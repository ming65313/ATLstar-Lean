// Run after lake build in project 05. No npm packages required.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const docs = path.resolve(__dirname, "../../docs/opt");
const cwd = path.resolve(__dirname, "../lean");
const html = fs.readFileSync(path.join(docs, "index.html"), "utf8");
const build=require(path.join(docs,"engine.js"));
const samples = [...html.split("</select>")[0].matchAll(/<option value="([^"]+)">/g)]
  .map(m => m[1].replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&amp;", "&"));
assert.equal(samples.length,9);
const dir=fs.mkdtempSync(path.join(cwd,".lake","web-"));
const file=path.join(dir,"Replay.lean");
let count=0;
function answer(src,kind){
  const it=build(2).decide(src);
  for(;;){
    const {value,done}=it.next();
    if(!done)continue;
    assert.equal(value.kind,kind,src);
    assert(value.stats.verified);
    if(kind==="proof"){
      const engine=build(2),pr=engine.replay(src,value);
      if(!count)assert.deepEqual(pr.instructions.map(r=>r[0]).filter(k=>k===5||k===6),[6,5]);
      assert(value.stats.dpa>0&&value.stats.controller>0&&value.stats.tests.length===2);
      if(pr.lineCount<10000)assert(pr.transcript().includes("⊢"));
      console.log(src,value.stats.tests[0].removed+" deletion steps");
      fs.writeFileSync(file,engine.exportLean(pr));
      execFileSync("lake",["env","lean","--run",file],{cwd,stdio:"inherit"});
      count++;
      return pr;
    }
    const {initial,trace,transition}=value;
    const walk=trace.prefix.concat(trace.cycle,trace.cycle[0]);
    assert(trace.cycle.length&&walk[0]===initial);
    walk.slice(1).forEach((q,i)=>assert(transition[walk[i]].includes(q)));
    return value;
  }
}
try{
for(const [i,s] of samples.entries())answer(s,[6,7].includes(i)?"countermodel":"proof");
for(const s of ["<<a>> G p -> <<a>> X <<a>> G p","F G p -> G F p","G p <-> (p & X G p)","F p <-> (p | X F p)",
  "<<a>> p -> A p","A(p -> q) -> (<<a>> p -> <<a>> q)","!<<a>>X 0","<<a>>X p -> !<<b>>X !p","G(p -> q) -> (F p -> F q)",
  "<<a>> F p -> <<a>> F(p | q)","<<a>> p <-> p"])answer(s,"proof");
for(const s of ["p","X p -> p","(<<a>> X p & <<a>> X q) -> <<a>> X (p & q)",
  "G F p -> F G p","<<a>> G F p -> <<b>> G F p","E X p -> A X p",
  "<<a>>X p | <<b>>X !p","A (p U q) -> A G p"])answer(s,"countermodel");
assert.throws(()=>build(2).decide("<<c>> T").next());
console.log(count+" Lean certificates accepted");
// Independently compute one-step effectiveness from joint actions.
const names=['','a','b','a,b'];
function force(m,C){
 const groups=new Map();
 assert(!m.compact);
 m.transition[0].forEach((to,j)=>{
  const tuple=[j%m.moves[0],Math.floor(j/m.moves[0])];
  const key=tuple.filter((_,i)=>C&(1<<i)).join(',');
  groups.set(key,(groups.get(key)??true)&&m.labels[to].includes('p'));
 });
 return [...groups.values()].some(Boolean);
}
let pos=0,neg=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 const src='<<'+names[i]+'>> X p -> <<'+names[j]+'>> X p';
 const it=build(2).decide(src);
 let r; do{r=it.next()}while(!r.done);
 if((i&~j)===0){
  assert.equal(r.value.kind,'proof',src);build(2).replay(src,r.value);pos++;
 }else{
  assert.equal(r.value.kind,'countermodel',src);
  assert(force(r.value,i)&&!force(r.value,j),src);neg++;
 }
}
console.log(pos+" inclusion proofs and "+neg+" voting countermodels verified");

}finally{
  if(fs.existsSync(file))fs.unlinkSync(file);
  fs.rmdirSync(dir);
}
