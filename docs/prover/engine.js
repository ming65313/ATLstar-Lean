function agentName(idx){
  return idx < 26 ? String.fromCharCode(97 + idx) : "a" + (idx + 1);
}
function agentNameLatex(idx){
  return idx < 26 ? String.fromCharCode(97 + idx) : "a_{" + (idx + 1) + "}";
}
function formatAgentSet(n){
  if(n <= 8) return "{" + Array.from({length:n}, (_,i)=>agentName(i)).join(", ") + "}";
  return "{" + agentName(0) + ", " + agentName(1) + ", …, " + agentName(n-1) + "} (" + n + " agents)";
}
function formatAgentSetLatex(n){
  if(n <= 8) return "N = \\{" + Array.from({length:n}, (_,i)=>agentNameLatex(i)).join(", ") + "\\}";
  return "N = \\{" + agentNameLatex(0) + ", " + agentNameLatex(1) + ", \\ldots, " + agentNameLatex(n-1) + "\\}\\;(" + n + "\\text{ agents})";
}

function createOptEngine(numAgents,synthesize=globalThis.synthesize,checkPath=globalThis.checkPath){
  const N = numAgents;
  const grand = (1n << BigInt(N)) - 1n;
  let budget=300000;
  const forms=[], ids=new Map(), memo=new Map();

  function form(code,...args){
    const key=[code,...args.map(v=>typeof v==="object"?"f"+v.id:String(v))].join(",");
    if(!ids.has(key)){
      ids.set(key,{code,args,id:forms.length});
      forms.push([code,...args.map(v=>typeof v==="object"?v.id:v)]);
    }
    return ids.get(key);
  }

  const a=i=>form(0,i), bot=form(1), n=p=>form(2,p), and=(p,q)=>form(3,p,q),
    can=(c,p)=>form(4,BigInt(c),p), x=p=>form(5,p), u=(p,q)=>form(6,p,q);
  const top=n(bot),
    or=(p,q)=>n(and(n(p),n(q))),
    imp=(p,q)=>n(and(p,n(q))),
    iff=(p,q)=>and(imp(p,q),imp(q,p)),
    f=p=>u(top,p),
    g=p=>n(f(n(p))),
    A=p=>can(0n,p),
    E=p=>n(A(n(p))),
    ag=p=>A(g(p)),
    ax=p=>A(x(p)),
    ex=p=>E(x(p)),
    eg=p=>E(g(p)),
    step=(c,p)=>can(BigInt(c),x(p));

  const all=ps=>ps.length?ps.reduceRight((q,p)=>and(p,q)):top;
  const isImp=p=>p.code===2&&p.args[0].code===3&&p.args[0].args[1].code===2;
  const ip=p=>[p.args[0].args[0],p.args[0].args[1].args[0]];
  const gb=p=>p.args[0].args[1].args[0];

  function state(p){
    return p.code===0||p.code===1||p.code===4||
      (p.code===2&&state(p.args[0]))||
      (p.code===3&&p.args.every(state));
  }
  function someLetter(p,letters){
    return p.code===0?letters.has(p.args[0]):p.args.some(t=>typeof t==="object"&&someLetter(t,letters));
  }
  function rename(p,table){
    if(p.code===0)return table.get(p.args[0])??p;
    return form(p.code,...p.args.map(q=>typeof q==="object"?rename(q,table):q));
  }
  function collectAtoms(p,out=new Set()){
    if(p.code===0)out.add(p.args[0]);
    else for(const arg of p.args)if(typeof arg==="object")collectAtoms(arg,out);
    return out;
  }

  function cache(name,fn){
    return (...args)=>{
      let map=memo;
      for(const v of [name,...args]){
        if(!map.has(v))map.set(v,new Map());
        map=map.get(v);
      }
      if(!map.has(null))map.set(null,fn(...args));
      return map.get(null);
    };
  }
  const countNodes=cache("count",p=>1+p.args.reduce((s,v)=>s+(typeof v==="object"?countNodes(v):0),0));
  function line(result,row,...deps){if(--budget<0)throw Error("Proof budget reached.");return {result,row,deps};}

  const AXIOM_META=[
    {tag:0, name:"P1", stateMask:[0,0,0], coal:0},
    {tag:1, name:"P2", stateMask:[0,0,0], coal:0},
    {tag:2, name:"P3", stateMask:[0,0,0], coal:0},
    {tag:3, name:"P4", stateMask:[0,0,0], coal:0},
    {tag:4, name:"P5", stateMask:[0,0,0], coal:0},
    {tag:5, name:"P6", stateMask:[0,0,0], coal:0},
    {tag:6, name:"P7", stateMask:[0,0,0], coal:0},
    {tag:7, name:"P8", stateMask:[0,0,0], coal:0},
    {tag:8, name:"T1", stateMask:[0,0,0], coal:0},
    {tag:9, name:"T2", stateMask:[0,0,0], coal:0},
    {tag:10,name:"T3", stateMask:[0,0,0], coal:0},
    {tag:11,name:"T4", stateMask:[0,0,0], coal:0},
    {tag:12,name:"T5", stateMask:[0,0,0], coal:0},
    {tag:13,name:"T6", stateMask:[0,0,0], coal:0},
    {tag:14,name:"T7", stateMask:[0,0,0], coal:0},
    {tag:15,name:"T8", stateMask:[0,0,0], coal:0},
    {tag:20,name:"A1", stateMask:[0,0,0], coal:0},
    {tag:21,name:"A2", stateMask:[0,0,0], coal:0},
    {tag:22,name:"A3", stateMask:[0,0,0], coal:0},
    {tag:23,name:"A4", stateMask:[0,0,0], coal:0},
    {tag:24,name:"A5", stateMask:[1,0,0], coal:0},
    {tag:25,name:"A6", stateMask:[0,0,0], coal:0},
    {tag:26,name:"Grand",stateMask:[0,0,0]}
  ];
  const base=cache("base",(tag,p=bot,q=bot,r=bot)=>{
    let result;
    switch(tag){
      case 0: result=imp(p,imp(q,p));break;
      case 1: result=imp(imp(p,imp(q,r)),imp(imp(p,q),imp(p,r)));break;
      case 2: result=imp(imp(p,r),imp(imp(n(p),r),r));break;
      case 3: result=top;break;
      case 4: result=imp(p,n(n(p)));break;
      case 5: result=imp(p,imp(q,and(p,q)));break;
      case 6: result=imp(n(p),n(and(p,q)));break;
      case 7: result=imp(n(q),n(and(p,q)));break;
      case 8: result=iff(f(n(n(p))),f(p));break;
      case 9: result=iff(x(n(p)),n(x(p)));break;
      case 10: result=imp(x(imp(p,q)),imp(x(p),x(q)));break;
      case 11: result=imp(g(imp(p,q)),imp(g(p),g(q)));break;
      case 12: result=imp(g(p),all([p,x(p),x(g(p))]));break;
      case 13: result=imp(g(imp(p,x(p))),imp(p,g(p)));break;
      case 14: result=iff(u(p,q),or(q,and(p,x(u(p,q)))));break;
      case 15: result=imp(u(p,q),f(q));break;
      case 20: result=imp(A(imp(p,q)),imp(A(p),A(q)));break;
      case 21: result=imp(A(p),p);break;
      case 22: result=imp(A(p),A(A(p)));break;
      case 23: result=imp(p,A(E(p)));break;
      case 24:
        if(!state(p))throw Error("Invalid A5.");
        result=imp(p,A(p));break;
      case 25: result=imp(ax(p),x(A(p)));break;
      case 26: result=iff(can(grand,p),E(p));break;
      default: throw Error("Unknown axiom tag.");
    }
    return line(result,tag===26?[4,p.id]:[0,tag,p.id,q.id,r.id]);
  });

  const mp=cache("mp",(p,q)=>{
    const [input,result]=ip(q.result);
    if(p.result!==input)throw Error("MP mismatch.");
    return line(result,[1,input.id,result.id],p,q);
  });

  const nec=cache("nec",(m,pr)=>line(m(pr.result),[m===A?3:2,pr.result.id],pr));
  function us(proof,entries){
    const seen=new Set(), clean=[];
    for(const [atomId,repl] of entries){
      if(seen.has(atomId)||!state(repl))throw Error("Invalid US.");
      seen.add(atomId);clean.push([atomId,repl]);
    }
    const out=rename(proof.result,new Map(clean));
    return line(out,[7,proof.result.id,...clean.flatMap(([id,f])=>[id,f.id])],proof);
  }

  const assume=cache("assume",p=>line(p,null));
  const hypotheses=cache("hypotheses",l=>l.row?new Set(l.deps.flatMap(d=>[...hypotheses(d)])):new Set([l.result]));
  const discharge=cache("discharge",(p,l)=>{
    if(!hypotheses(l).has(p))return mp(l,base(0,l.result,p));
    if(l.result===p){
      const pp=imp(p,p);
      return mp(base(0,p,p),mp(base(0,p,pp),base(1,p,pp,p)));
    }
    const [da,db]=l.deps;
    return mp(discharge(p,da),mp(discharge(p,db),base(1,p,da.result,l.result)));
  });

  const pair=(p,q)=>mp(q,mp(p,base(5,p.result,q.result)));
  const dist=(m,p,q)=>base(m===A?20:m===g?11:10,p,q);
  const customAtomToId=new Map(), customIdToName=new Map();
  let nextCustomAtom=1000000;
  function resolveAtom(t){
    const idx=baseAtoms.indexOf(t);
    if(idx>=0)return a(idx);
    if(/^p[1-9]\d{0,5}$/.test(t)){
      const num=Number(t.slice(1));
      if(num>=5&&num<1000000)return a(num);
    }
    if(/^[a-z]\d*$/.test(t)){
      if(!customAtomToId.has(t)){
        const id=nextCustomAtom++;
        customAtomToId.set(t,id);
        customIdToName.set(id,t);
      }
      return a(customAtomToId.get(t));
    }
    return null;
  }
  function normalizeInput(raw){
    let s=String(raw||"");
    // Strip outer LaTeX math delimiters and line breaks
    s=s.replace(/\\\\/g," ").replace(/\\\[|\\\]|\\\(|\\\)|\$\$|\$/g," ");
    // Strip LaTeX sizing and spacing macros (never strip '~' since TATL uses '~' for negation)
    s=s.replace(/\\(?:left|right|biggl|biggr|Biggl|Biggr|bigl|bigr|Bigl|Bigr|bigg|Bigg|big|Big)\b/g," ");
    s=s.replace(/\\(?:quad|qquad|enspace|thinspace)\b/g," ");
    s=s.replace(/\\[,;:! ]/g,"");
    // LaTeX coalition brackets
    s=s.replace(/\\langle\s*\\langle/g,"<<").replace(/\\rangle\s*\\rangle/g,">>");
    s=s.replace(/\\ll\b/g,"<<").replace(/\\gg\b/g,">>");
    // LaTeX temporal / modal / font wrappers
    s=s.replace(/\\mathbin\s*\{\s*\\(?:mathrm|mathsf|mathbf|mathcal|text)\s*\{\s*U\s*\}\s*\}/g," U ");
    s=s.replace(/\\(?:mathrm|mathsf|mathbf|mathcal|text|operatorname)\s*\{\s*([UXFGAE])\s*\}/g," $1 ");
    s=s.replace(/\\(?:mathit|mathrm|mathsf|mathbf|text)\s*\{\s*([a-zA-Z]\w*)\s*\}/g," $1 ");
    // LaTeX connectives & constants
    s=s.replace(/\\(?:leftrightarrow|iff|Leftrightarrow)\b/g," <-> ");
    s=s.replace(/\\(?:rightarrow|to|implies|Rightarrow)\b/g," -> ");
    s=s.replace(/\\(?:land|wedge)\b/g," & ");
    s=s.replace(/\\(?:lor|vee)\b/g," | ");
    s=s.replace(/\\(?:neg|lnot|sim)\b/g," ! ");
    s=s.replace(/\\top\b/g," T ");
    s=s.replace(/\\bot\b/g," 0 ");
    s=s.replace(/\\(?:Box|square)\b/g," G ");
    s=s.replace(/\\(?:Diamond|lozenge)\b/g," F ");
    s=s.replace(/\\(?:bigcirc|circ)\b/g," X ");
    s=s.replace(/\\(?:varnothing|emptyset)\b/g,"");
    // LaTeX subscripts on atoms/agents: a_{27} -> a27, p_1 -> p1
    s=s.replace(/([a-z])_\{\s*(\d+)\s*\}/g,"$1$2").replace(/([a-z])_(\d+)/g,"$1$2");
    // Unicode & ASCII aliases
    s=s.replaceAll("⟨⟨","<<").replaceAll("⟩⟩",">>").replaceAll("∧","&").replaceAll("∨","|")
      .replaceAll("□","G").replaceAll("◇","F").replaceAll("¬","!").replaceAll("⊥","0")
      .replaceAll("⊤","T").replaceAll("→","->").replaceAll("↔","<->")
      .replaceAll("<=>","<->").replaceAll("=>","->");
    // Strip optional braces inside << ... >> (e.g. <<{a,b}>>)
    s=s.replace(/<<([^>]*)>>/g,(_,inner)=>"<<"+inner.replace(/[{}]/g,"")+">>");
    // Grouping brackets
    s=s.replaceAll("[","(").replaceAll("]",")");
    return s;
  }
  function parse(src){
    src=normalizeInput(src);
    const tokens=src.match(/<->|->|<<|>>|[a-z]\d*|\S/g)||[];
    if(!tokens.length)throw Error("Enter a formula.");
    let i=0;
    function take(v){if(tokens[i]===v){i++;return true;}return false;}
    function expect(v){if(!take(v))throw Error("Expected '"+v+"' near token "+(i+1)+".");}
    function unary(){
      if(take("(")){const p=expr(0);expect(")");return p;}
      if(take("<<")){
        let mask=0n;
        if(!take(">>")){
          do{
            const tok=tokens[i++];
            if(tok==="N"){mask|=grand;continue;}
            const j=Array.from({length:N},(_,k)=>agentName(k)).indexOf(tok);
            if(j<0){
              const needed=/^[a-z]$/.test(tok)?(tok.charCodeAt(0)-96):(/^a(\d+)$/.test(tok)?Number(tok.slice(1)):null);
              const hint=needed&&needed<=100?" Increase Agents (n) to at least "+needed+".":" Check Agents (n).";
              throw Error("Unknown agent '"+(tok??"")+"'."+hint);
            }
            mask|=1n<<BigInt(j);
          }while(take(","));
          expect(">>");
        }
        return can(mask,unary());
      }
      const t=tokens[i++];
      if(t==="T")return top;
      if(t==="0")return bot;
      const op={"!":n,"~":n,X:x,F:f,G:g,A,E}[t];
      if(op)return op(unary());
      const atom=resolveAtom(t||"");
      if(atom)return atom;
      throw Error("Unexpected token '"+(t??"")+"' at position "+i+".");
    }
    function expr(min){
      let p=unary();
      while(true){
        const k=["<->","->","|","&","U"].indexOf(tokens[i]);
        if(k<min)return p;
        i++;p=[iff,imp,or,and,u][k](p,expr(k));

      }
    }
    const goal=expr(0);
    if(i!==tokens.length)throw Error("Unexpected trailing token '"+tokens[i]+"'.");
    return goal;
  }
  const baseAtoms=["p","q","r","s","t"];
  const atomName=id=>baseAtoms[id]??customIdToName.get(id)??("p"+id);
  function coalitionMembers(mask, latex=false){
    const res=[];
    for(let i=0;i<N;i++){
      if(((mask>>BigInt(i))&1n)===1n)res.push(latex?agentNameLatex(i):agentName(i));
    }
    return res.join(",");
  }

  function render(root,format="unicode"){
    const ascii=format==="tatl", latex=format==="latex";
    const sym=latex
      ? {top:"\\top",bot:"\\bot",and:"\\land",or:"\\lor",imp:"\\to",iff:"\\leftrightarrow",not:"\\neg ",until:"\\mathbin{\\mathrm{U}}"}
      : ascii
        ? {top:"T",bot:"~T",and:"&",or:"|",imp:"->",not:"~",until:"U"}
        : {top:"⊤",bot:"⊥",and:"∧",or:"∨",imp:"→",iff:"↔",not:"¬",until:"U"};
    const pref=op=>op+" ";
    const inf=(p,op,q,outer)=>outer
      ? disp(p,false)+" "+sym[op]+" "+disp(q,false)
      : "("+disp(p,false)+" "+sym[op]+" "+disp(q,false)+")";
    const getImp=p=>isImp(p)?ip(p):null;
    function dispAtom(id){
      const nm=atomName(id);
      if(!latex)return nm;
      const [,bs,idx]=/^(.+?)(\d+)$/.exec(nm)??[null,nm];
      const pr=bs.length===1?bs:"\\mathit{"+bs+"}";
      return idx===undefined?pr:pr+"_{"+idx+"}";
    }
    function strat(mask){
      const mem=coalitionMembers(mask, latex);
      if(ascii)return "<<"+mem+">>";
      if(mask===0n)return pref("A");
      return latex?"\\langle\\!\\langle "+mem+"\\rangle\\!\\rangle ":"⟨⟨"+mem+"⟩⟩ ";
    }
    function disp(p,outer=false){
      const [l,r]=p.args;
      if(p===top)return sym.top;
      if(p===bot)return sym.bot;
      switch(p.code){
        case 0:return dispAtom(l);
        case 3:{
          const ll=getImp(l),rr=getImp(r);
          if(!ascii&&ll&&rr&&ll[0]===rr[1]&&ll[1]===rr[0])return inf(ll[0],"iff",ll[1],outer);
          return inf(l,"and",r,outer);
        }
        case 4:{
          const inner=disp(r,false);
          if(ascii&&/^[a-z]/.test(inner))return strat(l)+" "+inner;
          return strat(l)+inner;
        }
        case 5:return pref("X")+disp(l,false);
        case 6:return l===top?pref("F")+disp(r,false):inf(l,"until",r,outer);
        case 2:{
          if(l.code===6&&l.args[0]===top&&l.args[1].code===2)return pref("G")+disp(l.args[1].args[0],false);
          if(!ascii&&l.code===4&&l.args[0]===0n&&l.args[1].code===2)return pref("E")+disp(l.args[1].args[0],false);
          const pr=getImp(p);
          if(pr){
            const [lhs,rhs]=pr, inner=lhs.args[0];
            const abbrev=lhs===top || (lhs.code===2 && inner.args[1]?.code===2 &&
              ((inner.code===6 && inner.args[0]===top)||(inner.code===4 && inner.args[0]===0n)));
            return lhs.code===2&&!abbrev?inf(inner,"or",rhs,outer):inf(lhs,"imp",rhs,outer);
          }
          return sym.not+disp(l,false);
        }
      }
    }
    return disp(root, !ascii);
  }

  const TAG_NAMES=Object.fromEntries(AXIOM_META.map(m=>[m.tag,m.name]));
  const RULE_NAMES=[null,"MP","Nec-G","Nec-A","Grand","Memory (M_f)","Witness (W_s)","US"];
  function compileProof(rootLine){
    const instructions=[], conclusions=[], references=[], seen=new Map(), pending=[[rootLine,false]];
    let hasM=false, hasW=false;
    while(pending.length){
      const [item,ready]=pending.pop();
      if(item!==rootLine&&seen.has(item.result))continue;
      if(!ready){
        pending.push([item,true],...item.deps.slice().reverse().map(d=>[d,false]));
        continue;
      }
      instructions.push(item.row);
      conclusions.push(item.result);
      references.push(item.deps.map(d=>seen.get(d.result)));
      seen.set(item.result,instructions.length);
      if(item.row[0]===5)hasM=true;
      if(item.row[0]===6)hasW=true;
    }
    const byId=new Map([...ids.values()].map(t=>[t.id,t]));
    function atomLatex(id){
      const nm=atomName(id);
      const [,bs,idx]=/^(.+?)(\d+)$/.exec(nm)??[null,nm];
      const pr=bs.length===1?bs:"\\mathit{"+bs+"}";
      return idx===undefined?pr:pr+"_{"+idx+"}";
    }
    function parameters(row){
      const result=[],text=i=>render(byId.get(row[i]));
      if(row[0]===6){
        for(let j=1;j<row.length;j+=5)
          result.push((row[j+1]?"+":"−")+" {"+coalitionMembers(row[j])+"} · goal "+text(j+2)+" · start "+text(j+3)+" · continue "+text(j+4));
      }else if(row[0]===5||row[0]===7){
        for(let j=2;j<row.length;j+=2)
          result.push(atomName(row[j])+(row[0]===5?" ← ":" ↦ ")+text(j+1));
      }
      return result;
    }
    function parametersLatex(row){
      const result=[],tex=i=>render(byId.get(row[i]),"latex");
      if(row[0]===6){
        for(let j=1;j<row.length;j+=5){
          const sign=row[j+1]?"+":"-";
          const mem=coalitionMembers(row[j],true);
          const coal=mem?"\\{"+mem+"\\}":"\\varnothing";
          result.push("("+sign+",\\,"+coal+"),\\;\\text{goal: }"+tex(j+2)+",\\; s: "+tex(j+3)+",\\; c: "+tex(j+4));
        }
      }else if(row[0]===5||row[0]===7){
        const arrow=row[0]===5?"\\leftarrow":"\\mapsto";
        for(let j=2;j<row.length;j+=2)
          result.push(atomLatex(row[j])+" "+arrow+" "+tex(j+1));
      }
      return result;
    }
    const rawLatex=render(rootLine.result,"latex");
    const tatlState=state(rootLine.result)?rootLine.result:A(rootLine.result);
    return {
      instructions, conclusions, references,
      target:rootLine.result,
      lineCount:instructions.length,
      nodeCount:countNodes(rootLine.result),
      hasM, hasW,
      unicode:render(rootLine.result,"unicode"),
      rawLatex,
      latex:"\\[\n"+rawLatex+"\n\\]",
      tatl:render(n(tatlState),"tatl"),
      transcript(){
        const out=["H_opt   N = "+formatAgentSet(N),"⊢ "+this.unicode,""];
        for(let j=0;j<instructions.length;j++){
          const row=instructions[j],name=row[0]===0?TAG_NAMES[row[1]]:RULE_NAMES[row[0]];
          out.push((j+1)+". "+render(conclusions[j])+"    ["+name+" "+references[j].join(", ")+"]");
          for(const detail of parameters(row))out.push("    "+detail);
        }
        return out.join("\n");
      },
      page(start,size){
        return conclusions.slice(start-1,start-1+size).map((fObj,idx)=>{
          const off=start-1+idx, row=instructions[off], kind=row[0];
          const rule=kind===0?TAG_NAMES[row[1]]:RULE_NAMES[kind];
          return {
            line:off+1, rule, refs:references[off],
            parameters:parameters(row),
            parametersLatex:parametersLatex(row),
            unicode:render(fObj,"unicode"),
            latex:render(fObj,"latex")
          };
        });
      }
    };
  }

  function jsonWithBigInt(val){
    if(typeof val==="bigint")return val.toString();
    if(Array.isArray(val))return "["+val.map(jsonWithBigInt).join(",")+"]";
    return JSON.stringify(val);
  }

  function exportLean(compiled){
    const idMap=new Map(), rows=[];
    const childCols=code=>code===2||code===5?[1]:code===3||code===6?[1,2]:code===4?[2]:[];
    function reindex(k){
      if(idMap.has(k))return idMap.get(k);
      const row=forms[k].slice();
      for(const idx of childCols(row[0]))row[idx]=reindex(row[idx]);
      const slot=rows.length;
      rows.push(row);idMap.set(k,slot);
      return slot;
    }
    const recs=compiled.instructions.map((src,index)=>{
      const row=src.slice(), kind=row[0];
      let cols;
      if(kind===5||kind===7){
        cols=[1];for(let i=3;i<row.length;i+=2)cols.push(i);
      }else if(kind===6){
        cols=[];for(let i=3;i<row.length;i+=5)cols.push(i,i+1,i+2);
      }else{
        cols=[[2,3,4],[1,2],[1],[1],[1]][kind];
      }
      for(const idx of cols)row[idx]=reindex(row[idx]);
      return [reindex(compiled.conclusions[index].id),compiled.references[index].length,
        ...compiled.references[index].map(r=>index-r),...row];
    });
    const wireStr=jsonWithBigInt([rows,[recs,reindex(compiled.target.id)]]);
    return `import ATLstarOpt.Lines
import Lean.Data.Json

open ATLstar ATLstar.Formula Lean

abbrev F := Formula ${N}
abbrev Ins := Opt.Instruction ${N}
abbrev Row := List Nat

private def decodeFormulas (rows : List Row) : Option (Array F) := do
  let mut fs : Array F := #[]
  for row in rows do
    let a ← match row with
      | [0, p] => some (.atom p)
      | [1] => some .bot
      | [2, i] => Formula.neg <$> fs[i]?
      | [3, i, j] => Formula.conj <$> fs[i]? <*> fs[j]?
      | [4, c, i] => Formula.can (BitVec.ofNat ${N} c) <$> fs[i]?
      | [5, i] => Formula.nextTime <$> fs[i]?
      | [6, i, j] => Formula.untilF <$> fs[i]? <*> fs[j]?
      | _ => none
    fs := fs.push a
  return fs

private def tags : Array AxiomTag := #[.p1,.p2,.p3,.p4,.p5,.p6,.p7,.p8,
  .t1,.t2,.t3,.t4,.t5,.t6,.t7,.t8,.c1,.c2,.c3,.c4,.a1,.a2,.a3,.a4,.a5,.a6,.lc]

private def updates (fs : Array F) : Row → Option (List (Nat × F))
  | [] => some []
  | p :: i :: rest => do return (p, ← fs[i]?) :: (← updates fs rest)
  | _ => none

private def requests (fs : Array F) : Row → Option (List (Opt.Request ${N}))
  | [] => some []
  | c :: pos :: g :: s :: t :: rest => do
      guard (pos ≤ 1)
      return ⟨BitVec.ofNat ${N} c, pos == 1, ← fs[g]?, ← fs[s]?, ← fs[t]?⟩ :: (← requests fs rest)
  | _ => none

private def instruction (fs : Array F) : Row → Option Ins
  | [0, t, i, j, k] => do return .base (← tags[t]?) (← fs[i]?) (← fs[j]?) (← fs[k]?)
  | [1, i, j] => do return .mp (← fs[i]?) (← fs[j]?)
  | [2, i] => do return .necG (← fs[i]?)
  | [3, i] => do return .necA (← fs[i]?)
  | [4, i] => do return .grand (← fs[i]?)
  | 5 :: goal :: rest => do return .memory (← updates fs rest) (← fs[goal]?)
  | 6 :: rest => do
      let rs ← requests fs rest
      return .witness rs.length rs.get
  | 7 :: a :: rest => do return .us (← updates fs rest) (← fs[a]?)
  | _ => none

private def decodeLine (fs : Array F) : Row → Option (Opt.Line ${N})
  | target :: k :: rest => do
      return ⟨← instruction fs (rest.drop k), rest.take k, ← fs[target]?⟩
  | _ => none

private def verify (wire : String) : Except String Nat := do
  let (frows, irows, target) ← Json.parse wire >>= fromJson? (α := List Row × List Row × Nat)
  let some (proof, goal) := (do
    let fs ← decodeFormulas frows
    let proof ← irows.mapM (decodeLine fs)
    return (proof, ← fs[target]?)) | throw "Malformed proof input"
  if ATLstar.Opt.checkLines proof goal then return proof.length
  throw "ATLstar.Opt.checkLines rejected the proof"

private def wire := r#"${wireStr}"#

def main : IO Unit := do
  match verify wire with
  | .ok n => IO.println s!"ATLstar.Opt.checkLines accepted {n} instructions"
  | .error e => throw (IO.userError e)
`;
  }
  function memory(pr,entries){
    if(!isImp(pr.result))return;
    const [condition,goal]=ip(pr.result),bits=new Set(entries.map(e=>e[0]));
    const test=t=>t.code===4?!someLetter(t,bits):t.code<=1||
      ((t.code===2||t.code===3)&&t.args.every(test));
    if(bits.size!==entries.length||!state(goal)||someLetter(goal,bits)||!entries.every(e=>test(e[1])))return;
    const init=all(entries.map(([i])=>n(a(i))));
    const laws=all(entries.map(([i,t])=>and(imp(t,ax(a(i))),imp(n(t),ax(n(a(i)))))));
    if(condition===and(init,ag(laws)))return line(goal,[5,goal.id,...entries.flatMap(([j,t])=>[j,t.id])],pr);
  }
  function witness(pr,slots){
    const bad=[],clauses=[],row=[6];
    for(const [c,b,t,s,h] of slots){
      if(c<0n||c>grand||![0,1].includes(b)||!state(s)||!state(h))return;
      const signed=p=>b?p:n(p);
      row.push(c,b,t.id,s.id,h.id);
      bad.push(n(and(s,h)));
      clauses.push(imp(and(signed(can(c,t)),and(s,x(g(h)))),signed(t)));
    }
    slots.forEach(([c,b,,s,h],i)=>slots.forEach(([d,e,,v,z],j)=>{
      if(b===e?i<j&&(!b||(c&d)!==0n):b&&(c&~d)!==0n)
        bad.push(n(and(or(s,h),or(v,z))));
    }));
    if(pr.result===all(bad))return line(eg(all(clauses)),row,pr);
  }
  function serialize(c){
    const rows=[],used=new Set();
    function add(t){
      if(used.has(t.id))return;
      used.add(t.id);
      for(const u of t.args)if(typeof u==="object")add(u);
      rows.push([t.id,...forms[t.id]]);
    }
    const byId=new Map([...ids.values()].map(t=>[t.id,t]));
    c.conclusions.forEach(add);
    c.instructions.forEach(r=>{
      const addAt=i=>add(byId.get(r[i]));
      if(r[0]===0)[2,3,4].forEach(addAt);
      if(r[0]===5||r[0]===7)for(let j=3;j<r.length;j+=2)addAt(j);
      if(r[0]===6)for(let j=3;j<r.length;j+=5)[j,j+1,j+2].forEach(addAt);
    });
    return {kind:"proof",rows,steps:c.instructions.map((row,i)=>[c.conclusions[i].id,row,c.references[i]])};
  }
  function replay(src,packet){
    const table=new Map(),proof=[];
    const get=i=>{if(!table.has(i))throw Error("Missing formula");return table.get(i);};
    for(const [id,op,l,r] of packet.rows){
      if(op===4&&(l<0n||l>grand))throw Error("Bad coalition");
      table.set(id,[()=>a(l),()=>bot,()=>n(get(l)),()=>and(get(l),get(r)),
        ()=>can(l,get(r)),()=>x(get(l)),()=>u(get(l),get(r))][op]());
    }
    budget=Infinity;
    for(const [id,row,refs] of packet.steps){
      const [first,second]=refs.map(j=>proof[j-1]);
      const [op,k,b,c,d]=row;
      let pr;
      switch(op){
        case 0:pr=base(k,get(b),get(c),get(d));break;
        case 1:if(isImp(second.result))pr=mp(first,second);break;
        case 2:case 3:pr=nec(op===2?g:A,first);break;
        case 4:pr=base(26,get(k));break;
        case 5:case 7:{
          const entries=[];
          for(let j=2;j<row.length;j+=2)entries.push([row[j],get(row[j+1])]);
          pr=op===5?memory(first,entries):us(first,entries);break;
        }
        case 6:{
          const slots=[];
          for(let j=1;j<row.length;j+=5)slots.push([row[j],row[j+1],get(row[j+2]),get(row[j+3]),get(row[j+4])]);
          pr=witness(first,slots);break;
        }
      }
      if(!pr||pr.result!==get(id)||pr.deps.length!==refs.length)throw Error("Invalid line "+(proof.length+1));
      proof.push(pr);
    }
    if(proof.at(-1)?.result!==parse(src))throw Error("Wrong conclusion");
    return {...compileProof(proof.at(-1)),stats:packet.stats};
  }

  function problem(goal){
    const phi=state(goal)?goal:A(goal),atoms=[...collectAtoms(phi)];
    let next=10000000;
    const names=new Map(),slots=[],universal=[],sub=[],substitution=[];
    function hat(t){
      if(t.code===4){
        if(!names.has(t)){
          const [c,path]=t.args,body=hat(path),name=next++;
          names.set(t,a(name));substitution.push([name,t]);sub.push({name,t});
          for(const pos of [true,false]){
            const record={name,c,pos,goal:body,path};
            (c===(pos?0n:grand)?universal:slots).push(record);
          }
        }
        return names.get(t);
      }
      return form(t.code,...t.args.map(v=>typeof v==="object"?hat(v):v));
    }
    const target=hat(phi),vars=atoms.concat(sub.map(r=>r.name)),letters=[],markers=[];
    function alphabet(i,val){
      if(i===vars.length){letters.push({id:letters.length,val:new Map(val)});return;}
      for(const b of [false,true]){val.set(vars[i],b);alphabet(i+1,val);}
    }
    alphabet(0,new Map());
    function legal(v,positive,negative){
      if(v.length===slots.length){markers.push({id:markers.length,v});return;}
      const {c,pos}=slots[v.length];
      legal([...v,0],positive,negative);
      if(pos?((c&positive)!==0n||(negative!==null&&(c&~negative)!==0n)):
        (negative!==null||(positive&~c)!==0n))return;
      for(const b of [1,2])legal([...v,b],pos?positive|c:positive,pos?negative:c);
    }
    legal([],0n,null);
    return {goal,phi,atoms,vars,letters,markers,slots,universal,target,sub,substitution,fresh:next};
  }

  // Boolean consequences with a shared Hilbert DAG. Only the atoms of the
  // Boolean skeleton can be split. Each propagation uses a constant template.
  const idProof=cache("identity",p=>discharge(p,assume(p)));
  function absurd(positive,negative,target){
    const p=positive.result;
    if(negative.result!==n(p))throw Error("Contradictory literals expected");
    return mp(positive,mp(negative,base(6,p,n(target))));
  }
  const dne=cache("dne",p=>{
    const h=assume(n(n(p))),k=assume(n(p));
    return discharge(h.result,mp(discharge(k.result,absurd(k,h,p)),mp(idProof(p),base(2,p,bot,p))));
  });
  const project=cache("project",(p,q,i)=>{
    const t=i?q:p,z=and(p,q),h=assume(z),k=assume(n(t));
    const fail=mp(k,base(i?7:6,p,q));
    return discharge(z,mp(discharge(k.result,absurd(h,fail,t)),mp(idProof(t),base(2,t,bot,t))));
  });
  function both(pr){
    const [p,q]=pr.result.args;
    return [mp(pr,project(p,q,0)),mp(pr,project(p,q,1))];
  }
  const reject=cache("reject",(p,q,i)=>{
    const h=assume(n(and(p,q))),k=assume(i?q:p),s=assume(i?p:q);
    const conflict=absurd(i?pair(s,k):pair(k,s),h,n(s.result));
    const from=discharge(s.result,conflict);
    return discharge(h.result,discharge(k.result,mp(idProof(n(s.result)),mp(from,base(2,s.result,bot,n(s.result))))));
  });
  function deduce(goal,premises=[]){
    const roots=[goal,...premises.map(pr=>pr.result)],nodes=new Set(),leaves=[];
    function walk(p){
      if(nodes.has(p))return;
      nodes.add(p);
      if(p.code===2||p.code===3)p.args.forEach(walk);
      else if(p!==bot)leaves.push(p);
    }
    roots.forEach(walk);
    // Derived X(Boolean) variables are forced after the primed basis.
    const late=t=>Number(t.code===5&&[1,2,3].includes(t.args[0].code));
    leaves.sort((a,b)=>late(a)-late(b));
    const positive=new Map(),negative=new Map(),trail=[];
    let clash=null;
    function put(p,b,pr){
      if(clash)return;
      const map=b?positive:negative,other=b?negative:positive;
      if(map.has(p))return;
      if(pr.result!==(b?p:n(p)))throw Error("Bad Boolean reason");
      if(other.has(p)){
        clash=b?absurd(pr,other.get(p),goal):absurd(other.get(p),pr,goal);return;
      }
      map.set(p,pr);trail.push([map,p]);
    }
    const neg=(p,pr)=>put(p,false,pr),yes=(p,pr)=>put(p,true,pr);
    neg(bot,base(3));
    for(const pr of premises)yes(pr.result,pr);
    function close(){
      let changed;
      do{
        const size=trail.length;
        for(const t of nodes){
          if(clash)return clash;
          if(positive.has(goal))return positive.get(goal);
          const [p,q]=t.args,a=positive.get(t),b=negative.get(t);
          if(t.code===2){
            if(a)neg(p,a);
            else if(b&&!positive.has(p))yes(p,mp(b,dne(p)));
            if(!a&&negative.has(p))yes(t,negative.get(p));
            if(!b&&positive.has(p))neg(t,mp(positive.get(p),base(4,p)));
          }else if(t.code===3){
            const l=positive.get(p),r=positive.get(q);
            if(a){
              if(!l)yes(p,mp(a,project(p,q,0)));
              if(!r)yes(q,mp(a,project(p,q,1)));
            }else if(b){
              if(l&&!negative.has(q))neg(q,mp(l,mp(b,reject(p,q,0))));
              if(r&&!negative.has(p))neg(p,mp(r,mp(b,reject(p,q,1))));
            }else if(negative.has(p))neg(t,mp(negative.get(p),base(6,p,q)));
            else if(negative.has(q))neg(t,mp(negative.get(q),base(7,p,q)));
            else if(l&&r)yes(t,pair(l,r));
          }
        }
        changed=trail.length!==size;
      }while(changed&&!clash);
      if(clash)return clash;
      if(positive.has(goal))return positive.get(goal);
      const p=leaves.find(t=>!positive.has(t)&&!negative.has(t));
      if(!p)throw Error("Boolean countervaluation in proof extraction");
      function branch(b){
        const size=trail.length,h=assume(b?p:n(p));
        put(p,b,h);
        const pr=close();
        clash=null;
        while(trail.length>size){const [map,t]=trail.pop();map.delete(t);}
        return discharge(h.result,pr);
      }
      return mp(branch(false),mp(branch(true),base(2,p,bot,goal)));
    }
    const h=assume(n(goal));
    neg(goal,h);
    const result=close();
    if(!hypotheses(result).has(h.result))return result;
    return mp(discharge(h.result,result),mp(idProof(goal),base(2,goal,bot,goal)));
  }
  const necessX=cache("necessX",pr=>both(both(mp(nec(g,pr),base(12,pr.result)))[1])[0]);
  const push=cache("push",(op,pr)=>{
    const [s,t]=ip(pr.result);
    const necessary=op===x?necessX(pr):nec(op,pr);
    return mp(necessary,dist(op,s,t));
  });

  // Section 6. ROBDD operations over interleaved current/next types.
  function linearProof(xi,stats,hints=[]){
    const basis=[],index=new Map(),seen=new Set();
    function visit(t){
      if(seen.has(t))return;
      seen.add(t);
      if(t.code===4)throw Error("Nonlinear proof obligation");
      if([0,5,6].includes(t.code)){index.set(t,basis.length);basis.push(t);}
      for(const v of t.args)if(typeof v==="object")visit(v);
    }
    visit(xi);
    const nodes=[{i:Infinity},{i:Infinity}],unique=new Map(),memo=new Map(),negated=[1,0];
    function mk(i,l,h){
      if(l===h)return l;
      const key=[i,l,h].join(",");
      if(!unique.has(key)){unique.set(key,nodes.length);nodes.push({i,l,h});}
      return unique.get(key);
    }
    function inv(a){
      if(negated[a]!==undefined)return negated[a];
      const {i,l,h}=nodes[a];
      return negated[a]=mk(i,inv(l),inv(h));
    }
    function meet(a,b){
      if(!a||!b)return 0;
      if(a===1||a===b)return b;
      if(b===1)return a;
      const key=a+","+b;
      if(memo.has(key))return memo.get(key);
      const u=nodes[a],v=nodes[b],i=Math.min(u.i,v.i);
      const result=mk(i,meet(i===u.i?u.l:a,i===v.i?v.l:b),meet(i===u.i?u.h:a,i===v.i?v.h:b));
      memo.set(key,result);return result;
    }
    const join=(a,b)=>inv(meet(inv(a),inv(b)));
    const equal=(a,b)=>join(meet(a,b),meet(inv(a),inv(b)));
    const bool=cache("bool"+xi.id,(t,j=0)=>{
      const [l,r]=t.args;
      if(t===bot)return 0;
      if(t.code===2)return inv(bool(l,j));
      if(t.code===3)return meet(bool(l,j),bool(r,j));
      return mk(index.get(t)*2+j,0,1);
    });
    const masks=new Map();
    function remap(a,shift,remove){
      if(a<2)return a;
      const key=[a,shift,remove].join();
      if(masks.has(key))return masks.get(key);
      const {i,l,h}=nodes[a],p=remap(l,shift,remove),q=remap(h,shift,remove);
      const value=i%2===remove?join(p,q):mk(i+shift,p,q);
      masks.set(key,value);return value;
    }
    const bad=inv(bool(xi));
    const info={basis:basis.length,removed:0,traps:0};
    stats.push(info);
    if(!bad)return deduce(xi);
    // Short refutations: strengthen local type tests with derived T-clauses.
    // A successful propagation is already a Hilbert proof. Otherwise continue
    // with the full transition and fairness deletion below.
    if(hints.length){
      const extra=hints.slice();
      for(const t of seen){
        if(t.code===2&&t.args[0].code===6&&t.args[0].args[0]===top&&t.args[0].args[1].code===2)
          extra.push(base(12,gb(t)));
        if(t.code===6){
          extra.push(base(14,...t.args),base(15,...t.args));
          if(t.args[0]===top)extra.push(base(8,t.args[1]));
        }
        if(t.code===5){
          const v=t.args[0];
          if(v.code===2)extra.push(base(9,v.args[0]));
          if(v.code===3)extra.push(push(x,project(...v.args,0)),push(x,project(...v.args,1)),
            push(x,base(5,...v.args)),dist(x,v.args[1],v));
        }
      }
      const previous=budget;
      try{
        budget=16000;
        const proof=deduce(xi,extra);
        info.local=true;
        return proof;
      }catch(e){
        if(!["Proof budget reached.","Boolean countervaluation in proof extraction"].includes(e.message))throw e;
      }finally{budget=previous;}
    }
    let edges=1;
    const until=[],rules=[],sources=[];
    for(const t of basis){
      const [l,r]=t.args;
      if(t.code===5){edges=meet(edges,equal(bool(t),bool(l,1)));sources.push(l);}
      if(t.code===6){
        edges=meet(edges,equal(bool(t),join(bool(r),meet(bool(l),bool(t,1)))));
        rules.push(base(14,l,r));until.push(t);
      }
    }
    const pre=S=>remap(meet(edges,remap(S,1,-1)),0,1);
    const post=S=>remap(meet(edges,S),-1,0);
    const encoded=new Map([[0,bot],[1,top],[bad,n(xi)]]);
    function encode(d){
      if(encoded.has(d))return encoded.get(d);
      const {i,l,h}=nodes[d],t=basis[i/2];
      const lo=encode(l),hi=encode(h);
      const out=!l?(h===1?t:and(t,hi)):!h?(l===1?n(t):and(n(t),lo)):
        h===1?or(t,lo):l===1?or(n(t),hi):or(and(t,hi),and(n(t),lo));
      encoded.set(d,out);return out;
    }
    // Only retain types reachable from a falsifying type. This set is
    // successor-closed even before any eliminations, so all refutations
    // below are unconditional theorems.
    let alive=bad;
    for(;;){
      const more=join(alive,post(alive));
      if(more===alive)break;
      alive=more;
    }
    const excluded=[];
    function step(goal,extra){
      const coherence=[],seen=new Set();
      function distribute(t){
        if(seen.has(t))return;
        seen.add(t);
        const [p,q]=t.args;
        if(t===bot)coherence.push(necessX(base(3)),base(9,bot));
        if(t.code===2){coherence.push(base(9,p));distribute(p);}
        if(t.code===3){
          coherence.push(push(x,project(p,q,0)),push(x,project(p,q,1)),
            push(x,base(5,p,q)),dist(x,q,t));
          distribute(p);distribute(q);
        }
      }
      [...sources,...extra,...excluded.map(pr=>pr.result)].forEach(distribute);
      return deduce(goal,[...rules,...excluded.map(pr=>necessX(pr)),...coherence]);
    }
    let possible=1;
    function forget(d,i){
      const key="f"+d+":"+i;
      if(masks.has(key))return masks.get(key);
      const t=nodes[d];
      const out=t.i>i?d:t.i===i?join(t.l,t.h):mk(t.i,forget(t.l,i),forget(t.h,i));
      masks.set(key,out);return out;
    }
    function generalize(R,v){
      if(!v){
        // Generalize a dead type to a cube whose every extension has
        // no successor outside the already refuted regions.
        const allowed=pre(possible);
        let t=R,d=1;
        while(t>1){
          const {i,l,h}=nodes[t];d=meet(d,mk(i,l?1:0,l?0:1));t=l||h;
        }
        for(let j=0;j<basis.length;j++){
          const broad=forget(d,2*j);
          if(!meet(broad,allowed))d=broad;
        }
        return d;
      }
      // Drop irrelevant coordinates only while the whole cylinder still
      // implies the pending request and is closed under remaining edges.
      const pending=meet(bool(v),inv(bool(v.args[1])));
      for(let j=0;j<basis.length;j++){
        const broad=forget(R,2*j);
        if(R!==broad&&!meet(broad,inv(pending))&&!meet(broad,pre(meet(possible,inv(broad)))))R=broad;
      }
      return R;
    }
    function remove(R,v){
      R=generalize(R,v);
      possible=meet(possible,inv(R));

      const d=encode(R);
      let refutation;
      if(!v)refutation=step(n(d),[]);
      else{
        info.traps++;
        const gamma=v.args[1],persist=step(imp(d,x(d)),[d]);
        const always=mp(nec(g,persist),base(13,d));
        const avoid=deduce(imp(d,n(gamma)));
        const forward=deduce(imp(d,v));
        refutation=deduce(n(d),[always,push(g,avoid),forward,base(15,...v.args),base(8,gamma)]);
      }
      excluded.push(refutation);info.removed++;
      alive=meet(alive,inv(R));
    }
    while(meet(alive,bad)){
      const dead=meet(alive,inv(pre(alive)));
      if(dead){remove(dead,null);continue;}
      let removed=false;
      for(const v of until){
        let reach=meet(alive,join(inv(bool(v)),bool(v.args[1])));
        for(;;){
          const next=join(reach,meet(alive,pre(reach)));
          if(next===reach)break;
          reach=next;
        }
        const trap=meet(alive,inv(reach));
        if(trap){remove(trap,v);removed=true;break;}
      }
      if(!removed)throw Error("A falsifying fair type survived controller validation");
    }
    info.bdd=nodes.length;
    return deduce(xi,excluded);
  }

  function extract(T,result){
    const {machine,stats}=result;
    const {slots,universal,target,phi,goal,letters,vars,markers,substitution,fresh}=T;
    const width=Math.max(1,Math.ceil(Math.log2(machine.length)));
    const bits=Array.from({length:width},(_,i)=>a(fresh+i)),inputs=bits.concat(vars.map(a));
    const flag=(q,i)=>Math.floor(q/(2**i))%2===1;
    // Compile each output column by Shannon expansion of the full truth table.
    // Equal halves share a formula. Unused encodings have zero output/next.
    function column(fn){
      function split(i,q,j){
        if(i===width&&q>=machine.length)return bot;
        if(i===inputs.length)return fn(machine[q][j])?top:bot;
        const p=inputs[i],l=i<width?split(i+1,q,j):split(i+1,q,2*j);
        const h=i<width?split(i+1,q+2**i,j):split(i+1,q,2*j+1);
        return l===h?l:l===bot?(h===top?p:and(p,h)):h===bot?(l===top?n(p):and(n(p),l)):
          l===top?or(n(p),h):h===top?or(p,l):or(and(p,h),and(n(p),l));
      }
      return split(0,0,0);
    }
    const tau=bits.map((_,i)=>column(e=>flag(e.next,i)));
    const requests=slots.map((r,i)=>[r.c,Number(r.pos),r.goal,
      column(e=>markers[e.y].v[i]===1),column(e=>markers[e.y].v[i]===2)]);
    const compatibility=[],body=[];
    requests.forEach(([c,b,t,s,h],i)=>{
      compatibility.push(n(and(s,h)));
      const signed=p=>b?p:n(p);
      body.push(imp(and(signed(a(slots[i].name)),and(s,x(g(h)))),signed(t)));
    });
    requests.forEach(([c,b,,s,h],i)=>requests.forEach(([d,e,,v,z],j)=>{
      if(b===e?i<j&&(!b||(c&d)!==0n):b&&(c&~d)!==0n)
        compatibility.push(n(and(or(s,h),or(v,z))));
    }));
    function universalClause(r){
      const sign=p=>r.pos?p:n(p);
      return imp(sign(a(r.name)),sign(r.goal));
    }
    const initial=all(bits.map(n)),linearLaw=all(bits.map((b,i)=>iff(tau[i],x(b))));
    const dl=and(initial,g(linearLaw)),z=g(all(body)),u0=g(all(universal.map(universalClause)));
    const xi=imp(dl,imp(and(z,u0),target));
    stats.tests=[];stats.memoryBits=width;
    const hints=[];
    if(stats.simple&&tau[0]===top){
      const b=bits[0],stay=imp(b,x(b));
      const next=deduce(imp(linearLaw,x(b)));
      const stable=deduce(imp(linearLaw,stay),[next]);
      hints.push(deduce(imp(g(linearLaw),x(g(b))),[
        base(12,linearLaw),next,push(g,stable),base(12,stay),
        push(x,base(13,b)),dist(x,b,g(b))]));
    }
    if(stats.simple&&tau[0]===bot)hints.push(base(3));

    const xiProof=linearProof(xi,stats.tests,hints),compatProof=linearProof(all(compatibility),stats.tests);
    const subst=new Map(substitution),sub=t=>rename(t,subst);
    const inst=us(xiProof,substitution),comp=us(compatProof,substitution);
    const chosen=requests.map(([c,b,,s,h],i)=>[c,b,slots[i].path,sub(s),sub(h)]);
    const ez=witness(comp,chosen);
    if(!ez||ez.result!==E(sub(z)))throw Error("Witness compilation failed");
    const conjProof=ps=>ps.length?ps.reduceRight((q,p)=>pair(p,q)):base(3);
    const universalProof=conjProof(universal.map(r=>{
      if(r.pos)return base(21,r.path);
      return deduce(sub(universalClause(r)),[base(26,r.path),base(21,n(r.path))]);
    }));
    const au=nec(A,nec(g,universalProof));
    const updates=tau.map((t,i)=>[fresh+i,sub(t)]);
    const laws=bits.map((b,i)=>and(imp(updates[i][1],ax(b)),imp(n(updates[i][1]),ax(n(b)))));
    const law=all(laws),mem=and(initial,ag(law));
    const local=deduce(imp(law,sub(linearLaw)),bits.flatMap(b=>[base(21,x(b)),base(21,x(n(b))),base(9,b)]));
    const update=push(A,push(g,local));
    const L=sub(dl),Z=sub(z),U=sub(u0);
    const join=push(A,base(5,initial,g(sub(linearLaw))));
    const adl=deduce(imp(mem,A(L)),[base(24,initial),update,join,dist(A,g(sub(linearLaw)),L)]);
    const contra=deduce(imp(inst.result,imp(L,imp(U,imp(n(phi),n(Z))))));
    const liftContra=mp(nec(A,inst),push(A,contra));
    const premise=deduce(imp(mem,phi),[adl,au,ez,liftContra,base(24,n(phi)),
      dist(A,L,imp(U,imp(n(phi),n(Z)))),dist(A,U,imp(n(phi),n(Z))),dist(A,n(phi),n(Z))]);
    const closed=memory(premise,updates);
    if(!closed)throw Error("Memory side conditions failed");
    return phi===goal?closed:mp(closed,base(21,goal));
  }

  function countermodel(T,result){
    const {machine,stats}=result;
    const {goal,atoms,markers,slots,letters,sub}=T;
    const labels=machine.map(row=>atoms.filter(i=>letters[row.letter].val.get(i)));
    const answers=new Map(sub.map(({name,t})=>[t,machine.map(row=>letters[row.letter].val.get(name))]));
    const positive=[null],negative=[null];
    slots.forEach((r,i)=>{for(const b of [1,2])(r.pos?positive:negative).push([i,b]);});
    const lookup=new Map(markers.map(y=>[y.v.join(),y.id]));
    const mod=negative.length,actions=positive.length*mod;
    function vote(j){
      let sum=0,active=0n;
      const choices=[];
      for(let i=0;i<N;i++){
        const d=j%actions;j=Math.floor(j/actions);
        choices.push(Math.floor(d/mod));sum=(sum+d%mod)%mod;
      }
      const v=slots.map(()=>0);
      for(let h=1;h<positive.length;h++){
        const [i,b]=positive[h],C=slots[i].c;
        if(choices.every((z,j)=>!(C&(1n<<BigInt(j)))||z===h)){
          v[i]=b;active|=C;
        }
      }
      if(sum){
        const [i,b]=negative[sum];
        if((active&~slots[i].c)===0n)v[i]=b;
      }
      const y=lookup.get(v.join());
      if(y===undefined)throw Error("Illegal vote");
      return y;
    }
    const profiles=actions**N,compact=profiles*machine.length>10000;
    const ids=compact?markers.map(y=>y.id):Array.from({length:profiles},(_,j)=>vote(j));
    const transition=machine.map(row=>ids.map(y=>row.next[y]));
    const edges=transition.map(row=>[...new Set(row)]);
    const trace=checkPath(goal,edges,labels,answers);
    if(!trace)throw Error("No falsifying path in the extracted model");
    const voting={mod,positive,negative,slots:slots.map(r=>({coalition:coalitionMembers(r.c),positive:r.pos})),
      markers:markers.map(y=>y.v),encoding:"Move = support index × modulus + vote. Unanimous positive labels activate. Sum votes modulo modulus and activate the selected negative label if it covers all active coalitions. 0/1/2 = off/start/continue."};
    return {kind:"countermodel",initial:0,moves:Array(N).fill(actions),transition,compact,voting,trace,
      stats,labels:labels.map(xs=>xs.map(atomName)),atoms:atoms.map(atomName),
      strategic:sub.filter(r=>state(goal)||r.t!==T.phi).map(({t})=>({formula:render(t),holds:answers.get(t)}))};
  }
  function hasOp(t,codes){
    if(codes.includes(t.code))return true;
    for(const v of t.args)if(typeof v==="object"&&hasOp(v,codes))return true;
    return false;
  }
  function isBooleanTautology(root){
    const leaves=[], idx=new Map();
    function collect(t){
      if(t===bot)return;
      if(t.code===2||t.code===3){for(const v of t.args)collect(v);return;}
      if(!idx.has(t)){idx.set(t,leaves.length);leaves.push(t);}
    }
    collect(root);
    if(leaves.length>14)return null;
    const total=1<<leaves.length;
    function evalAt(t,mask){
      if(t===bot)return false;
      if(t.code===2)return !evalAt(t.args[0],mask);
      if(t.code===3)return evalAt(t.args[0],mask)&&evalAt(t.args[1],mask);
      return ((mask>>idx.get(t))&1)===1;
    }
    for(let m=0;m<total;m++)if(!evalAt(root,m))return false;
    return true;
  }
  function* decide(src){
    const goal=parse(src);
    budget=Infinity;
    const taut=isBooleanTautology(goal);
    if(taut===true){
      yield {phase:"Propositional proof"};
      const pr=deduce(goal);
      if(pr.result!==goal)throw Error("Wrong proof target");
      return {...serialize(compileProof(pr)),stats:{fast:"prop"}};
    }
    if(!hasOp(goal,[4,5,6])&&taut===false){
      return {kind:"countermodel"};
    }
    if(!hasOp(goal,[4])){
      yield {phase:"Pure LTL type elimination"};
      try{
        const tests=[];
        const pr=linearProof(goal,tests);
        if(pr.result!==goal)throw Error("Wrong proof target");
        return {...serialize(compileProof(pr)),stats:{fast:"ltl",tests}};
      }catch(e){
        if(e.message==="A falsifying fair type survived controller validation"){
          return {kind:"countermodel"};
        }
        throw e;
      }
    }
    const T=problem(goal);
    const result=yield* synthesize(T);
    const stats=result.stats;
    stats.inputs=T.letters.length;stats.markers=T.markers.length;
    if(result.model)return countermodel(T,result);
    yield {phase:"Type deletion and Hilbert extraction",...stats};
    const pr=extract(T,result);
    if(pr.result!==goal)throw Error("Wrong proof target");
    return {...serialize(compileProof(pr)),stats};
  }

  return {exportLean,decide,replay,parse,problem,render};
}
if(typeof module!=="undefined" && module.exports)
  module.exports=N=>createOptEngine(N,require("./game.js"),require("./models.js"));
