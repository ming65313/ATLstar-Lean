// Min-parity convention: even = challenger, odd = model.
// The nondeterministic monitor recognizes NOT Lambda. It guesses a failed
// obligation and the round where it starts. No alphabet larger than P x Y.
function* synthesize(T){
  const {vars,slots,universal,target,letters,markers}=T;
  const states=[],keyed=new Map(),cache=new Map(),untils=new Set();
  const test=(p,b)=>[p,b],code=([p,b])=>p.id*2+Number(b);
  function visit(t){
    if(t.code===6)untils.add(t);
    for(const q of t.args)if(typeof q==="object")visit(q);
  }
  [...slots,...universal].forEach(r=>visit(r.goal));
  const debts=[...untils];
  function state(tasks,keep,idx,accept){
    const set=new Map(tasks.map(z=>[code(z),z]));
    const key=[keep,idx,+accept,...[...set.keys()].sort((a,b)=>a-b)].join(",");
    if(!keyed.has(key)){
      keyed.set(key,states.length);
      states.push({tasks:[...set.values()],keep,idx,accept});
    }
    return keyed.get(key);
  }
  // 0 is the initial node, 1 waits forever for a violation, 2 is irrevocable.
  states.push({},{},{accept:true});
  function move(id,letter,y){
    const key=id+":"+letter.id+":"+y.id;
    if(cache.has(key))return cache.get(key);
    const out=new Set();
    function expand(todo,next,postponed,done,keep,idx){
      while(todo.length){
        const [t,b]=todo.pop(),[l,r]=t.args;
        if(done.has(t)){if(done.get(t)!==b)return;continue;}
        done.set(t,b);
        function branch(...extra){
          expand(todo.concat(extra),next.slice(),new Set(postponed),new Map(done),keep,idx);
        }
        switch(t.code){
          case 0:if(letter.val.get(l)!==b)return;break;
          case 1:if(b)return;break;
          case 2:todo.push(test(l,!b));break;
          case 3:
            if(b)todo.push(test(l,true),test(r,true));
            else{branch(test(l,false));todo.push(test(r,false));}
            break;
          case 5:next.push(test(l,b));break;
          case 6:
            if(b){
              branch(test(r,true));
              todo.push(test(l,true),test(r,false));next.push(test(t,true));postponed.add(t);
            }else{
              todo.push(test(r,false));branch(test(l,false));next.push(test(t,false));
            }
            break;
          default:throw Error("Strategic formula in linear monitor");
        }
      }
      if(!next.length&&keep<0){out.add(2);return;}
      while(idx<debts.length&&!postponed.has(debts[idx]))idx++;
      const hit=idx===debts.length;
      out.add(state(next,keep,hit?0:idx,hit));
    }
    const begin=(tasks,keep,idx=0)=>expand(tasks,[],new Set(),new Map(),keep,idx);
    if(id===2)out.add(2);
    else if(id<=1){
      out.add(1);
      if(!id)begin([[target,true]],-1);
      for(const r of universal)if(letter.val.get(r.name)===r.pos)begin([[r.goal,!r.pos]],-1);
      slots.forEach((r,i)=>{
        if(y.v[i]===1&&letter.val.get(r.name)===r.pos)begin([[r.goal,!r.pos]],i);
      });
    }else{
      const q=states[id];
      if(q.keep<0||y.v[q.keep]===2)begin(q.tasks.slice(),q.keep,q.idx);
    }
    cache.set(key,out);return out;
  }
  // Compact Safra trees (Piterman). Old names are used for both events
  // before compaction. Good name i has priority 2i; deletion i has 2i-1.
  const trees=[],lookup=new Map();
  function intern(nodes){
    const key=nodes.map(t=>t.parent+":"+[...t.set].sort((a,b)=>a-b).join(",")).join("/");
    if(!lookup.has(key)){lookup.set(key,trees.length);trees.push(nodes);}
    return lookup.get(key);
  }
  intern([{parent:-1,set:new Set([0])}]);
  function delta(q,a,y){
    const old=trees[q],nodes=old.map(({parent,set})=>{
      const dst=new Set();
      for(const s of set)for(const v of move(s,a,y))dst.add(v);
      return {parent,set:dst,children:[]};
    });
    if(nodes[0].set.has(2))return [-1,0];
    for(let i=0;i<old.length;i++){
      const set=new Set([...nodes[i].set].filter(s=>states[s].accept));
      if(set.size)nodes.push({parent:i,set,children:[]});
    }
    for(let i=1;i<nodes.length;i++)nodes[nodes[i].parent].children.push(i);
    let priority=Infinity;
    function prune(i,allowed){
      const t=nodes[i];
      if(allowed)for(const s of t.set)if(!allowed.has(s))t.set.delete(s);
      const free=new Set(t.set);
      for(const j of t.children){
        prune(j,free);
        for(const s of nodes[j].set)free.delete(s);
      }
      t.green=t.set.size>0&&!free.size;
    }
    prune(0);
    const kept=[],map=[];
    for(let i=0;i<nodes.length;i++){
      const {set,parent,green}=nodes[i];
      if(!set.size||parent>=0&&(map[parent]===undefined||nodes[parent].green)){
        priority=Math.min(priority,2*i+1);continue;
      }
      if(green)priority=Math.min(priority,2*i+2);
      map[i]=kept.length;
      kept.push({set,parent:parent<0?-1:map[parent]});
    }
    return [intern(kept),priority];
  }

  // Reachable arena. Share identical second-player choice sets and edge vertices.
  const arena=[],roots=new Map(),choices=new Map(),trans=new Map(),rows=[];
  function vertex(owner,priority=Infinity,out=[]){
    const id=arena.length;arena.push({owner,priority,out});return id;
  }
  const won=vertex(0,0);arena[won].out=[won];
  function root(i){
    if(!roots.has(i))roots.set(i,vertex(1));
    return roots.get(i);
  }
  root(0);
  for(let q=0;q<trees.length;q++){
    const row=[];
    for(const a of letters){
      const opts=new Map();
      for(const y of markers){
        const [next,priority]=delta(q,a,y);
        const key=next+"/"+priority;
        if(!trans.has(key))trans.set(key,next<0?won:vertex(0,priority,[root(next)]));
        const edge=trans.get(key);
        if(!opts.has(edge))opts.set(edge,{y:y.id,next,priority});
      }
      const key=[...opts.keys()].sort((a,b)=>a-b).join(",");
      if(!choices.has(key))choices.set(key,vertex(0,Infinity,[...opts.keys()]));
      row.push({v:choices.get(key),opts});
      yield {phase:"Determinization",states:trees.length,vertices:arena.length};
    }
    arena[root(q)].out=[...new Set(row.map(r=>r.v))];rows.push(row);
  }
  const neutral=4*states.length+5;
  for(const v of arena)if(v.priority===Infinity)v.priority=neutral;
  // Zielonka recursion with positional moves for both winning regions.
  function attract(V,p,seeds){
    const set=new Set(seeds),strategy=new Map();
    let changed=true;
    while(changed){
      changed=false;
      for(const i of V)if(!set.has(i)){
        const v=arena[i],out=v.out.filter(j=>V.has(j));
        const edge=out.find(j=>set.has(j));
        if(v.owner===p?edge!==undefined:out.every(j=>set.has(j))){
          if(v.owner===p)strategy.set(i,edge);
          set.add(i);changed=true;
        }
      }
    }
    return {set,strategy};
  }
  const minus=(a,b)=>new Set([...a].filter(k=>!b.has(k)));
  function solve(V){
    if(!V.size)return {win:[new Set(),new Set()],strategy:new Map()};
    let d=Infinity;
    for(const i of V)d=Math.min(d,arena[i].priority);
    const p=d%2,other=1-p,top=[...V].filter(i=>arena[i].priority===d);
    const A=attract(V,p,top),R=solve(minus(V,A.set));
    if(!R.win[other].size){
      for(const [k,v] of A.strategy)R.strategy.set(k,v);
      for(const i of top)if(arena[i].owner===p)R.strategy.set(i,arena[i].out.find(j=>V.has(j)));
      R.win[p]=V;return R;
    }
    const B=attract(V,other,R.win[other]),S=solve(minus(V,B.set));
    for(const i of B.set){
      S.win[other].add(i);
      if(arena[i].owner===other)S.strategy.set(i,B.strategy.get(i)??R.strategy.get(i));
    }
    return S;
  }
  const stats={nba:states.length,dpa:trees.length,vertices:arena.length,priorities:new Set(arena.map(t=>t.priority)).size};
  yield {phase:"Parity game",...stats};
  const {win,strategy}=solve(new Set(arena.keys())),model=win[1].has(root(0));
  // Recheck the actual Mealy/Moore table in product with the deterministic
  // monitor. A reachable cycle with losing minimum priority is a refutation.
  function valid(policy){
    const todo=new Map(),adj=[],bad=new Set();
    function add(q,k){
      const key=q+":"+k;
      if(!todo.has(key))todo.set(key,{id:todo.size,q,k});
      return todo.get(key).id;
    }
    add(0,0);
    for(const {id,q,k} of todo.values()){
      const row=policy[k],out=[];
      for(const h of model?markers:letters){
        const a=model?letters[row.letter]:h,y=model?h:markers[row[h.id].y];
        const [next,d]=delta(q,a,y);
        if(next<0){if(model)return false;continue;}
        const p=d===Infinity?neutral:d;
        if(p%2!==Number(model))bad.add(p);
        out.push([add(next,model?row.next[y.id]:row[h.id].next),p]);
      }
      adj[id]=out;
    }
    for(const d of bad){
      const low=[],num=[],inside=new Set(),stack=[];
      let order=0;
      function visit(i){
        num[i]=low[i]=++order;inside.add(i);stack.push(i);
        for(const [j,p] of adj[i])if(p>=d){
          if(!num[j]){
            if(visit(j))return true;
            low[i]=Math.min(low[i],low[j]);
          }else if(inside.has(j))low[i]=Math.min(low[i],num[j]);
        }
        if(low[i]===num[i]){
          const block=new Set();
          do{const j=stack.pop();inside.delete(j);block.add(j);}while(!block.has(i));
          for(const j of block)if(adj[j].some(([to,p])=>p===d&&block.has(to)))return true;
        }
        return false;
      }
      for(let i=0;i<adj.length;i++)if(!num[i]&&visit(i))return false;
    }
    return true;
  }
  function finish(policy){
    if(!valid(policy))throw Error("Extracted controller failed parity replay");
    stats.controller=policy.length;
    stats.verified=true;
    return {model,machine:policy,stats};
  }
  // Redirect and discard unreachable states, then remove input dependencies
  // one at a time. Only accept rechecked reductions. This optional pass is
  // limited to small controllers to keep replay cheaper than extraction.
  function minimize(policy){
    if(model||policy.length>16||letters.length*trees.length>5000)return policy;
    function redirect(i,j){
      const renumber=new Map([[0,0]]),out=[];
      for(const [q] of renumber){
        out.push(policy[q].map(({y,next})=>{
          const dest=next===i?j:next;
          if(!renumber.has(dest))renumber.set(dest,renumber.size);
          return {y,next:renumber.get(dest)};
        }));
      }
      return out;
    }
    for(let pass=0;pass<2;pass++){
      for(let i=policy.length-1;i>0;i--)for(let j=0;j<policy.length;j++){
        if(i===j)continue;
        const trial=redirect(i,j);
        if(trial.length<policy.length&&valid(trial)){policy=trial;i=policy.length;break;}
      }
      for(let i=0;i<policy.length;i++)for(let bit=1;bit<letters.length;bit*=2){
        for(const b of [0,1]){
          const trial=policy.slice();
          trial[i]=policy[i].map((_,j)=>policy[i][b?j|bit:j&~bit]);
          if(valid(trial)){policy=trial;break;}
        }
      }
    }
    return policy;
  }
  // A positional solution need not minimize the witness table. Try a
  // constant initial marker followed by its continuation forever. Accept
  // a simplification only after checking every reachable odd-minimum cycle.
  if(!model){
    const index=new Map(markers.map(m=>[m.v.join(),m.id]));
    function verify(start,cont){
      const first=letters.map(a=>delta(0,a,start)[0]).filter(q=>q>=0);
      const reach=new Set(first),adj=new Map(),odd=new Set();
      for(const q of reach){
        const out=[];
        for(const a of letters){
          const [v,d]=delta(q,a,cont);
          if(v<0)continue;
          const p=d===Infinity?neutral:d;
          reach.add(v);out.push([v,p]);if(p%2)odd.add(p);
        }
        adj.set(q,out);
      }
      for(const d of odd)for(const [src,out] of adj)for(const [dst,p] of out)if(p===d){
        const todo=new Set([dst]);
        for(const q of todo){
          if(q===src)return false;
          for(const [v,c] of adj.get(q))if(c>=d)todo.add(v);
        }
      }
      return true;
    }
    for(const start of markers){
      if(start.v.includes(2))continue;
      const cont=markers[index.get(start.v.map(b=>b*2).join())];
      if(verify(start,cont)){
        const machine=(start===cont?[start]:[start,cont]).map(m=>letters.map(()=>({y:m.id,next:start===cont?0:1})));
        stats.controller=machine.length;stats.simple=true;
        return finish(machine);
      }
    }
  }
  const reachable=new Map([[0,0]]),controller=[];
  function ref(t){
    if(t<0)return 0; // The challenger already won, any suffix works.
    if(!reachable.has(t))reachable.set(t,reachable.size);
    return reachable.get(t);
  }
  for(const [q] of reachable){
    const row=rows[q];
    if(model){
      const letter=row.findIndex(r=>r.v===strategy.get(root(q)));
      const r=row[letter];
      if(!r||!win[1].has(r.v))throw Error("Model policy missing");
      controller.push({letter,next:markers.map(y=>ref(delta(q,letters[letter],y)[0]))});
    }else{
      controller.push(row.map(({v,opts})=>{
        const edge=opts.get(strategy.get(v));
        if(!edge)throw Error("Challenge policy missing");
        return {y:edge.y,next:ref(edge.next)};
      }));
    }
  }
  // Quotient the chosen transducer by output and successor equivalence.
  let part=controller.map(()=>0);
  for(;;){
    const classes=new Map();
    const next=controller.map(row=>{
      const key=JSON.stringify(model?[row.letter,row.next.map(i=>part[i])]:row.map(e=>[e.y,part[e.next]]));
      if(!classes.has(key))classes.set(key,classes.size);
      return classes.get(key);
    });
    if(next.every((v,i)=>v===part[i]))break;
    part=next;
  }
  const machine=[];
  controller.forEach((row,i)=>{
    machine[part[i]]=model?{letter:row.letter,next:row.next.map(j=>part[j])}:row.map(e=>({y:e.y,next:part[e.next]}));
  });
  return finish(minimize(machine));
}
if(typeof module!=="undefined"&&module.exports)module.exports=synthesize;
