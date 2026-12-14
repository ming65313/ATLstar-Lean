function checkPath(goal,edges,labels,answers){
  // Independently evaluate the reported lasso. Until starts at the empty
  // set and iterates its least fixed point on the finite prefix and cycle.
  function audit(trace,t,expected,truth){
    const seq=trace.prefix.concat(trace.cycle);
    if(!trace.cycle.length)throw Error("Empty cycle");
    const next=i=>i+1<seq.length?i+1:trace.prefix.length;
    const cache=new Map();
    function values(p){
      if(cache.has(p))return cache.get(p);
      const [l,r]=p.args;
      let xs;
      switch(p.code){
        case 0:case 1:case 4:xs=seq.map(s=>truth(p,s));break;
        case 2:xs=values(l).map(v=>!v);break;
        case 3:xs=values(l).map((v,i)=>v&&values(r)[i]);break;
        case 5:xs=seq.map((_,i)=>values(l)[next(i)]);break;
        case 6:
          xs=seq.map(()=>false);
          for(let step=0;step<seq.length;step++){
            const ys=xs.map((_,i)=>values(r)[i]||(values(l)[i]&&xs[next(i)]));
            if(ys.every((b,i)=>b===xs[i]))break;
            xs=ys;
          }
          break;
      }
      cache.set(p,xs);return xs;
    }
    if(values(t)[0]!==expected)throw Error("Path evaluation disagrees with tableau");
  }



    function val(t,s){
      const [l,r]=t.args;
      switch(t.code){
        case 0:return labels[s].includes(l);
        case 1:return false;
        case 2:return !val(l,s);
        case 3:return val(l,s)&&val(r,s);
        case 4:return answers.get(t)[s];
        default:throw Error("Non-local test");
      }
    }

    // Find an actual ultimately periodic path, or exhaust the reachable product.
    function path(edges,start,t,sign,states){
      const nodes=[],index=new Map(),untils=new Set();
      function add(s,tasks,parent){
        const uniq=new Map(tasks.map(([p,b])=>[2*p.id+Number(b),[p,b]]));
        const key=s+":"+[...uniq.keys()].sort((a,b)=>a-b).join(",");
        if(!index.has(key)){
          const v={s,tasks:[...uniq.values()],out:[],parent};
          nodes.push(v);index.set(key,v);
        }
        return index.get(key);
      }
      add(start,[[t,sign]],null);
      for(const v of nodes){
        function expand(todo,next,debts,done){
          while(todo.length){
            const [p,b]=todo.pop(),[l,r]=p.args;
            if(done.has(p)){if(done.get(p)!==b)return;continue;}
            done.set(p,b);
            switch(p.code){
              case 0:case 1:case 4:if(val(p,v.s%states)!==b)return;break;
              case 2:todo.push([l,!b]);break;
              case 3:
                if(b)todo.push([l,true],[r,true]);
                else{
                  expand([...todo,[l,false]],next.slice(),new Set(debts),new Map(done));
                  todo.push([r,false]);
                }
                break;
              case 5:next.push([l,b]);break;
              case 6:
                if(b){
                  untils.add(p);
                  expand([...todo,[r,true]],next.slice(),new Set(debts),new Map(done));
                  todo.push([l,true],[r,false]);next.push([p,true]);debts.add(p);
                }else{
                  todo.push([r,false]);
                  expand([...todo,[l,false]],next.slice(),new Set(debts),new Map(done));
                  next.push([p,false]);
                }
                break;
            }
          }
          for(const q of edges[v.s])v.out.push({to:add(q,next,v),debts});
        }
        expand(v.tasks.slice(),[],new Set(),new Map());
      }
      let serial=0,answer=null;
      const stack=[];
      function dfs(v){
        v.low=v.num=++serial;stack.push(v);v.on=true;
        for(const {to:w} of v.out){
          if(!w.num){dfs(w);v.low=Math.min(v.low,w.low);}
          else if(w.on)v.low=Math.min(v.low,w.num);
        }
        if(v.low!==v.num)return;
        const comp=new Set();
        do{const w=stack.pop();w.on=false;comp.add(w);}while(!comp.has(v));
        if(answer)return;
        const internal=[];
        for(const w of comp)for(const e of w.out)if(comp.has(e.to))internal.push([w,e]);
        if(!internal.length)return;
        const tour=[internal[0]];
        for(const u of untils){
          const hit=internal.find(([,e])=>!e.debts.has(u));
          if(!hit)return;
          tour.push(hit);
        }
        const walk=[];
        for(let w=v;w;w=w.parent)walk.unshift(w);
        const loop=walk.length-1;
        function connect(dest){
          const src=walk.at(-1),prev=new Map([[src,null]]);
          for(const [w] of prev){
            if(w===dest)break;
            for(const {to} of w.out)if(comp.has(to)&&!prev.has(to))prev.set(to,w);
          }
          const tail=[];
          for(let w=dest;w!==src;w=prev.get(w))tail.unshift(w);
          walk.push(...tail);
        }
        for(const [w,e] of tour){connect(w);walk.push(e.to);}
        connect(v);walk.pop();
        answer={prefix:walk.slice(0,loop).map(w=>w.s%states),cycle:walk.slice(loop).map(w=>w.s%states)};
      }
      dfs(nodes[0]);
      if(answer){
        const cycle=answer.cycle;
        for(let len=1;len<cycle.length;len++){
          if(cycle.length%len===0&&cycle.every((v,i)=>v===cycle[i%len])){
            answer.cycle=cycle.slice(0,len);break;
          }
        }
        while(answer.prefix.length&&answer.prefix.at(-1)===answer.cycle.at(-1)){
          answer.prefix.pop();answer.cycle.unshift(answer.cycle.pop());
        }
        audit(answer,t,sign,val);
      }
      return answer;
    }


    return path(edges,0,goal,false,labels.length);
}
if(typeof module!=="undefined"&&module.exports)module.exports=checkPath;
