# Dynamic work-splitting driver: each task runs the exact search on a box for a time budget;
# subtrees not started when the budget is exhausted become new tasks (placeholder ('SEG', child)).
# Results are stored per task (resumable).  The full stream is task 0 with placeholders expanded.
import sys, os, time, pickle
ARGS=sys.argv[1:]
sys.argv=[sys.argv[0]]
exec(open('gen.py').read().split("if __name__=='__main__':")[0])
import multiprocessing as mp
BUDGET=[60.0]
def solve_b(B,ins,st,kids,t0,depth=0):
    if time.time()-t0>BUDGET[0]:
        ins.append(('SEG',len(kids))); kids.append(B); return
    st['nodes']+=1
    pre,ok,B=close_node(B); ins.extend(pre)
    for I in pre: st[I[0]]=st.get(I[0],0)+1
    if ok: return
    if depth>300: raise Exception('too deep')
    fc=face_cut(B)
    if fc is not None: f,a,m,b1,b2=fc
    else: _,f,a,m,b1,b2=split_choice(B)
    ins.append(('S',f,a,m)); st['S']=st.get('S',0)+1
    solve_b(b1,ins,st,kids,t0,depth+1); solve_b(b2,ins,st,kids,t0,depth+1)
def work(args):
    tid,B,outdir,budget=args
    BUDGET[0]=budget
    sys.setrecursionlimit(20000)
    ins=[]; st={'nodes':0}; kids=[]; t0=time.time()
    solve_b([tuple(b) for b in B],ins,st,kids,t0)
    st['time']=round(time.time()-t0,1)
    return tid,B,ins,kids,st
if __name__ == '__main__':
    nproc=int(ARGS[0]); outdir=ARGS[1]; budget=float(ARGS[2]) if len(ARGS)>2 else 60.0
    os.makedirs(outdir,exist_ok=True)
    pickle.dump(dict(root=ROOT,acc=ACC,img=[(b,p) for b,p,_ in IMG]),open(os.path.join(outdir,'meta.pkl'),'wb'))
    # resume: load finished tasks; pending = children of finished tasks without a result file
    done={}
    for fn in os.listdir(outdir):
        if fn.startswith('task') and fn.endswith('.pkl'):
            r=pickle.load(open(os.path.join(outdir,fn),'rb')); done[r['tid']]=r
    nextid=[1+max([0]+[c for r in done.values() for c in r['kid_ids']])]
    pend=[]
    if 0 not in done: pend.append((0,ROOT))
    for r in done.values():
        for cid,cb in zip(r['kid_ids'],r['kids']):
            if cid not in done: pend.append((cid,cb))
    print('resume: done',len(done),'pending',len(pend)); sys.stdout.flush()
    t0=time.time(); tot={}; ndone=0
    with mp.Pool(nproc) as P:
        running={}
        def submit(tid,B): running[tid]=P.apply_async(work,((tid,B,outdir,budget),))
        for tid,B in pend: submit(tid,B)
        while running:
            time.sleep(0.5)
            for tid in [t for t,a in running.items() if a.ready()]:
                a=running.pop(tid); _,B,ins,kids,st=a.get()
                kid_ids=list(range(nextid[0],nextid[0]+len(kids))); nextid[0]+=len(kids)
                ins=[('SEG',kid_ids[I[1]]) if I[0]=='SEG' else I for I in ins]
                rec=dict(tid=tid,box=B,ins=ins,kids=kids,kid_ids=kid_ids,st=st)
                fn=os.path.join(outdir,'task%06d.pkl'%tid); pickle.dump(rec,open(fn+'.tmp','wb')); os.replace(fn+'.tmp',fn)
                for cid,cb in zip(kid_ids,kids): submit(cid,cb)
                for k,v in st.items(): tot[k]=tot.get(k,0)+v
                ndone+=1
                if ndone%50==0: print('done',ndone,'running',len(running),{k:round(v,1) for k,v in tot.items()},round(time.time()-t0)); sys.stdout.flush()
    print('ALLDONE',ndone,{k:round(v,1) for k,v in tot.items()},round(time.time()-t0))
