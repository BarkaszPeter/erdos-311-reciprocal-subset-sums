"""Select a theorem from MIT's hash-checked export. All declarations must still pass Lean."""
from indexproof import Path,H,info
from struct import Struct
import json,array,sys,mmap,os
sys.setrecursionlimit(100000)
assert Path('index.sha256').read_text(encoding='ascii')==H
target=sys.argv[1] if len(sys.argv)>1 else 'Arithmetic.V.SharpForm.towerCondition_5'
prefix=sys.argv[2] if len(sys.argv)>2 else 'Sharp'
u=Struct('<I').pack
def seq(xs):return u(len(xs))+b''.join(map(u,xs))
def txt(s):
    b=s.encode('utf8')
    return u(len(b))+b
def tag(i):return bytes([i])
names=[''];lvls=1;known=set(Path('mathlib-names.txt').read_text(encoding='utf8').splitlines())
defs={};ids={};decls=[];serial=[]
prior=set()
if prefix=='Full':
    from extendproof import read_sharp_ids
    prior=read_sharp_ids()
    known.update(Path('statement-names.txt').read_text(encoding='utf8').splitlines())
def is_known(n):return n in prior or names[n] in known
def declare(d):
    k,v=next(iter(d.items()))
    if k=='inductive':
        ns=[x['name'] for x in v['types']+v['ctors']+v['recs']]
    else:ns=[v['name']]
    if k=='inductive' and any(n in prior for n in ns):
        prior.update(ns)
        return
    if all(map(is_known,ns)):return
    if k in ('quot','axiom'):info('Unmatched base name',names[ns[0]])
    for n in ns:
        defs[n]=len(decls)
        if names[n]==target:ids[target]=n
    decls.append((k,v));serial.append(None)
with open(prefix+'.names','wb',buffering=2**20) as nf,open(prefix+'.lvls','wb',buffering=2**20) as lf:
    nf.write(u(0));lf.write(u(0))
    for ln in open('context.ndjson','rb'):
        d=json.loads(ln)
        if 'in' in d:
            assert d['in']==len(names)
            if 'str' in d:
                v=d['str'];p=v['pre'];s=v['str'];nf.write(tag(0)+u(p)+txt(s))
            else:
                v=d['num'];p=v['pre'];s=str(v['i']);nf.write(tag(1)+u(p)+txt(s))
            names.append((names[p]+'.' if p else '')+s)
        elif 'il' in d:
            assert d['il']==lvls
            lvls+=1
            if 'param' in d:lf.write(tag(0)+u(d['param']))
            elif 'succ' in d:lf.write(tag(1)+u(d['succ']))
            elif 'max' in d:lf.write(tag(2)+b''.join(map(u,d['max'])))
            elif 'imax' in d:lf.write(tag(3)+b''.join(map(u,d['imax'])))
            else:raise ValueError(d)
        elif 'meta' in d:info(d)
        else:declare(d)
    nf.seek(0);nf.write(u(len(names)-1));lf.seek(0);lf.write(u(lvls-1))
info('names',len(names),'levels',lvls,'new declarations',len(decls),'target',ids)
if not ids:
    info('similar names',[n for n in names if 'towerCondition_5' in n][:8]);raise SystemExit(2)
off=array.array('I')
with open('expr.idx','rb') as f:off.fromfile(f,os.path.getsize('expr.idx')//4)
reidx=array.array('I',[0])*len(off)
raw=open('solution.ndjson','rb'); data=mmap.mmap(raw.fileno(),0,access=mmap.ACCESS_READ)
ef=open(prefix+'.expr','wb',buffering=2**21);ef.write(u(0));nexpr=0
todo=[defs[ids[target]]]
binders={'default':0,'implicit':1,'strictImplicit':2,'instImplicit':3}
def visit(i):
    global nexpr
    ix=reidx[i]
    if ix:return ix-1
    pos=off[i]
    stop=data.find(b'\n',pos)
    d=json.loads(data[pos:stop])
    assert d['ie']==i,(i,d)
    if 'app' in d:
        v=d['app'];b=tag(3)+u(visit(v['fn']))+u(visit(v['arg']))
    elif 'const' in d:
        v=d['const'];n=v['name']
        if not is_known(n):todo.append(defs[n])
        b=tag(2)+u(n)+seq(v['us'])
    elif 'bvar' in d:b=tag(0)+u(d['bvar'])
    elif 'sort' in d:b=tag(1)+u(d['sort'])
    elif 'lam' in d or 'forallE' in d:
        k='lam' if 'lam' in d else 'forallE';v=d[k]
        b=tag(4 if k=='lam' else 5)+u(v['name'])+u(visit(v['type']))+u(visit(v['body']))+tag(binders[v['binderInfo']])
    elif 'letE' in d:
        v=d['letE']
        b=tag(6)+u(v['name'])+u(visit(v['type']))+u(visit(v['value']))+u(visit(v['body']))+tag(v['nondep'])
    elif 'natVal' in d:b=tag(7)+txt(d['natVal'])
    elif 'strVal' in d:b=tag(8)+txt(d['strVal'])
    elif 'proj' in d:
        v=d['proj'];b=tag(9)+u(v['typeName'])+u(v['idx'])+u(visit(v['struct']))
    else:raise ValueError(d)
    ef.write(b)
    nexpr+=1;reidx[i]=nexpr
    if nexpr%1000000==0:info(nexpr,'expression nodes, pending',len(todo))
    return nexpr-1
def encode(k,v):
    if k=='inductive':
        tys=v['types']; ctors={c['name']:c for c in v['ctors']}
        out=tag(3)+seq(tys[0]['levelParams'])+u(tys[0]['numParams'])+u(len(tys))
        for t in tys:
            assert not t['isUnsafe']
            out+=u(t['name'])+u(visit(t['type']))+u(len(t['ctors']))
            for c in t['ctors']:out+=u(c)+u(visit(ctors[c]['type']))
        return out
    assert k in ('thm','def','opaque'),(k,names[v['name']])
    assert not v.get('isUnsafe') and v.get('safety','safe')=='safe'
    out=tag({'thm':0,'def':1,'opaque':2}[k])+u(v['name'])+seq(v['levelParams'])+u(visit(v['type']))+u(visit(v['value']))+seq(v['all'])
    if k=='def':
        h=v['hints']
        out+=tag(0) if h=='opaque' else tag(1) if h=='abbrev' else tag(2)+u(h['regular'])
    return out
cnt=0
while todo:
    n=todo.pop()
    if serial[n] is not None:continue
    serial[n]=encode(*decls[n])
    cnt+=1
ef.seek(0);ef.write(u(nexpr));ef.close()
with open(prefix+'.decls','wb') as f:
    f.write(u(cnt))
    for record in serial:
        if record:f.write(record)
info('Done',cnt,'declarations',nexpr,'expression nodes','target',target)
