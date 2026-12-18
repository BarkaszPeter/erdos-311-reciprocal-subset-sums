"""Index only MIT's public export. No Lean declarations are added by this program."""
from pathlib import Path
import os, sys, hashlib, array, json, time
os.chdir(Path(__file__).resolve().parent)
H='2ecb4aec37f2d15bef6bc0b1435eaba5e37f829d6d2cedbf82b7020ed5b3d97c'
def info(*args):print(time.strftime('%H:%M:%S'),*args,flush=True)
if __name__=='__main__':
    assert Path('solution.sha256').read_text(encoding='ascii')==H
    pos=array.array('I')
    offset=0
    kinds=(b'{"in":',b'{"il":',b'{"axiom":',b'{"def":',b'{"opaque":',b'{"thm":',b'{"inductive":',b'{"quot":',b'{"meta":')
    h=hashlib.sha256()
    with open('solution.ndjson','rb',buffering=2**22) as f,open('context.ndjson','wb',buffering=2**22) as o:
        tail=b''
        while block:=f.read(2**24):
            h.update(block)
            lines=(tail+block).split(b'\n')
            tail=lines.pop()
            for line in lines:
                if line.startswith(kinds):o.write(line+b'\n')
                else:pos.append(offset)
                offset+=len(line)+1
            if offset//2**27!=(offset-len(block))//2**27:info('Bytes',offset,'expressions',len(pos))
        assert not tail
    assert h.hexdigest()==H
    info('Index',len(pos),'expressions')
    pos.append(offset)
    with open('expr.idx','wb') as f:pos.tofile(f)
    Path('index.sha256').write_text(H,encoding='ascii')
