"""List or print a section of the adjacent manuscript. No writing or uploading."""
import argparse, hashlib, re, sys
from pathlib import Path

def ranges(lines):
    indices=[j for j,line in enumerate(lines) if re.match(r'^## [0-9]+\. ',line)]
    keys=['A'+str(i) for i in range(1,10)]+['B'+str(i) for i in range(1,11)]
    if len(indices)!=len(keys) or any(not lines[i].startswith('## '+key[1:]+'. ') for i,key in zip(indices,keys)):
        raise ValueError('Check the source edition.')
    # Include each part's own introduction in its first section.
    for offset,title in ((0,'甲'),(9,'乙')):
        indices[offset]=next(i for i,x in enumerate(lines) if x.startswith('# '+title+'部. '))
    return dict(zip(keys,zip(indices,indices[1:]+[len(lines)])))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('edition',choices=('short',))
    parser.add_argument('section',nargs='?',help='A1 through A9 or B1 through B10. Omit to list.')
    args=parser.parse_args()
    file='uniform-gcd-short.md'
    folder=Path(__file__).resolve().parent
    data=(folder/file).read_bytes()
    sha=hashlib.sha256(data).hexdigest()
    if sha+'  '+file not in (folder/'uniform-gcd-AI.sha256').read_text(encoding='utf-8').splitlines():
        parser.error('The text and file list differ. Check the source edition.')
    lines=data.decode('utf-8').splitlines(keepends=True)
    pieces=ranges(lines)
    if args.section is None:
        print(file,sha)
        for key,(i,j) in pieces.items():
            print(key,'lines',i+1,'to',j,len(''.join(lines[i:j]).encode('utf-8')),'bytes',lines[i].strip())
        return
    if args.section not in pieces:
        parser.error('Expected A1 through A9 or B1 through B10.')
    i,j=pieces[args.section]
    intro=''.join(lines[:pieces['A1'][0]])
    body=''.join(lines[i:j])
    start=f'{file}  {sha[:12]}  {args.section}  lines {i+1}-{j}'
    sys.stdout.buffer.write((intro+start+'\n\n'+body+'\n\nEND '+start+'\n').encode('utf-8'))

if __name__=='__main__':
    main()
