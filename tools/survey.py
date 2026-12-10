import sys, os, re, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "harness"))
from leanscan import declarations, mask_comments
root = sys.argv[1]
skip = ('Data', 'Cert1024', 'PolyData', 'Test', 'TraceReplay')
for dp, dn, fn in os.walk(os.path.join(root, 'GroupDimension')):
    if any(s in dp.split(os.sep) for s in skip):
        continue
    for f in fn:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        t = open(p).read()
        for d in declarations(t):
            body = t[d['assign']:d['end']]
            stmt = t[d['kw']:d['assign']]
            flags = []
            if 'native_decide' in body: flags.append('native')
            if re.search(r'\bdecide\b', body): flags.append('decide')
            print(f"{os.path.relpath(p, root)}\t{d['name']}\t{d['kw_line']}\t{stmt.count(chr(10))+1}\t{body.count(chr(10))+1}\t{','.join(flags)}")
