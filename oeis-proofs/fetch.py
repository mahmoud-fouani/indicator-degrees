"""Download the OEIS entries checked by check.py into family.json."""
import json, urllib.request
IDS = ['227161','227261','227267','227330','227438','227439','227747','227748','227749',
       '227099','227121','227122','227162','227259','227265','227266','227329','227382',
       '227554','227555','227637','227638','227675']
fam = {}
for a in IDS:
    req = urllib.request.Request('https://oeis.org/search?q=id:A%s&fmt=json' % a,
                                 headers={'User-Agent': 'Mozilla/5.0 (compatible; oeis-check-script)'})
    with urllib.request.urlopen(req, timeout=60) as r:
        d = json.load(r)
    res = d if isinstance(d, list) else d.get('results')
    fam[a] = res[0]
json.dump(fam, open('family.json', 'w'))
print(len(fam), 'entries saved')
