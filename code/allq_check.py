"""allq_check.py: strict check of code/allq.out (Corollary 3.2). For each of the 48 odd q in [17,121] not in Corollary 3.1:
the exact odd_cusp command (N = 10) and CERTIFIED line, the exact odd_certify command and CERTIFIED line with the claim
targets 100000004/10^16 and 9999/10000, no NOT CERTIFIED/FAILED, exactly two 'exit' lines, both 'exit 0'. The superseded
first q = 69 attempt (last block) is excluded. Exits 0 and prints OK only if all pass. Run: python3 allq_check.py"""
import re,sys,os
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'allq.out')).read()
main,_,sup=s.partition('## q = 69, first attempt (superseded)')
blocks=dict((int(m.group(1)),m.group(2)) for m in re.finditer(r'^## q = (\d+)\n(.*?)(?=^## q = |\Z)',main,re.M|re.S))
ten={7,9,11,13,15,21,31,41,61,101}; want=[q for q in range(7,122,2) if q not in ten]
bad=[]
for q in want:
    b=blocks.get(q,'')
    ok=(f'$ ./odd_cusp {q} 0.0207 10 9999/10000\n' in b
      and f'q={q} CERTIFIED: (H2)-(H4) margins > 0 for all a in (0, a1], a1 = 0.02069999999999999965027975 (the double nearest the input), and q*eps(a1) <= 9999/10000' in b
      and re.search(rf'^\$ \./odd_certify {q} 0\.9999 (1e-8|0\.99e-8) 9999/10000 100000004/10000000000000000$',b,re.M)
      and f'q={q} CERTIFIED: every eps with 100000004/10000000000000000 <= q*eps <= 9999/10000\n' in b
      and 'NOT CERTIFIED' not in b and 'FAILED' not in b
      and len(re.findall(r'^exit',b,re.M))==2 and len(re.findall(r'^exit 0',b,re.M))==2)
    if not ok: bad.append(q)
if len(blocks)!=len(want) or set(blocks)!=set(want): bad.append('block set mismatch')
print(f'{len(want)} q checked; bad: {bad}'); print('OK' if not bad else 'NOT OK'); sys.exit(0 if not bad else 1)
