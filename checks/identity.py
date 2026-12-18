"""Verify the counts and all structure constants from the public formulas."""
from itertools import product
import json
from pathlib import Path

def check():
    data = json.loads(Path(__file__).with_name("eleven-products.json").read_text())
    for p, row in [(2,[11,15,17,17,18,17]),(3,[11,14,15,15,15,15])]:
        for a, bound in enumerate(row,1):
            b=12-a
            terms=data[f"{p},{a}"]
            if len(terms)!=bound or not all(type(v)==int and 0<v<p**w for t in terms for v,w in zip(t,(a,b,11))):
                raise ValueError((p,a,"incorrect term count or mask"))
            for i,j,k in product(range(a),range(b),range(11)):
                s=sum((u//p**i%p)*(v//p**j%p)*(w//p**k%p) for u,v,w in terms)
                if s%p!=int(i+j==k):
                    raise ValueError((p,a,i,j,k))
            print(f"F{p}  {a} x {b}   {bound} terms  {11*a*b} coefficients")

if __name__=="__main__":
    check()
