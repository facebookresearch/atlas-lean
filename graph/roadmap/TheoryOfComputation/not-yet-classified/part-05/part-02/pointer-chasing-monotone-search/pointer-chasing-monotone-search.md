# Pointer chasing as a monotone search problem

On a nonempty finite set choose a
starting vertex, two pointer tables $a,b$, and a length $k$. Follow $a,b$ alternately, starting
with $a$. Leaves of a depth-$k$ formula are all length-$k$ vertex strings; the gates alternate
between AND and OR starting with AND, each branching over all next vertices. Alice writes zero
on exactly the leaves consistent with her steps and Bob writes one on exactly those consistent
with his. The formula evaluates to zero on Alice's table and one on Bob's. The only leaf where
Alice writes zero and Bob writes one is the actual pointer path. Thus any solution of the
monotone search problem (find such a leaf) determines the entire path.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644) (not read; unverified). The statement and proof here are this formalization’s own.
