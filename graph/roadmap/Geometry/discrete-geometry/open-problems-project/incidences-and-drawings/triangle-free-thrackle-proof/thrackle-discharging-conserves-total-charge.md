# The discharging transfers conserve the total charge

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Suppose $G$ has $m>1.3984(n-1)$ edges. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. Give each face charge equal to its size and apply, in order, the first transfer ($1/6$ from a face of size at least $8$ to a $6$-face across each separating edge), the $1/24$ transfer between large faces and the final $1/288$ transfer. Each transfer moves charge from one face to another, so the sum of the face charges is the same before and after each transfer. In particular the sum of the final face charges equals the sum $\sum_F d(F)$ of the initial charges.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The 1/24 transfer between large faces](second-face-charge.md).
- [The final 1/288 face-charge transfer](third-face-charge.md).

## Proof depends on

This follows from the three transfer rules: each rule subtracts from one face the charge it adds to another.

## Remarks

**The source's claims beyond the statement above.**

Fulek and Pach (2018), §3, proof of Lemma 2, p. 163: "Since the total charge $\sum_F d(F) = 2e$ has not changed during the procedure ...".

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, first discharging step before Proposition 2, the $1/24$ step after Proposition 2 and the last discharging step, p. 163.
