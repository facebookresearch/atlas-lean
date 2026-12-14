# Every face has final charge at least $7+1/48$

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Suppose $G$ has $m>1.3984(n-1)$ edges. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. Give each face charge equal to its size, apply the first transfer, the $1/24$ transfer between large faces and the final $1/288$ transfer, in this order. Every face then has charge at least $7+1/48$.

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

- [Every face has first charge at least seven](first-charge-lower-bound.md).
- [The only short face sizes in a parity-embedded thrackle](short-face-sizes.md).
- [Adjacent large faces cannot both have first charge seven](../adjacent-large-faces-cannot-both-have-charge-seven.md): Proposition 2 excludes this for distinct adjacent faces outside the stated exception.
- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-are-cycles.md).
- [The charge retained by a donor in the 1/24 step](second-charge-donor-bound.md).

## Expansion

Split the final step by face size. A $6$-face gains $1/288$ across each bad edge, a case the source does not compute, while an $8^+$-face loses $1/288$ across each of its bad edges. Record how the source reaches the bound $7+1/24-6\cdot\frac1{288}$ for the $8$-faces, which have at most six bad edges. For a $9^+$-face the source states only that its charge is at least $d(F)-d(F)/6\ge 7+1/2$ before the final step and, as for the $6$-faces, does not compute that step.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, the paragraph after Proposition 2 and the last discharging step in the proof of Lemma 2, p. 163: "In the last discharging step, we discharge through each bad edge of an $8^+$-face an additional charge of $1/288$ to the neighboring $6$-face. At the end, the charge of every face is at least $7+\tfrac1{24}-6\cdot\tfrac1{288}=7+\tfrac1{48}$."
