# Final face charges in the thrackle edge bound

Let $G$ be a finite simple, $2$-connected, triangle-free graph on $n>3$ vertices that admits a topological thrackle drawing. Suppose $G$ has $m>1.3984(n-1)$ edges. Fix a parity embedding of $G$ in the real projective plane. Exclude the case where $G$ has $12$ vertices and $14$ edges. Each face has final charge at least $7+1/48$. If the embedding has $f$ faces, the total charge remains $2m$, so

$$
2m\ge (7+1/48)f.
$$

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md), with $k=2$
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)
- [First face charge in the thrackle edge bound](../first-face-charge-in-the-thrackle-edge-bound.md).
- [The final 1/288 face-charge transfer](third-face-charge.md).

## Proof depends on

- [Every face has first charge at least seven](first-charge-lower-bound.md).
- [The only short face sizes in a parity-embedded thrackle](short-face-sizes.md).
- [Adjacent large faces of first charge seven force the exceptional counts](../adjacent-large-face-charge/fulek-pach-adjacent-large-face-charge.md): Proposition 2 excludes this for distinct adjacent faces outside the stated exception.
- [Short facial walks in a parity-embedded thrackle](../short-facial-walks-in-parity-embedded-thrackles.md).
- [The charge retained by a donor in the 1/24 step](second-charge-donor-bound.md).

## Expansion

Record the initial double count of edge sides, with multiplicities, and conservation under the three transfers. Derived here, not stated by the cited sources: spell out the $1/24$ receipts of a large face with first charge exactly $7$, then check the $1/288$ transfers separately for $6$-faces, $8$-faces, and larger faces, including the loss bound when the size can exceed $8$.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, projective-plane setting and Proposition 1, p. 162; Proposition 2 and the last two discharging steps in the proof of Lemma 2, p. 163.
