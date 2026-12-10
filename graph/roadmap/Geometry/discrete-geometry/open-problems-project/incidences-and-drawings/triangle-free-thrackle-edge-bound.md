# The edge bound for triangle-free thrackles

If a triangle-free finite simple graph on $n>3$ vertices has a topological thrackle drawing and has $m$ edges, then

$$
m\le 1.3984(n-1).
$$

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md): triangle-freeness excludes cycle subgraphs of length three.

## Proof depends on

- [Generalized thrackles and parity embeddings](generalized-thrackles-and-parity-embeddings.md): the published proof uses Corollary 1 to choose an embedding for a $2$-connected counterexample.
- [Short facial walks in a parity-embedded thrackle](short-facial-walks-in-parity-embedded-thrackles.md): Proposition 1 supplies the short-face property for the projective-plane argument.
- [Adjacent large faces cannot both have first charge seven](adjacent-large-faces-cannot-both-have-charge-seven.md): Proposition 2 is used before the later transfers between large faces, with the $12$-vertex, $14$-edge case handled separately.

## Expansion

Separate the reduction to a $2$-connected vertex-minimal counterexample, the bipartite planar case, and the even-face and forbidden-cycle prerequisites. Record the remaining discharging steps of §3, including the $1/24$ and $1/288$ transfers, and the use of the final face-charge estimate with Euler's inequality (1).

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, Lemma 2 and its proof, pp. 162–163, including Corollary 1 and Proposition 1, p. 162, and Proposition 2, p. 163.
