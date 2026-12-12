# The face sizes of an embedding sum to twice the number of edges

Let $G$ be a finite connected simple graph with $m$ edges, embedded in the Euclidean plane or in the real projective plane, and let $d(F)$ be the size of a face $F$, the length of its facial walk counted with multiplicity. Then

$$
\sum_F d(F) = 2m,
$$

the sum running over the faces of the embedding.

## Depends on

- [Graph embeddings in the plane and projective plane](../graph-embeddings-in-the-two-planes.md)
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md)

## Proof depends on

This is the count of edge sides: the source states the identity without a proof.

## Remarks

**The source's claims beyond the statement above.**

Fulek and Pach (2018), §3, proof of Lemma 2, p. 163: "Since the total charge $\sum_F d(F) = 2e$ has not changed during the procedure ...". The faces carry the charge $d(F)$ before any transfer, so the sum of the initial charges is this total.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §2, terminology of facial walks and face size, p. 161, and §3, the initial charge $d(F)$ on each face and the total charge $\sum_F d(F)=2e$ in the last discharging step, p. 163.
