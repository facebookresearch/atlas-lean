# Faces of a parity embedding have even size

Let $G$ be a finite, nonempty, simple, connected graph with a parity embedding in the real projective plane. For a face $F$ of the embedding, let $d(F)$ be the length of its facial walk, counting every edge traversal separately. Then $d(F)$ is even for every face $F$. For the graph consisting of a single vertex, the facial walk is constant and has length zero.

## Depends on

- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Face size in a graph embedding](../face-size-in-a-graph-embedding.md).

## Proof depends on

- [Facial walks have zero mod-two homology class](facial-walks-have-zero-mod-two-class.md).
- [The mod-two class of a closed walk detects its length parity](closed-walk-parity-and-mod-two-class.md).

The facial walk need not be a cycle, so the parity condition on cycles does not apply to it directly. Its mod-two class is zero, and the closed-walk parity criterion then gives the result.

## Sources

- R. Fulek and J. Pach, *Thrackles: An Improved Upper Bound*, GD 2017 proceedings, LNCS 10692 (2018), §2, p. 161, definition of face size for connected graphs and the final sentence on even face sizes; §3, p. 162, proof of Lemma 2, for its use in the projective-plane case (not read; unverified).
