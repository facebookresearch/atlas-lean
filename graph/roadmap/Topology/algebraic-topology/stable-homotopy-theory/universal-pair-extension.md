# Extension property of $\pi_*$-universal pairs

Fix a [functor](../../../CategoryTheory/categories-and-functors/functor.md) $h$ as in [$n$-universal and $\pi_*$-universal pairs](universal-pairs.md). Let $(K, u)$ be a [$\pi_*$-universal pair](universal-pairs.md) and let $(X, A)$ be a basepointed CW pair. Then for each $x \in h(X)$ and each map $f \colon A \to K$ with $f^*(u) = x|_A$, there exists a map $g \colon X \to K$ extending $f$ with $g^*(u) = x$. Here $x|_A$ is the [restriction](universal-pairs.md) of $x$ to $A$.

## Depends on

- [$n$-universal and $\pi_*$-universal pairs](universal-pairs.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

- [Existence of $\pi_*$-universal pairs](universal-pair-existence.md)

## Expansion

- Prove that if the inclusion $K \hookrightarrow K'$ of connected [CW complexes](../homotopy-theory/cw-complex.md) induces bijections on all [homotopy groups](../homotopy-theory/higher-homotopy-groups/homotopy-group.md), then $K'$ deformation-retracts onto $K$ (used without proof in Hatcher, §4.E, proof of Lemma 4E.4).

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.E, Lemma 4E.4, p. 451.
