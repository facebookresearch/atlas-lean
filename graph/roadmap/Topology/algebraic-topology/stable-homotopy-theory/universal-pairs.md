# $n$-universal and $\pi_*$-universal pairs

Let $h$ be a contravariant [functor](../../../CategoryTheory/categories-and-functors/functor.md) from the category of connected basepointed [CW complexes](../homotopy-theory/cw-complex.md) and basepoint-preserving maps to the category of pointed sets, satisfying the following three conditions.

- Homotopy: if $f \simeq g \colon X \to Y$ in the basepointed sense, then $f^* = g^* \colon h(Y) \to h(X)$.
- Wedge: for a wedge sum $X = \bigvee_\alpha X_\alpha$ with inclusions $i_\alpha \colon X_\alpha \hookrightarrow X$, the product map $\prod_\alpha i_\alpha^* \colon h(X) \to \prod_\alpha h(X_\alpha)$ is a bijection.
- Mayer–Vietoris: if the CW complex $X$ is the union of subcomplexes $A$ and $B$ containing the basepoint, and $a \in h(A)$ and $b \in h(B)$ have the same image in $h(A \cap B)$ under the maps induced by inclusion (their *restrictions*), then there is $x \in h(X)$ whose images in $h(A)$ and $h(B)$ are $a$ and $b$.

Write $\langle X, K \rangle$ for the set of basepointed homotopy classes of basepoint-preserving maps $X \to K$. For a basepointed connected CW complex $K$ and $u \in h(K)$, the pair $(K, u)$ is $n$-universal if the map $T_u \colon$ [$\pi_i(K)$](../homotopy-theory/higher-homotopy-groups/homotopy-group.md) $\to h(S^i)$, $T_u(f) = f^*(u)$, is a bijection for $i < n$ and surjective for $i = n$. The pair is $\pi_*$-universal if it is $n$-universal for every $n$.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [CW complexes](../homotopy-theory/cw-complex.md)

## Proof depends on

None.

## Sources

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §4.E, pp. 448–450.
