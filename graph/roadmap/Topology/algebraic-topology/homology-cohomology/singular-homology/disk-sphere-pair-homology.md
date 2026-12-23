# Relative singular homology of the pair $(D^n, S^{n-1})$: $H_k(D^n, S^{n-1}) \cong \mathbb{Z}$ for $k = n$ and $0$ for $k \ne n$

Let $n \ge 0$. Let $D^n \subseteq \mathbb{R}^n$ be the closed unit disk and $S^{n-1} = \partial D^n$ its boundary sphere. For $n = 0$, $D^0$ is a point and $S^{-1} = \emptyset$. Then the relative singular homology groups with integer coefficients satisfy $H_n(D^n, S^{n-1}) \cong \mathbb{Z}$ and $H_k(D^n, S^{n-1}) = 0$ for every integer $k \ne n$.

## Proof sketch

For $n = 0$, the relative group with empty subspace is the absolute homology of a point, which is $\mathbb{Z}$ in degree $0$ and $0$ otherwise. For $n \ge 1$, $S^{n-1}$ is nonempty, so the pair has a long exact sequence in reduced homology. $D^n$ is contractible, so its reduced homology vanishes. The sequence therefore gives isomorphisms $H_k(D^n, S^{n-1}) \cong \tilde H_{k-1}(S^{n-1})$ for all $k$. The reduced homology of spheres is $\mathbb{Z}$ in degree $n-1$ and $0$ otherwise, which gives the claim.

## Expansion

A good expansion of this node links each result it uses: Closed unit disc $D^n = \{x \in \mathbb{R}^n : x_1^2 + \dots + x_n^2 \le 1\}$ with the subspace topology from the Euclidean topology on $\mathbb{R}^n$; Singular homology of a one-point space: $H_0 \cong \mathbb{Z}$ and $H_n = 0$ for $n \neq 0$.

## Depends on

- [Relative singular homology of a pair of spaces](relative-homology.md)

## Proof depends on

- [A contractible space has trivial reduced singular homology](contractible-reduced-homology-vanishes.md)
- [Homology groups of spheres](homology-of-spheres.md)
- [Long exact sequence of reduced homology of a pair: for a nonempty subspace $A$ of $X$, $\cdots \to \tilde H_n(A) \to \tilde H_n(X) \to H_n(X, A) \to \tilde H_{n-1}(A) \to \cdots$ is exact](../../../not-yet-classified/reduced-pair-sequence/reduced-singular-homology-pair-exact.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
