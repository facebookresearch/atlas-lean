# Finite regular fibre with disjoint diffeomorphic sheets

Let $f:M\to N$ be smooth between closed oriented Hausdorff second-countable real manifolds of the same dimension $n\ge 1$, with $N$ nonempty and connected. Let $y\in N$ be a regular value, meaning that for every $x\in M$ with $f(x)=y$, the [differential](../../tangent-spaces-and-point-derivations/differential-smooth-map.md) $df_x$ is surjective, hence an isomorphism. Then the fibre $F=f^{-1}(y)$ is finite, possibly empty. There exists a connected open neighbourhood $V$ of $y$ contained in a coordinate chart domain of $N$, and for each $x\in F$ an open neighbourhood $V_x$ of $x$ in $M$, such that the sets $V_x$ are pairwise disjoint, each restriction $f|_{V_x}:V_x\to V$ is a diffeomorphism onto $V$, and $f^{-1}(V)$ equals the disjoint union of the $V_x$ over $x\in F$. If $F$ is empty, this means $f^{-1}(V)=\emptyset$.

## Depends on

- [Differential of a smooth map at a point, acting on derivations](../../tangent-spaces-and-point-derivations/differential-smooth-map.md)

## Proof depends on

- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

- Prove that $(\bigcap_{x\in F}f(U_x))\setminus f(M\setminus\bigcup_{x\in F}U_x)$ is an open neighbourhood of $y$, for pairwise disjoint open $U_x\ni x$ on which $f$ is a diffeomorphism onto its image (stated without proof in Paulin, Introduction topologique à la géométrie, 2026, proof of Lem. 5.13, p. 198).
- Prove that for such a neighbourhood $V$, $f^{-1}(V)$ is the disjoint union of the sets $U_x\cap f^{-1}(V)$, each mapped diffeomorphically onto $V$ (Paulin, Introduction topologique à la géométrie, 2026, proof of Lem. 5.13, p. 198).

## Sources

- The proof of Theorem 6.58 in the first of Paulin's texts listed on [Measuring degree on a regular fibre](signed-fibres-over-regular-values.md) uses this statement (§6.6.1, p. 272; not read; unverified).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=198), Orsay, 2025–26, PDF dated 23 April 2026 (SHA-256 9566b033857e3313da9ae3ffbe78eb2a5da1f63ce122efb32d6e71632942adf6), §5.5, proof of Lem. 5.13, p. 198.
- F. Paulin, *Géométrie différentielle élémentaire*, version préliminaire, PDF dated 13 April 2026 (SHA-256 1a5a0a97cf5a2f0d808440192b7c9ab64d96dd0ab5cafc50281ea8fc73e0a224), §6.6.1, proof of Thm. 6.58, p. 272 (not read; unverified).
