# Finite regular fibre with disjoint diffeomorphic sheets

Let $f:M\to N$ be smooth between closed oriented Hausdorff second-countable real manifolds of the same dimension $n\ge 1$, with $N$ nonempty and connected. Let $y\in N$ be a regular value, meaning that for every $x\in M$ with $f(x)=y$, the [differential](../../tangent-spaces-and-point-derivations/differential-smooth-map.md) $df_x$ is surjective, hence an isomorphism. Then the fibre $F=f^{-1}(y)$ is finite, possibly empty. There exists a connected open neighbourhood $V$ of $y$ contained in a coordinate chart domain of $N$, and for each $x\in F$ an open neighbourhood $V_x$ of $x$ in $M$, such that the sets $V_x$ are pairwise disjoint, each restriction $f|_{V_x}:V_x\to V$ is a diffeomorphism onto $V$, and $f^{-1}(V)$ equals the disjoint union of the $V_x$ over $x\in F$. If $F$ is empty, this means $f^{-1}(V)=\emptyset$.

## Depends on

- [Differential of a smooth map at a point, acting on derivations](../../tangent-spaces-and-point-derivations/differential-smooth-map.md)

## Proof depends on

- [Inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- F. Paulin, [Géométrie différentielle élémentaire](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07: §6.6.1, Thm. 6.58, proof.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=198), Orsay, 2025–26, §5.5, proof of Lem. 5.13, p. 198 (the neighbourhood $V$ avoiding $f(M\setminus\bigcup_x U_x)$; shrink it to a connected chart neighbourhood of $y$).
