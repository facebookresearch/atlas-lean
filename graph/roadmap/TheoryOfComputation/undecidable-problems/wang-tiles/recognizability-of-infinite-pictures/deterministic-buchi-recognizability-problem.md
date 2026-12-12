# Deterministic Büchi recognizability of a Büchi picture language

Fix $\Sigma=\{a,b\}$. For $z\in\mathbb N$, let $T_z$ be the nondeterministic Büchi tiling system of index $z$ over $\Sigma$, and let $L^B(T_z)\subseteq\Sigma^{\omega,\omega}$ be its language of infinite pictures.

Let $S$ range over Büchi tiling systems over the same alphabet, equipped with their own acceptance data. The index set

$$
\bigl\{z\in\mathbb N\mid \exists S\text{ deterministic},\ L^B(T_z)=L^B(S)\bigr\}
$$

is $\Pi^1_2$-complete in the analytical hierarchy under total computable injective reductions.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Deterministic tiling systems on infinite pictures](deterministic-tiling-systems.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The indices of deterministic Büchi tiling systems are recursive](recursive-deterministic-tiling-indices.md)
- [Equivalence of Büchi picture languages](equivalence-of-buchi-picture-languages.md)
- [The universal or non-Borel picture language reduction](universal-or-non-borel-pictures.md)
- [Topological bounds for deterministic tiling systems](borel-bounds-for-deterministic-recognition.md)
- [Index problems for Turing machines on infinite words](index-problems-for-infinite-word-machines.md)

## Proof idea

For the upper bound, let $D$ be the recursive set of indices of deterministic Büchi tiling systems. The comparison $L^B(T_z)=L^B(T_y)$ is $\Pi^1_2$, and the restricted quantifier $\exists y\in D$ is over natural numbers. The reduction from word-machine universality yields either the full picture space, recognized by a deterministic Büchi tiling system, or a non-Borel language, which no such system recognizes.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Theorem 5.13(1) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
