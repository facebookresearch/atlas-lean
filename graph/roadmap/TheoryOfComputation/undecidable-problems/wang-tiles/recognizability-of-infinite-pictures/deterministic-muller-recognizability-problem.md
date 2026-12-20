# Deterministic Muller recognizability of a Büchi picture language

Fix $\Sigma=\{a,b\}$. For $z\in\mathbb N$, let $T_z$ be the nondeterministic Büchi tiling system of index $z$ over $\Sigma$, and let $L^B(T_z)\subseteq\Sigma^{\omega,\omega}$ be its language of infinite pictures.

Let $S$ range over Muller tiling systems over the same alphabet, equipped with their own acceptance data. The index set

$$
\bigl\{z\in\mathbb N\mid \exists S\text{ deterministic},\ L^B(T_z)=L^M(S)\bigr\}
$$

is $\Pi^1_2$-complete in the analytical hierarchy under total computable injective reductions.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Deterministic tiling systems on infinite pictures](deterministic-tiling-systems.md)
- [Muller acceptance of infinite pictures](muller-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [The indices of deterministic Büchi tiling systems are recursive](recursive-deterministic-tiling-indices.md)
- [Comparing Büchi and deterministic Muller acceptance](comparing-buchi-and-deterministic-muller-acceptance.md)
- [The universal or non-Borel picture language reduction](universal-or-non-borel-pictures.md)
- [Topological bounds for deterministic tiling systems](borel-bounds-for-deterministic-recognition.md)
- [Index problems for Turing machines on infinite words](index-problems-for-infinite-word-machines.md)

## Proof idea

For the upper bound, Finkel gives the Büchi case using the recursive test for deterministic indices and equality of the recognized languages. In the analogous Muller case the candidate has Muller acceptance: the comparison is with $L^M(S)$, not the Büchi language of $S$. Finkel leaves this comparison’s details to the reader. The reduction from word-machine universality yields either the full picture space, recognized by a deterministic Muller tiling system, or a non-Borel language, which no such system recognizes.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Theorem 5.13(2) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
