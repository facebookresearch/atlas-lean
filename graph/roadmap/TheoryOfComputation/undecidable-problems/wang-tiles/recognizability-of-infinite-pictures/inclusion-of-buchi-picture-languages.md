# Inclusion of Büchi picture languages

Fix $\Sigma=\{a,b\}$. For each $i\in\mathbb N$, let $T_i$ be the nondeterministic Büchi tiling system of index $i$ over $\Sigma$, with picture language $L^B(T_i)\subseteq\Sigma^{\omega,\omega}$.

The set of index pairs

$$
\bigl\{(y,z)\in\mathbb N^2\mid L^B(T_y)\subseteq L^B(T_z)\bigr\}
$$

is $\Pi^1_2$-complete in the analytical hierarchy under total computable injective reductions.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding infinite pictures and tiling runs by words](arithmetical-coding-of-picture-runs.md)
- [The first-row simulation accepting all other pictures](first-row-simulation-with-all-other-pictures.md)
- [Index problems for Turing machines on infinite words](index-problems-for-infinite-word-machines.md)

## Proof idea

For every picture code and every accepting run of $T_y$ on that picture, there must be an accepting run of $T_z$ on it. For hardness, applying the simulation that accepts all other pictures to both word machines preserves and reflects inclusion.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Theorem 5.10(1) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
