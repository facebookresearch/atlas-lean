# Universality of Büchi picture languages

Fix $\Sigma=\{a,b\}$. For $z\in\mathbb N$, let $T_z$ be the nondeterministic Büchi tiling system of index $z$ over $\Sigma$, and let $L^B(T_z)\subseteq\Sigma^{\omega,\omega}$ be its language of infinite pictures.

The index set

$$
\bigl\{z\in\mathbb N\mid L^B(T_z)=\Sigma^{\omega,\omega}\bigr\}
$$

is $\Pi^1_2$-complete in the analytical hierarchy under total computable injective reductions.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Infinite pictures over a finite alphabet](infinite-pictures.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding infinite pictures and tiling runs by words](arithmetical-coding-of-picture-runs.md)
- [The first-row simulation accepting all other pictures](first-row-simulation-with-all-other-pictures.md)
- [Index problems for Turing machines on infinite words](index-problems-for-infinite-word-machines.md)

## Proof idea

Universality says that for every picture code there is a code for a Büchi-accepting run. For hardness, the simulation accepting all pictures outside the first-row encoding transfers universality of word machines.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Theorem 5.9 in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
