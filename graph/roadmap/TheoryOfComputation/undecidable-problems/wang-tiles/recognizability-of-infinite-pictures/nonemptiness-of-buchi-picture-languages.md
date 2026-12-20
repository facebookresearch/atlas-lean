# Nonemptiness of Büchi picture languages

Fix $\Sigma=\{a,b\}$. For $z\in\mathbb N$, let $T_z$ be the nondeterministic Büchi tiling system of index $z$ over $\Sigma$, and let $L^B(T_z)\subseteq\Sigma^{\omega,\omega}$ be its language of infinite pictures.

The index set

$$
\bigl\{z\in\mathbb N\mid L^B(T_z)\ne\varnothing\bigr\}
$$

is $\Sigma^1_1$-complete in the analytical hierarchy under total computable injective reductions.

## Depends on

- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Coding infinite pictures and tiling runs by words](arithmetical-coding-of-picture-runs.md)
- [Simulating infinite words in the first row](first-row-simulation.md)
- [Index problems for Turing machines on infinite words](index-problems-for-infinite-word-machines.md)

## Proof idea

Membership asks for a picture code and a code for an accepting run. For hardness, the first-row simulation sends a word machine to a tiling system whose language is nonempty exactly when the word language is nonempty.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Theorem 5.6(1) in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
