# Completeness of the classical Wang domino problem

Let $D_{\square}$ be the decision problem whose inputs are nonempty finite sets of unit-square tiles with a natural-number color assigned to each of the four sides. A yes-instance admits a tile at every site of $\mathbb Z^2$, with no rotations or reflections, such that the two colors on each shared edge agree. The problem $D_{\square}$ is $\Pi^0_1$-complete under computable many-one reductions: it is co-computably enumerable, and for every co-computably enumerable set $A\subseteq\mathbb N$ there is a total computable map $f$ from $\mathbb N$ to the input tilesets such that, for every $k\in\mathbb N$,

$$
k\in A \quad\Longleftrightarrow\quad D_{\square}(f(k))=1.
$$

## Depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [The arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Finite patch tests for the rhombus domino problem](finite-patch-tests-for-rhombus-domino.md) (for membership in $\Pi^0_1$, using the one-square full shift)

## Sources

- Benjamin Hellouin de Menibus, Victor H. Lutfalla and Camille Noûs, "The Domino problem is undecidable on every rhombus subshift", [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1), Section 2.3, Definitions 9–11; Section 2.4, Theorem 13 (attributed there to R. Berger) and the identification of the classical problem with the one-square full shift following Definition 14.
