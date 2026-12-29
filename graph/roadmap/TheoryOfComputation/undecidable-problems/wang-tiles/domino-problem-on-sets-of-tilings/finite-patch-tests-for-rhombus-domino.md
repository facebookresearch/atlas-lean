# Finite patch tests for the rhombus domino problem

Fix a finite shapeset $\mathcal S$ of nondegenerate rhombi and a subshift $X$ of edge-to-edge tilings by translates of these shapes. The subshift may be empty. Let $F$ be a finite or infinite list of uncolored forbidden patterns defining $X$, and let $F_n$ be its first $n$ entries, or the entire list if it has fewer than $n$. A forbidden pattern occurs in a patch or tiling if a translate of it is a subpatch.

For an input tileset $T$ and a positive integer $n$, a witness of rank $n$ is a finite, simply connected, edge-to-edge patch of translates of tiles in $T$ whose support contains the closed disk of radius $n$ about one of its vertices. Colors must agree across each shared edge, and the patch obtained by erasing colors must avoid every pattern in $F_n$. The following equivalence holds for every $T$:

$$
\mathrm{Domino}(X)(T)=1 \quad\Longleftrightarrow\quad \text{there is a witness of rank }n\text{ for every positive integer }n.
$$

If $F$ is a finite list or a computable sequence of patterns, then $\mathrm{Domino}(X)$ belongs to $\Pi^0_1$: there is a total computable Boolean predicate on tileset codes and positive integers whose universal quantification over the integers gives the yes-instances of $\mathrm{Domino}(X)$. Tileset codes use fixed labels for shapes, fixed edge orders, and natural-number color labels.

## Depends on

- [The domino problem on a rhombus subshift](domino-problem-on-a-rhombus-subshift.md)
- [The arithmetical hierarchy](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Geometric tilings and the domino problem on a set of tilings](geometric-tilings-and-the-domino-problem-on-a-se.md)

## Sources

- Benjamin Hellouin de Menibus, Victor H. Lutfalla and Camille Noûs, "The Domino problem is undecidable on every rhombus subshift", [arXiv:2302.12086v1](https://arxiv.org/abs/2302.12086v1), Section 2.1 (forbidden patterns and finite local complexity), Section 2.3, Definition 9, and Section 3.1, Lemma 15 and Proposition 16.
