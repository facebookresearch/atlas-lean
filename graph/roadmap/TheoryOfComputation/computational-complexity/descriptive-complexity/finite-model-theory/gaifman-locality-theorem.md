# Gaifman's locality theorem

Every first-order sentence is equivalent to a Boolean combination of basic local sentences, each asserting that there are several pairwise far-apart elements whose bounded neighbourhoods satisfy a fixed local property, with radii bounded in terms of the quantifier rank.

**Theorem (Gaifman, 1982).** Let $\sigma$ be a finite relational vocabulary. For a $\sigma$-structure $\mathfrak A$ let $d$ be the distance in its Gaifman graph, and call a formula $\psi(x)$ $r$-local if its truth at $a$ depends only on the substructure induced on the ball $B_r(a) = \{ b : d(a, b) \le r \}$. A basic local sentence is a sentence of the form $\exists x_1 \cdots \exists x_s \bigl( \bigwedge_{i < j} d(x_i, x_j) > 2r \wedge \bigwedge_i \psi(x_i) \bigr)$ with $\psi$ $r$-local. Then every first-order $\sigma$-sentence of quantifier rank $q$ is equivalent, over all $\sigma$-structures (finite or infinite), to a Boolean combination of basic local sentences whose radii satisfy $r \le 7^q$. More generally, every formula $\varphi(\bar x)$ of quantifier rank $q$ is equivalent to a Boolean combination of basic local sentences and of $r$-local formulas around $\bar x$ with $r \le 7^q$.

## Expansion

The proof proceeds by induction on quantifier rank, using Ehrenfeucht–Fraïssé games: two tuples with the same local types up to the stated radius and two structures satisfying the same basic local sentences of the relevant parameters are shown to be equivalent up to rank $q$, by constructing Duplicator strategies that answer far moves with far moves, and near moves by a strategy for the remaining rounds inside the neighbourhoods. The neighbourhoods need not be isomorphic: it is enough that they satisfy the same formulas up to a sufficiently large quantifier rank, and both the radius and this rank decrease from round to round. (For example, two vertices in different components of a disjoint union of two complete graphs with different, sufficiently large numbers of vertices satisfy the same formulas of rank at most $q$, but their neighbourhoods of radius $1$ are not isomorphic.) The equivalence then follows because there are only finitely many local types up to equivalence of bounded rank.

Key unstated prerequisites needed before this node is ready for formalization:

- Gaifman graph, distance formulas $d(x, y) \le r$ and the relativization of formulas to balls $B_r(\bar x)$
- Finite-index property of rank-$q$ equivalence and its characterization by Ehrenfeucht–Fraïssé games

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](ehrenfeuchtfraisse-theorem.md)

## Sources

- H. Gaifman, "On local and non-local properties", in *Proceedings of the Herbrand Symposium, Logic Colloquium '81*, Studies in Logic and the Foundations of Mathematics 107, North-Holland (1982), 105–135, [doi:10.1016/S0049-237X(08)71879-2](https://doi.org/10.1016/S0049-237X%2808%2971879-2) (Main Theorem).
- L. Libkin, *Elements of Finite Model Theory*, Springer (2004), [doi:10.1007/978-3-662-07003-1](https://doi.org/10.1007/978-3-662-07003-1) (Chapter 4, Gaifman's theorem).
