# Besicovitch covering of a bounded set of centers

For each $n\ge1$ there are positive integers $P_n,Q_n$ with the following properties. Let $A\subseteq\mathbb R^n$ be bounded and let $\mathcal F$ be a collection of closed balls of positive radius. Here $C(x,r)=\{y\in\mathbb R^n:|y-x|\le r\}$. For each $x\in A$ assume that $C(x,r)\in\mathcal F$ for some $r>0$.

- There is an at most countable subfamily $\mathcal G\subseteq\mathcal F$ whose union contains $A$. Every point of $\mathbb R^n$ belongs to at most $P_n$ members of $\mathcal G$.
- There are at most $Q_n$ subfamilies of $\mathcal F$ whose combined union contains $A$. Each subfamily is at most countable, and two distinct balls in the same subfamily have empty intersection.

The balls retain their original radii. The set to be covered is $A$, not the union of all the original balls. The disjointness in the second assertion is within each subfamily, not between subfamilies.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Euclidean Volume](../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): compare volumes of disjoint subballs at each radius scale and use bounded overlap when forming the disjoint subfamilies.

## Expansion

Attach the common-point packing bound of Lemma 4.5 and the scale selection and grouping in the proof of Kinnunen’s Theorem 4.2, pp. 89–93.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§4.1, Theorem 4.2(1–2), p. 87](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90), [interpretation, p. 88](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=91), and [proof after Lemma 4.5, pp. 90–93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=93).
