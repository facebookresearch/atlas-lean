# Hanf's locality theorem for first-order logic

First-order sentences over finite structures cannot distinguish two structures that admit a bijection matching the isomorphism types of their bounded-radius neighborhoods; over structures of bounded degree, truth depends only on neighborhood multiplicities up to a finite threshold.

**Theorem (Hanf, 1965; Fagin, Stockmeyer, and Vardi, 1995; Libkin, 2004, Chapter 4).** Let $\sigma$ be a finite relational vocabulary. For a $\sigma$-structure $\mathfrak{A}$, its *Gaifman graph* $G(\mathfrak{A})$ has vertex set $A$ with an undirected edge between distinct $a, b \in A$ whenever $a$ and $b$ co-occur in some tuple of some relation $R^{\mathfrak{A}}$ ($R \in \sigma$); for $r \in \mathbb{N}$ and $a \in A$, the *$r$-neighborhood* $N_r^{\mathfrak{A}}(a)$ is the substructure of $\mathfrak{A}$ induced on all elements at Gaifman distance at most $r$ from $a$, with $a$ distinguished as a constant.

1. (**Bijective Hanf locality**) Let $q \in \mathbb{N}$ and set $r = (3^q - 1) / 2$ (equivalently, any radius $r \ge (3^q - 1)/2$). If $\mathfrak{A}$ and $\mathfrak{B}$ are finite $\sigma$-structures (or arbitrary $\sigma$-structures of bounded Gaifman degree) admitting a bijection $f : A \to B$ such that $(N_r^{\mathfrak{A}}(a), a) \cong (N_r^{\mathfrak{B}}(f(a)), f(a))$ for every $a \in A$, then $\mathfrak{A}$ and $\mathfrak{B}$ agree on every first-order sentence of quantifier rank at most $q$ ($\mathfrak{A} \equiv_q \mathfrak{B}$).
2. (**Bounded-degree threshold form**) For every quantifier rank $q \in \mathbb{N}$ and degree bound $d \in \mathbb{N}$, there exists a threshold $m = m(q, d) \in \mathbb{N}$ (specifically $m = q \cdot (1 + d + d(d-1) + \cdots + d(d-1)^{2r-1})$ with $r = (3^q - 1)/2$) such that any two $\sigma$-structures $\mathfrak{A}, \mathfrak{B}$ of maximum Gaifman degree at most $d$ in which every isomorphism type of $r$-neighborhood occurs either the same number of times or at least $m$ times in both structures satisfy $\mathfrak{A} \equiv_q \mathfrak{B}$.

## Depends on

None.

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Add planned definition pages for the Gaifman graph $G(\mathfrak{A})$, $r$-neighborhoods $N_r^{\mathfrak{A}}(a)$, and rank-$q$ elementary equivalence $\equiv_q$. Prove Duplicator's winning strategy in the $q$-round Ehrenfeucht–Fraïssé game (`ehrenfeuchtfraisse-theorem.md`) on $(\mathfrak{A}, \mathfrak{B})$: maintain the invariant that after $k$ rounds ($0 \le k \le q$), with radius $r_k = (3^{q - k} - 1) / 2$, there is an isomorphism between the union of $r_k$-balls around the pebbled elements $(a_1, \dots, a_k)$ in $\mathfrak{A}$ and $(b_1, \dots, b_k)$ in $\mathfrak{B}$. On round $k + 1$, if Spoiler plays within distance $2 r_{k+1} + 1$ of an existing pebble, Duplicator responds via the current partial isomorphism; if Spoiler plays far from all existing pebbles, Duplicator chooses an unmatched element in $\mathfrak{B}$ with an isomorphic $r_{k+1}$-ball via the bijection $f$ (or the multiplicity threshold $m(q, d)$ in the bounded-degree threshold form), preserving disjointness of the new $r_{k+1}$-ball from all prior balls.

## Sources

- W. Hanf, "Model-theoretic methods in the study of elementary logic", in *The Theory of Models* (J. W. Addison, L. Henkin, and A. Tarski, eds.), North-Holland, 1965, 132–145.
- R. Fagin, L. J. Stockmeyer, and M. Y. Vardi, "On monadic NP vs. monadic co-NP", *Information and Computation* 120(1) (1995), 78–92, Section 2.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Chapter 4 (Theorem 4.9 and Section 4.2).
