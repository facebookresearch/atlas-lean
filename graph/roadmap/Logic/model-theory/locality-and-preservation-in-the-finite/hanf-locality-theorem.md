# Hanf's locality theorem for first-order logic

Every first-order sentence over relational structures is local: two structures of bounded degree whose counts of each bounded-radius neighborhood isomorphism type agree up to a threshold depending on the degree, or two finite structures whose counts agree exactly, satisfy the same first-order sentences of bounded quantifier rank.

**Theorem (Hanf, 1965; Fagin, Stockmeyer, and Vardi, 1995; Libkin, 2004, Chapter 4).** Let $\tau$ be a finite relational vocabulary. For any $\tau$-structure $\mathfrak{A}$, let $G(\mathfrak{A})$ denote its *Gaifman graph* (vertex set $A$, with an undirected edge between distinct $a, b \in A$ whenever $a, b$ occur together in some tuple of some relation $R^{\mathfrak{A}}$), let $\mathrm{dist}_{\mathfrak{A}}(a, b)$ be shortest-path distance in $G(\mathfrak{A})$, and for $r \in \mathbb{N}$ let $N_r^{\mathfrak{A}}(a)$ denote the substructure of $\mathfrak{A}$ induced on the ball $\{b \in A : \mathrm{dist}_{\mathfrak{A}}(a, b) \le r\}$ with distinguished center $a$.

1. (**Bounded-degree threshold form, Hanf 1965; Libkin 2004, Chapter 4**) For every quantifier rank $q \in \mathbb{N}$ and maximum Gaifman-graph degree $d \in \mathbb{N}$, set $r = (3^q - 1)/2$ (the same holds for any larger radius); there exists a finite threshold $m = m(q, d) \in \mathbb{N}$ (specifically $m = q \cdot \bigl(1 + d + d(d - 1) + \cdots + d(d - 1)^{2r - 1}\bigr)$ in Libkin, 2004, Chapter 4) such that if two $\tau$-structures $\mathfrak{A}, \mathfrak{B}$ of maximum degree at most $d$ satisfy that for every rooted $r$-neighborhood isomorphism type $t$, either both structures realize $t$ the same finite number of times or both realize $t$ at least $m$ times, then $\mathfrak{A} \equiv_q \mathfrak{B}$ (they satisfy the same first-order sentences of quantifier rank at most $q$).
2. (**Finite-structure Hanf equivalence, Fagin–Stockmeyer–Vardi 1995**) For every quantifier rank $q \in \mathbb{N}$ and $r = (3^q - 1)/2$, if two finite $\tau$-structures $\mathfrak{A}, \mathfrak{B}$ admit a bijection $f : A \to B$ such that $N_r^{\mathfrak{A}}(a) \cong N_r^{\mathfrak{B}}(f(a))$ for every $a \in A$, then $\mathfrak{A} \equiv_q \mathfrak{B}$.

## Depends on

- [Logics on finite structures as query languages](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Add a planned definition page extending quantifier rank and $\equiv_q$ equivalence from finite structures ([logics on finite structures](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/logics-on-finite-structures-as-query-languages.md)) to arbitrary relational structures, together with Gaifman graphs and rooted $r$-neighborhoods $N_r^{\mathfrak{A}}(a)$. Prove Hanf's theorem by constructing a winning Duplicator strategy in the $q$-round Ehrenfeucht–Fraïssé game ([the Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)): maintain the invariant after round $i \le q$ that for $r_i = (3^{q-i} - 1)/2$, the union of $r_i$-balls around the pebbled elements $(a_1, \dots, a_i)$ in $\mathfrak{A}$ is isomorphic (preserving pebbles) to the union of $r_i$-balls around $(b_1, \dots, b_i)$ in $\mathfrak{B}$. On Spoiler's move $a_{i+1}$ at round $i+1$, either $a_{i+1}$ lies within distance $2r_{i+1} + 1$ of an existing pebble (so the existing $r_i$-isomorphism immediately supplies $b_{i+1}$, using $r_i = 3 r_{i+1} + 1$), or $a_{i+1}$ is far from all existing pebbles, in which case the multiplicity/bijection hypothesis guarantees a fresh matching $r_{i+1}$-neighborhood disjoint from all existing $r_{i+1}$-balls in $\mathfrak{B}$.

## Sources

- W. Hanf, "Model-theoretic methods in the study of elementary logic", in *The Theory of Models*, North-Holland, 1965, 132–145.
- R. Fagin, L. J. Stockmeyer, and M. Y. Vardi, "On monadic NP vs. monadic co-NP", *Information and Computation* 120(1) (1995), 78–92.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, Chapter 4.
