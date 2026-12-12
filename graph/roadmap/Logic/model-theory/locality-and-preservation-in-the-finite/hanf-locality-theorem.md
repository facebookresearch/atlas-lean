# Hanf's locality theorem for first-order logic on finite structures

First-order logic on finite relational structures is purely local: any sentence of quantifier rank $q$ depends only on the multiset of isomorphism types of bounded-radius neighborhoods up to a fixed multiplicity threshold.

**Theorem (Hanf, 1965; Fagin, Stockmeyer, and Vardi, 1995).** Let $\sigma$ be a finite relational vocabulary and let $q \ge 0$ be an integer. Set radius $r = 3^q$. Let $\mathfrak{A}$ and $\mathfrak{B}$ be two finite $\sigma$-structures (or arbitrary $\sigma$-structures of bounded degree) that are *Hanf $r$-equivalent*, meaning there exists a bijection $f : A \to B$ such that for every element $a \in A$, the pointed $r$-neighborhood balls in the Gaifman graph satisfy

$$
\left(N_r^{\mathfrak{A}}(a), a\right) \cong \left(N_r^{\mathfrak{B}}(f(a)), f(a)\right).
$$

Then $\mathfrak{A}$ and $\mathfrak{B}$ satisfy the same first-order $\sigma$-sentences of quantifier rank at most $q$ ($\mathfrak{A} \equiv_q \mathfrak{B}$).

More generally, over structures of maximum Gaifman degree at most $d$, agreement on neighborhood counts truncated at threshold $m(q, d)$ already implies $\mathfrak{A} \equiv_q \mathfrak{B}$.

## Depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Proof depends on

- [Ehrenfeucht–Fraïssé theorem](../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Formalize the Gaifman graph of a relational $\sigma$-structure $\mathfrak{A}$, graph distance $d_{\mathfrak{A}}(a, b)$, pointed $r$-balls $(N_r^{\mathfrak{A}}(a), a)$, and Hanf $r$-equivalence. Prove Hanf's theorem via the $q$-round Ehrenfeucht–Fraïssé game: maintain after round $i \in \{0, \dots, q\}$ with pebbled tuples $\bar{a} = (a_1, \dots, a_i)$ and $\bar{b} = (b_1, \dots, b_i)$ the invariant that the induced structures on the union of $r_i$-balls around $\bar{a}$ and $\bar{b}$ (with $r_i = 3^{q - i}$) are isomorphic via a map sending $\bar{a} \mapsto \bar{b}$. When Spoiler plays $a_{i+1}$ inside $N_{2 r_{i+1}}(\bar{a})$, Duplicator copies via the local isomorphism; when Spoiler plays outside $N_{2 r_{i+1}}(\bar{a})$, Duplicator uses the Hanf bijection (or threshold multiplicity) to pick $b_{i+1}$ with an isomorphic $r_{i+1}$-ball disjoint from $N_{r_{i+1}}(\bar{b})$, preserving the invariant through round $q$.

## Sources

- W. Hanf, "Model-theoretic methods in the study of elementary logic", in *The Theory of Models* (J. W. Addison, L. Henkin, and A. Tarski, eds.), North-Holland, 1965, 132–145.
- R. Fagin, L. J. Stockmeyer, and M. Y. Vardi, "On monadic NP vs. monadic co-NP", *Information and Computation* 120(1) (1995), 78–92.
- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004.
