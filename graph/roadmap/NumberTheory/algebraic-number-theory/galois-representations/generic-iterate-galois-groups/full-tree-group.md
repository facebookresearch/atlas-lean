# Juul’s tree-group theorem for iterates of generic rational maps and monic polynomials

Let $k$ be any field, $d>1$ an integer and $n\ge 1$. Take algebraically independent indeterminates $s_0,\ldots,s_{d-1},u_0,\ldots,u_d$ over $k$. Write $F=k(s_0,\ldots,s_{d-1})$ and $L=F(u_0,\ldots,u_d)$ for the coefficient fields. In a separate variable $X$, put

$$
G(X)=X^d+\sum_{i=0}^{d-1}s_iX^i,\qquad
\Phi(X)=\frac{G(X)}{\sum_{i=0}^{d}u_iX^i}.
$$

For either map $H$, write $H^{\circ n}$ for its $n$-fold composition with itself. For the rational map, reduce $\Phi^{\circ n}=P_n/Q_n$ to coprime polynomials in $L[X]$. Multiplying $P_n$ by a nonzero element of $L$ does not change its splitting field. The roots in question map to **zero** after $n$ iterations; no periodicity condition is imposed.

Let $W_n$ be the automorphism group of the regular rooted $d$-ary tree of height $n$: the root has level zero, each vertex below level $n$ has $d$ children, and automorphisms fix the root and preserve the parent relation. In the preimage tree, a vertex $\beta$ at level $j$ lies over $H(\beta)$ at level $j-1$. Juul writes $[S_d]^n$ for this iterated wreath product, not the direct power of $S_d$.

**Theorem 1.1 (Juul).** Write $\operatorname{Gal}(P/B)$ for the group of the splitting field of a polynomial $P$ over its coefficient field $B$.

1. For the generic rational map, $\operatorname{Gal}(P_n/L)\cong W_n$ in every characteristic.
2. For the generic monic polynomial, $\operatorname{Gal}(G^{\circ n}/F)\cong W_n$ provided $(d,\operatorname{char} k)\ne(2,2)$.

Only the polynomial assertion has the simultaneous degree-two and characteristic-two restriction. Juul credits R. W. K. Odoni with the characteristic-zero polynomial result and notes that Odoni also proved the polynomial versions of the Galois results in an unpublished manuscript (v6, pp. 1–2).

## Depends on

- An [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) of coefficients makes $F$ and $L$ rational function fields over $k$; the theorem concerns these generic maps, not all choices of coefficients in $k$.
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) applies to $P_n$ over $L$ and to $G^{\circ n}$ over $F$; its automorphisms fix the relevant coefficient field (`Polynomial.Gal`).
- In a [Rooted tree (arborescence) in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md), orient the edges from parent to child. At height one the group is $S_d$ ([Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)).
- The [Permutational wreath product](../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/permutational-wreath-product.md) gives the recursion: at level $j+1$, independently permute the $d$ children of each of the $d^j$ leaves of the height-$j$ tree, while $W_j$ permutes those parent blocks (v6, §2.1, pp. 3–4).

## Proof depends on

- [The Galois group acts faithfully on the roots](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md), and its permutations commute with the map to the preceding level, giving the upper bound by $W_n$ in Corollary 2.3 (v6, pp. 3–4).
- Outside the simultaneous quadratic and characteristic-two case, Juul uses Theorem 3.1 on ramification and Theorem 3.7 to obtain, over algebraically closed constants, a comparison polynomial $f$ for which $f^{\circ n}(X)-t$ over $\bar k(t)$ has the full tree group, with $t$ transcendental (v6, pp. 8–13).
- The translation $g(X)=f(X+t)-t$ gives $g^{\circ n}(X)=f^{\circ n}(X+t)-t$, so Lemma 4.1 (from Odoni) embeds the full group of this degree-preserving separable specialization in the generic group over the fraction field of the coefficient ring, a [Normal domain](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md) (§4, v6, p. 13).
- For degree two in characteristic two, Theorem 5.1 supplies a rational map with full tree action over a transcendental target, and Corollary 5.2 uses specialization to finish the rational-map assertion (v6, p. 14).

## Expansion

A good expansion identifies the action on the successive fibers over zero with automorphisms of the finite rooted tree, using the reduced numerator for the rational map, and adds planned pages in the order of the source (v6):

- the upper bound of the Galois group by $W_n$ (Lemma 2.2 and Corollary 2.3, pp. 3–4);
- the ramification criterion of Theorem 3.1 (p. 8);
- the nonempty Zariski-open set $H(d,N,k)$ and the full tree group of $f^{\circ N}(X)-t$ over $k(t)$ for $k$ algebraically closed and $(d,\operatorname{char}k)\ne(2,2)$ (Lemma 3.6 and Theorem 3.7, pp. 10–13);
- the specialization Lemma 4.1 (p. 13);
- the quadratic rational maps in characteristic two (Theorem 5.1 and Corollary 5.2, p. 14).

## Related results

- [Surjective arboreal Galois representations](../arboreal-galois-representations/odoni-index-one.md) states the full-tree condition for one polynomial and one base point over a field, for every iterate; Theorem 1.1 gives the full tree group for the generic monic polynomial over its coefficient field, with base point zero, when $(d,\operatorname{char}k)\ne(2,2)$.
- [Odoni's conjecture on arboreal Galois representations](../arboreal-galois-representations/odoni-conjecture.md) asks for a single monic polynomial over each Hilbertian field of characteristic zero whose iterates all have the full tree group, whereas Theorem 1.1 concerns the generic polynomial.

## Sources

- Jamie Juul, *Iterates of generic polynomials and generic rational functions*, *Transactions of the American Mathematical Society* **371** (2019), no. 2, 809–831. DOI: `10.1090/tran/7229`. Locators for [arXiv:1410.3814v6](https://arxiv.org/pdf/1410.3814v6): conventions, attribution and Theorem 1.1, pp. 1–2; §2.1, Corollary 2.3 and the tree action, pp. 3–4; Theorems 3.1 and 3.7, pp. 8 and 12–13; Lemma 4.1 and proof of Theorem 1.1, p. 13; Theorem 5.1 and Corollary 5.2, p. 14.
