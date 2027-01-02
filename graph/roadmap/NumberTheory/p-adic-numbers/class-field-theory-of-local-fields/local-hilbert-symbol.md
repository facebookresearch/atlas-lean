# The Hilbert symbol and norms over a local field

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$. Let $n\ge 1$ be an integer
such that $K$ contains a primitive $n$-th root of unity $\zeta$. Write $\mu_n$ for the group of
$n$-th roots of unity and $K^{\times n}$ for the subgroup of $n$-th powers in $K^\times$.
Consider the Hilbert symbol

$$K^\times/K^{\times n} \times K^\times/K^{\times n} \longrightarrow \mu_n,
\qquad (\bar a,\bar b) \longmapsto (a,b)_n.$$

Use the cup product of the Kummer classes of $a$ and $b$ in $H^1(K,\mu_n)$, with $H^i(K,-)$
denoting continuous cohomology of the absolute Galois group with discrete coefficients.
Identify $\mu_n \otimes \mu_n$ with $\mu_n$ by $\zeta\otimes\zeta \mapsto \zeta$. For the
resulting class in $H^2(K,\mu_n)$ take the local invariant of its image in $\mathrm{Br}(K)$,
reading $j/n + \mathbb{Z}$ as $\zeta^j$.

The pairing is nondegenerate in each variable: the only class pairing to $1$ with every class
in the other variable is the identity. For all $a,b \in K^\times$ and any $\alpha$ with
$\alpha^n=a$ in an algebraic closure of $K$,

$$(a,b)_n = 1 \quad\Longleftrightarrow\quad
b \in \mathrm{Nm}_{K(\alpha)/K}(K(\alpha)^\times).$$

## Expansion

Distinguish the definition via the Kummer pairing, the two trivial kernels and the norm
criterion. The nondegeneracy statement needs the density of the image of the local Artin map.

## Depends on

- [Kummer map](../../../RepresentationTheory/group-cohomology/kummer-classes-in-first-galois-cohomology/kummer-map.md)
- [Cup products for profinite groups](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md)
- [Degree-two Galois symbol and cyclic algebras in the Brauer group](../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/hilbert-symbol-and-brauer-group-identification.md), for the identification with $\mathrm{Br}(K)[n]$
- [The local invariant map](local-invariant-map.md)
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md)
- [Kummer theory for abelian extensions of exponent dividing n](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md)
- [The cup-product formula for local reciprocity](local-cup-product-formula.md)
- [Restriction and Frobenius for the finite local Artin maps](finite-local-artin-maps.md)
- [The local fundamental class and Tate's isomorphism](local-fundamental-class.md), for the norm quotient

## Sources

Proposition III.4.3 and Theorem III.4.4(c), (d):

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
