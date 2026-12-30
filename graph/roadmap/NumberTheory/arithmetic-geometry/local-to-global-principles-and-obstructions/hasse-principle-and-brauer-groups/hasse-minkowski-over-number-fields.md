# Hasse–Minkowski theorem over number fields

A nondegenerate quadratic form over an arbitrary number field $K$ represents zero nontrivially over $K$ if and only if it represents zero nontrivially over every completion $K_v$ (both archimedean and non-archimedean).

**Theorem (Hasse–Minkowski over a number field).** Let $K$ be a number field and let $q \colon V \to K$ be a nondegenerate quadratic form on a finite-dimensional $K$-vector space $V$ of dimension $n \ge 1$. For each place $v$ of $K$, let $q_v$ be the base change of $q$ to the completion $K_v$. Then there exists a nonzero vector $x \in V$ with $q(x) = 0$ if and only if for every place $v$ of $K$ there exists a nonzero vector $x_v \in V \otimes_K K_v$ with $q_v(x_v) = 0$.

Equivalently, for every $a \in K^\times$, $q$ represents $a$ over $K$ if and only if $q_v$ represents $a$ over $K_v$ for every place $v$ of $K$. In projective terms, every smooth quadric hypersurface $Q \subset \mathbb{P}^{n-1}_K$ ($n \ge 3$) satisfies the Hasse principle: $Q(K) \ne \emptyset$ if and only if $Q(\mathbb{A}_K) \ne \emptyset$.

## Depends on

- [Places of a number field](../../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [Adelic points of a proper variety](../brauer-manin-obstruction/brauer-manin-pairing.md)
- [Hasse–Minkowski theorem for zeros of rational quadratic forms](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-for-zero.md)
- [Hasse norm theorem for cyclic extensions](../../../algebraic-number-theory/adeles-class-field-theory/hasse-norm-theorem.md)
- [Hasse principle for H² of the multiplicative group of a number field](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/hasse-principle-for-h2.md)

## Proof depends on

- [Hasse–Minkowski theorem for zeros of rational quadratic forms](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-for-zero.md)
- [Hasse norm theorem for cyclic extensions](../../../algebraic-number-theory/adeles-class-field-theory/hasse-norm-theorem.md)
- [Chebotarev density theorem](../../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- [Universality of nondegenerate isotropic quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/isotropy-pfister-and-round-forms/isotropic-quadratic-forms-over-a-field/exists-apply-eq-of-isotropic.md)
- [The Hilbert symbol and its norm criterion at finite places](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md)
- [Sign rule for the real Hilbert symbol](../../../p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/the-real-hilbert-symbol/eq-neg-one-iff-both-neg.md)
- [Triviality of the global Artin map on principal idèles](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/artin-map-trivial-on-principal-ideles.md)
- [Existence theorem of global class field theory](../../../algebraic-number-theory/adeles-class-field-theory/existence-theorem/existence-of-class-fields.md)
- [Weak approximation for pairwise inequivalent nontrivial absolute values](../../../p-adic-numbers/exists-forall-sub-lt-of-pairwise-not-is.md)
- [Hensel's lemma with a derivative bound over complete discrete valuation rings](../../../../RingTheory/valuation-rings/henselian-rings-and-hensel-s-lemma/exists-is-root-of-two-mul-add-val-deriva.md)

## Expansion

Extending the rational case $K = \mathbb{Q}$ to an arbitrary number field $K$ requires:

- Hilbert's product formula $\prod_v (a,b)_v = 1$ for the quadratic Hilbert symbols of $a,b \in K^\times$;
- a global representative of prescribed local square classes at a finite set $S$ of places containing all archimedean places, with at most one prime outside $S$ where it is not a unit;
- for $n \ge 5$, the existence of a nondegenerate subform of $q$ of rank $n-1$ isotropic over every $K_v$ whenever $q$ is isotropic over every $K_v$.

## Sources

- O. Timothy O'Meara, *Introduction to Quadratic Forms*, Grundlehren der mathematischen Wissenschaften 117, Springer, 1973, §66, Theorem 66:1, <https://doi.org/10.1007/978-3-642-62031-7>.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67, American Mathematical Society, 2005, Chapter VI, §3, Theorem 3.1, <https://doi.org/10.1090/gsm/067>.
