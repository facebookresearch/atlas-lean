# Lifting a linear form between Lubin–Tate series

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with residue field of size $q$.
Let $L$ be the completion of an unramified extension of $K$, allowing $L=K$. Write $B$ for its
valuation ring, $\mathfrak{m}$ for the maximal ideal and $\sigma$ for arithmetic Frobenius over
$K$, acting by $x\mapsto x^q$ on residues. On power series, $\sigma$ acts on the coefficients.

For uniformizers $\pi,\varpi$ of $L$, take $f,g\in B[[T]]$ with

$$
f(T)\equiv\pi T\pmod{T^2},\qquad g(T)\equiv\varpi T\pmod{T^2},\qquad
f(T)\equiv g(T)\equiv T^q\pmod{\mathfrak{m}}.
$$

For $d\ge 1$ take $c_1,\ldots,c_d\in B$ with $\pi\sigma(c_i)=\varpi c_i$ for every $i$. There is a
unique $H\in B[[X_1,\ldots,X_d]]$ with zero constant term and linear part $\sum_{i=1}^d c_i X_i$
such that

$$
g\bigl(H(X_1,\ldots,X_d)\bigr)=\sigma(H)\bigl(f(X_1),\ldots,f(X_d)\bigr).
$$

For $L=K$ and $\varpi=\pi$ one may prescribe any linear form over the ring of integers of $K$,
and the right hand side is $H(f(X_1),\ldots,f(X_d))$.

## Depends on

- [Uniformizers for a discrete valuation](../../../RingTheory/valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [The completion of a discretely valued field](../../../RingTheory/dedekind-domains/completions-of-dedekind-domains-at-primes/adic-completion-properties.md), for $L$ and $B$
- [Existence and uniqueness of the Frobenius element under trivial inertia](../../../RingTheory/ramification/frobenius-elements/frobenius-elements-under-trivial-inertia/exists-unique-of-inertia-eq-bot.md), for arithmetic Frobenius on finite unramified extensions
- [Admissible families of formal power series](../../../RingTheory/formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/admissible-families.md), for substitution of series with zero constant term

## Proof depends on

- [The coefficient of a multivariate formal substitution](../../../RingTheory/formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md), for lifting one homogeneous degree at a time
- [Power series identities over complete non-archimedean fields](../power-series-identities-over-complete-nonarchimedean-fields.md), for convergence of the series giving each coefficient correction

## Sources

- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), §2.2, Definition 2.4, §3.2, Definition 3.3, (3.2.1) and Lemma 3.4.
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  Definition I.2.9 and the statement of Lemma I.2.11 for $L=K$ and $\varpi=\pi$ (with the series interchanged).
