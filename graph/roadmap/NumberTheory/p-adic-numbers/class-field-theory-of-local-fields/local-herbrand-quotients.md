# Herbrand quotients of a cyclic extension of local fields

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, or $\mathbb{R}$ or $\mathbb{C}$.
Let $L/K$ be a finite cyclic extension of degree $n$ with Galois group $G$. For a $G$-module $M$
write $h(M) = |\hat H^0(G,M)|/|\hat H^{-1}(G,M)|$ when both Tate cohomology groups are finite.

For the natural action on $L^\times$, the quotient is defined and

$$h(L^\times) = n.$$

When $K$ is non-archimedean, the quotient for the units $U_L = \mathcal{O}_L^\times$ of the
ring of integers is also defined and $h(U_L) = 1$. For $\mathbb{C}/\mathbb{R}$ the two groups for
$\mathbb{C}^\times$ are $\mathbb{R}^\times/\mathbb{R}_{>0}$ in degree $0$ and $0$ in degree $-1$.

## Expansion

The unit calculation needs a statement about an open $G$-stable subgroup of $U_L$ with
trivial Tate cohomology. Distinguish this from the calculation for the valuation group
$\mathbb{Z}$ with trivial action.

## Depends on

- [Herbrand quotient](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-quotient.md)
- [Finiteness hypothesis for the Herbrand quotient](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-finite.md)
- [Spectral-norm unit ball is the integral closure](../local-fields-units-and-extensions/spectral-norm-on-algebraic-extensions/spectral-norm-le-one-iff-is-integral.md), for $\mathcal{O}_L$

## Proof depends on

- [The p-adic exponential on a neighbourhood of zero](../p-adic-exponential.md)
- [Normal basis theorem](../../../FieldTheory/galois-theory/finite-galois-extensions/normal-basis-theorem.md)
- [Shapiro's lemma for Tate cohomology](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/shapiro-s-lemma-for-tate-cohomology.md)
- [Herbrand quotients agree across a map with finite kernel and cokernel](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-quotient-finite-kernel-cokernel.md)
- [Multiplicativity of the Herbrand quotient in short exact sequences](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-quotient-mul-of-short-exact.md)
- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md), for the cyclic norm-one condition

## Sources

Lemma III.2.5:

- J. S. Milne, *Class Field Theory*, version 4.03 (2020): Chapter I, Section 1 (Corollary 1.2, Lemma 1.3,
  Theorem 1.4, Corollary 1.5, 1.6, 1.7, Theorem 1.13); Chapter II, Remark 3.5 and Theorem 3.11 (Tate's
  theorem); Chapter III, Sections 1–5 (Propositions 1.1, 1.2 and 1.9, Theorem 2.1, Lemmas 2.4 and 2.5,
  Theorem 3.1, 3.3 with its footnote 3, Theorems 3.4 and 3.5, Proposition 3.6, Lemma 3.7, Propositions
  4.1 and 4.3, Theorem 4.4, Theorem 5.1); Section VIII.4 (the invariant map of $\mathbb{R}$).
