# Hilbert’s tenth problem over twisted polynomial rings

Let $q$ be a power of a prime $p$ and let $K$ contain $\mathbb F_q$. In $K\{\tau\}$ the coefficients are written on the left and $\tau a=a^q\tau$. The Carlitz module sends the ordinary indeterminate $T$ to $\gamma(T)+\tau$, where $\gamma:\mathbb F_q[T]\to K$ is an $\mathbb F_q$-algebra map. Commutation with this one element picks out a copy of $\mathbb F_q[T]$ inside the twisted ring.

## The polynomial centralizer

- [The Frobenius-twisted polynomial ring](frobenius-twisted-polynomial-ring.md)
- [The Carlitz module over an $\mathbb{F}_q[T]$-field](carlitz-module.md)
- [The module of Carlitz endomorphisms has rank one](rank-of-carlitz-endomorphisms.md)
- [The polynomial centralizer of the Carlitz generator](carlitz-polynomial-centralizer.md)

## The decision problem

The polynomial case transfers Denef’s negative answer over $\mathbb F_q[T]$ to $K\{\tau\}$. The translation preserves simultaneous solvability, not just individual equations. Choosing $\gamma$ to be evaluation at zero leaves only $\tau$ to name besides the ring constants (Eggink, Remark 6.1.4).

- [Finite systems of equations in a ring with named constants](systems-of-ring-equations.md)
- [Effective Diophantine maps between rings with named constants](effective-diophantine-map-of-rings.md)
- [Transfer of Hilbert’s tenth problem along an effective Diophantine map](effective-diophantine-transfer.md)
- [Hilbert’s tenth problem over a finite-field polynomial ring with the indeterminate named](hilbert-tenth-finite-field-polynomials.md)
- [The Carlitz module is an effective Diophantine map](effective-carlitz-model.md)
- [Hilbert’s tenth problem over the twisted polynomial ring](hilbert-tenth-twisted-polynomial-ring.md)

## The division ring of fractions

Here $K(\tau)$ is the [left division ring of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md) of $K\{\tau\}$: every element is of the form $b^{-1}a$ with $b\ne0$. Eggink extends the Carlitz homomorphism from $\mathbb F_q[T]$ to its fraction field $\mathbb F_q(T)$. In Lemma 6.2.4 of arXiv:2410.03485v1, Eggink states that the image of this extension is the centralizer of $\gamma(T)+\tau$ in $K(\tau)$; Theorems 6.2.6 and 6.2.8 use that identification to claim an effective Diophantine model and undecidability. Theorem 1.2.2(2) states the negative answer with coefficients in $\mathbb F_p(\tau)$ and solutions in $K(\tau)$.

- [Hilbert’s tenth problem over rational functions over a finite field](hilbert-tenth-finite-field-rational-functions.md)
- [The Carlitz embedding of the rational function field](carlitz-fraction-field-embedding.md)

## Related results in the source

Eggink also states that recursively enumerable and Diophantine sets coincide over $\mathbb F_{q^n}\{\tau\}$ when coefficients from the whole ring are allowed (§1.2 and Theorem 6.3.4). The commutative input is [Every recursively enumerable set over a polynomial ring over a finite field is Diophantine](../../../../NumberTheory/function-fields/undecidability-in-function-fields/recursively-enumerable-sets-over-fq-t-diophantine.md). For twisted power series and Laurent series, Theorem 1.2.2(3)–(4) gives conditional transfers from the corresponding commutative series rings: a negative answer over $\mathbb F_q[[T]]$ or $\mathbb F_q((T))$ to the twisted case over $K$, and a positive answer over $\mathbb F_p[[T]]$ or $\mathbb F_p((T))$ to the twisted case over $\mathbb F_{q^n}$. These are implications, not unconditional decidability statements.

## Sources

- A. Eggink, [*Hilbert’s Tenth Problem for some Noncommutative Rings*](https://arxiv.org/abs/2410.03485v1), arXiv:2410.03485v1, Definitions 1.2.1 and 1.3.1, Theorem 1.2.2, and §§5–6.5. Numbered results on this page refer to this version.
- A. Eggink, [*Diophantine Maps*](https://studenttheses.uu.nl/handle/20.500.12932/47603), Utrecht University master’s thesis (2024), §§4.1–4.3, chapter 5 and §§7.1–7.6.
- Journal publication: A. Eggink, [“Hilbert’s tenth problem for some noncommutative rings”](https://doi.org/10.1016/j.apal.2026.103745), *Annals of Pure and Applied Logic* 177 (2026), article 103745.
