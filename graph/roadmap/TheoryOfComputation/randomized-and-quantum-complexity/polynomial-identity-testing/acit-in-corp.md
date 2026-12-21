# Arithmetic circuit identity testing over the integers is in coRP

The decision problem $\mathrm{ACIT}$ over $\mathbb{Z}$ (deciding whether a given division-free arithmetic circuit over $\mathbb{Z}$ computes the identically zero polynomial) belongs to the complexity class $\mathsf{coRP}$.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [The class coRP](../../complexity-classes/time-and-space-complexity-classes/co-rp.md)

## Proof depends on

- [Degree bound for arithmetic circuits and formulas](circuit-and-formula-degree-bound.md): bounds the total degree of the polynomial computed by a size-$s$ circuit by $2^s$
- [Schwartz–Zippel lemma](schwartz-zippel-lemma.md): bounds the vanishing probability of a nonzero polynomial at a random point $a \in \{1, \dots, 2^{s^2}\}^n$ by $2^s / 2^{s^2}$ (strictly less than $2^{-s}$ for $s \ge 3$)
- [Prime number theorem](../../../NumberTheory/distribution-of-primes/prime-number-theorem/prime-number-theorem/prime-number-theorem.md): bounds the density of primes in $[2^{s^2}, 2^{s^3}]$ so that evaluating modulo independent random moduli in $[2^{s^2}, 2^{s^3}]$ detects a nonzero value $p(a)$ with high probability in polynomial time

## Remarks

The source's claims beyond the statement above. Kabanets and Impagliazzo (§2.4, Corollary 2.21, p. 17 of the author's copy) state that both $\mathrm{AFIT}$ and $\mathrm{SDIT}$ over $\mathbb{Z}$ belong to $\mathsf{coRNC}$, combining the Schwartz–Zippel lemma with parallel evaluation of arithmetic formulas (Brent 1974; Buss et al. 1992 (not read; unverified)) and of integer determinants (Chistov 1985 (not read; unverified)).

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.4, Lemma 2.20, p. 16 (crediting Ibarra and Moran 1983 (not read; unverified)); Corollary 2.21, p. 17.
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3) (2012), <https://doi.org/10.1561/0400000010>, published December 2012 version (<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>): §2.2.2, Theorem 2.12, p. 19; §2.5, Problem 2.4, p. 41.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007 (<https://theory.cs.princeton.edu/complexity/book.pdf>): §7.2.2, pp. 118–119 (related formulation $\mathrm{ZEROP}$, where sources are labeled only by variables rather than also admitting integer constants).
