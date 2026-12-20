# Unbounded consecutive gaps are definable in MSO+P

On the natural-number order, the following MSO+P formula holds for a set $X$ exactly when $\mathsf U_1(X)$ holds:

$$
\operatorname{Inf}(X)\land\mathsf P Y\Bigl(\operatorname{Inf}(Y)\to\exists a\,\exists b\,\bigl(a<b\land a\in Y\land b\in Y\land\neg\exists c\,(a<c\land c<b\land c\in X)\bigr)\Bigr).
$$

Here $\operatorname{Inf}(Z)$ abbreviates the MSO formula $\forall t\,\exists z\,(t<z\land z\in Z)$, which says that $Z$ is infinite.

## Depends on

- [The unbounded consecutive gaps predicate](unbounded-consecutive-gaps-predicate.md)
- [Monadic second-order logic with the ultimately periodic quantifier](mso-with-the-ultimately-periodic-quantifier.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability of a weak version of MSO+U", Logical Methods in Computer Science 16(1) (2020), paper 12, doi:10.23638/LMCS-16(1:12)2020, arXiv:1807.08506v5, Section 4, proof of Theorem 1.4, p. 12:13; definition of U₁ in Section 1, p. 12:2.
