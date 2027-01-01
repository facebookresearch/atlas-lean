# Gram projection preserves a polynomial modulo the equality constraints

Let $n\ge 1$ and $m,d,k\ge 0$ be integers. Let $p_1,\ldots,p_m$ be real polynomials in the distinct variables $x_1,\ldots,x_n$, and let $S\subseteq\mathbb R^n$ be a finite nonempty set on which every $p_i$ vanishes. Let $v_d$ be the column vector of all monomials of total degree at most $d$, in a fixed order, let $N$ be its length, and let $M=|S|^{-1}\sum_{a\in S}v_d(a)v_d(a)^{\mathsf T}$. Assume completeness at degree $k$: for each $u\in\ker M$ there are real polynomials $\sigma_1,\ldots,\sigma_m$ with $u^{\mathsf T}v_d=\sum_{i=1}^m\sigma_i p_i$ and every nonzero product $\sigma_i p_i$ of total degree at most $k$. Let $E$ be the Euclidean orthogonal projection onto the image of $M$. For every real symmetric $N\times N$ matrix $C$ with nonnegative quadratic form, $C'=ECE$ also has nonnegative quadratic form and its image lies in the image of $M$. There are real polynomials $\tau_1,\ldots,\tau_m$ such that every nonzero product $\tau_i p_i$ has total degree at most $d+k$ and

$$v_d^{\mathsf T}Cv_d-v_d^{\mathsf T}C'v_d=\sum_{i=1}^m\tau_i p_i.$$

The sum is zero if $m=0$.

## Depends on

- [Degree Monomials](degree-monomials.md)
- [Monomial Vector](monomial-vector.md)
- [Uniform Moment Matrix](uniform-moment-matrix.md)
- [Richness of a finite solution set for a polynomial system](rich-solution-set-of-a-polynomial-system.md)

## Proof depends on

None.

## Sources

- Prasad Raghavendra and Benjamin Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*, ICALP 2017, doi:10.4230/LIPIcs.ICALP.2017.80, §4, proof of Theorem 10, p. 80:9 (projection identity).
