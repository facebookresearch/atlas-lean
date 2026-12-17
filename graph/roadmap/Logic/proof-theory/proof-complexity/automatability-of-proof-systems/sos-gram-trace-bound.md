# A trace bound for Gram matrices supported on the moment-matrix image

Let $n\ge 1$ and $d,\ell\ge 0$ be integers, and let $S\subseteq\mathbb R^n$ be finite and nonempty. For $a\in S$, let $w_a$ be the column vector of all monomials in the distinct variables $x_1,\ldots,x_n$ of total degree at most $d$, evaluated at $a$ in a common fixed order. Let $N$ be the vector length and set $M=|S|^{-1}\sum_{a\in S}w_aw_a^{\mathsf T}$. Suppose every nonzero eigenvalue of $M$ is at least $\delta>0$. Let $q_1,\ldots,q_\ell,r$ be real polynomials in these variables, with $q_j(a)>\varepsilon>0$ for all $1\le j\le\ell$ and $a\in S$. Let $C,C_1,\ldots,C_\ell$ be real symmetric $N\times N$ matrices with nonnegative quadratic forms and images contained in the image of $M$. If for all $a\in S$ one has $r(a)=w_a^{\mathsf T}Cw_a+\sum_{j=1}^{\ell}q_j(a)w_a^{\mathsf T}C_jw_a$, then

$$\delta\operatorname{tr}(C)+\varepsilon\delta\sum_{j=1}^{\ell}\operatorname{tr}(C_j)\le\frac{1}{|S|}\sum_{a\in S}r(a).$$

Here $\operatorname{tr}$ is the sum of the diagonal entries, and sums indexed by $j$ vanish when $\ell=0$.

## Depends on

- [Degree Monomials](degree-monomials.md)
- [Monomial Vector](monomial-vector.md)
- [Uniform Moment Matrix](uniform-moment-matrix.md)
- [Richness of a finite solution set for a polynomial system](rich-solution-set-of-a-polynomial-system.md)

## Proof depends on

None.

## Sources

- Prasad Raghavendra and Benjamin Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*, ICALP 2017, doi:10.4230/LIPIcs.ICALP.2017.80, §4, proof of Theorem 10, pp. 80:8–9 (averaging and the trace estimate).
