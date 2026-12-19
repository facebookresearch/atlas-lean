# The required denominator primes are computable

Let $E$ be the elliptic curve $y^2=x^3-4$ and $Q=(2,2)$. For each positive integer $n$, write the $x$-coordinate of $nQ$ in lowest terms as $A_n/B_n^2$ with $B_n>0$. Let $\ell_1<\ell_2<\cdots$ be a computable sequence of primes such that every prime dividing any $B_{\ell_i}$ is a prime of good reduction for the given equation of $E$.

**Lemma (Eisenträger–Everest, §3.4).** The set of primes dividing at least one of the terms $B_{\ell_i}$ is computable. For a prime $p$ of good reduction, membership is equivalent to the order of the reduction of $Q$ in $E(\mathbb F_p)$ being one of the $\ell_i$, where $\mathbb F_p$ is the field with $p$ elements.

The test rejects bad primes. At a good prime the reduction of $Q$ is affine, so its order is greater than one. By the reduction criterion in §2, this order divides $\ell_i$ exactly when $p$ divides $B_{\ell_i}$. Since $\ell_i$ is prime, divisibility here is equality. The increasing sequence can be computed up to the first term at least as large as the order.

## Sources

- Kirsten Eisenträger and Graham Everest, *Descent on elliptic curves and Hilbert's tenth problem*, Proc. Amer. Math. Soc. 137 (2009), no. 6, 1951–1959, https://doi.org/10.1090/S0002-9939-08-09740-2; [arXiv:0707.1485v5](https://arxiv.org/pdf/0707.1485v5), Remark 2.2 and equation (5), p. 4; Example 3.1, p. 6; and §3.4, the membership test for $S_1$ and $T_1$, p. 9.
