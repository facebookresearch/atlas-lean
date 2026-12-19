# Diophantine arithmetic on elliptic-curve coordinates approximating positive integers

Let $S$ be a set of rational primes and let $R=\mathbb Z[1/S]$ be the subring of $\mathbb Q$ in which only primes from $S$ are allowed in reduced denominators. A subset of $R^d$ is Diophantine over $R$ if membership is equivalent to the existence of witnesses in $R$ satisfying a polynomial equation over $R$.

On the curve $y^2=x^3-4$, take $Q=(2,2)$. For a strictly increasing sequence of primes $\ell_i$, indexed by positive integers $i$, let $y_i$ be the second coordinate of $\ell_i Q$. Assume that $A=\{y_i:i\ge 1\}$ is a Diophantine subset of $R$ and that $|y_i-i|<10^{-i}$ for every $i\ge 1$.

**Lemma (Eisenträger–Everest, Lemma 3.3).** The addition graph $\{(y_i,y_j,y_k):k=i+j\}$ and multiplication graph $\{(y_i,y_j,y_k):k=ij\}$, with all indices positive integers, are Diophantine subsets of $R^3$.

The approximation lets the model distinguish $k=i+j$ by the test $|y_i+y_j-y_k|<1/3$ and $k=i^2$ by the test $|y_i^2-y_k|<2/5$. Shlapentokh, §4.1, uses these tests to describe addition and squaring and then recovers multiplication from the two operations.

## Sources

- Kirsten Eisenträger and Graham Everest, *Descent on elliptic curves and Hilbert's tenth problem*, Proc. Amer. Math. Soc. 137 (2009), no. 6, 1951–1959, https://doi.org/10.1090/S0002-9939-08-09740-2; [arXiv:0707.1485v5](https://arxiv.org/pdf/0707.1485v5), Definition 1.4, p. 2; Example 3.1, p. 6; equation (8), p. 7; and Lemma 3.3, p. 8.
- Alexandra Shlapentokh, *Defining integers*, Bull. Symbolic Logic 17 (2011), no. 2, 230–251, https://doi.org/10.2178/bsl/1305810912; [arXiv:1008.0809v1](https://arxiv.org/pdf/1008.0809v1), §4.1, the addition and squaring tests, pp. 9–10.
