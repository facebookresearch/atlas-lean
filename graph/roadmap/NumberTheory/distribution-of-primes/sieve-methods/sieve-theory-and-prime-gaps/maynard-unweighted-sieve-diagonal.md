# The diagonal estimate for Maynard's unweighted sieve sum

Fix $k\ge 2$, distinct integer shifts $h_1,\ldots,h_k$, and $0<\alpha<1/2$. As the positive integer $N$ tends to infinity, set $R=N^\alpha$, $D_0=\log\log\log N$, and $W=\prod_{p\le D_0}p$, with natural logarithms and the product over primes. Let $v_0$ be an integer satisfying $\gcd(v_0+h_i,W)=1$ for every $1\le i\le k$. Let $\lambda_{\mathbf d}$ be real coefficients indexed by positive integer $k$-tuples, vanishing unless $\prod_{i=1}^k d_i$ is squarefree, coprime to $W$, and less than $R$. Write $\mu$ for the Möbius function and $\varphi$ for Euler's totient. For each positive integer $k$-tuple $\mathbf r$, set

$$
y_{\mathbf r}=\left(\prod_{i=1}^k\mu(r_i)\varphi(r_i)\right)\sum_{\substack{\mathbf d\\ r_i\mid d_i\ (1\le i\le k)}}\frac{\lambda_{\mathbf d}}{\prod_{i=1}^k d_i},\qquad Y=\max_{\mathbf r}|y_{\mathbf r}|.
$$

The maximum exists because this transform has finite support. For $w_n=(\sum_{\mathbf d:\,d_i\mid n+h_i\ (1\le i\le k)}\lambda_{\mathbf d})^2$, one has

$$
\sum_{\substack{N\le n<2N\\ n\equiv v_0\pmod W}} w_n
=\frac{N}{W}\sum_{\mathbf r}\frac{y_{\mathbf r}^2}{\prod_{i=1}^k\varphi(r_i)}+O\!\left(\frac{Y^2\varphi(W)^kN(\log R)^k}{W^{k+1}D_0}\right).
$$

The implied constant may depend on $k$, the shifts, and $\alpha$, but not on $v_0$ or the coefficients.

## Depends on

- [Maynard–Tao multidimensional Selberg sieve weights](maynard-tao-multidimensional-sieve-weights.md)

## Proof depends on

- [Congruence counts in Maynard's sieve](maynard-sieve-congruence-count.md)

## Sources

- J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), 383–413, doi:10.4007/annals.2015.181.1.7, arXiv:1311.4600v3, Section 5, Lemma 5.1.
