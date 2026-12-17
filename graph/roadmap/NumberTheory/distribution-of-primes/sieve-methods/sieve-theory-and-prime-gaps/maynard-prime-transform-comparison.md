# Averaging the Selberg transform over one Maynard coordinate

Fix an integer $k\ge 2$, an index $m\in\{1,\ldots,k\}$, and a real number $\alpha>0$. As the positive integer $N$ tends to infinity, set $R=N^\alpha$, $D_0=\log\log\log N$, and $W=\prod_{p\le D_0}p$, with natural logarithms and the product over primes. Let $\lambda_{\mathbf d}$ be real coefficients indexed by positive integer $k$-tuples $\mathbf d=(d_1,\ldots,d_k)$, vanishing unless $\prod_{i=1}^k d_i$ is squarefree, coprime to $W$, and less than $R$. Write $\mu$ for the Möbius function, which is $(-1)^j$ on products of $j$ distinct primes (including $1$ for $j=0$) and zero on nonsquarefree integers. Write $\varphi(b)$ for Euler's totient, the number of residue classes modulo $b$ coprime to $b$. For each positive integer $k$-tuple $\mathbf r=(r_1,\ldots,r_k)$, define

$$
y_{\mathbf r}=\left(\prod_{i=1}^k\mu(r_i)\varphi(r_i)\right)\sum_{\substack{\mathbf d\\ r_i\mid d_i\ (1\le i\le k)}}\frac{\lambda_{\mathbf d}}{\prod_{i=1}^k d_i},\qquad Y=\max_{\mathbf r}|y_{\mathbf r}|.
$$

The maximum exists because $y_{\mathbf r}$ has finite support. Let $g$ be the completely multiplicative function with $g(1)=1$ and $g(p)=p-2$ at every prime $p$. Define the prime-coordinate transform by

$$
y^{(m)}_{\mathbf r}=\left(\prod_{i=1}^k\mu(r_i)g(r_i)\right)\sum_{\substack{\mathbf d:\ d_m=1\\ r_i\mid d_i\ (1\le i\le k)}}\frac{\lambda_{\mathbf d}}{\prod_{i=1}^k\varphi(d_i)}.
$$

For $r_m=1$ one has, uniformly in $\mathbf r$ and the coefficients,

$$
y^{(m)}_{\mathbf r}=\sum_{a\ge 1}\frac{y_{r_1,\ldots,r_{m-1},a,r_{m+1},\ldots,r_k}}{\varphi(a)}+O\!\left(\frac{Y\varphi(W)\log R}{WD_0}\right).
$$

The sum is over positive integers $a$ and has only finitely many nonzero terms. The implied constant may depend on $k$ and $\alpha$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), 383–413, doi:10.4007/annals.2015.181.1.7, arXiv:1311.4600v3, Section 5, equation (5.23) and Lemma 5.3.
