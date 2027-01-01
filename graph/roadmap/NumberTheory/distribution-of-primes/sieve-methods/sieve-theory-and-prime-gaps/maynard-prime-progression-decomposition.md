# Prime progression decomposition for one Maynard shift

Fix $k\ge 2$, distinct integer shifts $h_1,\ldots,h_k$, $m\in\{1,\ldots,k\}$, and $0<\alpha<1/2$. For a sufficiently large positive integer $N$, let $R=N^\alpha$, $D_0=\log\log\log N$, and $W=\prod_{p\le D_0}p$, with natural logarithms and the product over primes. Let $v_0$ be an integer satisfying $\gcd(v_0+h_i,W)=1$ for every $1\le i\le k$. Let $\lambda_{\mathbf d}$ be real coefficients on positive integer $k$-tuples, vanishing unless their coordinate product is squarefree, coprime to $W$, and less than $R$. Put $w_n=(\sum_{\mathbf d:\,d_i\mid n+h_i\ (1\le i\le k)}\lambda_{\mathbf d})^2$ and let $S_2^{(m)}$ be the sum of $w_n$ over integers $N\le n<2N$ with $n\equiv v_0\pmod W$ and $n+h_m$ prime. Write $X_N$ for the number of primes in $[N,2N)$ and, for each positive integer $q$, put

$$
E_N(q)=1+\max_{\substack{a\bmod q\\\gcd(a,q)=1}}\left|\#\{p\text{ prime}:N\le p<2N,\ p\equiv a\pmod q\}-\frac{X_N}{\varphi(q)}\right|,
$$

where $\varphi$ is Euler's totient. Let $\mathcal C_m$ be the set of ordered pairs $(\mathbf d,\mathbf e)$ with nonzero coefficients, $d_m=e_m=1$, and pairwise coprime $L_i=\operatorname{lcm}(d_i,e_i)$ for $1\le i\le k$. For each such pair set $q_{\mathbf d,\mathbf e}=W\prod_{i\ne m}L_i$, a squarefree integer less than $WR^2$. Then

$$
S_2^{(m)}=X_N\sum_{(\mathbf d,\mathbf e)\in\mathcal C_m}\frac{\lambda_{\mathbf d}\lambda_{\mathbf e}}{\varphi(q_{\mathbf d,\mathbf e})}+O\!\left(\sum_{(\mathbf d,\mathbf e)\in\mathcal C_m}|\lambda_{\mathbf d}\lambda_{\mathbf e}|E_N(q_{\mathbf d,\mathbf e})\right).
$$

The implied constant may depend on the fixed shifts, but not on $v_0$ or the coefficients.

## Depends on

- [Maynard–Tao multidimensional Selberg sieve weights](maynard-tao-multidimensional-sieve-weights.md)

## Proof depends on

- [Congruence counts in Maynard's sieve](maynard-sieve-congruence-count.md)

## Sources

- J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), 383–413, doi:10.4007/annals.2015.181.1.7, arXiv:1311.4600v3, Section 5, proof of Lemma 5.2, equations (5.14)–(5.18) and the modulus restriction preceding (5.19).
