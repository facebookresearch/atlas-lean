# Leading term of the GPY double contour integral

Let $\zeta$ be the meromorphic continuation of $\sum_{n\ge1}n^{-s}$, initially defined for $\Re s>1$. Put $W(s)=s\zeta(1+s)$ for $s\ne0$ and $W(0)=1$. Fix $0<c\le 10^{-2}$ small enough that $\zeta(1+\sigma+it)$ has no zeros for $\sigma\ge -4c/\log(|t|+3)$. Let $\Omega$ be the region $\sigma\ge -c/\log(|t|+3)$ for $s=\sigma+it$. All logarithms are natural.

Fix a positive integer $M$ and positive constants $C,C_0,K$, with $C_0M^2\log 2>e$. Let $a,b,d,u,v$ be integers in $[0,M]$ satisfying $a+u\ge1$, $b+v\ge1$, and $d\le\min(a,b)$. For real $R>1$ and an integer $1\le h\le R^C$, put $U=C_0M^2\log(2h)$. Suppose $G$ is holomorphic on a neighborhood of $\Omega\times\Omega$ and that there, for $s_1,s_2\in\Omega$ and $\sigma_j=\Re s_j$, it satisfies

$$
|G(s_1,s_2)|\le K\exp\!\left(K U^{\max(0,-\sigma_1)+\max(0,-\sigma_2)}\log\log U\right).
$$

Then, with both integrations up the line $\Re s=1$, the following estimate holds as $R\to\infty$, uniformly in $h$ and $G$ under these bounds:

$$
\frac{1}{(2\pi i)^2}\int_{1-i\infty}^{1+i\infty}\int_{1-i\infty}^{1+i\infty}\frac{G(s_1,s_2)W(s_1+s_2)^d R^{s_1+s_2}}{W(s_1)^a W(s_2)^b s_1^{u+1}s_2^{v+1}(s_1+s_2)^d}\,ds_1\,ds_2
=(\log R)^{u+v+d}\left(\frac{\binom{u+v}{u}}{(u+v+d)!}G(0,0)+o(1)\right).
$$

Here $o(1)$ tends to zero with the fixed constants held fixed.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, "Primes in tuples I", Ann. of Math. (2) 170 (2009), 819–862, doi:10.4007/annals.2009.170.819, Section 5, (5.2)–(5.5), pp. 834–835; (7.13), p. 843; Section 8, Lemma 3, (8.1)–(8.6) and (8.17), pp. 844–851.
