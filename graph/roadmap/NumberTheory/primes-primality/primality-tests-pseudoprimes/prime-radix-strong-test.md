# Prime-radix strong probable-prime test

If $N=Kp^e+1$ and both $p$ and $N$ are prime,
then for each nonzero residue $a$ modulo $N$ either $a^K=1$, or some $0\le j\lt e$ satisfies
$\Phi_p(a^{Kp^j})=0$ modulo $N$. In particular a prime cannot fail this test.

## Sources

- J. M. Grau and A. M. Oller-Marcén, [*A primality test for $Kp^n+1$ numbers*](https://arxiv.org/pdf/1011.4836v3), §3, Theorem 8, p. 4. The source assumes $K$ even and $\gcd(K,p)=1$, and the version without these is derived here.
