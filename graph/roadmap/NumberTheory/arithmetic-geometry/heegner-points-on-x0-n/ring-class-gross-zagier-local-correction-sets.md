# Local correction sets in the ring class Gross–Zagier formula

**Lemma (Cai–Shu–Tian, §1B, pp. 2530 and 2533–2534, specialized to the coprime conductor case).** Let $K$ be an imaginary quadratic field of discriminant $D$, let $N$ be a positive integer, and let $c$ be the conductor of the order $\mathcal O_c=\mathbb Z+c\mathcal O_K$ in $K$, where $\mathcal O_K$ is the ring of integers. Assume $\gcd(c,N)=1$, no prime dividing $N$ is inert in $K$, and every prime $p$ with $p^2\mid N$ splits in $K$. Write $v_p(m)$ for the exponent of $p$ in a positive integer $m$, and write $p\parallel N$ for $v_p(N)=1$.

In the notation of Theorem 1.5 and Special case 2, $\Sigma_1$ consists of the nonsplit primes $p\mid N$ with $v_p(c)<v_p(N)$; $c_1$ is obtained from $c$ by deleting its factors at primes in $\Sigma_1$; and $\Sigma_D$ consists of the primes $p\mid\gcd(N,|D|)$ with $v_p(c)<v_p(N)$. In Special case 2, the set $\Sigma$ of primes whose Euler factors are omitted consists of the primes $p\mid\gcd(N,c|D|)$ subject to the condition that $p\parallel N$ implies $p\nmid D$. Then

$$\Sigma_1=\Sigma_D=\{p:p\mid\gcd(N,|D|)\},\qquad c_1=c,\qquad \Sigma=\varnothing.$$

Indeed, the nonsplit primes dividing $N$ are all ramified, and coprimality gives $v_p(c)=0$ at each prime dividing $N$. Every prime dividing both $N$ and $c|D|$ therefore divides $D$ and occurs to exponent one in $N$, so it is excluded from $\Sigma$. Thus Special case 2 retains all finite Euler factors and contributes one factor of $1/2$ for each prime dividing both $N$ and $D$.

## Depends on

- [Ring class field](../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md), for the order of conductor $c$

## Sources

- L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra & Number Theory 8 (2014), no. 10, 2523–2572, [doi:10.2140/ant.2014.8.2523](https://doi.org/10.2140/ant.2014.8.2523): §1B, p. 2530 for $\Sigma_1$ and $c_1$; Theorem 1.5 and its notation, pp. 2532–2533, for $\Sigma_D$; Special case 2, pp. 2533–2534, for $\Sigma$ and the factor $2^{-\#\Sigma_D}$.
