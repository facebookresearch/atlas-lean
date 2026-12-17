# Oesterlé’s Petersson norm formula for the leading constant

Let $N$ be a positive integer and let $f(\tau)=\sum_{n\ge 1}a_n e^{2\pi i n\tau}$ be a normalized weight-two newform for $\Gamma_0(N)$. Here $\Gamma_0(N)$ consists of the integer matrices of determinant one whose lower-left entry is divisible by $N$, acting by fractional linear transformations on the upper half-plane. A normalized newform here is a cuspidal Hecke eigenform with $a_1=1$ in the Petersson orthogonal complement of the span of the forms $g(m\tau)$, where $L$ ranges over proper positive divisors of $N$, $m$ ranges over positive divisors of $N/L$, and $g$ ranges over weight-two cusp forms for $\Gamma_0(L)$.

Let $\lambda$ be the completely multiplicative function on the positive integers with $\lambda(p)=-1$ for each prime $p$. For $\operatorname{Re}(s)$ sufficiently large put

$$
\Psi_f(s)=\left(\sum_{n\ge 1}a_n n^{-s}\right)\left(\sum_{n\ge 1}a_n\lambda(n)n^{-s}\right).
$$

Then $\Psi_f$ extends holomorphically to a neighborhood of $s=1$ with $\Psi_f(1)=0$, and in the normalization $M=N/(4\pi^2)$ the leading constant $c_1(f)=M\Psi_f'(1)$ satisfies

$$
c_1(f)=2\pi\prod_{p\mid N}\frac{p}{p-1}\iint_{D_0(N)}|f(\tau)|^2\,|d\tau\wedge d\bar\tau|.
$$

The product runs over the distinct prime divisors of $N$ and is $1$ when $N=1$. The domain $D_0(N)$ is any measurable fundamental domain for $\Gamma_0(N)$ on the upper half-plane, and $|d\tau\wedge d\bar\tau|=2\,dx\,dy$ for $\tau=x+iy$.

## Depends on

- [Prime number](../../primes-primality/prime-number.md)

## Proof depends on

None.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, exposé 631, Astérisque 121–122 (1985), 309–323, §4.1 (formula for c₁), §3.2 (definition of c₁), and §2.3, (2.3.1) and (2.3.3), https://www.numdam.org/item/SB_1983-1984__26__309_0/.
