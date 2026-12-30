# Parity supports of Selberg's two sieve sequences

For a positive integer $n$, let $\Omega(n)$ count prime factors with multiplicity,
with $\Omega(1)=0$. Put $\lambda(n)=(-1)^{\Omega(n)}$ and $a_n^\pm=1\pm\lambda(n)$.
The two sequences are nonnegative and have disjoint supports:

$$
(a_n^+,a_n^-)=
\begin{cases}
(2,0) & \text{if }\Omega(n)\text{ is even},\\
(0,2) & \text{if }\Omega(n)\text{ is odd}.
\end{cases}
$$

In particular every prime has weights $(0,2)$. For real $z>1$ let $P(z)$ be the
product of the primes strictly below $z$, with empty product $1$. If
$1<n<z^3$ and $\gcd(n,P(z))=1$, then exactly one of the following holds:

- $n$ is a prime at least $z$, with weights $(0,2)$;
- $n=pq$ for primes $z\le p\le q$, with weights $(2,0)$. This includes $p=q$.

## Depends on

None.

## Proof depends on

- [Prime factor bounds](../../../arithmetic-functions/special-integer-classes/pow-card-factors-le-of-le-prime-dvd.md)

## Expansion

- Parity characterisation of the two supports.
- Classification of sifted integers $1<n<z^3$.

## Sources

For Selberg's two sequences and the separation of their supports by the
parity of $\Omega(n)$, see Selberg (§20) and Bombieri, as well as
Friedlander and Iwaniec (§16.1, pp. 311–314). The classification below $z^3$ includes
$n=z$ and $1<z<2$; these boundary cases are derived here.
For the Liouville convention see
[the definition in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Liouville.lean#L28-L36).

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20.
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314.
