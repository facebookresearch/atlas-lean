# Liouville sign and complementary support weights

For a positive integer $n$, let $\Omega(n)$ be the number of prime factors of $n$ counted
with multiplicity, with $\Omega(1)=0$. Define the Liouville function $\lambda(n)=(-1)^{\Omega(n)}$
and Selberg's two weights $a_n^+=1+\lambda(n)$ and $a_n^-=1-\lambda(n)$. Then

$$
(a_n^+,a_n^-)=
\begin{cases}
(2,0) & \text{if }\Omega(n)\text{ is even},\\
(0,2) & \text{if }\Omega(n)\text{ is odd}.
\end{cases}
$$

Both weights are nonnegative. Their supports partition the positive integers: the plus
weight is nonzero precisely for even $\Omega(n)$ and the minus weight precisely for odd
$\Omega(n)$. The pair at $1$ is $(2,0)$, and at every prime it is $(0,2)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Separate the two values of the Liouville sign from the description of the supports.

## Sources

For the Liouville convention see [the definition in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Liouville.lean#L28-L36).
The following references concern Selberg's two sequences and the separation of their supports by parity:

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20 (not read; unverified).
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269 (not read; unverified).
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314 (not read; unverified).

The weight formula is derived here.
