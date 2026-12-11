# Erdős primitive-set sum $f(A)$ and prime-factor partition

For a primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the Erdős sum is $f(A) = \sum_{a \in A} \frac{1}{a \log a}$, which decomposes by least prime factor into $A = \bigsqcup_p A_p$ and defines Erdős-strong primes via $f(A_p) \le \frac{1}{p \log p}$.

Let $A \subseteq \mathbb{Z}_{\ge 2}$ be a [primitive set](../../additive-number-theory/primitive-sets/is-primitive.md) of integers (so no element of $A$ divides any other element of $A$). Define the Erdős reciprocal-logarithmic sum of $A$ by

$$
f(A) := \sum_{a \in A} \frac{1}{a \log a} \in [0, \infty],
$$

where $\log$ denotes the natural logarithm (so $a \log a \ge 2 \log 2 > 0$ for every $a \in \mathbb{Z}_{\ge 2}$). For the set $\mathbb{P}$ of all prime numbers, $f(\mathbb{P}) = \sum_{p \in \mathbb{P}} \frac{1}{p \log p} \approx 1.63661632\dots$.

For each prime $p$, let $p(n)$ denote the smallest prime factor of $n \ge 2$ and define the prime-indexed slice

$$
A_p := \{a \in A : p(a) = p\},
$$

so that $A = \bigsqcup_{p \in \mathbb{P}} A_p$ and $f(A) = \sum_{p \in \mathbb{P}} f(A_p)$. A prime $p$ is called **Erdős strong** if $f(A_p) \le f(\{p\}) = \frac{1}{p \log p}$ holds for every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets/is-primitive.md)

## Proof depends on

None.

## Sources

- P. Erdős, *Note on sequences of integers no one of which is divisible by any other*, [J. London Math. Soc. (1) 10 (1935), 126–128](https://doi.org/10.1112/jlms/s1-10.1.126).
- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Section 1, pp. 2–4.
