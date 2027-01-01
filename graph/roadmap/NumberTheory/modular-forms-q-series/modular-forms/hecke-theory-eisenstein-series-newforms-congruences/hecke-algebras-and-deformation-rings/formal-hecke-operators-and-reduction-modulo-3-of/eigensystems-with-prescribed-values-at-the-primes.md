# Eigensystems with prescribed values at the primes, and their reduction

Let $A$ be a commutative ring, and let elements $e_p,\alpha_p\in A$ be given for every prime $p$. There is exactly one sequence $a:\mathbb N\to A$ with $a_0=0$, $a_1=1$ and $a_p=\alpha_p$ for every prime $p$, such that

$$
a_{pn}+e_p\,a_{n/p}=a_p\,a_n\qquad\text{for all primes }p\text{ and all }n\ge0,
$$

where $a_{n/p}$ is read as $0$ when $p\nmid n$. So $a$ is a [formal eigensystem](is-eigensystem.md) for the values $e_p$.

The sequence is compatible with ring homomorphisms. Let $\pi:A\to B$ be a homomorphism to a commutative ring and let $b:\mathbb N\to B$ be an eigensystem for the values $\pi(e_p)$ with $b_0=0$. If $\pi(\alpha_p)=b_p$ for every prime $p$, then $\pi(a_n)=b_n$ for every $n\ge0$.

In particular, for surjective $\pi$ every eigensystem over $B$ for the values $\pi(e_p)$ that vanishes at $0$ is the reduction of an eigensystem over $A$ for the values $e_p$, and the lifts of its values at the primes can be chosen freely.

## Depends on

- [Formal Hecke eigensystems](is-eigensystem.md)

## Proof depends on

- [A positive natural number is the product of its recorded prime powers](../../../../../primes-primality/divisibility-factorization/reconstruction-from-prime-power-factors/a-positive-natural-number-is-the-product-of-its.md), for the product formula that defines $a_n$
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../../../p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md), for the exponents of $pn$ and $n/p$

## Expansion

A good expansion first solves the recurrence along the powers of one prime, then defines $a_n$ as the product over the prime powers exactly dividing $n$, and proves the uniqueness by induction on $n$. The compatibility with $\pi$ follows from the uniqueness over $B$.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12), for the definition of an eigensystem only.
- F. Diamond and J. Shurman, [*A First Course in Modular Forms*](https://doi.org/10.1007/978-0-387-27226-9), Graduate Texts in Mathematics 228, Springer, 2005, §5.3: background for the recurrence at prime powers and the multiplicativity of Hecke operators.

The statement and its proof are derived here.
