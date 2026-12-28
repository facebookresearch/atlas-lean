# The natural numbers are interpretable in a polynomial ring over a finite field

Let $p$ be a prime, and regard the polynomial ring $\mathbb F_p[t]$ as a structure for the language of rings with a constant symbol for $t$.

**Theorem.** The set $\{t^n : n \in \mathbb N\}$ and the relations

$$\{(t^a, t^b, t^{a+b}) : a, b \in \mathbb N\}, \qquad \{(t^a, t^b, t^{ab}) : a, b \in \mathbb N\}$$

are definable in $\mathbb F_p[t]$ by formulas of this language without parameters. So the structure $(\mathbb N, +, \cdot)$ is
[interpretable without parameters](interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md) in $\mathbb F_p[t]$, by the map $t^n \mapsto n$.

For an interpretation in the language of rings alone, see clause 2 of
[Polynomial rings over indecomposable rings have undecidable theories](../../../../Algebra/polynomials/theories-of-polynomial-rings/indecomposable-polynomial-rings-are-undecidable.md).

## Expansion

A good expansion states:

- a formula that defines the set of powers of $t$ in $\mathbb F_p[t]$;
- $t^a - 1$ divides $t^b - 1$ in $\mathbb F_p[t]$ exactly when $a$ divides $b$ in $\mathbb N$;
- multiplication of natural numbers is definable from addition and divisibility.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Interpreting a model of a finitely axiomatized essentially undecidable theory gives hereditary undecidability](interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md), for the definition of interpretability without parameters

## Proof depends on

None.

## Sources

The theorem is derived here. The references concern the interpretability of the natural numbers in $\mathbb F_p[t]$ with a constant for $t$.

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73, arXiv:2210.12729v4, proof of Corollary 1.8, where it is used without proof (not read; unverified).
- R. M. Robinson, "Undecidable rings", *Transactions of the American Mathematical Society* 70 (1951), 137–159, §4a–4b (not read; unverified).
