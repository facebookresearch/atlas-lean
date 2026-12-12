# Conditional expectation of an independent function

Let $m_1, m_2 \subseteq m$ be σ-algebras on $\Omega$, let $\mu$ be a measure on $(\Omega, m)$ whose restriction to $m_2$ is σ-finite, let $E$ be a real Banach space, and let $f \colon \Omega \to E$ be strongly measurable with respect to $m_1$. If $m_1$ and $m_2$ are independent under $\mu$, then

$$\mu[f \mid m_2] = \int f\, d\mu \qquad \mu\text{-almost everywhere},$$

where both sides are $0$ when $f$ is not integrable.

## Proof sketch

For integrable $f$, the constant $\int f\, d\mu$ is $m_2$-measurable and has the same integral as $f$ over every $s \in m_2$ of finite measure, by independence: first for indicators of sets in $m_1$, then for simple functions, then by density in $L^1$. Uniqueness of the conditional expectation gives the claim.

## Sources

- [Mathlib, `MeasureTheory.condExp_indep_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ConditionalExpectation.lean#L37-L40), module `Mathlib.Probability.ConditionalExpectation`, at the pinned Mathlib commit.
