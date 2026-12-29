# Amice transform of p-adic measures

Let $p$ be prime and let $R$ be a commutative topological ring with a $\mathbb Z_p$-algebra structure and continuous scalar multiplication. An $R$-valued measure here is a continuous $R$-linear functional $\mu$ on the continuous functions $\mathbb Z_p\to R$. Its Amice transform is the formal power series whose coefficient of $X^n$ is $\mu(x\mapsto\binom{x}{n}\,1_R)$, for every $n\geq0$. This construction is $R$-linear in $\mu$; it does not require evaluating the formal variable $X$.

## Idea

The transform records the values of the measure on the binomial polynomials rather than on ordinary monomials. For example, evaluation at an integer $m\geq0$ is a measure whose transform is $(1+X)^m$: its coefficients are $\binom{m}{n}$ and vanish for $n>m$. If $R$ is Hausdorff and the binomial polynomials have dense $R$-linear span, agreement on all the coefficients forces two measures to agree everywhere.

## Statements

- [A measure as a power series of binomial moments](a-measure-as-a-power-series-of-binomial-moments.md) — `AbstractMeasure.amiceTransform`.

## In Mathlib

- [`AbstractMeasure.coeff_amiceTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/Measure/AmiceTransform.lean#L82 "AbstractMeasure.coeff_amiceTransform") — each coefficient is the value on the corresponding binomial polynomial.
- [`AbstractMeasure.injective_amiceTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/Measure/AmiceTransform.lean#L93 "AbstractMeasure.injective_amiceTransform") — for a complete ultrametric normed commutative coefficient ring with bounded scalar multiplication the coefficients determine the measure.
