# A measure as a power series of binomial moments

Let $p$ be prime and let $R$ be a commutative topological ring with a $\mathbb Z_p$-algebra structure and continuous scalar multiplication. An $R$-valued measure here is a continuous $R$-linear functional $\mu$ on the continuous functions $\mathbb Z_p\to R$. Its Amice transform is the formal power series whose coefficient of $X^n$ is $\mu(x\mapsto\binom{x}{n}\,1_R)$, for every $n\geq0$. This construction is $R$-linear in $\mu$; it does not require evaluating the formal variable $X$.

Source: Mathlib, [`AbstractMeasure.amiceTransform`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/Measure/AmiceTransform.lean#L77 "AbstractMeasure.amiceTransform").
