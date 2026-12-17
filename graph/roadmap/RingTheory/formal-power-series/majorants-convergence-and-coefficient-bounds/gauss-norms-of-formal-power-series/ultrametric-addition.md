# The Gauss bound for a sum of formal series

Fix a unital semiring $R$, a set $S$ of variables and nonnegative real weights $c(s)$. Let $v:R\to\mathbb R$ be nonnegative and satisfy $v(a+b)\le\max\{v(a),v(b)\}$ for all $a,b\in R$. For any formal series $h$, let $G(h)$ denote the real supremum of $v(h_t)c^t$ over the finite-support exponents $t$, with $c^t=\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)}$ and $h_t$ the coefficient at $t$. Use $0$ for an unbounded supremum. If the weighted coefficients of $f$ and those of $g$ are each bounded above, then

$$
 G(f+g)\le\max\{G(f),G(g)\}.
$$

The weights may vanish. This sum inequality does not require a multiplication rule for $v$.

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), Proposition 2.2.3, p. 15, for the inequality for analytic functions of a single variable over a non-Archimedean field. The formal-series assertion allows arbitrary variable sets and nonnegative weights.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.gaussNorm_add_le_max](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L94 "MvPowerSeries.gaussNorm_add_le_max").
