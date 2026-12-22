# Bounding an individual coefficient term by the Gauss value

Let $f$ be a formal power series over a unital semiring $R$ in variables indexed by any set $S$. Give its coefficient $a_t$ at each finite-support exponent $t$ the real value

$$
 A_t=v(a_t)\prod_{s\in\operatorname{supp}(t)}c(s)^{t(s)},
$$

where $v:R\to\mathbb R$ and $c:S\to\mathbb R$ are arbitrary. If the family $(A_t)_t$ is bounded above, then $A_u\le G(f)$ for every exponent $u$, where $G(f)=\sup_t A_t$. The hypothesis concerns the family as a whole; it does not require a largest term.

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, definition preceding Proposition 2.2.1, p. 14, for the coefficient supremum in one variable. Proposition 2.2.1 concerns bounds on evaluations; the present statement bounds a coefficient term, not a value at a point.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.le_gaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/GaussNorm.lean#L67 "MvPowerSeries.le_gaussNorm").
