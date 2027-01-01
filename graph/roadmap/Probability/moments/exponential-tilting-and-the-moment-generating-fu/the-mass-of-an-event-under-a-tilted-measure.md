# The mass of an event under a tilted measure

Let $μ$ be an s-finite measure, $X$ a real function and $t$ a real parameter. Write $M_X(t)=\int \exp(tX)\,dμ$. For any set $A$, measurable or not, the mass of $A$ under the tilt by $tX$ is the nonnegative extended integral of the positive part of $\exp(tX)/M_X(t)$ with respect to $μ$ restricted to $A$. The positive part is viewed in $[0,∞]$. If the exponential is not integrable, its real integral is defined as zero. Whenever the denominator is zero, division gives zero, so the tilted measure is the zero measure.

Source: Mathlib, [`ProbabilityTheory.tilted_mul_apply_mgf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Tilted.lean#L47 "ProbabilityTheory.tilted_mul_apply_mgf").
