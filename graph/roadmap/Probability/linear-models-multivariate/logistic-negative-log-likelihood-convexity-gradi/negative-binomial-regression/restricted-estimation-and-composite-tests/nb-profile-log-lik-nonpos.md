# The profile log-likelihood is nonpositive

For a design $X$, offset $o$ and counts $y$, let $\ell(\beta, \theta)$ be the joint negative binomial log-likelihood, $\ell_0(\theta) = \ell(\beta_0, \theta)$ its restriction to the null $\beta = \beta_0$, and $\ell_{\mathrm{prof}}(\theta) = \sup_\beta\ell(\beta, \theta)$ the profile log-likelihood of the shape. For $\theta > 0$, $\ell_{\mathrm{prof}}(\theta) \le 0$.

## Remarks

In general, if $f \colon \iota \to \alpha$ is a family in a conditionally complete lattice indexed by a nonempty type $\iota$, and $c \in \alpha$ satisfies $f(x) \le c$ for every $x \in \iota$, then $\sup_{x \in \iota} f(x) \le c$.

## Sources

- Mathlib, [`ciSup_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Indexed.lean#L64 "ciSup_le"), for the remark.
