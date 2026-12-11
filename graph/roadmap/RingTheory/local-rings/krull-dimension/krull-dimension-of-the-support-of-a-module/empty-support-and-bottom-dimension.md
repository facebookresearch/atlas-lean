# Bottom support dimension characterizes the zero module

Let $M$ be a module over a commutative ring $R$ with identity. Then $\dim_R M=-\infty$ if and only if $M$ is the zero module, meaning that every element is zero. Here $-\infty$ is the value for an empty support; it is distinct from dimension zero.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.35), p. 81, for the equivalence between vanishing of the module and emptiness of its support. The numerical bottom convention is from the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim_eq_bot_iff_subsingleton](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L41 "Module.supportDim_eq_bot_iff_subsingleton").
