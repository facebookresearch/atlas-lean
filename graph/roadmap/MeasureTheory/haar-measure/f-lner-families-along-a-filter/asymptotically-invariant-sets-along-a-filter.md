# Asymptotically invariant sets along a filter

Let a group $G$ act on a measurable space with measure $\mu$, and let $(F_i)$ be a family of sets indexed by a type with a filter. The family is Følner along this filter if eventually the sets are measurable with finite nonzero mass and, for every $g\in G$, the ratio $\mu(gF_i\mathbin{\triangle}F_i)/\mu(F_i)$ tends to zero in the extended nonnegative reals $[0,\infty]$. The action need not preserve measure, so even when $F_i$ has finite mass the numerator can be infinite. For the bottom filter all these conditions hold vacuously.

Source: Mathlib, [`IsFoelner`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/FoelnerFilter.lean#L91 "IsFoelner").
