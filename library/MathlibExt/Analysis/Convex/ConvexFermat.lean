/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import MathlibExt.Analysis.Convex.Subdifferential

/-!
# Fermat's rule for the extended-real subdifferential

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §23.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16, <https://doi.org/10.1007/978-3-319-48311-5>.
-/

namespace MetaMathlibExt

/-- **Fermat's rule.** At a point $x$ where the extended-real value $f(x)$ is finite, $x$ is
a global minimizer of $f$ if and only if zero belongs to its convex subdifferential. The zero
functional gives the lower bound $f(x) \le f(y)$ for every $y$, so no convexity assumption is
needed. -/
public theorem isMinOn_univ_iff_zero_mem_convexSubdifferential {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) :
    IsMinOn f Set.univ x ↔ (0 : E →L[ℝ] ℝ) ∈ convexSubdifferential f x := by
  rw [isMinOn_univ_iff, mem_convexSubdifferential_iff]
  simp only [zero_apply, EReal.coe_zero, add_zero]
  exact ⟨fun h => ⟨hbot, htop, h⟩, fun h => h.2.2⟩

end MetaMathlibExt
