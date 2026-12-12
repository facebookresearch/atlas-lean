/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Local semiconcavity

A function `u` on a real inner product space is locally semiconcave on a set `U` if, on every
convex compact subset `K` of `U`, subtracting a large enough multiple of `‖z‖²` makes it concave:
some constant `L` makes `z ↦ u z - (L / 2) ‖z‖²` concave on `K`. This is the form in which Hynd,
Ikpe and Pendleton prove the semiconcavity of a value function (their Theorem 1.3), and Jang and
Kim call it local semiconcavity (their Theorem 5).

## Main definitions

* `LocallySemiconcaveOn u U`: for every convex compact `K ⊆ U` there is `L` with
  `z ↦ u z - (L / 2) ‖z‖²` concave on `K`.

## Main results

* `ConcaveOn.locallySemiconcaveOn`: a function concave on `U` is locally semiconcave on `U`.
* `locallySemiconcaveOn_norm_sq`: `‖z‖²` is locally semiconcave everywhere.
* `LocallySemiconcaveOn.mono`: local semiconcavity passes to subsets.

## References

* R. Hynd, D. Ikpe and T. Pendleton, "An eradication time problem for the SIR model",
  J. Differential Equations 303 (2021) 214–252, <https://doi.org/10.1016/j.jde.2021.09.001>
  (arXiv:2008.12744v2), Theorem 1.3, where this property is proved for a value function.
* J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with time-dependent
  coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980,
  <https://doi.org/10.1090/proc/17156> (arXiv:2311.14657v1), Theorem 5, which calls the
  conclusion of that theorem local semiconcavity.
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.Semiconcave

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {U V : Set E}

/-- **Local semiconcavity.** A function `u` is locally semiconcave on `U` if for every convex
compact set `K ⊆ U` there is a constant `L` such that `z ↦ u z - (L / 2) ‖z‖²` is concave on
`K`. This is the form of Hynd, Ikpe and Pendleton's Theorem 1.3, which Jang and Kim's
Theorem 5 calls local semiconcavity.

Sources: R. Hynd, D. Ikpe and T. Pendleton, "An eradication time problem for the SIR model",
J. Differential Equations 303 (2021) 214–252 (arXiv:2008.12744v2), Theorem 1.3; J. Jang and
Y. Kim, "On a minimum eradication time for the SIR model with time-dependent coefficients",
Proc. Amer. Math. Soc. 153 (2025) 2965–2980 (arXiv:2311.14657v1), Theorem 5. -/
def LocallySemiconcaveOn (u : E → ℝ) (U : Set E) : Prop :=
  ∀ K ⊆ U, Convex ℝ K → IsCompact K → ∃ L : ℝ, ConcaveOn ℝ K fun z => u z - L / 2 * ‖z‖ ^ 2

/-- **Local semiconcavity passes to subsets.** If `u` is locally semiconcave on `U` and
`V ⊆ U`, then `u` is locally semiconcave on `V`. -/
theorem LocallySemiconcaveOn.mono (h : LocallySemiconcaveOn u U) (hVU : V ⊆ U) :
    LocallySemiconcaveOn u V := fun K hK => h K (hK.trans hVU)

/-- **Concave functions are locally semiconcave.** If `u` is concave on `U`, then `u` is locally
semiconcave on `U`, with constant `L = 0` on every convex compact subset. -/
theorem _root_.ConcaveOn.locallySemiconcaveOn (h : ConcaveOn ℝ U u) :
    LocallySemiconcaveOn u U := fun K hKU hK _ =>
  ⟨0, by simpa using h.subset hKU hK⟩

/-- **The squared norm is locally semiconcave.** `z ↦ ‖z‖²` is locally semiconcave on every set:
with `L = 2`, `‖z‖² - (2 / 2) ‖z‖² = 0` is concave. -/
theorem locallySemiconcaveOn_norm_sq (U : Set E) :
    LocallySemiconcaveOn (fun z : E => ‖z‖ ^ 2) U := fun K _ hK _ =>
  ⟨2, by simpa using concaveOn_const (0 : ℝ) hK⟩

end MathlibExt.Analysis.Convex.Semiconcave
