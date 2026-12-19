/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TFAE

/-!
# Complementarity of the kernel and range of an endomorphism
-/

public section

namespace LinearMap

/-- **When the kernel and range are complementary.** Let $T$ be an endomorphism of a
finite-dimensional left vector space $V$ over a division ring. The following are equivalent:
$V$ is the internal direct sum of $\ker T$ and $\operatorname{im} T$; these subspaces span $V$;
and their intersection consists only of zero.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 4, p. 172](https://linear.axler.net/LADR4e.pdf#page=186), for real or complex
vector spaces. The extension to division rings is derived here. -/
theorem ker_range_isCompl_tfae {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) :
    List.TFAE [IsCompl (ker T) (range T), ker T ⊔ range T = ⊤, ker T ⊓ range T = ⊥] := by
  have hdim := T.finrank_range_add_finrank_ker
  tfae_have 1 → 2 := IsCompl.sup_eq_top
  tfae_have 2 → 3 := by
    intro h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ker T) (range T)
    rw [h, finrank_top] at hsum
    exact Submodule.finrank_eq_zero.mp (by omega)
  tfae_have 3 → 1 := by
    intro h
    exact (Submodule.isCompl_iff_disjoint _ _ (by omega)).2 (disjoint_iff.mpr h)
  tfae_finish

end LinearMap
