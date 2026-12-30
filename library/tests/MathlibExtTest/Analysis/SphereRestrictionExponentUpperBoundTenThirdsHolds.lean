/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundTenThirdsHolds

@[expose] public section

/-!
# Tests for the upper bound `10 / 3` on the sphere restriction exponent

The theorem gives an admissible exponent below every value above `10 / 3`; in particular there is
one below `7 / 2`. At such an exponent every `L∞` source has a finite extension norm, and so has
the nonzero constant source.
-/

open scoped ENNReal
open MeasureTheory
open MathlibExt.Analysis.SphereRestrictionExponentWanted

namespace MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundTenThirdsHolds

private theorem exists_admissible_lt {a : ENNReal} (ha : 10 / 3 < a) :
    ∃ p, FiniteAdmissibleExponent p ∧ p < a :=
  sInf_lt_iff.1 (upperBoundTenThirds_holds.trans_lt ha)

private theorem ten_thirds_lt_seven_halves : (10 : ENNReal) / 3 < 7 / 2 := by
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.div_ne_top (by simp) (by simp))]
  norm_num

example : ∃ p, FiniteAdmissibleExponent p ∧ p < 7 / 2 :=
  exists_admissible_lt ten_thirds_lt_seven_halves

example : ∃ p < (7 / 2 : ENNReal), ∀ f : AmbientSpace → ℂ, MemLp f ⊤ surfaceMeasure →
    eLpNorm (extension f) p volume < ⊤ := by
  obtain ⟨p, ⟨_, _, C, hC, h⟩, hlt⟩ := exists_admissible_lt ten_thirds_lt_seven_halves
  exact ⟨p, hlt, fun f hf ↦ (h f hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)⟩

example : ∃ p < (7 / 2 : ENNReal),
    eLpNorm (extension fun _ ↦ (1 : ℂ)) p volume < ⊤ := by
  obtain ⟨p, ⟨_, _, C, hC, h⟩, hlt⟩ := exists_admissible_lt ten_thirds_lt_seven_halves
  have hf : MemLp (fun _ : AmbientSpace ↦ (1 : ℂ)) ⊤ surfaceMeasure := memLp_top_const 1
  exact ⟨p, hlt, (h _ hf).2.trans_lt (ENNReal.mul_lt_top hC hf.eLpNorm_lt_top)⟩

end MathlibExtTest.Analysis.SphereRestrictionExponentUpperBoundTenThirdsHolds
