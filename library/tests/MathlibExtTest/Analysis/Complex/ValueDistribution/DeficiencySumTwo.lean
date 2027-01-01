/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.DeficiencySumTwo

/-!
# Tests for meromorphic functions with deficiency sum two
-/

@[expose] public section

open Filter MathlibExt.Analysis.DeficiencySumTwoNevanlinnaAMR22Problem1003Wanted

namespace MathlibExtTest.Analysis.Complex.ValueDistribution.DeficiencySumTwo

-- The theorem with the order and the deficiencies written out in terms of Mathlib's proximity and
-- characteristic functions.
example (f : ℂ → ℂ) (hf : Meromorphic f) (hc : ¬ ∃ c : ℂ, ∀ᶠ z in codiscrete ℂ, f z = c)
    (hfin : limsup (fun r : ℝ ↦ ((Real.log (ValueDistribution.characteristic f ⊤ r) / Real.log r :
      ℝ) : EReal)) atTop < ⊤)
    (hsum : ∑' a : WithTop ℂ, ENNReal.ofReal (liminf (fun r : ℝ ↦
      ValueDistribution.proximity f a r / ValueDistribution.characteristic f ⊤ r) atTop) = 2) :
    (∃ n : ℕ, 2 ≤ n ∧ limsup (fun r : ℝ ↦ ((Real.log (ValueDistribution.characteristic f ⊤ r) /
      Real.log r : ℝ) : EReal)) atTop = (n : EReal) / 2) ∧
      ∀ a : WithTop ℂ, ∃ q : ℚ, liminf (fun r : ℝ ↦ ValueDistribution.proximity f a r /
        ValueDistribution.characteristic f ⊤ r) atTop = q :=
  deficiencySumTwoConjecture_holds f hf hc hfin hsum

-- Under the hypotheses the order is at least one.
example (f : ℂ → ℂ) (hf : Meromorphic f) (hc : ¬ ∃ c : ℂ, ∀ᶠ z in codiscrete ℂ, f z = c)
    (hfin : order f < ⊤) (hsum : ∑' a : WithTop ℂ, ENNReal.ofReal (deficiency f a) = 2) :
    1 ≤ order f := by
  obtain ⟨⟨n, hn, h⟩, -⟩ := deficiencySumTwoConjecture_holds f hf hc hfin hsum
  have h1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [h]
  have h2 : ((n : EReal) / 2) = (((n : ℝ) / 2 : ℝ) : EReal) := by
    rw [EReal.coe_div]
    rfl
  rw [h2]
  exact_mod_cast h1

-- The deficiencies of a non-constant meromorphic function lie between zero and one.
example (f : ℂ → ℂ) (hf : Meromorphic f) (hc : ¬ ∃ c : ℂ, ∀ᶠ z in codiscrete ℂ, f z = c)
    (a : WithTop ℂ) : deficiency f a ∈ Set.Icc 0 1 :=
  ⟨deficiency_nonneg hf (meromorphicOrderAt_sub_ne_top hf hc) a,
    deficiency_le_one hf (meromorphicOrderAt_sub_ne_top hf hc) a⟩

end MathlibExtTest.Analysis.Complex.ValueDistribution.DeficiencySumTwo
