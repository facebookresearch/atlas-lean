/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Tree.AronszajnExistence

/-! # Tests for the extension order on injection prefixes -/

namespace MathlibExtTest.SetTheory.AronszajnExistence

open MetaMathlibExt Set Cardinal Ordinal

/-- An actual limit level of the constructed tree is both nonempty and countable. -/
example : ∃ (T : Type) (po : PartialOrder T) (wf : @WellFoundedLT T po.toLT),
    @IsAronszajnTree T po wf ∧ (@level T po wf ω).Nonempty ∧ (@level T po wf ω).Countable := by
  obtain ⟨T, p, w, h⟩ := MetaMathlibExt.exists_aronszajn_tree.{0}
  have hω : ω < (ℵ₁ : Cardinal.{0}).ord := by
    simpa only [Cardinal.ord_aleph] using omega0_lt_omega_one
  obtain ⟨hne, hsize⟩ := h.1.2.2 ω hω
  exact ⟨T, p, w, h, hne, mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hsize)⟩

/-- The identity assignment below a finite cutoff. -/
private def identityPrefix (n : ℕ) : NatInjectionPrefix ℕ where
  cutoff := n
  value x := if x < n then x else 0
  value_of_not_lt _ h := by simp [h]
  injOn := by
    intro a ha b hb hab
    change a < n at ha
    change b < n at hb
    simpa [ha, hb] using hab

/-- The single-entry prefix taking value `1` at `0`. -/
private def onePrefix : NatInjectionPrefix ℕ where
  cutoff := 1
  value x := if x = 0 then 1 else 0
  value_of_not_lt x hx := by
    have hn : x ≠ 0 := fun h => hx (h.symm ▸ Nat.zero_lt_one)
    simp [hn]
  injOn _ ha _ hb _ := (Nat.lt_one_iff.mp ha).trans (Nat.lt_one_iff.mp hb).symm

/-- Restricting the length-five identity prefix to length two is a strict predecessor. -/
example : (identityPrefix 5).restrict 2 (by decide) < identityPrefix 5 := by
  refine NatInjectionPrefix.lt_iff.mpr ⟨NatInjectionPrefix.restrict_le _ _ _, ?_⟩
  decide

/-- Equal or ordered cutoffs alone do not imply extension: the assignments must agree. -/
example : ¬ onePrefix ≤ identityPrefix 4 := by
  intro h
  have hmem : (0 : ℕ) ∈ Iio onePrefix.cutoff := by decide
  have h0 := (NatInjectionPrefix.le_def.mp h).2 hmem
  change 1 = 0 at h0
  exact Nat.one_ne_zero h0

end MathlibExtTest.SetTheory.AronszajnExistence
