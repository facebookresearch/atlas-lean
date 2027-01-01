/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.PermutationModuleLoewySeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Tests for the Loewy series of transitive permutation modules -/

open MathlibExt.Algebra.PermutationModuleLoewySeriesKourovka8Problem49Wanted

-- The group of order two acting on itself over the field with two elements.
example : ∃ L, radicalLayer ℤˣ ℤˣ (ZMod 2) L = ⊥ ∧
    ∀ k ≤ L, radicalLayer ℤˣ ℤˣ (ZMod 2) k = socleLayer ℤˣ ℤˣ (ZMod 2) (L - k) :=
  permutationModuleLoewySeriesCoincide_holds 2 ℤˣ (IsPGroup.of_card (n := 1) (by simp)) ℤˣ
    inferInstance (ZMod 2)

-- For this action the first layers of the two series are equal.
example : radicalLayer ℤˣ ℤˣ (ZMod 2) 1 = socleLayer ℤˣ ℤˣ (ZMod 2) 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun m hm => Submodule.subset_span ?_
  · rintro _ ⟨g, m, -, rfl⟩ h
    change permAct h (permAct g m - m) - (permAct g m - m) = 0
    revert g m h
    decide
  · have h : ∀ m : ℤˣ → ZMod 2, permAct (-1 : ℤˣ) m - m = 0 →
        m = permAct (-1 : ℤˣ) (Pi.single 1 (m 1)) - Pi.single 1 (m 1) := by decide
    exact ⟨-1, Pi.single 1 (m 1), trivial, h m (hm (-1))⟩

-- Over the rational numbers the radical series of the same action never reaches zero.
example (L : ℕ) : radicalLayer ℤˣ ℤˣ ℚ L ≠ ⊥ := by
  let v (u : ℤˣ) : ℚ := (u : ℤ)
  have hv : v = (-1 / 2 : ℚ) • (permAct (-1 : ℤˣ) v - v) := by
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [v, permAct]
  have h : v ∈ radicalLayer ℤˣ ℤˣ ℚ L := by
    induction L with
    | zero => trivial
    | succ L ih =>
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-1, v, ih, rfl⟩)
  intro h0
  rw [h0, Submodule.mem_bot] at h
  simpa [v] using congrFun h 1

-- The units of `ZMod 3`, a group of order two, act on `ZMod 3` with the orbits `{0}` and `{1, 2}`.
-- No `L` works for this action, so transitivity cannot be dropped.
example : ¬ ∃ L, radicalLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) L = ⊥ ∧
    ∀ k ≤ L, radicalLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) k =
      socleLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) (L - k) := by
  rintro ⟨L, hL, h⟩
  have h0 {m : ZMod 3 → ZMod 2} (hm : m ∈ radicalLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) L) : m = 0 := by
    rwa [hL, Submodule.mem_bot] at hm
  rcases L with _ | L
  · exact absurd (h0 (m := 1) trivial) (by decide)
  · have h1 : Pi.single 0 1 ∈ radicalLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) L := by
      rw [h L (Nat.le_succ L), Nat.add_sub_cancel_left]
      change ∀ g : (ZMod 3)ˣ, permAct g (Pi.single 0 1 : ZMod 3 → ZMod 2) - Pi.single 0 1 = 0
      decide
    rcases L with _ | L
    · exact absurd (h0 (Submodule.subset_span ⟨-1, Pi.single 1 1, trivial, rfl⟩)) (by decide)
    · have h2 (m : ZMod 3 → ZMod 2) (hm : m ∈ radicalLayer (ZMod 3)ˣ (ZMod 3) (ZMod 2) (L + 1)) :
          m 0 = 0 := by
        induction hm using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨g, r, -, rfl⟩ := hv
          simp [permAct]
        | zero => rfl
        | add v w _ _ hv hw => simp [hv, hw]
        | smul a v _ hv => simp [hv]
      exact absurd (h2 _ h1) (by decide)
