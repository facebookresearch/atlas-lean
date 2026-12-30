/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RepeatedPulses
import Mathlib.Tactic.NormNum

/-! # Checks for repeated pulses of donor ancestry -/

open MathlibExt.Biology.PopulationGenetics.RepeatedPulses
open Filter Topology

namespace DomainsTest.Biology.PopulationGenetics.RepeatedPulses

-- Even a zero-weight parent remains a listed parent at either endpoint.
example (m : Set.Icc (0 : ℝ) 1) : (pulseGraph 1 m).parents (some (.inl 1)) =
    {some (.inl 0), some (.inr 1)} := rfl

-- At time zero the recipient reaches the root but not the donor edge, even for m = 1.
example : (pulseGraph 0 ⟨1, by simp⟩).visit (some (.inl 0)) none = 1 :=
  (pulseGraph 0 ⟨1, by simp⟩).visit_root _

example : donorWeight 0 ⟨1, by simp⟩ = 0 := by
  rw [(donorWeight_eq_and_tendsto.1 _ _).2]
  norm_num

example (t : ℕ) : donorWeight t ⟨0, by simp⟩ = 0 := by
  rw [(donorWeight_eq_and_tendsto.1 _ _).2]
  simp

example (t : ℕ) : donorWeight (t + 1) ⟨1, by simp⟩ = 1 := by
  rw [(donorWeight_eq_and_tendsto.1 _ _).2]
  simp

-- The second pulse draws from B₂, not from B₀ or B₁.
example (m : Set.Icc (0 : ℝ) 1) : (pulseGraph 2 m).prop (some (.inl 2)) (some (.inr 2)) = m.val :=
  rfl

example (m : Set.Icc (0 : ℝ) 1) : (pulseGraph 2 m).prop (some (.inl 2)) (some (.inr 1)) = 0 :=
  rfl

example : donorWeight 2 ⟨1 / 4, by constructor <;> norm_num⟩ = 7 / 16 := by
  rw [(donorWeight_eq_and_tendsto.1 _ _).2]
  norm_num

-- Zero elapsed time for any nonnegative rate, on exactly the admissible tail.
example (μ : ℝ) (hμ : 0 ≤ μ) :
    Tendsto (fun K : {n : ℕ // μ < (n : ℝ)} =>
      donorWeight 0 ⟨μ / K.val, div_nonneg hμ (Nat.cast_nonneg _),
        (div_le_one (hμ.trans_lt K.property)).mpr K.property.le⟩) atTop (𝓝 0) := by
  obtain ⟨p, hp, _, ht⟩ := donorWeight_eq_and_tendsto.2 μ 0 hμ le_rfl
  simpa [hp] using ht

end DomainsTest.Biology.PopulationGenetics.RepeatedPulses
