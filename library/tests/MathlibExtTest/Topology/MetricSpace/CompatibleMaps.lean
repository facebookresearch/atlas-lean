/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Int
import MathlibExt.Topology.MetricSpace.CompatibleMaps

/-!
# Examples of compatibility for self-maps

On the integers, a pair with a common value can satisfy all three notions or fail all three.
On the reals, weak compatibility can hold vacuously while compatibility fails, and compatibility
can hold while type K compatibility fails.
-/

open Filter Function
open scoped Topology

-- The identity and the constant zero map coincide at zero.
example : (∃ z : ℤ, id z = 0) ∧ CompatibleMaps (id : ℤ → ℤ) (fun _ ↦ 0) ∧
    CompatibleMapsOfTypeK (id : ℤ → ℤ) (fun _ ↦ 0) ∧
    WeaklyCompatible (id : ℤ → ℤ) (fun _ ↦ 0) := by
  have h : WeaklyCompatible (id : ℤ → ℤ) (fun _ ↦ 0) := fun _ _ ↦ rfl
  have hK := (compatibleMapsOfTypeK_iff_weaklyCompatible _ _).mpr h
  exact ⟨⟨0, rfl⟩, (compatibleMapsOfTypeK_iff_compatibleMaps _ _).mp hK, hK, hK.weaklyCompatible⟩

private def intLeft (x : ℤ) : ℤ := if x = 0 then 1 else if x = 1 then 5 else 0
private def intRight (x : ℤ) : ℤ := if x = 0 then 1 else if x = 1 then 7 else 0

-- The maps coincide at zero but their compositions differ there.
example : ¬ WeaklyCompatible intLeft intRight ∧ ¬ CompatibleMaps intLeft intRight ∧
    ¬ CompatibleMapsOfTypeK intLeft intRight := by
  have h : ¬ WeaklyCompatible intLeft intRight := by
    intro h
    have heq := h 0 (by simp [intLeft, intRight])
    norm_num [intLeft, intRight] at heq
  exact ⟨h, fun hc ↦ h ((compatibleMaps_iff_weaklyCompatible _ _).mp hc),
    fun hk ↦ h hk.weaklyCompatible⟩

private noncomputable def approachingZero (n : ℕ) : ℝ := 1 / (↑(n + 2) : ℝ)

private lemma approachingZero_pos (n : ℕ) : 0 < approachingZero n := by
  unfold approachingZero
  positivity

private lemma approachingZero_lt_one (n : ℕ) : approachingZero n < 1 := by
  simp only [approachingZero, Nat.cast_add, Nat.cast_ofNat]
  apply (div_lt_one (by positivity)).2
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_approachingZero : Tendsto approachingZero atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

private noncomputable def noCoincidenceLeft (x : ℝ) : ℝ := if x ≤ 0 then 1 else x
private noncomputable def noCoincidenceRight (x : ℝ) : ℝ := if x ≤ 0 then 2 else -x

-- The maps have no coincidence points. Along a positive sequence tending to zero,
-- both images tend to zero but the distance between their two compositions tends to one.
example : (∀ x, noCoincidenceLeft x ≠ noCoincidenceRight x) ∧
    WeaklyCompatible noCoincidenceLeft noCoincidenceRight ∧
    ¬ CompatibleMaps noCoincidenceLeft noCoincidenceRight := by
  have hne (x : ℝ) : noCoincidenceLeft x ≠ noCoincidenceRight x := by
    intro heq
    by_cases hx : x ≤ 0
    · norm_num [noCoincidenceLeft, noCoincidenceRight, hx] at heq
    · simp [noCoincidenceLeft, noCoincidenceRight, hx] at heq
      linarith [lt_of_not_ge hx]
  refine ⟨hne, fun x hx ↦ (hne x hx).elim, ?_⟩
  intro h
  have hS (n : ℕ) : noCoincidenceLeft (approachingZero n) = approachingZero n := by
    simp [noCoincidenceLeft, (approachingZero_pos n).not_ge]
  have hT (n : ℕ) : noCoincidenceRight (approachingZero n) = -approachingZero n := by
    simp [noCoincidenceRight, (approachingZero_pos n).not_ge]
  have hTlim : Tendsto (fun n ↦ noCoincidenceRight (approachingZero n)) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_approachingZero.neg.congr (fun n ↦ (hT n).symm)
  have h0 := h approachingZero 0 (tendsto_approachingZero.congr fun n ↦ (hS n).symm) hTlim
  have h1 : Tendsto (fun n ↦ 1 + approachingZero n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_approachingZero
  refine one_ne_zero (tendsto_nhds_unique (h1.congr ?_) h0)
  intro n
  have hp := approachingZero_pos n
  rw [hT, hS, hT, noCoincidenceLeft, ite_eq_left (neg_nonpos.mpr hp.le), Real.dist_eq,
    sub_neg_eq_add, abs_of_pos (by positivity)]

private noncomputable def patchedIdentity (x : ℝ) : ℝ := if x = 0 ∨ x = 1 then 1 else x
private noncomputable def patchedDouble (x : ℝ) : ℝ := if x = 0 ∨ x = 1 then 1 else 2 * x

private lemma patched_commute {x : ℝ} (hx : x ≠ 1 / 2) :
    patchedIdentity (patchedDouble x) = patchedDouble (patchedIdentity x) := by
  by_cases h : x = 0 ∨ x = 1
  · simp [patchedIdentity, patchedDouble, h]
  · have hx0 : x ≠ 0 := fun he ↦ h (Or.inl he)
    have hx1 : x ≠ 1 := fun he ↦ h (Or.inr he)
    have h2x : 2 * x ≠ 1 := by
      intro he
      exact hx (by linarith)
    simp [patchedIdentity, patchedDouble, hx0, hx1, mul_ne_zero two_ne_zero hx0, h2x]

-- The maps commute everywhere. The proof uses commutation away from one half.
-- A sequence with a common image limit eventually avoids that input, where the maps differ by 1/2.
private lemma patched_compatible : CompatibleMaps patchedIdentity patchedDouble := by
  intro x t hS hT
  have hdist : Tendsto (fun n ↦ dist (patchedIdentity (x n)) (patchedDouble (x n)))
      atTop (𝓝 0) := by
    simpa only [dist_self] using hS.dist hT
  have hclose := hdist.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hclose] with n hn
  have hne : x n ≠ 1 / 2 := by
    intro hx
    change dist (patchedIdentity (x n)) (patchedDouble (x n)) < 1 / 2 at hn
    rw [hx] at hn
    norm_num [patchedIdentity, patchedDouble, Real.dist_eq] at hn
  rw [patched_commute hne, dist_self]

-- Both maps take zero to one. The type K condition would force the distance from
-- the twice-applied patched identity along the positive sequence to one to tend to zero.
example : CompatibleMaps patchedIdentity patchedDouble ∧
    WeaklyCompatible patchedIdentity patchedDouble ∧
    ¬ CompatibleMapsOfTypeK patchedIdentity patchedDouble := by
  refine ⟨patched_compatible, patched_compatible.weaklyCompatible, ?_⟩
  intro h
  have hS (n : ℕ) : patchedIdentity (approachingZero n) = approachingZero n := by
    simp [patchedIdentity, (approachingZero_pos n).ne', (approachingZero_lt_one n).ne]
  have hT (n : ℕ) : patchedDouble (approachingZero n) = 2 * approachingZero n := by
    simp [patchedDouble, (approachingZero_pos n).ne', (approachingZero_lt_one n).ne]
  have hTlim : Tendsto (fun n ↦ patchedDouble (approachingZero n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_approachingZero.const_mul 2).congr (fun n ↦ (hT n).symm)
  have h0 := (h approachingZero 0 (tendsto_approachingZero.congr fun n ↦ (hS n).symm) hTlim).1
  have h1 : Tendsto (fun n ↦ 1 - approachingZero n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_approachingZero
  refine one_ne_zero (tendsto_nhds_unique (h1.congr ?_) h0)
  intro n
  have hT0 : patchedDouble 0 = 1 := by simp [patchedDouble]
  rw [hS, hS, hT0, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (approachingZero_lt_one n))]
