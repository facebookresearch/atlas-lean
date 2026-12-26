/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.ResidualNullPatterns
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Nat

open Set MeasureTheory MeasureTheory.Measure ResidualNullPatterns
open scoped ENNReal Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §10.3, Exercise 10.3.5, p. 115, https://www.jirka.org/ra/.
example (n : ℕ) [NeZero n] : ∃ E : Set (Fin n → ℝ), volume E = 0 ∧ closure E = univ := by
  obtain ⟨T, -, hd, h0, -⟩ := euclidean_patterns n
  exact ⟨T, h0, hd.closure_eq⟩

-- The same set is Lebesgue null and misses every rational atom at once, even though the
-- atom locations are dense. It can also be made symmetric without losing density.
private noncomputable def measures : Option ℚ → Measure ℝ
  | none => volume
  | some q => dirac (q : ℝ)

example : ∃ S : Set ℝ, Dense S ∧ IsGδ S ∧ volume S = 0 ∧
    (∀ q : ℚ, (q : ℝ) ∉ S) ∧ ∀ x ∈ S, -x ∈ S := by
  let inst₁ (i : Option ℚ) : SFinite (measures i) := by
    cases i <;> dsimp [measures] <;> infer_instance
  let inst₂ (i : Option ℚ) : (measures i).OuterRegular := by
    cases i <;> dsimp [measures] <;> infer_instance
  obtain ⟨T, hG, hd, hm⟩ := (common_iff measures).mpr
    (fun _ x ho => (not_isOpen_singleton x ho).elim)
  obtain ⟨hK, hKd, hg⟩ := invariant_core (G := ℤˣ) hG hd
  let K := {x : ℝ | ∀ g : ℤˣ, g • x ∈ T}
  have sub : K ⊆ T := hg.1.1
  refine ⟨K, hKd, hK, measure_mono_null sub (hm none), ?_, ?_⟩
  · intro q hq; have he := hm (some q)
    change dirac (q : ℝ) T = 0 at he
    rw [dirac_apply_of_mem (sub hq)] at he; exact one_ne_zero he
  · intro x hx; have hn : (-1 : ℤˣ) • x ∈ K := hg.1.2 (-1 : ℤˣ) x hx
    simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] using hn

-- On a discrete space the same construction is impossible at a charged isolated point.
example : ¬ ∃ S : Set ℕ, IsGδ S ∧ Dense S ∧ dirac 0 S = 0 := by
  rintro ⟨S, hS, hd, h0⟩
  have h := (common_iff (fun _ : Unit => dirac (0 : ℕ))).mp ⟨S, hS, hd, fun _ => h0⟩
    () 0 (isOpen_discrete _)
  simp at h

-- In every nonempty open window there is an anchor for the *whole* countable pattern,
-- not just a possibly different anchor for each of its finite subsets.
example (n : ℕ) [NeZero n] : ∃ T : Set (Fin n → ℝ), volume T = 0 ∧
    ∀ a : ℕ → Fin n → ℝ, ∀ W : Set (Fin n → ℝ), IsOpen W → W.Nonempty →
      ∃ u ∈ W, ∀ k, u + a k ∈ T := by
  obtain ⟨T, -, -, h0, h⟩ := euclidean_patterns n
  refine ⟨T, h0, fun a W ho hw => ?_⟩
  obtain ⟨u, hu, hall⟩ := ((h _ (countable_range a)).2.inter_open_nonempty W ho hw)
  exact ⟨u, hu, fun k => hall _ ⟨k, rfl⟩⟩
