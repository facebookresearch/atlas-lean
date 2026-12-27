/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Lp.GeometricSequencesL1
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Tests for geometric sequences in `ℓ¹(ℕ, ℂ)`

Covers the coordinate formula, membership in `ℓ¹(ℕ, ℂ)` for complex ratios in the open unit
disk (including `z = 0` and purely imaginary ratios), failure of membership at `‖z‖ = 1`,
and linear independence of finite subsets.
-/

noncomputable section

namespace MathlibExtTest.GeometricSequencesL1

open MathlibExt.Analysis.Normed.Lp

/-- The zero ratio gives the first standard basis vector `(1, 0, 0, ...)`. -/
example : geometricSeqL1 0 (by norm_num) 0 = 1 ∧ geometricSeqL1 0 (by norm_num) 3 = 0 := by
  simp

/-- A purely imaginary ratio `i / 2` lies in the open unit disk and alternates signs/axes. -/
example :
    let z : ℂ := Complex.I / 2
    have hz : ‖z‖ < 1 := by norm_num [z]
    geometricSeqL1 z hz 0 = 1 ∧
      geometricSeqL1 z hz 1 = Complex.I / 2 ∧
      geometricSeqL1 z hz 2 = -(1 / 4 : ℂ) := by
  intro z hz
  refine ⟨by simp, by simp [z], ?_⟩
  simp only [geometricSeqL1_apply, z]
  rw [div_pow, Complex.I_sq]
  norm_num

/-- On the boundary `‖z‖ = 1`, the constant sequence `(1^n)` is not in `ℓ¹(ℕ, ℂ)`. -/
example : ¬ Memℓp (fun n : ℕ => (1 : ℂ) ^ n) 1 := by
  intro h
  have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp h
  simp only [ENNReal.toReal_one, Real.rpow_one, one_pow, norm_one] at hs
  have ht : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at ht

/-- The witness from `geometric_sequences_linearIndependent` evaluates to `r^n` and is linearly
independent over `ℂ`, so any two-term relation
`a • v_{1/2} + b • v_{1/3} = 0` forces `a = b = 0`.
-/
example :
    ∃ v : ↥(Set.Ioo (0 : ℝ) 1) → ↥(lp (fun _ : ℕ => ℂ) 1),
      (∀ r n, v r n = ((r.val ^ n : ℝ) : ℂ)) ∧
        (∀ a b : ℂ,
          a • v ⟨1 / 2, by norm_num⟩ + b • v ⟨1 / 3, by norm_num⟩ = 0 →
            a = 0 ∧ b = 0) ∧
        Uncountable ↥(Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨v, hval, hli, hunc⟩ :=
    WantedExt.Analysis.GeometricSequencesL1Wanted.geometric_sequences_linearIndependent
  refine ⟨v, hval, ?_, hunc⟩
  intro a b hab
  classical
  let r₁ : ↥(Set.Ioo (0 : ℝ) 1) := ⟨1 / 2, by norm_num⟩
  let r₂ : ↥(Set.Ioo (0 : ℝ) 1) := ⟨1 / 3, by norm_num⟩
  have hr : r₁ ≠ r₂ := by
    intro h
    have := congrArg Subtype.val h
    norm_num [r₁, r₂] at this
  let c : ↥(Set.Ioo (0 : ℝ) 1) → ℂ := fun r =>
    if r = r₁ then a else if r = r₂ then b else 0
  have hsum : ∑ r ∈ ({r₁, r₂} : Finset ↥(Set.Ioo (0 : ℝ) 1)), c r • v r = 0 := by
    rw [Finset.sum_pair hr]
    simpa only [c, ↓reduceIte, hr.symm] using hab
  have hzero := linearIndependent_iff'.mp hli {r₁, r₂} c hsum
  exact ⟨by simpa [c] using hzero r₁ (by simp),
    by simpa [c, hr.symm] using hzero r₂ (by simp)⟩

/-- Any three distinct ratios `0`, `1 / 2`, and `i / 2` in the open unit disk yield linearly
independent sequences via `linearIndependent_geometricSeqL1`. -/
example :
    let z : Fin 3 → ℂ := ![0, 1 / 2, Complex.I / 2]
    have hz : ∀ i, ‖z i‖ < 1 := fun i => by fin_cases i <;> norm_num [z]
    ∀ c : Fin 3 → ℂ,
      (∑ i : Fin 3, c i • geometricSeqL1 (z i) (hz i)) = 0 → ∀ i, c i = 0 := by
  intro z hz c hc i
  have hinj : Function.Injective z := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [z, Complex.ext_iff] at hab ⊢
  have hli := linearIndependent_geometricSeqL1 z hinj hz
  exact linearIndependent_iff'.mp hli Finset.univ c hc i (Finset.mem_univ i)

end MathlibExtTest.GeometricSequencesL1
