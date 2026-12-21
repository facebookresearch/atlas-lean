/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SynapticNormalization
import Mathlib.Tactic.NormNum

/-!
# Tests for synaptic normalization

The examples specialize
`WantedExt.Biology.SynapticNormalizationWanted.subtractive_vs_multiplicative_normalization`
to two inputs with `a = b = τ = 1` and `S = 2`. They check the spectrum, convergence from
an asymmetric initial state, the subtractive field and conservation of the coordinate sum,
and an explicit nonzero perturbation with strict growth at positive time.
The private test `DomainsTest.Biology.SynapticNormalization.nonzero_perturbation_growth`
constructs that solution and checks its norm scaling and strict growth at time one.
The three-input examples use `a = 3`, `b = 1`, `τ = 2`, and `S = 6` to check the
leading eigenvalue six, scaled Oja convergence, the equilibrium `2 • 1`, and subtractive
conservation and evolution at rate `3 / 2`.
`DomainsTest.Biology.SynapticNormalization.nontrivial_perturbation_growth` checks an
explicit nonzero zero-sum perturbation at that rate, including strict growth at time one.

Sources: K. D. Miller and D. J. C. MacKay, "The role of constraints in Hebbian learning",
Neural Computation 6(1) (1994), 100–126, https://doi.org/10.1162/neco.1994.6.1.100.
P. Dayan and L. F. Abbott, Theoretical Neuroscience, MIT Press (2001), Ch. 8, §8.2.
-/

public section

namespace DomainsTest.Biology.SynapticNormalization

open Matrix Filter Topology WantedExt.Biology.Neuroscience.OjaRuleWanted
  WantedExt.Biology.SynapticNormalizationWanted

local notation "u" => (fun _ : Fin 2 => (1 : ℝ))
local notation "Q" => (1 + vecMulVec u u : Matrix (Fin 2) (Fin 2) ℝ)
local notation "c" => ((Real.sqrt (2 : ℝ))⁻¹ • u)
local notation "e" => (u)
local notation "δ" => (![1 / 2, -1 / 2] : Fin 2 → ℝ)

example : Qᵀ = Q ∧ (Q).PosDef ∧ IsTopEigenvector Q 3 c ∧
    (1 : ℝ) < 3 ∧ Q *ᵥ δ = δ := by
  have h := subtractive_vs_multiplicative_normalization 2 (by decide) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simp, by simpa using h.1.2.1, ?_, ?_, ?_⟩
  · convert h.1.2.2.1 using 1 <;> norm_num
  · convert h.1.2.2.2.1 using 1; norm_num
  · simpa using h.1.2.2.2.2 δ (by norm_num [dotProduct, Fin.sum_univ_two])

example (w : ℝ → Fin 2 → ℝ) (hw : IsOjaSolution Q w)
    (hw0 : w 0 = ![3 / 2, 1 / 2]) : Tendsto w atTop (𝓝 c) := by
  have h := subtractive_vs_multiplicative_normalization 2 (by decide) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply h.2.1.2 w (by simpa using hw)
  rw [hw0]
  norm_num [dotProduct, Fin.sum_univ_two]

example : u ⬝ᵥ subtractiveField Q (![3, 1] : Fin 2 → ℝ) = 0 ∧
    subtractiveField Q e = 0 ∧ subtractiveField Q (![3 / 2, 1 / 2] : Fin 2 → ℝ) = δ := by
  have h := subtractive_vs_multiplicative_normalization 2 (by decide) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa using h.2.2.1.1 ![3, 1], by simpa using h.2.2.1.2.1, ?_⟩
  have hf := h.2.2.1.2.2.1 (![3 / 2, 1 / 2] : Fin 2 → ℝ)
    (by norm_num [dotProduct, Fin.sum_univ_two])
  convert hf using 1
  · simp
  · ext i
    fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]

example (w : ℝ → Fin 2 → ℝ) (hw : IsSubtractiveSolution Q 1 w)
    (hw0 : w 0 = ![3 / 2, 1 / 2]) (t : ℝ) (ht : 0 ≤ t) :
    u ⬝ᵥ w t = 2 ∧ w t - e = Real.exp t • δ := by
  have h := subtractive_vs_multiplicative_normalization 2 (by decide) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := h.2.2.1.2.2.2 w (by simpa using hw)
    (by rw [hw0]; norm_num [dotProduct, Fin.sum_univ_two]) t ht
  have hdev : w 0 - e = δ := by
    rw [hw0]
    ext i
    fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]
  simpa [hdev] using hs

/-- `DomainsTest.Biology.SynapticNormalization.nonzero_perturbation_growth` constructs
an explicit nonzero perturbation solution, checks its norm scaling for nonnegative times,
and proves strict growth at time one. -/
private theorem nonzero_perturbation_growth :
    IsSubtractiveSolution Q 1 (fun t => e + Real.exp t • δ) ∧
    (∀ t : ℝ, 0 ≤ t → ‖Real.exp t • δ‖ = Real.exp t * ‖δ‖) ∧
    ‖δ‖ < ‖Real.exp 1 • δ‖ := by
  have h := subtractive_vs_multiplicative_normalization 2 (by decide) 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero : u ⬝ᵥ δ = 0 := by norm_num [dotProduct, Fin.sum_univ_two]
  have hne : δ ≠ 0 := by
    intro hz
    have hz0 := congrFun hz 0
    norm_num at hz0
  have hg := h.2.2.2.2 δ hzero hne
  refine ⟨by simpa using hg.1, ?_, ?_⟩
  · intro t ht
    simpa using (hg.2 t ht).1
  · simpa using (hg.2 1 (by norm_num)).2 (by norm_num)

section ThreeInputs

local notation "u₃" => (fun _ : Fin 3 => (1 : ℝ))
local notation "Q₃" => ((3 : ℝ) • 1 + vecMulVec u₃ u₃ : Matrix (Fin 3) (Fin 3) ℝ)
local notation "c₃" => ((Real.sqrt (3 : ℝ))⁻¹ • u₃)
local notation "e₃" => ((2 : ℝ) • u₃)
local notation "δ₃" => (![1, -1, 0] : Fin 3 → ℝ)

example : Q₃ᵀ = Q₃ ∧ (Q₃).PosDef ∧ IsTopEigenvector Q₃ 6 c₃ ∧
    (3 : ℝ) < 6 ∧ Q₃ *ᵥ δ₃ = (3 : ℝ) • δ₃ := by
  have h := subtractive_vs_multiplicative_normalization 3 (by decide) 3 1 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simp, by simpa using h.1.2.1, ?_, ?_, ?_⟩
  · convert h.1.2.2.1 using 1 <;> norm_num
  · convert h.1.2.2.2.1 using 1; norm_num
  · simpa using h.1.2.2.2.2 δ₃ (by norm_num [dotProduct, Fin.sum_univ_three])

example (w : ℝ → Fin 3 → ℝ) (hw : IsOjaSolution ((2 : ℝ)⁻¹ • Q₃) w)
    (hw0 : w 0 = ![3, 1, 2]) : ojaField Q₃ c₃ = 0 ∧ Tendsto w atTop (𝓝 c₃) := by
  have h := subtractive_vs_multiplicative_normalization 3 (by decide) 3 1 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by simpa using h.2.1.1, ?_⟩
  apply h.2.1.2 w (by simpa using hw)
  rw [hw0]
  norm_num [dotProduct, Fin.sum_univ_three]

example : u₃ ⬝ᵥ subtractiveField Q₃ (![4, 1, 2] : Fin 3 → ℝ) = 0 ∧
    subtractiveField Q₃ e₃ = 0 ∧
    subtractiveField Q₃ (![3, 1, 2] : Fin 3 → ℝ) =
      (3 : ℝ) • ((![3, 1, 2] : Fin 3 → ℝ) - e₃) ∧
    subtractiveField Q₃ (![3, 1, 2] : Fin 3 → ℝ) = (3 : ℝ) • δ₃ := by
  have h := subtractive_vs_multiplicative_normalization 3 (by decide) 3 1 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf := h.2.2.1.2.2.1 (![3, 1, 2] : Fin 3 → ℝ)
    (by norm_num [dotProduct, Fin.sum_univ_three])
  refine ⟨by simpa using h.2.2.1.1 ![4, 1, 2], ?_, ?_, ?_⟩
  · convert h.2.2.1.2.1 using 1; norm_num
  · convert hf using 1 <;> norm_num
  · convert hf using 1
    · simp
    · ext i
      fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]

example (w : ℝ → Fin 3 → ℝ) (hw : IsSubtractiveSolution Q₃ 2 w)
    (hw0 : w 0 = ![3, 1, 2]) (t : ℝ) (ht : 0 ≤ t) :
    u₃ ⬝ᵥ w t = 6 ∧ w t - e₃ = Real.exp (((3 : ℝ) / 2) * t) • δ₃ := by
  have h := subtractive_vs_multiplicative_normalization 3 (by decide) 3 1 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := h.2.2.1.2.2.2 w (by simpa using hw)
    (by rw [hw0]; norm_num [dotProduct, Fin.sum_univ_three]) t ht
  have hdev : w 0 - e₃ = δ₃ := by
    rw [hw0]
    ext i
    fin_cases i <;> norm_num [Pi.sub_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail]
  norm_num at hs
  simpa [hdev] using hs

/-- `DomainsTest.Biology.SynapticNormalization.nontrivial_perturbation_growth` constructs
the three-input perturbation solution at rate `3 / 2`, checks its norm scaling for
nonnegative times, and proves strict growth at time one. -/
private theorem nontrivial_perturbation_growth :
    0 < (3 : ℝ) / 2 ∧
    IsSubtractiveSolution Q₃ 2 (fun t => e₃ + Real.exp (((3 : ℝ) / 2) * t) • δ₃) ∧
    (∀ t : ℝ, 0 ≤ t → ‖Real.exp (((3 : ℝ) / 2) * t) • δ₃‖ =
      Real.exp (((3 : ℝ) / 2) * t) * ‖δ₃‖) ∧
    ‖δ₃‖ < ‖Real.exp ((3 : ℝ) / 2) • δ₃‖ := by
  have h := subtractive_vs_multiplicative_normalization 3 (by decide) 3 1 2 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero : u₃ ⬝ᵥ δ₃ = 0 := by norm_num [dotProduct, Fin.sum_univ_three]
  have hne : δ₃ ≠ 0 := by
    intro hz
    have hz0 := congrFun hz 0
    norm_num at hz0
  have hg := h.2.2.2.2 δ₃ hzero hne
  refine ⟨h.2.2.2.1, ?_, ?_, ?_⟩
  · convert hg.1 using 1 <;> norm_num
  · intro t ht
    simpa using (hg.2 t ht).1
  · simpa using (hg.2 1 (by norm_num)).2 (by norm_num)

end ThreeInputs

end DomainsTest.Biology.SynapticNormalization
