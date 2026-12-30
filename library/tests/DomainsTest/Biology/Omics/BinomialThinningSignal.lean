/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.BinomialThinningSignal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for signal addition by binomial thinning -/

@[expose] public section

set_option autoImplicit false

open Matrix MeasureTheory ProbabilityTheory Domains.Biology.Omics.BinomialThinningSignal
open scoped NNReal

namespace DomainsTest.Biology.Omics.BinomialThinningSignal

/-! ### Thinning exponents of a `2 × 2` signal

Two genes, two samples and the signal `Λ = [[1, 3], [-2, 0]]`. The row maxima are `e = (3, 0)`,
so `Q = Λ - e 1ᵀ = [[-2, 0], [-2, 0]]`: each row's largest entry becomes `0`, with thinning
probability `2 ^ 0 = 1`, and the other entries become `-2`, with probability `1/4 < 1`. -/

/-- The signal matrix of the example. -/
def signal₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; -2, 0]

theorem rowMax_signal₀_zero : rowMax signal₀ 0 = 3 :=
  rowMax_eq_of_le 1 (by simp [signal₀]) (by intro n; fin_cases n <;> norm_num [signal₀])

theorem rowMax_signal₀_one : rowMax signal₀ 1 = 0 :=
  rowMax_eq_of_le 1 (by simp [signal₀]) (by intro n; fin_cases n <;> norm_num [signal₀])

example : thinningExponent signal₀ = !![-2, 0; -2, 0] := by
  ext i j
  rw [thinningExponent_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rowMax_signal₀_zero, rowMax_signal₀_one] <;>
    norm_num [signal₀]

example : (thinningProb signal₀ 0 1 : ℝ) = 1 ∧ (thinningProb signal₀ 1 1 : ℝ) = 1 := by
  rw [coe_thinningProb, coe_thinningProb, rowMax_signal₀_zero, rowMax_signal₀_one]
  norm_num [signal₀]

example : (thinningProb signal₀ 0 0 : ℝ) = 1 / 4 ∧ (thinningProb signal₀ 1 0 : ℝ) = 1 / 4 := by
  have h : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  rw [coe_thinningProb, coe_thinningProb, rowMax_signal₀_zero, rowMax_signal₀_one]
  norm_num [signal₀, h]

example : (thinningProb signal₀ 0 0 : ℝ) < 1 := by
  rw [coe_thinningProb, rowMax_signal₀_zero]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num [signal₀])

/-! ### The permuted design

With the transposition `σ = swap 0 1`, `(Π X₃) n = X₃ (σ n)`: the signal `B₃ X₃ᵀ Πᵀ` of a single
column `X₃ = (1, 5)` with coefficient `B₃ = 2` reads `(2 · 5, 2 · 1)` in the two samples. -/

example :
    signal (0 : Matrix (Fin 1) (Fin 0) ℝ) (0 : Matrix (Fin 2) (Fin 0) ℝ) !![2] !![1; 5]
        (Equiv.swap 0 1) = !![10, 2] := by
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [signal_apply]

/-! ### No samples

With `N` empty the row maximum is `0` by convention. -/

example (Λ : Matrix (Fin 3) (Fin 0) ℝ) (g : Fin 3) : rowMax Λ g = 0 :=
  Real.iSup_of_isEmpty _

/-! ### Two-group model

For log2 fold changes `b = (1, -1)` and the group indicator `x = (0, 1)`, the intercept shift is
`e = (max 1 0, max (-1) 0) = (1, 0)`. -/

example (σ : Equiv.Perm (Fin 2)) :
    rowMax (vecMulVec ![1, -1] (![0, 1] ∘ σ)) 0 = 1 ∧
      rowMax (vecMulVec ![1, -1] (![0, 1] ∘ σ)) 1 = 0 := by
  have hx : ∀ n : Fin 2, (![0, 1] : Fin 2 → ℝ) n = 0 ∨ (![0, 1] : Fin 2 → ℝ) n = 1 := by
    intro n
    fin_cases n <;> simp
  constructor
  · rw [rowMax_twoGroup_of_indicator _ σ hx ⟨0, rfl⟩ ⟨1, rfl⟩]
    norm_num
  · rw [rowMax_twoGroup_of_indicator _ σ hx ⟨0, rfl⟩ ⟨1, rfl⟩]
    norm_num

/-! ### The Proposition on the canonical space

One gene and one sample, with the canonical joint space `ℕ × ℕ` of `(y, ỹ)`: the hypothesis of
`hasLaw_thinned_poisson` is satisfiable, and the thinned count is Poisson with the thinned mean.
Here `μ = 1`, `B₁ X₁ᵀ = 1`, `A Zᵀ = 0`, `Ω = 0`, and the signal `B₂ X₂ᵀ = 2` is the row maximum,
so `Q = 0` and `Θ̃ = (1 - 2) + 1 + 2 = 2 = Θ`. -/

/-- The log2 mean `Θ = μ + B₁ X₁ᵀ` of the single entry. -/
noncomputable def θ₀ : Matrix Unit Unit ℝ :=
  logMean (fun _ => 1) (of fun _ _ => 1 : Matrix Unit Unit ℝ) (of fun _ _ => 1)
    (0 : Matrix Unit Unit ℝ) (0 : Matrix Unit Unit ℝ) 0

/-- The signal `B₂ X₂ᵀ = 2` of the single entry, with no permuted design. -/
noncomputable def signal₁ : Matrix Unit Unit ℝ :=
  signal (of fun _ _ => 2 : Matrix Unit Unit ℝ) (of fun _ _ => 1)
    (0 : Matrix Unit (Fin 0) ℝ) (0 : Matrix Unit (Fin 0) ℝ) 1

/-- The joint law of `(y, ỹ)` for the single entry. -/
noncomputable def joint₀ : Measure (ℕ × ℕ) :=
  poissonMeasure ((2 : ℝ≥0) ^ θ₀ () ()) ⊗ₘ binomialKernel (thinningProb signal₁ () ())

example :
    HasLaw (Prod.snd : ℕ × ℕ → ℕ)
      (poissonMeasure ((2 : ℝ≥0) ^ thinnedLogMean (fun _ => 1)
        (of fun _ _ => 1 : Matrix Unit Unit ℝ) (of fun _ _ => 1) (0 : Matrix Unit Unit ℝ)
        (0 : Matrix Unit Unit ℝ) 0 (of fun _ _ => 2 : Matrix Unit Unit ℝ) (of fun _ _ => 1)
        (0 : Matrix Unit (Fin 0) ℝ) (0 : Matrix Unit (Fin 0) ℝ) 1 () ())) joint₀ :=
  hasLaw_thinned_poisson (P := joint₀) (Y := fun _ _ => Prod.fst) (Y' := fun _ _ => Prod.snd)
    _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => HasLaw.id) () ()

example : θ₀ () () = 2 := by
  norm_num [θ₀, logMean, Matrix.mul_apply, vecMulVec_apply]

example : (thinningProb signal₁ () () : ℝ) = 1 := by
  rw [coe_thinningProb, rowMax_eq_of_le () rfl (fun _ => le_rfl), sub_self, Real.rpow_zero]

end DomainsTest.Biology.Omics.BinomialThinningSignal
