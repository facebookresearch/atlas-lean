/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemicalHamiltonian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Tests for the chemical Hamiltonian

The reversible reaction `A ⇌ B`, listed as two reactions `A → B` (rate constant `1`) and
`B → A` (rate constant `2`), at the concentrations `x = (4, 1)`. With `q = (log 2, 0)`, the
gradient of the relative entropy to the balanced state `(2, 1)`, the Hamiltonian is symmetric,
`H(p, x) = H(q - p, x)`, so the conservative part vanishes; the adiabatic relative entropies
vanish too, and the entropy identity gives the nonadiabatic part `⟪K q, q⟫ = 2 log 2`.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Dynamics.ConservativeDissipative
open Domains.Biology.Dynamics.ChemicalHamiltonian
open scoped RealInnerProductSpace

namespace DomainsTest.Biology.Dynamics.ChemicalHamiltonian

-- Reaction `0` is `A → B` with rate constant `1`, reaction `1` is `B → A` with rate constant `2`;
-- the concentrations are `(4, 1)` and the momentum is `(log 2, 0)`.
local notation "abNet" =>
  (⟨![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]⟩ : ReactionNetwork (Fin 2) (Fin 2))
local notation "abRates" => (![1, 2] : Fin 2 → ℝ)
local notation "abState" => (![4, 1] : Fin 2 → ℝ)
local notation "abMomentum" => (WithLp.toLp 2 ![Real.log 2, 0] : EuclideanSpace ℝ (Fin 2))

private theorem abHamiltonian (p : EuclideanSpace ℝ (Fin 2)) (x : Fin 2 → ℝ) :
    chemicalHamiltonian abNet abRates p x =
      x 0 * (Real.exp (p 1 - p 0) - 1) + 2 * x 1 * (Real.exp (p 0 - p 1) - 1) := by
  simp only [chemicalHamiltonian, ReactionNetwork.rate, Fin.sum_univ_two,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf

-- The Hamiltonian vanishes at zero momentum.
example : chemicalHamiltonian abNet abRates 0 abState = 0 :=
  chemicalHamiltonian_zero_left abNet abRates abState

-- The mass-action field at `(4, 1)` is `(-2, 2)`, and it is the zero-momentum gradient.
example : gradient (fun p => chemicalHamiltonian abNet abRates p abState) 0 =
    WithLp.toLp 2 ![-2, 2] := by
  rw [gradient_chemicalHamiltonian_zero]
  congr 1
  funext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, Fin.sum_univ_two] <;>
    norm_num

private theorem ab_steady : chemicalHamiltonian abNet abRates abMomentum abState = 0 := by
  rw [abHamiltonian]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [zero_sub, sub_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- The Hamiltonian is symmetric about `q = (log 2, 0)`, so the conservative part is zero.
example :
    conservativePart (fun p => chemicalHamiltonian abNet abRates p abState) abMomentum = 0 := by
  refine (conservativePart_eq_zero_of_symmetric
    (fun p (y : Fin 2 → ℝ) => chemicalHamiltonian abNet abRates p y) abState abMomentum
    ((contDiff_chemicalHamiltonian abNet abRates abState).of_le le_top) fun p => ?_).1
  simp only [abHamiltonian, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have e1 : Real.exp (0 - p 1 - (Real.log 2 - p 0)) = Real.exp (p 0 - p 1) / 2 := by
    rw [show (0 : ℝ) - p 1 - (Real.log 2 - p 0) = (p 0 - p 1) - Real.log 2 by ring,
      Real.exp_sub, h2]
  have e2 : Real.exp (Real.log 2 - p 0 - (0 - p 1)) = 2 * Real.exp (p 1 - p 0) := by
    rw [show Real.log 2 - p 0 - (0 - p 1) = Real.log 2 + (p 1 - p 0) by ring, Real.exp_add, h2]
  rw [e1, e2]
  ring

-- The adiabatic relative entropies vanish here, so the total entropy production `2 log 2` is
-- the nonadiabatic part `⟪K q, q⟫`.
example : ⟪dissipationOperator (fun p => chemicalHamiltonian abNet abRates p abState) abMomentum
    abMomentum, abMomentum⟫ = 2 * Real.log 2 := by
  have hσ : ∀ r, ReactionNetwork.src abNet (Equiv.swap 0 1 r) = ReactionNetwork.prod abNet r ∧
      ReactionNetwork.prod abNet (Equiv.swap 0 1 r) = ReactionNetwork.src abNet r := by
    intro r
    fin_cases r <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  obtain ⟨htot, -, -, -, -⟩ := entropyProduction_eq_add abNet (Equiv.swap 0 1) hσ
    (kBT := 1) zero_le_one abMomentum (by intro r; fin_cases r <;> simp)
    (by intro s; fin_cases s <;> simp) ab_steady
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  dsimp only at htot
  set I := ⟪dissipationOperator (fun p => chemicalHamiltonian abNet abRates p abState) abMomentum
    abMomentum, abMomentum⟫ with hI
  simp only [Fin.sum_univ_two, ReactionNetwork.rate, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.swap_apply_left, Equiv.swap_apply_right, one_mul] at htot
  norm_num [Real.exp_neg, h2] at htot
  have hl : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hl] at htot
  linarith

end DomainsTest.Biology.Dynamics.ChemicalHamiltonian
