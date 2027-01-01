/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PerturbedEquilibrium
import MathlibExt.GameTheory.MatchingPennies
import Mathlib.Tactic

open Convexity

namespace MathlibExtTest.GameTheory.PerturbedEquilibrium

open MathlibExt.GameTheory
open MathlibExt.GameTheory.MixedNashExistence
open MathlibExt.GameTheory.PerturbedBestResponse
open MathlibExt.GameTheory.PerturbedEquilibrium

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable [∀ i, Nonempty (A i)]

example (u : ι → (∀ i, A i) → ℝ) (Q : ∀ i, (A i → ℝ) → ℝ)
    (hQ : ∀ i, IsAdmissiblePerturbation (Q i)) :
    ∃ σ : ∀ i, StdSimplex ℝ (A i),
      (∀ i, (fun a => (σ i).weights a) = choice (Q i) (pureExpectedPayoff u σ i)) ∧
        ∀ i a, 0 < (σ i).weights a := by
  obtain ⟨σ, hσ⟩ := exists_perturbedEquilibrium u Q hQ
  exact ⟨σ, fun i => (hσ i).1, fun i a => (hσ i).2.1 a⟩

omit [∀ i, DecidableEq (A i)] in
example (u : ι → (∀ i, A i) → ℝ) (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∃ σ : ∀ i, StdSimplex ℝ (A i),
      (∀ i, (fun a => (σ i).weights a) =
        Real.softmax (fun a => pureExpectedPayoff u σ i a / μ i)) ∧
      ∀ i a, 0 < (σ i).weights a := by
  obtain ⟨σ, hσ⟩ := exists_logitEquilibrium u μ hμ
  exact ⟨σ, fun i => (hσ i).1, fun i a => (hσ i).2.1 a⟩

private noncomputable def uniformBool : StdSimplex ℝ Bool :=
  StdSimplex.duple true false (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

private noncomputable def uniformMatchingPennies : Fin 2 → StdSimplex ℝ Bool :=
  fun _ => uniformBool

private theorem uniformMatchingPennies_weights (i : Fin 2) (a : Bool) :
    (uniformMatchingPennies i).weights a = 1 / 2 := by
  cases a <;> simp [uniformMatchingPennies, uniformBool]

private theorem uniformMatchingPennies_payoff (i : Fin 2) (a : Bool) :
    pureExpectedPayoff matchingPennies.payoff uniformMatchingPennies i a = 0 := by
  unfold pureExpectedPayoff expectedPayoff
  rw [← (piFinTwoEquiv fun _ : Fin 2 => Bool).symm.sum_comp, Fintype.sum_prod_type]
  fin_cases i <;> cases a <;>
    simp [piFinTwoEquiv_symm_apply, Fin.prod_univ_two, matchingPennies,
      uniformMatchingPennies, uniformBool]

example (μ : Fin 2 → ℝ) (_hμ : ∀ i, 0 < μ i) :
    ∀ i, (fun a => (uniformMatchingPennies i).weights a) =
      Real.softmax (fun a => pureExpectedPayoff matchingPennies.payoff
        uniformMatchingPennies i a / μ i) := by
  intro i
  funext a
  rw [uniformMatchingPennies_weights]
  have hp : (fun b => pureExpectedPayoff matchingPennies.payoff
      uniformMatchingPennies i b / μ i) = fun _ => 0 := by
    funext b
    rw [uniformMatchingPennies_payoff]
    simp
  rw [hp]
  simp [Real.softmax]

end MathlibExtTest.GameTheory.PerturbedEquilibrium
