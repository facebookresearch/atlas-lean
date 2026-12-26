/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.HornerChainGame
import Mathlib.Tactic.NormNum

/-!
# Tests for Datta's Horner-chain game

* The system `x - 1/2 = 0`, `x - 1/4 = 0` in one variable has two Horner steps, both final, so
  `D = 2`: the second player has only the slack strategy and the third has three strategies.
  Datta's Theorem 5 would set `D = -1 + 2 + 2 = 3`.
* A chain in two variables with degree bounds `(1, 1)` has `(1 + 1)(1 + 1) - 1 = 3` steps.
* For the single equation `x - 1/4 = 0`, the profile in which the first player puts `1/4` on its
  variable, the second plays its slack strategy and the third mixes `(1/2, 1/2)` is a totally
  mixed equilibrium, and no profile in which the first player puts `1/2` on its variable is.
* For `(x - 1/4)(x - 1/3) = 0`, of degree `2`, the chain has one intermediate step: for rescaling
  constants given by `exists_admissible`, the profile with the first player's weight `1/4`, the
  second player's weight on the intermediate step its rescaled Horner value, and the third player's
  weights `1/3`, is a totally mixed equilibrium, and the same profile with another weight for the
  second player is not.
* For `(x - 1/2)(x - 2) = 0`, whose zero `2` lies outside the open simplex, the documented
  characterization does not apply. For rescaling constants given by `exists_admissible_simplex`,
  the characterization by the common zeros in the open simplex shows that the profile with the first
  player's weight `1/2`, the second player's weight on the intermediate step its rescaled Horner
  value, and the third player's weights `1/3`, is a totally mixed equilibrium.
* For `x - 1/2 = 0` and `2x - 1 = 0`, with more equations than variables, one weight of the third
  player is free: with the first player's weight `1/2`, the third player's pinned weight `1/3` and
  its free weight `w`, the profile is a totally mixed equilibrium for every `0 < w < 2/3`.
* For `x - 1/4 = 0` and `y - 1/3 = 0`, in two variables, the profile with the first player's weights
  `(1/4, 1/3)` and the third player's weights `1/3` is a totally mixed equilibrium, and no profile
  with the first player's weight `1/2` on `x` is.
-/

open Convexity Finset MathlibExt.GameTheory.MixedNashExistence MvPolynomial
open MathlibExt.GameTheory.MixedNashExistence.HornerChain

namespace MathlibExtTest.GameTheory.HornerChainGame

private theorem degreeOf_X_sub_C (c : ℝ) : (X 0 - C c : MvPolynomial (Fin 1) ℝ).degreeOf 0 = 1 := by
  rw [degreeOf_eq_natDegree]
  simp

private theorem finSuccEquiv_C' (r : ℝ) : finSuccEquiv ℝ 0 (C r) = Polynomial.C (C r) := by
  simp [finSuccEquiv_apply]

-- The polynomial `x - c` in one variable is not constant.
private theorem X_sub_C_ne_C (c d : ℝ) : (X 0 - C c : MvPolynomial (Fin 1) ℝ) ≠ C d := by
  intro h
  have h0 := congrArg (eval fun _ => (0 : ℝ)) h
  have h1 := congrArg (eval fun _ => (1 : ℝ)) h
  simp only [map_sub, eval_X, eval_C] at h0 h1
  linarith

/-! ### Counting steps -/

private noncomputable def F₂ : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (1 / 2), X 0 - C (1 / 4)]

private theorem hF₂ : ∀ j, ∀ c : ℝ, F₂ j ≠ C c := by
  intro j c
  fin_cases j
  · exact X_sub_C_ne_C _ _
  · exact X_sub_C_ne_C _ _

example : numSteps F₂ = 2 := by
  simp [numSteps, HornerChain.degreeBounds, F₂, degreeOf_X_sub_C]

example : Fintype.card (Act F₂ .bob) = 1 := by
  rw [card_act_bob F₂ hF₂]
  simp [numSteps, HornerChain.degreeBounds, F₂, degreeOf_X_sub_C]

example : Fintype.card (Act F₂ .critter) = 3 := by
  rw [card_act_critter]
  simp [numSteps, HornerChain.degreeBounds, F₂, degreeOf_X_sub_C]

example : Fintype.card (Step 2 ![1, 1]) = 3 := by
  have := card_step_add_one 2 ![1, 1]
  simp [Fin.prod_univ_two] at this
  omega

/-! ### One equation -/

private noncomputable def F₁ : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (1 / 4)]

private theorem hF₁ : ∀ j, ∀ c : ℝ, F₁ j ≠ C c := by
  intro j c
  fin_cases j
  exact X_sub_C_ne_C _ _

private theorem numSteps_F₁ : numSteps F₁ = 1 := by
  simp [numSteps, HornerChain.degreeBounds, F₁, degreeOf_X_sub_C]

-- Its only zero, `1/4`, lies in the open simplex.
private theorem hZ₁ (a : Fin 1 → ℝ) (ha : ∀ j, eval a (F₁ j) = 0) :
    (∀ i, 0 < a i) ∧ ∑ i, a i < 1 := by
  have h := ha 0
  simp only [F₁, Matrix.cons_val_fin_one, map_sub, eval_X, eval_C] at h
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    linarith

-- Its only step is final, so the second player has no strategy besides the slack one.
private theorem isEmpty_inter : IsEmpty (Inter F₁) := by
  rw [← Fintype.card_eq_zero_iff, card_inter F₁ hF₁, numSteps_F₁]

private theorem card_sysStep_F₁ : Fintype.card (SysStep F₁) = 1 := by
  rw [card_sysStep, numSteps_F₁]

-- Any rescaling constants are admissible, as there is no intermediate step.
private theorem hadm₁ (sc δ : Inter F₁ → ℝ) (a : Fin 1 → ℝ) (_ : ∀ j, eval a (F₁ j) = 0) :
    (∀ t, 0 < (sysVal F₁ a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F₁ a t.1 - δ t) / sc t < 1 := by
  have := isEmpty_inter
  exact ⟨fun t => isEmptyElim t, by simp⟩

-- The weights of a profile, with the first player's weight `w` on its variable.
private noncomputable def x₁ (w : ℝ) : ∀ p, Act F₁ p → ℝ
  | .alice, a =>
    match (a : Option (Fin 1)) with
    | none => 1 - w
    | some _ => w
  | .bob, _ => 1
  | .critter, _ => 1 / 2

example (sc δ : Inter F₁ → ℝ) (hsc : ∀ t, sc t ≠ 0) :
    ∃ σ : ∀ p, StdSimplex ℝ (Act F₁ p), (∀ p u, (σ p).weights u = x₁ (1 / 4) p u) ∧
      IsTotallyMixedNash (hornerChainGame F₁ sc δ) σ := by
  have := isEmpty_inter
  refine (exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₁ hZ₁ hsc (hadm₁ sc δ) _).2
    ⟨fun j => ?_, ?_, fun t => isEmptyElim t, ?_, fun s _ => ?_, fun s _ => ?_, ?_, ?_⟩
  · fin_cases j
    simp [x₁, F₁]
  · simp [x₁]
  · simp [x₁]
  · simp only [x₁, numSteps_F₁]
    norm_num
  · simp only [x₁]
    norm_num
  · simp only [x₁]
    norm_num
  · simp only [x₁, Finset.sum_const, Finset.card_univ, card_sysStep_F₁]
    norm_num

example (sc δ : Inter F₁ → ℝ) (hsc : ∀ t, sc t ≠ 0) :
    ¬∃ σ : ∀ p, StdSimplex ℝ (Act F₁ p), (∀ p u, (σ p).weights u = x₁ (1 / 2) p u) ∧
      IsTotallyMixedNash (hornerChainGame F₁ sc δ) σ := by
  rw [exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₁ hZ₁ hsc (hadm₁ sc δ)]
  rintro ⟨hF, -⟩
  have h := hF 0
  simp [x₁, F₁] at h
  norm_num at h

/-! ### An intermediate step -/

private noncomputable def F₃ : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![(X 0 - C (1 / 4)) * (X 0 - C (1 / 3))]

private theorem hF₃ : ∀ j, ∀ c : ℝ, F₃ j ≠ C c := by
  intro j c h
  fin_cases j
  have h0 := congrArg (eval fun _ => (0 : ℝ)) h
  have h1 := congrArg (eval fun _ => (1 / 4 : ℝ)) h
  simp only [F₃, Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one, map_mul, map_sub, eval_X,
    eval_C] at h0 h1
  linarith

private theorem degreeOf_F₃ : (F₃ 0).degreeOf 0 = 2 := by
  rw [← natDegree_finSuccEquiv]
  simp only [F₃, Matrix.cons_val_fin_one, map_mul, map_sub, finSuccEquiv_X_zero, finSuccEquiv_C']
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

private theorem numSteps_F₃ : numSteps F₃ = 2 := by
  simp [numSteps, HornerChain.degreeBounds, degreeOf_F₃]

-- The chain of `F₃` has one intermediate step.
example : Fintype.card (Inter F₃) = 1 := by
  rw [card_inter F₃ hF₃, numSteps_F₃]

private theorem nonempty_inter_F₃ : Nonempty (Inter F₃) := by
  rw [← Fintype.card_pos_iff, card_inter F₃ hF₃, numSteps_F₃]
  norm_num

-- Its zeros, `1/4` and `1/3`, lie in the open simplex.
private theorem hZ₃ (a : Fin 1 → ℝ) (ha : ∀ j, eval a (F₃ j) = 0) :
    (∀ i, 0 < a i) ∧ ∑ i, a i < 1 := by
  have h := ha 0
  simp only [F₃, Matrix.cons_val_fin_one, map_mul, map_sub, eval_X, eval_C] at h
  have h' : a 0 = 1 / 4 ∨ a 0 = 1 / 3 := by
    rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; linarith
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    rcases h' with h' | h' <;> simp only [Fin.zero_eta, Fin.isValue, h'] <;> norm_num
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rcases h' with h' | h' <;> rw [h'] <;> norm_num

-- The profile with the first player's weight `1/4`, the second player's weight on each
-- intermediate step its rescaled Horner value plus `ε`, and the third player's weights `1/3`.
private noncomputable def x₃ (sc δ : Inter F₃ → ℝ) (ε : ℝ) : ∀ p, Act F₃ p → ℝ
  | .alice, a =>
    match (a : Option (Fin 1)) with
    | none => 3 / 4
    | some _ => 1 / 4
  | .bob, a =>
    match (a : Option (Inter F₃)) with
    | none => 1 - ∑ t, ((sysVal F₃ (fun _ => 1 / 4) t.1 - δ t) / sc t + ε)
    | some t => (sysVal F₃ (fun _ => 1 / 4) t.1 - δ t) / sc t + ε
  | .critter, _ => 1 / 3

private theorem eval_F₃ : eval (fun _ : Fin 1 => (1 / 4 : ℝ)) (F₃ 0) = 0 := by
  simp [F₃]

example : ∃ sc δ : Inter F₃ → ℝ, (∀ t, sc t ≠ 0) ∧
    ∃ σ : ∀ p, StdSimplex ℝ (Act F₃ p), (∀ p u, (σ p).weights u = x₃ sc δ 0 p u) ∧
      IsTotallyMixedNash (hornerChainGame F₃ sc δ) σ := by
  obtain ⟨sc, δ, hsc, hadm⟩ := exists_admissible F₃ hZ₃
  refine ⟨sc, δ, hsc, (exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₃ hZ₃ hsc hadm _).2
    ⟨fun j => ?_, ?_, fun t => ?_, ?_, fun s _ => ?_, fun s _ => ?_, ?_, ?_⟩⟩
  · fin_cases j
    exact eval_F₃
  · simp only [x₃, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  · simp only [x₃, add_zero]
  · simp only [x₃, add_zero]
  · simp only [x₃, numSteps_F₃]
    norm_num
  · simp only [x₃]
    norm_num
  · simp only [x₃]
    norm_num
  · simp only [x₃, Finset.sum_const, Finset.card_univ, card_sysStep, numSteps_F₃]
    norm_num

example (sc δ : Inter F₃ → ℝ) (hsc : ∀ t, sc t ≠ 0)
    (hadm : ∀ a : Fin 1 → ℝ, (∀ j, eval a (F₃ j) = 0) →
      (∀ t, 0 < (sysVal F₃ a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F₃ a t.1 - δ t) / sc t < 1) :
    ¬∃ σ : ∀ p, StdSimplex ℝ (Act F₃ p), (∀ p u, (σ p).weights u = x₃ sc δ (1 / 100) p u) ∧
      IsTotallyMixedNash (hornerChainGame F₃ sc δ) σ := by
  rw [exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₃ hZ₃ hsc hadm]
  rintro ⟨-, -, hB, -⟩
  obtain ⟨t⟩ := nonempty_inter_F₃
  have := hB t
  simp only [x₃] at this
  norm_num at this

/-! ### A common zero outside the open simplex -/

private noncomputable def F₆ : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![(X 0 - C (1 / 2)) * (X 0 - C 2)]

private theorem hF₆ : ∀ j, ∀ c : ℝ, F₆ j ≠ C c := by
  intro j c h
  fin_cases j
  have h0 := congrArg (eval fun _ => (0 : ℝ)) h
  have h1 := congrArg (eval fun _ => (1 / 2 : ℝ)) h
  simp only [F₆, Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one, map_mul, map_sub, eval_X,
    eval_C] at h0 h1
  linarith

private theorem degreeOf_F₆ : (F₆ 0).degreeOf 0 = 2 := by
  rw [← natDegree_finSuccEquiv]
  simp only [F₆, Matrix.cons_val_fin_one, map_mul, map_sub, finSuccEquiv_X_zero, finSuccEquiv_C']
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

private theorem numSteps_F₆ : numSteps F₆ = 2 := by
  simp [numSteps, HornerChain.degreeBounds, degreeOf_F₆]

-- The zero `2` lies outside the open simplex, so the documented characterization does not apply.
example : ¬∀ a : Fin 1 → ℝ, (∀ j, eval a (F₆ j) = 0) → (∀ i, 0 < a i) ∧ ∑ i, a i < 1 := by
  intro h
  have h2 := (h (fun _ => 2) fun j => by fin_cases j; simp [F₆]).2
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at h2
  norm_num at h2

-- The profile with the first player's weight `1/2`, the second player's weight on each
-- intermediate step its rescaled Horner value, and the third player's weights `1/3`.
private noncomputable def x₆ (sc δ : Inter F₆ → ℝ) : ∀ p, Act F₆ p → ℝ
  | .alice, _ => 1 / 2
  | .bob, a =>
    match (a : Option (Inter F₆)) with
    | none => 1 - ∑ t, (sysVal F₆ (fun _ => 1 / 2) t.1 - δ t) / sc t
    | some t => (sysVal F₆ (fun _ => 1 / 2) t.1 - δ t) / sc t
  | .critter, _ => 1 / 3

example : ∃ sc δ : Inter F₆ → ℝ, (∀ t, sc t ≠ 0) ∧
    ∃ σ : ∀ p, StdSimplex ℝ (Act F₆ p), (∀ p u, (σ p).weights u = x₆ sc δ p u) ∧
      IsTotallyMixedNash (hornerChainGame F₆ sc δ) σ := by
  obtain ⟨sc, δ, hsc, hadm⟩ := exists_admissible_simplex F₆
  refine ⟨sc, δ, hsc,
    (exists_isTotallyMixedNash_hornerChainGame_iff_simplex sc δ hF₆ hsc hadm _).2
    ⟨fun j => ?_, fun i => ?_, ?_, ?_, fun t => ?_, ?_, fun s _ => ?_, fun s _ => ?_, ?_, ?_⟩⟩
  · fin_cases j
    simp [F₆, x₆]
  · simp only [x₆]
    norm_num
  · simp only [x₆, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  · simp only [x₆, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  · simp only [x₆]
  · simp only [x₆]
  · simp only [x₆, numSteps_F₆]
    norm_num
  · simp only [x₆]
    norm_num
  · simp only [x₆]
    norm_num
  · simp only [x₆, Finset.sum_const, Finset.card_univ, card_sysStep, numSteps_F₆]
    norm_num

/-! ### A free weight -/

private noncomputable def F₄ : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (1 / 2), C 2 * X 0 - C 1]

private theorem degreeOf_F₄ (j : Fin 2) : (F₄ j).degreeOf 0 = 1 := by
  fin_cases j
  · exact degreeOf_X_sub_C _
  · rw [← natDegree_finSuccEquiv]
    simp only [F₄, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
      map_sub, finSuccEquiv_X_zero, finSuccEquiv_C']
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X]
    simp

private theorem hF₄ : ∀ j, ∀ c : ℝ, F₄ j ≠ C c := by
  intro j c h
  have := degreeOf_F₄ j
  rw [h, degreeOf_C] at this
  exact absurd this (by norm_num)

private theorem numSteps_F₄ : numSteps F₄ = 2 := by
  simp [numSteps, HornerChain.degreeBounds, degreeOf_F₄]

private theorem isEmpty_inter_F₄ : IsEmpty (Inter F₄) := by
  rw [← Fintype.card_eq_zero_iff, card_inter F₄ hF₄, numSteps_F₄]

-- The common zero `1/2` lies in the open simplex.
private theorem hZ₄ (a : Fin 1 → ℝ) (ha : ∀ j, eval a (F₄ j) = 0) :
    (∀ i, 0 < a i) ∧ ∑ i, a i < 1 := by
  have h := ha 0
  simp only [F₄, Matrix.cons_val_zero, map_sub, eval_X, eval_C] at h
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    linarith

private theorem hadm₄ (sc δ : Inter F₄ → ℝ) (a : Fin 1 → ℝ) (_ : ∀ j, eval a (F₄ j) = 0) :
    (∀ t, 0 < (sysVal F₄ a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F₄ a t.1 - δ t) / sc t < 1 := by
  have := isEmpty_inter_F₄
  exact ⟨fun t => isEmptyElim t, by simp⟩

-- One step is free and one is pinned.
private theorem card_free_F₄ : (Finset.univ.filter (IsFree F₄)).card = 1 := by
  rw [← Fintype.card_subtype, card_isFree F₄ hF₄]

private theorem card_not_free_F₄ : (Finset.univ.filter fun s => ¬IsFree F₄ s).card = 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (IsFree F₄)
  rw [card_free_F₄, Finset.card_univ, card_sysStep, numSteps_F₄] at h
  omega

-- The profile with the first player's weight `1/2`, the third player's free weight `w` and its
-- pinned weight `1/3`.
private noncomputable def x₄ (w : ℝ) : ∀ p, Act F₄ p → ℝ
  | .alice, a =>
    match (a : Option (Fin 1)) with
    | none => 1 / 2
    | some _ => 1 / 2
  | .bob, _ => 1
  | .critter, a =>
    match (a : Option (SysStep F₄)) with
    | none => 2 / 3 - w
    | some s => if IsFree F₄ s then w else 1 / 3

example (sc δ : Inter F₄ → ℝ) (hsc : ∀ t, sc t ≠ 0) (w : ℝ) (hw : 0 < w) (hw' : w < 2 / 3) :
    ∃ σ : ∀ p, StdSimplex ℝ (Act F₄ p), (∀ p u, (σ p).weights u = x₄ w p u) ∧
      IsTotallyMixedNash (hornerChainGame F₄ sc δ) σ := by
  have := isEmpty_inter_F₄
  refine (exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₄ hZ₄ hsc (hadm₄ sc δ) _).2
    ⟨fun j => ?_, ?_, fun t => isEmptyElim t, ?_, fun s hs => ?_, fun s hs => ?_, ?_, ?_⟩
  · fin_cases j
    · simp [x₄, F₄]
    · simp [x₄, F₄]
  · simp only [x₄, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  · simp [x₄]
  · simp only [x₄, hs, ↓reduceIte, numSteps_F₄]
    norm_num
  · simp only [x₄, hs, ↓reduceIte]
    exact hw
  · simp only [x₄]
    linarith
  · simp only [x₄]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_free_F₄, card_not_free_F₄]
    ring

/-! ### Two variables -/

private noncomputable def F₅ : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 - C (1 / 4), X 1 - C (1 / 3)]

private theorem finSuccEquiv_C₁ (r : ℝ) : finSuccEquiv ℝ 1 (C r) = Polynomial.C (C r) := by
  simp [finSuccEquiv_apply]

private theorem degreeOf_X_sub_C₂ (i j : Fin 2) (c : ℝ) :
    (X i - C c : MvPolynomial (Fin 2) ℝ).degreeOf j = if j = i then 1 else 0 := by
  apply le_antisymm
  · refine (degreeOf_sub_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_C]
    split_ifs <;> simp
  · split_ifs with h
    · subst h
      have hm : Finsupp.single j 1 ∈ (X j - C c : MvPolynomial (Fin 2) ℝ).support := by
        have h0 : Finsupp.single j 1 ≠ (0 : Fin 2 →₀ ℕ) :=
          Finsupp.single_ne_zero.2 one_ne_zero
        rw [mem_support_iff, AddMonoidAlgebra.coeff_sub]
        change (X j : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single j 1) -
          (C c : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single j 1) ≠ 0
        rw [coeff_X_same, coeff_C_of_ne_zero h0, sub_zero]
        exact one_ne_zero
      simpa using monomial_le_degreeOf j hm
    · exact Nat.zero_le _

private theorem degreeOf_F₅ (j i : Fin 2) : (F₅ j).degreeOf i = if i = j then 1 else 0 := by
  fin_cases j <;> exact degreeOf_X_sub_C₂ _ _ _

private theorem hF₅ : ∀ j, ∀ c : ℝ, F₅ j ≠ C c := by
  intro j c h
  have := degreeOf_F₅ j j
  rw [h, degreeOf_C] at this
  simp at this

private theorem numSteps_F₅ : numSteps F₅ = 2 := by
  simp [numSteps, HornerChain.degreeBounds, degreeOf_F₅, Fin.prod_univ_two, Fin.sum_univ_two]

private theorem isEmpty_inter_F₅ : IsEmpty (Inter F₅) := by
  rw [← Fintype.card_eq_zero_iff, card_inter F₅ hF₅, numSteps_F₅]

private theorem eval_F₅ (a : Fin 2 → ℝ) (j : Fin 2) :
    eval a (F₅ j) = a j - if j = 0 then 1 / 4 else 1 / 3 := by
  fin_cases j <;> simp [F₅]

-- The common zero `(1/4, 1/3)` lies in the open simplex.
private theorem hZ₅ (a : Fin 2 → ℝ) (ha : ∀ j, eval a (F₅ j) = 0) :
    (∀ i, 0 < a i) ∧ ∑ i, a i < 1 := by
  have h0 := ha 0
  have h1 := ha 1
  rw [eval_F₅] at h0 h1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
  · rw [Fin.sum_univ_two]
    linarith

private theorem hadm₅ (sc δ : Inter F₅ → ℝ) (a : Fin 2 → ℝ) (_ : ∀ j, eval a (F₅ j) = 0) :
    (∀ t, 0 < (sysVal F₅ a t.1 - δ t) / sc t) ∧ ∑ t, (sysVal F₅ a t.1 - δ t) / sc t < 1 := by
  have := isEmpty_inter_F₅
  exact ⟨fun t => isEmptyElim t, by simp⟩

-- No step is free: there are as many equations as variables.
private theorem not_isFree_F₅ (s : SysStep F₅) : ¬IsFree F₅ s := fun h => by
  have := h.2
  have := s.1.isLt
  omega

-- The profile with the first player's weights `(u, 1/3)` and the third player's weights `1/3`.
private noncomputable def x₅ (u : ℝ) : ∀ p, Act F₅ p → ℝ
  | .alice, a =>
    match (a : Option (Fin 2)) with
    | none => 2 / 3 - u
    | some i => if i = 0 then u else 1 / 3
  | .bob, _ => 1
  | .critter, _ => 1 / 3

example (sc δ : Inter F₅ → ℝ) (hsc : ∀ t, sc t ≠ 0) :
    ∃ σ : ∀ p, StdSimplex ℝ (Act F₅ p), (∀ p u, (σ p).weights u = x₅ (1 / 4) p u) ∧
      IsTotallyMixedNash (hornerChainGame F₅ sc δ) σ := by
  have := isEmpty_inter_F₅
  refine (exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₅ hZ₅ hsc (hadm₅ sc δ) _).2
    ⟨fun j => ?_, ?_, fun t => isEmptyElim t, ?_, fun s _ => ?_, fun s hs => absurd hs
      (not_isFree_F₅ s), ?_, ?_⟩
  · rw [eval_F₅]
    fin_cases j <;> simp [x₅]
  · simp only [x₅, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  · simp [x₅]
  · simp only [x₅, numSteps_F₅]
    norm_num
  · simp only [x₅]
    norm_num
  · simp only [x₅, Finset.sum_const, Finset.card_univ, card_sysStep, numSteps_F₅]
    norm_num

example (sc δ : Inter F₅ → ℝ) (hsc : ∀ t, sc t ≠ 0) :
    ¬∃ σ : ∀ p, StdSimplex ℝ (Act F₅ p), (∀ p u, (σ p).weights u = x₅ (1 / 2) p u) ∧
      IsTotallyMixedNash (hornerChainGame F₅ sc δ) σ := by
  rw [exists_isTotallyMixedNash_hornerChainGame_iff sc δ hF₅ hZ₅ hsc (hadm₅ sc δ)]
  rintro ⟨hF, -⟩
  have h := hF 0
  rw [eval_F₅] at h
  simp [x₅] at h
  norm_num at h

end MathlibExtTest.GameTheory.HornerChainGame
