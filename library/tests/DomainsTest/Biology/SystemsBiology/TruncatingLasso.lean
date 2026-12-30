/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TruncatingLasso
import Mathlib.Tactic.NormNum

/-! # Boundaries and run selection for the truncating lasso -/

open GeneRegulatoryNetwork GeneRegulatoryNetwork.IsTruncatingLassoEstimate
open Matrix Filter Cslib.MachineLearning.LeastSquares

-- The defining conditions are available without a private import.
example {n p T d : ℕ} {h : d < T} {X : Fin T → Matrix (Fin n) (Fin p) ℝ}
    {lam β M w pilot start order pick A ε cutoff lastLag}
    (hA : IsTruncatingLassoEstimate h X lam β M w pilot start order pick A ε cutoff lastLag) :
    0 < n :=
  (isTruncatingLassoEstimate_iff.mp hA).1

example {p T d : ℕ} (B : Fin d → Matrix (Fin p) (Fin p) ℝ) (t : Fin d) (M : ℝ) :
    factor (T := T) 0 M B t = 1 := by
  simp [factor, threshold]

-- One edge, into target 1 from regulator 0. At lag 2 the threshold is exactly one,
-- then two. Counting only the current target or using a weak inequality changes the result.
private def singleEdge : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
  Matrix.of fun i j => if t = 0 ∧ i = 1 ∧ j = 0 then 1 else 0

example : factor (T := 3) (1 / 4) 5 singleEdge 1 = 1 ∧
    factor (T := 3) (1 / 2) 5 singleEdge 1 = 5 := by
  have h : edges singleEdge 0 = {(1, 0)} := by
    ext ⟨i, j⟩
    simp [edges, singleEdge, Prod.mk.injEq]
  norm_num [factor, threshold, h]

-- Visiting the second lag first changes that lag alone.
example : step (by decide : 2 < 3) (n := 1) (p := 2) 0 1 0 2 0
    (fun _ => Equiv.swap 0 1) (fun _ _ _ _ _ => 1) 0 singleEdge =
    Function.update singleEdge 1 (Matrix.of fun _ _ => 1) := by
  simp [step, visit, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]

-- The first lag never takes the multiplier. The sole observation has predictor 2,
-- response 3 and coefficient 1, with weight 2 and tuning 3.
example : objective (by decide : 1 < 2) (n := 1) (p := 1)
    (fun t => Matrix.of fun _ _ => (t.val : ℝ) + 2) 3 (1 / 2) 5
    (fun _ => Matrix.of fun _ _ => 2) 0 0 (fun _ => 1) = 7 := by
  norm_num [objective, WeightedLasso.loss, design, response, mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_one, factor]

-- With one observation, one lag and zero data, the zero fit is an admissible pilot
-- for every positive pilot penalty, even with zero as the finite placeholder.
private theorem zeroPilot (lam₀ : ℝ) (hl : 0 < lam₀) :
    adaptive (by decide : 1 < 2) (n := 1) (p := 1) 0 0 lam₀ 0 := by
  refine ⟨hl, fun i => isMinOn_iff.mpr ?_, by simp⟩
  intro θ _
  have hd : design (by decide : 1 < 2) (n := 1) (p := 1) 0 = 0 := rfl
  simp [lasso, rss, hd, IsTruncatingLassoEstimate.row]
  exact mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)

-- Even a tie in the finite objective cannot introduce an edge outside the pilot support.
example {n p T d : ℕ} {h : d < T} {X : Fin T → Matrix (Fin n) (Fin p) ℝ}
    {lam β M w lam₀ P B t i C j}
    (ho : optimal h X lam β M w (some (lam₀, P)) B t i C) (hz : P t i j = 0) :
    C t i j = 0 :=
  ho.1 (lam₀, P) rfl j hz

-- With an empty pilot support the zero row competes only with itself, whatever the data.
example {n p T d : ℕ} {h : d < T} {X : Fin T → Matrix (Fin n) (Fin p) ℝ}
    {lam β M w lam₀ B t i} : optimal h X lam β M w (some (lam₀, 0)) B t i 0 := by
  refine ⟨by simp [feasible], isMinOn_iff.mpr ?_⟩
  intro x hx
  have hx0 : x = 0 := funext fun j => hx (lam₀, 0) rfl j rfl
  rw [hx0]
  exact le_rfl

-- At zero order even the initial state is unique.
example : IsTruncatingLassoEstimate (by decide : 0 < 1) (n := 1) (p := 1) 0 1 0 2 0 none 0
    (fun _ => 1) (fun _ _ _ _ => 0) 0 0 0 0 := by
  have he : path (by decide : 0 < 1) (n := 1) (p := 1) 0 1 0 2 0 0
      (fun _ => 1) (fun _ _ _ _ => 0) = fun _ => 0 := Subsingleton.elim _ _
  have hd : design (by decide : 0 < 1) (n := 1) (p := 1) 0 = 0 := rfl
  apply isTruncatingLassoEstimate_iff.mpr
  dsimp only
  rw [he]
  simp [model, hd, thresholdOrder, supportOrder]
  rfl

-- With a zero design, response and weights, every row is optimal. Keeping the old row
-- on ties makes every start yield itself, not an arbitrary stationary point.
private abbrev Coeff := Fin 1 → Matrix (Fin 1) (Fin 1) ℝ

private theorem stays (B : Coeff) :
    path (by decide : 1 < 2) (n := 1) 0 1 0 2 0 B (fun _ => 1)
      (fun C t i _ => C t i) = fun _ => B := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (by decide : 1 < 2) (n := 1) 0 1 0 2 0 (fun _ => 1)
      (fun C t i _ => C t i) k (path _ _ _ _ _ _ _ _ _ k) = B
    rw [ih]
    simp only [step, ↓reduceDIte, Nat.zero_lt_one]
    exact Function.update_eq_self _ B

-- The zero pilot also admits a complete run, with limit zero and no occupied lag.
example (lam₀ : ℝ) (hl : 0 < lam₀) :
    IsTruncatingLassoEstimate (by decide : 1 < 2) (n := 1) (p := 1) 0 1 0 2 0
      (some (lam₀, 0)) 0 (fun _ => 1) (fun C t i _ => C t i) 0 0 1 0 := by
  have hd : design (by decide : 1 < 2) (n := 1) (p := 1) 0 = 0 := rfl
  simp [isTruncatingLassoEstimate_iff, zeroPilot lam₀ hl, stays, optimal, feasible, isMinOn_iff,
    block, objective, WeightedLasso.loss, model, hd, response, thresholdOrder, supportOrder,
    edges, threshold]
  rfl

example (B : Coeff) :
    IsTruncatingLassoEstimate (by decide : 1 < 2) (n := 1) 0 1 0 2 0 none B
      (fun _ => 1) (fun C t i _ => C t i) B 0 1 (supportOrder B) := by
  have hd : design (by decide : 1 < 2) (n := 1) (p := 1) 0 = 0 := rfl
  have hl : (Finset.univ.filter fun t => ((edges B t).card : ℝ) < threshold (T := 2)
      (p := 1) 0 t) = ∅ := by ext; simp [threshold]
  simp only [IsTruncatingLassoEstimate, thresholdOrder, hl]
  simp [stays, optimal, feasible, isMinOn_iff, block, objective, WeightedLasso.loss, model, hd,
    response]
  rfl

example (B C : Coeff) (a b : ℕ) (e : Fin 1 → Fin 1 → ℝ)
    (h : IsTruncatingLassoEstimate (by decide : 1 < 2) (n := 1) 0 1 0 2 0 none B
      (fun _ => 1) (fun D t i _ => D t i) C e a b) : C = B := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ht, _⟩ := isTruncatingLassoEstimate_iff.mp h
  rw [stays] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds
