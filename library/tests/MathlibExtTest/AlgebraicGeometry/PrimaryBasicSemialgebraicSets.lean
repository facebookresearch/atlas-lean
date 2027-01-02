/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PrimaryBasicSemialgebraicSets
import MathlibExt.AlgebraicGeometry.SemialgebraicSets

/-! # Integer presentations and real polynomial sign conditions -/

open PrimaryData MvPolynomial TauCeti

/-- A single system can impose three different conditions on separate coordinates. -/
example : locus (fun _ : Fin 1 => (X 0 : P 3)) (fun _ : Fin 1 => X 1) (fun _ : Fin 1 => X 2) =
    {x : E 3 | x 0 = 0 ∧ x 1 < 0 ∧ x 2 ≤ 0} := by
  ext x
  simp [locus, evaluate]

/-- The weak condition `p ≤ 0` is redundant in the presence of `p < 0`, so this locus
is primary even though its displayed presentation has a weak inequality. -/
example {n : ℕ} (hn : 1 ≤ n) (p : P n) :
    primary hn (locus Fin.elim0 (fun _ : Fin 1 => p) (fun _ : Fin 1 => p)) := by
  refine ((rules hn).2.1 _).mpr ⟨0, 1, Fin.elim0, fun _ => p, ?_⟩
  intro x
  simp [locus, and_iff_left_of_imp (fun h : evaluate x p < 0 => h.le)]

/-- Extending coefficients to the reals before evaluation gives the same value. -/
example {n : ℕ} (x : E n) (p : P n) :
    evaluate x p = eval x (MvPolynomial.map (Int.castRingHom ℝ) p) :=
  eval₂_eq_eval_map _ _ _

/-- Every basic integer presentation is semialgebraic in the real Boolean-algebra sense. -/
example {n : ℕ} (hn : 1 ≤ n) {S : Set (E n)} (hS : basic hn S) : IsSemialgebraic S := by
  obtain ⟨r, s, t, f, g, h, rfl⟩ := hS
  let lift := MvPolynomial.map (σ := Fin n) (Int.castRingHom ℝ)
  have hf := IsSemialgebraic.iInter fun i => isSemialgebraic_eval_eq_zero (lift (f i))
  have hg := IsSemialgebraic.iInter fun i => isSemialgebraic_eval_neg (lift (g i))
  have hh := IsSemialgebraic.iInter fun i => isSemialgebraic_eval_nonpos (lift (h i))
  convert hf.inter (hg.inter hh) using 1
  ext x
  simp [locus, evaluate, lift]
