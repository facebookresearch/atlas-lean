/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AntipodalWalsh

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube

-- A two-valued character on three coordinates has no even Fourier modes.
example {n : ℕ} (i j k : Fin n) (S : Finset (Fin n)) (he : Even S.card) :
    boolFourierCoeff n (fun x => cubeVal (x i) * cubeVal (x j) * cubeVal (x k)) S = 0 := by
  apply ((antipodal_iff_odd_support _).1 ?_) S he
  intro x
  have flip (b : Bool) : cubeVal (!b) = -cubeVal b := by cases b <;> simp
  dsimp only
  simp [flip]

-- Without the sign-change hypothesis, even the constant coefficient need not vanish.
example {n : ℕ} : boolFourierCoeff n (fun _ => (2 : ℝ)) ∅ ≠ 0 := by simp

-- Dimension zero includes the empty even mode; an antipodal real function there vanishes.
example (f : BoolCube 0 → ℝ) (h : ∀ S, Even S.card → boolFourierCoeff 0 f S = 0)
    (x : BoolCube 0) : f x = 0 := by
  have eq := (antipodal_iff_odd_support f).2 h x
  have same : (fun i => !(x i)) = x := funext fun i => i.elim0
  rw [same] at eq
  linarith
