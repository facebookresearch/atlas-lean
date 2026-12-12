/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StratifiedEnsembleBrier
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : Fin 2 → ℝ) (inc : Monotone u) (hu : ∀ i,u i∈Set.Icc (0:ℝ) 1) :
    let p : Fin 2 → ℝ := ![1/4,2/3]
    let R := fun v : Fin 2 → ℝ => ∑ i,phaseCountLoss (2*v i) (2*p i)
    (∀ v,Monotone v ∧ (∀ i,v i∈Set.Icc (0:ℝ) 1) → R u≤R v) ↔ u 0≤1/2 ∧ u 1=1/2 := by
  intro p R; have mono : Monotone p := by intro i j ij; fin_cases i <;> fin_cases j <;> norm_num [p] at *
  have z := (stratified_ensemble_brier 2 (by decide) (fun _ => 1) p (by simp) mono
    (by intro i; fin_cases i <;> constructor <;> norm_num [p])).2.2 u ⟨inc,hu⟩
  simp only [Nat.cast_ofNat,one_mul] at z; rw [show (∀ v,Monotone v ∧
    (∀ i,v i∈Set.Icc (0:ℝ) 1) → R u≤R v) ↔ _ from z]
  constructor
  · intro h; have a := h 0; have b := h 1; norm_num [p,Set.mem_Icc] at a b
    constructor <;> linarith only [a.2,b]
  · rintro ⟨a,b⟩ i; fin_cases i <;> norm_num [p,Set.mem_Icc,b]
    constructor <;> linarith [(hu 0).1]
