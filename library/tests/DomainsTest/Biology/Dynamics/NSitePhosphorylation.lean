/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NSitePhosphorylation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Tests for the n-site phosphorylation network -/

open Domains.Biology.Dynamics nSitePhosphorylation
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

variable {n : ℕ}

-- The numbering of the complexes.
private theorem complex_SE (i : Fin (n + 1)) (h : i.val < 4 * n + 2) :
    complex ⟨i, h⟩ = Pi.single (S i) 1 + Pi.single (E n) 1 := by
  rw [complex, dite_eq_left i.isLt]

private theorem complex_ES (i : Fin n) (h : n + 1 + i.val < 4 * n + 2) :
    complex ⟨n + 1 + i, h⟩ = Pi.single (ES i) 1 := by
  rw [complex, dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
  congr 2
  ext
  simp

private theorem complex_SF (i : Fin (n + 1)) (h : 2 * n + 1 + i.val < 4 * n + 2) :
    complex ⟨2 * n + 1 + i, h⟩ = Pi.single (S i) 1 + Pi.single (F n) 1 := by
  rw [complex, dite_eq_right (by simp; omega), dite_eq_right (by simp; omega), dite_eq_left (by simp; omega)]
  congr 3
  ext
  simp

private theorem complex_FS (i : Fin n) (h : 3 * n + 2 + i.val < 4 * n + 2) :
    complex ⟨3 * n + 2 + i, h⟩ = Pi.single (FS i) 1 := by
  rw [complex, dite_eq_right (by simp; omega), dite_eq_right (by simp; omega),
    dite_eq_right (by simp)]
  congr 2
  ext
  simp

-- The state of `FutileCycleSteadyStates` in the numbering of the species.
private noncomputable def state (x : Fin (3 * n + 3) → ℝ) : State n where
  s i := x (S i)
  c i := x (ES i)
  d i := x (FS i)
  e := x (E n)
  f := x (F n)

private theorem monomial₁ (x : Fin (3 * n + 3) → ℝ) (a : Fin (3 * n + 3)) :
    ∏ s, x s ^ (Pi.single a 1 : Fin (3 * n + 3) → ℕ) s = x a := by
  simp [Pi.single_apply, pow_ite]

private theorem monomial₂ (x : Fin (3 * n + 3) → ℝ) (a b : Fin (3 * n + 3)) :
    ∏ s, x s ^ (Pi.single a 1 + Pi.single b 1 : Fin (3 * n + 3) → ℕ) s = x a * x b := by
  simp [pow_add, Finset.prod_mul_distrib, monomial₁]

-- The field is the sum of the contributions of the six reactions of each site.
private theorem field (κ) (x : Fin (3 * n + 3) → ℝ) (s : Fin (3 * n + 3)) :
    (nSitePhosphorylation (n := n) κ).2 x s = ∑ i : Fin n,
      ((κ.1.kon i * x (S i.castSucc) * x (E n) - κ.1.koff i * x (ES i)) *
          ((Pi.single (ES i) 1 : _ → ℝ) s - (Pi.single (S i.castSucc) 1 : _ → ℝ) s -
            (Pi.single (E n) 1 : _ → ℝ) s) +
        κ.1.kcat i * x (ES i) * ((Pi.single (S i.succ) 1 : _ → ℝ) s +
          (Pi.single (E n) 1 : _ → ℝ) s - (Pi.single (ES i) 1 : _ → ℝ) s) +
        (κ.1.lon i * x (S i.succ) * x (F n) - κ.1.loff i * x (FS i)) *
          ((Pi.single (FS i) 1 : _ → ℝ) s - (Pi.single (S i.succ) 1 : _ → ℝ) s -
            (Pi.single (F n) 1 : _ → ℝ) s) +
        κ.1.lcat i * x (FS i) * ((Pi.single (S i.castSucc) 1 : _ → ℝ) s +
          (Pi.single (F n) 1 : _ → ℝ) s - (Pi.single (FS i) 1 : _ → ℝ) s)) := by
  have cast (a : Fin (3 * n + 3)) : (((Pi.single a 1 : _ → ℕ) s : ℕ) : ℝ) =
      (Pi.single a 1 : _ → ℝ) s := by
    simp only [Pi.single_apply]
    split_ifs <;> simp
  rw [nSitePhosphorylation]
  dsimp only [ReactionNetwork.massActionField]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := complex_SE i.castSucc (by simp; omega)
  have h₂ := complex_SE i.succ (by simp; omega)
  have h₃ := complex_SF i.castSucc (by simp; omega)
  have h₄ : complex ⟨2 * n + 2 + i, by omega⟩ = Pi.single (S i.succ) 1 + Pi.single (F n) 1 :=
    (congrArg complex (Fin.ext (by simp; omega))).trans (complex_SF i.succ (by simp; omega))
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂ h₃
  simp only [Fin.sum_univ_six, network, source, target, rate, Matrix.cons_val, h₁, h₂, h₃, h₄,
    complex_ES, complex_FS, monomial₁, monomial₂]
  simp only [Pi.add_apply, Nat.cast_add, cast]
  ring

-- The numbers of the species are distinct.
private theorem species :
    (∀ k l : Fin (n + 1), S k = S l ↔ k = l) ∧ (∀ i j : Fin n, ES i = ES j ↔ i = j) ∧
      (∀ i j : Fin n, FS i = FS j ↔ i = j) ∧
      (∀ (k : Fin (n + 1)) (i : Fin n), S k ≠ ES i ∧ S k ≠ FS i ∧ ES i ≠ S k ∧ FS i ≠ S k) ∧
      (∀ k : Fin (n + 1), S k ≠ E n ∧ S k ≠ F n ∧ E n ≠ S k ∧ F n ≠ S k) ∧
      (∀ i j : Fin n, ES i ≠ FS j ∧ FS i ≠ ES j) ∧
      (∀ i : Fin n, ES i ≠ E n ∧ ES i ≠ F n ∧ FS i ≠ E n ∧ FS i ≠ F n ∧ E n ≠ ES i ∧ E n ≠ FS i ∧
        F n ≠ ES i ∧ F n ≠ FS i) ∧ E n ≠ F n ∧ F n ≠ E n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [S, ES, FS, E, F, Fin.ext_iff] <;> omega

-- The mass-action field is the vector field of the futile cycle in `FutileCycleSteadyStates`.
example (κ) (x : Fin (3 * n + 3) → ℝ) (k : Fin (n + 1)) :
    (nSitePhosphorylation (n := n) κ).2 x (S k) = (state x).ds κ.1 k := by
  rw [field, State.ds, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₁ : i.castSucc = k <;> by_cases h₂ : i.succ = k <;>
    simp [species, state, eq_comm (a := k), h₁, h₂] <;> ring

example (κ) (x : Fin (3 * n + 3) → ℝ) (j : Fin n) :
    (nSitePhosphorylation (n := n) κ).2 x (ES j) = (state x).dc κ.1 j := by
  rw [field, State.dc, Finset.sum_eq_single j]
  · simp [species, state]
    ring
  · intro i _ hi
    simp [species, Ne.symm hi]
  · simp

example (κ) (x : Fin (3 * n + 3) → ℝ) (j : Fin n) :
    (nSitePhosphorylation (n := n) κ).2 x (FS j) = (state x).dd κ.1 j := by
  rw [field, State.dd, Finset.sum_eq_single j]
  · simp [species, state]
    ring
  · intro i _ hi
    simp [species, Ne.symm hi]
  · simp

example (κ) (x : Fin (3 * n + 3) → ℝ) :
    (nSitePhosphorylation (n := n) κ).2 x (E n) = (state x).de κ.1 := by
  rw [field, State.de]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [species, state]
  ring

example (κ) (x : Fin (3 * n + 3) → ℝ) :
    (nSitePhosphorylation (n := n) κ).2 x (F n) = (state x).df κ.1 := by
  rw [field, State.df]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [species, state]
  ring

-- The complexes are distinct: there are six for one site and ten for two.
example : Function.Injective (complex (n := 1)) := by decide
example : Function.Injective (complex (n := 2)) := by decide
