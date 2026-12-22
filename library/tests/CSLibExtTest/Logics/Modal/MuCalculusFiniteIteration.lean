/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusFiniteIteration

/-!
# Tests for finite-model fixpoint iteration in the modal μ-calculus

Checks boundary cases (one-world reflexive and deadlock models, empty atom type, abstract
`[Finite W]` without `Fintype`), a three-world chain showing that step `n = Nat.card World` is
needed and sufficient for both `μ` and `ν`, and a formula with a free variable.
-/

open Cslib.Modal
open Cslib.Modal.MuCalculus

/-- One-world reflexive model over an empty atom type. -/
private def oneWorldRefl : KripkeModel (Fin 1) Empty :=
  ⟨⟨0⟩, fun _ _ => True, fun _ a => a.elim⟩

/-- One-world deadlock model over an empty atom type. -/
private def oneWorldDeadlock : KripkeModel (Fin 1) Empty :=
  ⟨⟨0⟩, fun _ _ => False, fun _ a => a.elim⟩

/-- Three-world chain `0 → 1 → 2` with the unique atom true only at `2`. -/
private def chain3Reach : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, fun w v => (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 2), fun w _ => w = 2⟩

/-- Three-world chain `0 → 1 → 2` with the unique atom false only at `2`. -/
private def chain3Safe : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, fun w v => (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 2), fun w _ => w ≠ 2⟩

-- One-world reflexive model, empty atom type: `μ X. ◇ X` is empty and `ν X. ◇ X` is all worlds.
example (env : ℕ → Fin 1 → Prop) :
    sat oneWorldRefl env (.mu (.dia (.var 0))) = ⊥ ∧
      sat oneWorldRefl env (.nu (.dia (.var 0))) = ⊤ := by
  have h := sat_mu_and_nu_eq_iterate oneWorldRefl env (.dia (.var 0))
  have hcard : Nat.card (Fin 1) = 1 := by simp
  rw [hcard] at h
  constructor
  · rw [h.1]
    funext w
    apply propext
    simp only [iSup_apply, iSup_Prop_eq, Pi.bot_apply, Prop.bot_eq_false, iff_false, not_exists]
    intro k hk
    match k with
    | 0 => simp
    | 1 =>
      rintro ⟨_, _, hv⟩
      exact hv
    | k + 2 => omega
  · rw [h.2]
    funext w
    apply propext
    simp only [iInf_apply, iInf_Prop_eq, Pi.top_apply, Prop.top_eq_true, iff_true]
    intro k hk
    match k with
    | 0 => simp
    | 1 => exact ⟨w, trivial, trivial⟩
    | k + 2 => omega

-- One-world deadlock model, empty atom type: `μ X. □ X` is all worlds (reached at `k = 1`) and
-- `ν X. ◇ X` is empty (reached at `k = 1`).
example (env : ℕ → Fin 1 → Prop) :
    sat oneWorldDeadlock env (.mu (.box (.var 0))) = ⊤ ∧
      sat oneWorldDeadlock env (.nu (.dia (.var 0))) = ⊥ := by
  have hbox := (sat_mu_and_nu_eq_iterate oneWorldDeadlock env (.box (.var 0))).1
  have hdia := (sat_mu_and_nu_eq_iterate oneWorldDeadlock env (.dia (.var 0))).2
  have hcard : Nat.card (Fin 1) = 1 := by simp
  rw [hcard] at hbox hdia
  constructor
  · rw [hbox]
    funext w
    apply propext
    simp only [iSup_apply, iSup_Prop_eq, Pi.top_apply, Prop.top_eq_true, iff_true]
    refine ⟨1, le_rfl, ?_⟩
    simp [muOp, oneWorldDeadlock]
  · rw [hdia]
    funext w
    apply propext
    simp only [iInf_apply, iInf_Prop_eq, Pi.bot_apply, Prop.bot_eq_false, iff_false, not_forall]
    refine ⟨1, le_rfl, ?_⟩
    simp [muOp, oneWorldDeadlock]

-- Three-world chain: `EF ()` holds at world `0` by step `k = 3 = Nat.card (Fin 3)`, while step
-- `k = 2` does not yet contain `0`.
example (env : ℕ → Fin 3 → Prop) :
    sat chain3Reach env (EF ()) 0 ∧
      ¬ ((muOp chain3Reach env (.or (.atom ()) (.dia (.var 0))))^[2] ⊥) 0 := by
  have h := (sat_mu_and_nu_eq_iterate chain3Reach env (.or (.atom ()) (.dia (.var 0)))).1
  have hcard : Nat.card (Fin 3) = 3 := by simp
  rw [hcard] at h
  constructor
  · change sat chain3Reach env (.mu (.or (.atom ()) (.dia (.var 0)))) 0
    rw [h]
    simp only [iSup_apply, iSup_Prop_eq]
    refine ⟨3, le_rfl, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
      sat_or, sat_atom, sat_dia, sat_var, extendEnv_zero, Pi.bot_apply, Prop.bot_eq_false,
      chain3Reach]
    exact Or.inr ⟨1, Or.inl ⟨trivial, rfl⟩, Or.inr ⟨2, Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
      sat_or, sat_atom, sat_dia, sat_var, extendEnv_zero, Pi.bot_apply, Prop.bot_eq_false,
      chain3Reach]
    rintro (h0 | ⟨v, (⟨_, rfl⟩ | ⟨h0, _⟩), h1 | ⟨u, _, hu⟩⟩)
    · exact (by decide : ¬ (0 : Fin 3) = 2) h0
    · exact (by decide : ¬ (1 : Fin 3) = 2) h1
    · exact hu
    · exact (by decide : ¬ (0 : Fin 3) = 1) h0
    · exact (by decide : ¬ (0 : Fin 3) = 1) h0

-- Three-world chain: `AG ()` fails at world `0` by step `k = 3 = Nat.card (Fin 3)`, while step
-- `k = 2` still contains `0`.
example (env : ℕ → Fin 3 → Prop) :
    ¬ sat chain3Safe env (AG ()) 0 ∧
      ((muOp chain3Safe env (.and (.atom ()) (.box (.var 0))))^[2] ⊤) 0 := by
  have h := (sat_mu_and_nu_eq_iterate chain3Safe env (.and (.atom ()) (.box (.var 0)))).2
  have hcard : Nat.card (Fin 3) = 3 := by simp
  rw [hcard] at h
  constructor
  · change ¬ sat chain3Safe env (.nu (.and (.atom ()) (.box (.var 0)))) 0
    rw [h]
    simp only [iInf_apply, iInf_Prop_eq, not_forall]
    refine ⟨3, le_rfl, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
      sat_and, sat_atom, sat_box, sat_var, extendEnv_zero, Pi.top_apply, Prop.top_eq_true,
      chain3Safe]
    intro h0
    exact (h0.2 1 (Or.inl ⟨trivial, rfl⟩)).2 2 (Or.inr ⟨rfl, rfl⟩) |>.1 rfl
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
      sat_and, sat_atom, sat_box, sat_var, extendEnv_zero, Pi.top_apply, Prop.top_eq_true,
      chain3Safe]
    refine ⟨by decide, fun v hv => ?_⟩
    rcases hv with ⟨_, rfl⟩ | ⟨h0, _⟩
    · exact ⟨by decide, fun _ _ => trivial⟩
    · exact False.elim ((by decide : ¬ (0 : Fin 3) = 1) h0)

-- Non-constant environment with a free variable inside a binder (`μ X. Y ∨ ◇ X`).
example :
    sat chain3Reach (fun n w => n = 0 ∧ w = 2) (.mu (.or (.var 1) (.dia (.var 0)))) 0 := by
  have h := (sat_mu_and_nu_eq_iterate chain3Reach (fun n w => n = 0 ∧ w = 2)
    (.or (.var 1) (.dia (.var 0)))).1
  have hcard : Nat.card (Fin 3) = 3 := by simp
  rw [hcard] at h
  rw [h]
  simp only [iSup_apply, iSup_Prop_eq]
  refine ⟨3, le_rfl, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
    sat_or, sat_var, sat_dia, extendEnv_zero, extendEnv_succ, Pi.bot_apply, Prop.bot_eq_false,
    chain3Reach]
  exact Or.inr ⟨1, Or.inl ⟨trivial, rfl⟩, Or.inr ⟨2, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨trivial, rfl⟩⟩⟩

-- Nested alternating fixpoint `μ X. ν Y. X` on the one-world reflexive model is empty.
example (env : ℕ → Fin 1 → Prop) :
    sat oneWorldRefl env (.mu (.nu (.var 1))) = ⊥ := by
  have h := (sat_mu_and_nu_eq_iterate oneWorldRefl env (.nu (.var 1))).1
  have hcard : Nat.card (Fin 1) = 1 := by simp
  rw [hcard] at h
  rw [h]
  funext w
  apply propext
  simp only [iSup_apply, iSup_Prop_eq, Pi.bot_apply, Prop.bot_eq_false, iff_false, not_exists]
  intro k hk
  match k with
  | 0 => simp
  | 1 =>
    rintro ⟨S, hS, hwS⟩
    exact hS w hwS
  | k + 2 => omega

-- Abstract `[Finite W]` without `Fintype` or decidability instances.
example {W : Type*} [Finite W] (M : KripkeModel W Unit) (env : ℕ → W → Prop)
    (φ : MuFormula Unit) :
    sat M env (.mu φ) = (⨆ k ≤ Nat.card W, (muOp M env φ)^[k] ⊥) ∧
      sat M env (.nu φ) = (⨅ k ≤ Nat.card W, (muOp M env φ)^[k] ⊤) :=
  sat_mu_and_nu_eq_iterate M env φ

#print axioms Cslib.Modal.MuCalculus.sat_mu_and_nu_eq_iterate
