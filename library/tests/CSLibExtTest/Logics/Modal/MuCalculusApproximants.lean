/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusApproximants

/-!
# Tests for approximants of fixpoint formulas of the modal μ-calculus

Checks boundary cases (one-world reflexive and deadlock models, empty atom type, ordinal `0`),
strict separation between `muLt`, `mu`, `nuLt`, `nu` on a three-world chain, a transfinite example
on `Option ℕ` separating `μ^{<ω}` from `μ^ω` and `ν^{<ω}` from `ν^ω`, a formula with a free
variable under a non-constant environment, nested fixpoints, uniqueness of the simultaneous
recursion, duality under negation, universe polymorphism, and an axiom audit.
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

/-- Infinitely branching acyclic transition graph on `Option ℕ` with no infinite forward path:
`none` transitions to every `some n`, `some (n + 1)` transitions to `some n`, and `some 0` is a
deadlock. -/
private def omegaTree : KripkeModel (Option ℕ) Empty :=
  ⟨⟨none⟩,
    fun w v => match w, v with
      | none, some _ => True
      | some (n + 1), some m => m = n
      | _, _ => False,
    fun _ a => a.elim⟩

-- Base cases at ordinal `0` on `oneWorldRefl` with arbitrary environment and formula.
example (env : ℕ → Fin 1 → Prop) (φ : MuFormula Empty) :
    (approximants oneWorldRefl env φ).muLt 0 = ⊥ ∧
      (approximants oneWorldRefl env φ).nuLt 0 = ⊤ :=
  ⟨approximants_muLt_zero oneWorldRefl env φ, approximants_nuLt_zero oneWorldRefl env φ⟩

-- One-world deadlock model: `μ^{<0} (□ x₀) = ⊥` while `μ^0 (□ x₀) = ⊤`, and
-- `ν^{<0} (◇ x₀) = ⊤` while `ν^0 (◇ x₀) = ⊥`.
example (env : ℕ → Fin 1 → Prop) :
    (approximants oneWorldDeadlock env (.box (.var 0))).muLt 0 = ⊥ ∧
      (approximants oneWorldDeadlock env (.box (.var 0))).mu 0 = ⊤ ∧
      (approximants oneWorldDeadlock env (.dia (.var 0))).nuLt 0 = ⊤ ∧
      (approximants oneWorldDeadlock env (.dia (.var 0))).nu 0 = ⊥ := by
  refine ⟨approximants_muLt_zero _ _ _, ?_, approximants_nuLt_zero _ _ _, ?_⟩
  · funext w
    apply propext
    rw [approximants_mu_iff]
    simp [oneWorldDeadlock]
  · funext w
    apply propext
    rw [approximants_nu_iff]
    simp [oneWorldDeadlock]

-- Three-world chain for the body of `EF ()`:
-- `muLt 0 ⊊ mu 0 = muLt 1 ⊊ mu 1 ⊊ mu 2`.
example (env : ℕ → Fin 3 → Prop) :
    let A := approximants chain3Reach env (.or (.atom ()) (.dia (.var 0)))
    ¬ A.muLt 0 2 ∧ A.mu 0 2 ∧ ¬ A.mu 0 1 ∧ A.muLt 1 2 ∧ ¬ A.muLt 1 1 ∧
      A.mu 1 1 ∧ ¬ A.mu 1 0 ∧ A.mu 2 0 := by
  intro A
  have h0lt : A.muLt 0 = ⊥ := approximants_muLt_zero _ _ _
  have h1lt : A.muLt 1 = A.mu 0 := by
    simpa using approximants_muLt_add_one chain3Reach env (.or (.atom ()) (.dia (.var 0))) 0
  have h2lt : A.muLt 2 = A.mu 1 := by
    have h11 : (2 : Ordinal.{0}) = 1 + 1 := by exact_mod_cast (rfl : (2 : ℕ) = 1 + 1)
    rw [h11]
    exact approximants_muLt_add_one chain3Reach env (.or (.atom ()) (.dia (.var 0))) 1
  have hmu0 : ∀ w : Fin 3, A.mu 0 w ↔ w = 2 := by
    intro w
    change sat chain3Reach (extendEnv env (A.muLt 0)) (.or (.atom ()) (.dia (.var 0))) w ↔ w = 2
    rw [h0lt]
    simp [chain3Reach, extendEnv_zero]
  have hmu1 : ∀ w : Fin 3, A.mu 1 w ↔ w = 2 ∨ w = 1 := by
    intro w
    change sat chain3Reach (extendEnv env (A.muLt 1)) (.or (.atom ()) (.dia (.var 0))) w ↔
      w = 2 ∨ w = 1
    rw [h1lt]
    simp only [sat_or, sat_atom, sat_dia, sat_var, extendEnv_zero, hmu0, chain3Reach]
    constructor
    · rintro (rfl | ⟨v, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hv⟩)
      · exact Or.inl rfl
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) hv)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨2, Or.inr ⟨rfl, rfl⟩, rfl⟩
  refine ⟨?_, (hmu0 2).mpr rfl, ?_, ?_, ?_, (hmu1 1).mpr (Or.inr rfl), ?_, ?_⟩
  · rw [h0lt]; exact id
  · rw [hmu0]; decide
  · rw [h1lt, hmu0]
  · rw [h1lt, hmu0]; decide
  · rw [hmu1]; decide
  · change sat chain3Reach (extendEnv env (A.muLt 2)) (.or (.atom ()) (.dia (.var 0))) 0
    rw [h2lt]
    exact Or.inr ⟨1, Or.inl ⟨rfl, rfl⟩, (hmu1 1).mpr (Or.inr rfl)⟩

-- Three-world chain for the body of `AG ()`: exact dual separation of `nuLt 0`, `nu 0`, `nu 1`,
-- `nu 2`.
example (env : ℕ → Fin 3 → Prop) :
    let A := approximants chain3Safe env (.and (.atom ()) (.box (.var 0)))
    A.nuLt 0 2 ∧ ¬ A.nu 0 2 ∧ A.nu 0 1 ∧ ¬ A.nu 1 1 ∧ A.nu 1 0 ∧ ¬ A.nu 2 0 := by
  intro A
  have h0lt : A.nuLt 0 = ⊤ := approximants_nuLt_zero _ _ _
  have h1lt : A.nuLt 1 = A.nu 0 := by
    simpa using approximants_nuLt_add_one chain3Safe env (.and (.atom ()) (.box (.var 0))) 0
  have h2lt : A.nuLt 2 = A.nu 1 := by
    have h11 : (2 : Ordinal.{0}) = 1 + 1 := by exact_mod_cast (rfl : (2 : ℕ) = 1 + 1)
    rw [h11]
    exact approximants_nuLt_add_one chain3Safe env (.and (.atom ()) (.box (.var 0))) 1
  have hnu0 : ∀ w : Fin 3, A.nu 0 w ↔ w ≠ 2 := by
    intro w
    change sat chain3Safe (extendEnv env (A.nuLt 0)) (.and (.atom ()) (.box (.var 0))) w ↔ w ≠ 2
    rw [h0lt]
    simp [chain3Safe, extendEnv_zero]
  have hnu1 : ∀ w : Fin 3, A.nu 1 w ↔ w = 0 := by
    intro w
    change sat chain3Safe (extendEnv env (A.nuLt 1)) (.and (.atom ()) (.box (.var 0))) w ↔ w = 0
    rw [h1lt]
    simp only [sat_and, sat_atom, sat_box, sat_var, extendEnv_zero, hnu0, chain3Safe]
    constructor
    · rintro ⟨hw2, hall⟩
      match w with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact False.elim (hall 2 (Or.inr ⟨rfl, rfl⟩) rfl)
      | ⟨2, _⟩ => exact False.elim (hw2 rfl)
    · rintro rfl
      refine ⟨by decide, fun v hv => ?_⟩
      rcases hv with ⟨_, rfl⟩ | ⟨h0, _⟩
      · decide
      · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) h0)
  refine ⟨?_, ?_, (hnu0 1).mpr (by decide), ?_, (hnu1 0).mpr rfl, ?_⟩
  · rw [h0lt]; trivial
  · rw [hnu0]; decide
  · rw [hnu1]; decide
  · intro h
    change sat chain3Safe (extendEnv env (A.nuLt 2)) (.and (.atom ()) (.box (.var 0))) 0 at h
    rw [h2lt] at h
    exact (by decide : (1 : Fin 3) ≠ 0) ((hnu1 1).mp (h.2 1 (Or.inl ⟨rfl, rfl⟩)))

-- Genuine transfinite limit step on `omegaTree`: for `φ = □ x₀`, `none` fails every finite
-- approximant `μ^n` and fails `μ^{<ω}`, but satisfies `μ^ω` (and hence `μ^{<ω+1}`).
private theorem omegaTree_box_mu_nat (env : ℕ → Option ℕ → Prop) :
    ∀ n : ℕ,
      (∀ k : ℕ, (approximants omegaTree env (.box (.var 0))).mu (n : Ordinal.{0}) (some k) ↔
        k ≤ n) ∧
      ¬ (approximants omegaTree env (.box (.var 0))).mu (n : Ordinal.{0}) none := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro k
      rw [Nat.cast_zero, approximants_mu_iff, approximants_muLt_zero]
      cases k with
      | zero => simp [omegaTree]
      | succ k =>
        simp only [sat_box, sat_var, extendEnv_zero, Pi.bot_apply, Prop.bot_eq_false]
        constructor
        · intro hall
          exact False.elim (hall (some k) rfl)
        · intro h
          omega
    · rw [Nat.cast_zero, approximants_mu_iff, approximants_muLt_zero]
      simp only [sat_box, sat_var, extendEnv_zero, Pi.bot_apply, Prop.bot_eq_false, not_forall]
      exact ⟨some 0, trivial, id⟩
  | succ n ih =>
    have hlt : (approximants omegaTree env (.box (.var 0))).muLt ((n + 1 : ℕ) : Ordinal.{0}) =
        (approximants omegaTree env (.box (.var 0))).mu (n : Ordinal.{0}) := by
      rw [Nat.cast_succ, approximants_muLt_add_one]
    constructor
    · intro k
      rw [approximants_mu_iff, hlt]
      cases k with
      | zero =>
        simp [omegaTree]
      | succ k =>
        simp only [sat_box, sat_var, extendEnv_zero]
        constructor
        · intro hall
          have hk := (ih.1 k).mp (hall (some k) rfl)
          omega
        · intro hle v hv
          cases v with
          | none => exact False.elim hv
          | some m =>
            have hm : m = k := hv
            subst hm
            exact (ih.1 m).mpr (by omega)
    · rw [approximants_mu_iff, hlt]
      simp only [sat_box, sat_var, extendEnv_zero, not_forall]
      exact ⟨some (n + 1), trivial, fun h => by
        have := (ih.1 (n + 1)).mp h
        omega⟩

example (env : ℕ → Option ℕ → Prop) :
    let A := approximants omegaTree env (.box (.var 0))
    (∀ n : ℕ, ¬ A.mu (n : Ordinal.{0}) none) ∧
      ¬ A.muLt Ordinal.omega0 none ∧
      A.mu Ordinal.omega0 none ∧
      A.muLt (Ordinal.omega0 + 1) none := by
  intro A
  have hnat := omegaTree_box_mu_nat env
  have hnot_lt_omega : ¬ A.muLt Ordinal.omega0 none := by
    rw [approximants_muLt_iff]
    rintro ⟨β, hβ, hw⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact (hnat n).2 hw
  have h_omega : A.mu Ordinal.omega0 none := by
    rw [approximants_mu_iff]
    intro v hv
    cases v with
    | none => exact False.elim hv
    | some k =>
      simp only [sat_var, extendEnv_zero]
      rw [approximants_muLt_iff]
      exact ⟨(k : Ordinal.{0}), Ordinal.natCast_lt_omega0 k, (hnat k).1 k |>.mpr le_rfl⟩
  refine ⟨fun n => (hnat n).2, hnot_lt_omega, h_omega, ?_⟩
  rw [approximants_muLt_add_one]
  exact h_omega

-- Dual transfinite separation on `omegaTree` for `φ = ◇ x₀`: `none` satisfies `ν^{<ω}` and fails
-- `ν^ω`, deduced directly from duality with `□ x₀`.
example (env : ℕ → Option ℕ → Prop) :
    let A := approximants omegaTree env (.dia (.var 0))
    A.nuLt Ordinal.omega0 none ∧ ¬ A.nu Ordinal.omega0 none := by
  intro A
  have hnat := omegaTree_box_mu_nat (fun n w => ¬ env n w)
  have hneg_lt := congrFun (approximants_neg_muLt omegaTree env (.dia (.var 0)) Ordinal.omega0) none
  have hneg_eq := congrFun (approximants_neg_mu omegaTree env (.dia (.var 0)) Ordinal.omega0) none
  have hmu_lt_false :
      ¬ (approximants omegaTree (fun n w => ¬ env n w) (.box (.var 0))).muLt
        Ordinal.omega0 none := by
    rw [approximants_muLt_iff]
    rintro ⟨β, hβ, hw⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    exact (hnat n).2 hw
  have hmu_true :
      (approximants omegaTree (fun n w => ¬ env n w) (.box (.var 0))).mu
        Ordinal.omega0 none := by
    rw [approximants_mu_iff]
    intro v hv
    cases v with
    | none => exact False.elim hv
    | some k =>
      simp only [sat_var, extendEnv_zero]
      rw [approximants_muLt_iff]
      exact ⟨(k : Ordinal.{0}), Ordinal.natCast_lt_omega0 k, (hnat k).1 k |>.mpr le_rfl⟩
  simp only [MuFormula.neg] at hneg_lt hneg_eq
  constructor
  · by_contra hnot
    exact hmu_lt_false (hneg_lt.mpr hnot)
  · intro h
    exact (hneg_eq.mp hmu_true) h

-- Free variable inside a binder (`φ = x₁ ∨ ◇ x₀`) with a non-constant environment.
example :
    (approximants chain3Reach (fun n w => n = 0 ∧ w = 2) (.or (.var 1) (.dia (.var 0)))).mu 2 0 := by
  change (approximants chain3Reach (fun n w => n = 0 ∧ w = 2)
    (.or (.var 1) (.dia (.var 0)))).mu ((2 : ℕ) : Ordinal.{0}) 0
  rw [approximants_mu_natCast]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, muOp, OrderHom.coe_mk,
    sat_or, sat_var, sat_dia, extendEnv_zero, extendEnv_succ, Pi.bot_apply, Prop.bot_eq_false,
    chain3Reach]
  exact Or.inr ⟨1, Or.inl ⟨trivial, rfl⟩, Or.inr ⟨2, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨trivial, rfl⟩⟩⟩

-- Nested alternating fixpoint `μ X. ν Y. X`: `μ^0 (ν x₁) = ⊥`.
example (env : ℕ → Fin 1 → Prop) :
    (approximants oneWorldRefl env (.nu (.var 1))).mu 0 = ⊥ := by
  funext w
  apply propext
  rw [approximants_mu_iff, approximants_muLt_zero]
  simp only [sat_nu, sat_var, extendEnv_succ, extendEnv_zero, Pi.bot_apply, Prop.bot_eq_false,
    iff_false]
  rintro ⟨S, hS, hwS⟩
  exact hS w hwS

-- Uniqueness of the simultaneous recursion: any `FixpointApproximants` satisfying the four
-- equations coincides with `approximants`.
example {W A : Type*} (M : KripkeModel W A) (env : ℕ → W → Prop) (φ : MuFormula A)
    (B : FixpointApproximants W)
    (h1 : ∀ α, B.muLt α = ⨆ β < α, B.mu β)
    (h2 : ∀ α, B.mu α = muOp M env φ (B.muLt α))
    (h3 : ∀ α, B.nuLt α = ⨅ β < α, B.nu β)
    (h4 : ∀ α, B.nu α = muOp M env φ (B.nuLt α)) :
    B = approximants M env φ :=
  eq_approximants_of_rec M env φ h1 h2 h3 h4

-- Universe polymorphism across distinct universes for `World` and `Atom`.
example (M : KripkeModel (ULift.{1} (Fin 2)) (ULift.{2} Unit))
    (env : ℕ → ULift.{1} (Fin 2) → Prop) (φ : MuFormula (ULift.{2} Unit))
    (α : Ordinal.{1}) :
    (approximants M env φ).muLt α = ⨆ β < α, (approximants M env φ).mu β ∧
      (approximants M env φ).nuLt α = ⨅ β < α, (approximants M env φ).nu β :=
  ⟨approximants_muLt_eq M env φ α, approximants_nuLt_eq M env φ α⟩

#print axioms Cslib.Modal.MuCalculus.FixpointApproximants
#print axioms Cslib.Modal.MuCalculus.approximants
#print axioms Cslib.Modal.MuCalculus.approximants_muLt_eq
#print axioms Cslib.Modal.MuCalculus.approximants_mu_eq
#print axioms Cslib.Modal.MuCalculus.approximants_nuLt_eq
#print axioms Cslib.Modal.MuCalculus.approximants_nu_eq
#print axioms Cslib.Modal.MuCalculus.eq_approximants_of_rec
#print axioms Cslib.Modal.MuCalculus.sat_mu_eq_iSup_approximants_mu
#print axioms Cslib.Modal.MuCalculus.sat_nu_eq_iInf_approximants_nu
#print axioms Cslib.Modal.MuCalculus.approximants_neg_muLt
#print axioms Cslib.Modal.MuCalculus.approximants_neg_mu
#print axioms Cslib.Modal.MuCalculus.approximants_neg_nuLt
#print axioms Cslib.Modal.MuCalculus.approximants_neg_nu
