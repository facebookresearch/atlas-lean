/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive.Safety

/-!
# Tests for iso-recursive types: preservation and safety

* Statement pins for `progress` and for every result of `IsoRecursive.Safety`.
* Safety and preservation along a concrete closed run that reaches a value.
* Negative controls:
  - `fold unit` has no type `unit`: types are iso-recursive, not equi-recursive;
  - the self-application `ω ω` of `ω = λx. (unfold x) x`, without `fold`, has no type;
  - `unfold unit` is closed, is not a value and takes no step, so it has no type: progress needs
    the typing hypothesis.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Safety

/-! ### Statement pins -/

section Pins

variable {Γ : List Ty} {t t' t₁ t₂ u f g v : Tm} {n c j : ℕ} {T a b : Ty}

example : HasType [] t a → Value t ∨ ∃ t', Step t t' := progress

example : HasType Γ .unit T → T = .unit := HasType.unit_inv

example : HasType Γ (.var n) T → Γ[n]? = some T := HasType.var_inv

example : HasType Γ (.lam t) T → ∃ a b, T = .arr a b ∧ HasType (a :: Γ) t b := HasType.lam_inv

example : HasType Γ (.app t u) T → ∃ a, HasType Γ t (.arr a T) ∧ HasType Γ u a :=
  HasType.app_inv

example : HasType Γ (.fold t) T → ∃ a, T = .mu a ∧ HasType Γ t a.unfold := HasType.fold_inv

example : HasType Γ (.unfold t) T → ∃ a, T = a.unfold ∧ HasType Γ t (.mu a) :=
  HasType.unfold_inv

example : HasType Γ (.pair t u) T → ∃ a b, T = .prod a b ∧ HasType Γ t a ∧ HasType Γ u b :=
  HasType.pair_inv

example : HasType Γ (.fst t) T → ∃ b, HasType Γ t (.prod T b) := HasType.fst_inv

example : HasType Γ (.snd t) T → ∃ a, HasType Γ t (.prod a T) := HasType.snd_inv

example : HasType Γ (.inl t) T → ∃ a b, T = .sum a b ∧ HasType Γ t a := HasType.inl_inv

example : HasType Γ (.inr t) T → ∃ a b, T = .sum a b ∧ HasType Γ t b := HasType.inr_inv

example : HasType Γ (.case t f g) T →
    ∃ a b, HasType Γ t (.sum a b) ∧ HasType Γ f (.arr a T) ∧ HasType Γ g (.arr b T) :=
  HasType.case_inv

example : Value v → HasType Γ v (.arr a b) → ∃ t, v = .lam t := Value.canonical_arr

example : Value v → HasType Γ v (.mu a) → ∃ w, v = .fold w ∧ Value w := Value.canonical_mu

example : Value v → HasType Γ v (.prod a b) → ∃ w₁ w₂, v = .pair w₁ w₂ ∧ Value w₁ ∧ Value w₂ :=
  Value.canonical_prod

example : Value v → HasType Γ v (.sum a b) →
    (∃ w, v = .inl w ∧ Value w) ∨ (∃ w, v = .inr w ∧ Value w) :=
  Value.canonical_sum

example : Value t → ¬ Step t t' := Value.not_step

example : Step t t₁ → Step t t₂ → t₁ = t₂ := Step.deterministic

example : HasType Γ t a → c ≤ Γ.length → HasType (Γ.insertIdx c b) (t.shift 1 c) a :=
  fun h hc => HasType.shift h hc

example : HasType (Γ.insertIdx j b) t a → HasType Γ u b → j ≤ Γ.length →
    HasType Γ (t.substAt j u) a :=
  HasType.substAt

example : HasType (b :: Γ) t a → HasType Γ u b → HasType Γ (t.subst u) a := HasType.subst

example : HasType Γ t a → Step t t' → HasType Γ t' a := preservation

example : HasType Γ t a → Relation.ReflTransGen Step t t' → HasType Γ t' a := preservation_steps

example : HasType [] t a → Relation.ReflTransGen Step t t' → Value t' ∨ ∃ t'', Step t' t'' :=
  safety

example : HasType [] t a → Relation.ReflTransGen Step t t' →
    ¬ (¬ Value t' ∧ Relation.Normal Step t') :=
  not_stuck

end Pins

/-! ### A closed run that reaches a value -/

/-- `case (inl unit) (λx. x) (λx. unit)`, of type `unit`. -/
def caseTerm : Tm := .case (.inl .unit) (.lam (.var 0)) (.lam .unit)

/-- `caseTerm` has type `unit`. -/
theorem caseTerm_hasType : HasType [] caseTerm .unit :=
  HasType.case (a := .unit) (b := .unit) (HasType.inl HasType.unit) (HasType.lam (HasType.var rfl))
    (HasType.lam HasType.unit)

/-- `caseTerm` reduces in two steps to the value `unit`. -/
theorem caseTerm_run : Relation.ReflTransGen Step caseTerm .unit :=
  .head (Step.caseInl Value.unit) (.single (Step.beta Value.unit))

/-- Safety along the run: the end of the run is a value or takes a step. -/
example : Value Tm.unit ∨ ∃ t'', Step Tm.unit t'' := safety caseTerm_hasType caseTerm_run

/-- Preservation along the run: the value reached has type `unit`. -/
example : HasType [] Tm.unit .unit := preservation_steps caseTerm_hasType caseTerm_run

/-- No stuck term along the run. -/
example : ¬ (¬ Value Tm.unit ∧ Relation.Normal Step Tm.unit) :=
  not_stuck caseTerm_hasType caseTerm_run

/-! ### Negative controls -/

/-- Types are iso-recursive, not equi-recursive: `fold unit` has no type `unit`; `fold` only
introduces recursive types. -/
theorem fold_unit_not_unit : ¬ HasType [] (.fold .unit) .unit := by
  intro h
  cases h

/-- `ω = λx. (unfold x) x`. -/
def omega : Tm := .lam (.app (.unfold (.var 0)) (.var 0))

/-- The self-application `ω ω`, without `fold`, has no type: the argument `ω` would need the
recursive type that the parameter of `ω` unfolds, but `ω` has a function type. -/
theorem omega_omega_untyped (B : Ty) : ¬ HasType [] (.app omega omega) B := by
  intro h
  obtain ⟨A, h₁, h₂⟩ := HasType.app_inv h
  obtain ⟨a, b, hA, -⟩ := HasType.lam_inv h₂
  obtain ⟨a', b', he, hbody⟩ := HasType.lam_inv h₁
  obtain ⟨c', hu, -⟩ := HasType.app_inv hbody
  obtain ⟨m, -, hx⟩ := HasType.unfold_inv hu
  have hm : a' = .mu m := by simpa using HasType.var_inv hx
  have hA' : A = a' := (Ty.arr.inj he).1
  rw [hA', hm] at hA
  cases hA

/-- `unfold unit` is closed but stuck: it is not a value and takes no step. -/
theorem unfold_unit_stuck :
    ¬ Value (.unfold .unit) ∧ ∀ t', ¬ Step (.unfold .unit) t' := by
  constructor
  · intro h
    cases h
  · intro t' h
    cases h with
    | unfoldL h => cases h

/-- Progress needs the typing hypothesis: the stuck term `unfold unit` has no type. -/
theorem unfold_unit_untyped (a : Ty) : ¬ HasType [] (.unfold .unit) a := fun h =>
  (progress h).elim unfold_unit_stuck.1 fun ⟨t', hs⟩ => unfold_unit_stuck.2 t' hs

end Cslib.Languages.LambdaCalculus.IsoRecursive.Tests.Safety
