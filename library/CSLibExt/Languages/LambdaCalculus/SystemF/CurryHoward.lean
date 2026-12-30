/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.SystemF.Typing
public import CSLibExt.Logics.Propositional.SecondOrderIntuitionistic
public import Mathlib.Data.Fintype.Basic

/-!
# Curry–Howard for System F

Inhabitation in Church-style System F is equivalent to natural deduction with implication
and universal propositional quantification. Every deduction in this fragment also gives a
judgment of the full second-order intuitionistic logic.
-/

public section

namespace Cslib.Languages.LambdaCalculus.SystemF

open Cslib.Logic.QuantifiedPL

variable {n m : ℕ}

/-- **System F types as quantified formulas.** In a scope of $n$ variables, read each type
variable as the propositional variable of the same index, each arrow as implication and each
universal type as a universal quantification binding the newest variable. -/
def Ty.toFormula {n : ℕ} : Ty n → Formula n
  | .var i => .var i
  | .arr A B => .imp A.toFormula B.toFormula
  | .all P => .all P.toFormula

theorem Ty.toFormula_def (A : Ty n) : A.toFormula = match A with
    | .var i => Formula.var i
    | .arr B C => .imp B.toFormula C.toFormula
    | .all P => .all P.toFormula := by
  cases A <;> rfl

/-- **Natural deduction with implication and universal quantification.** Formulas in a scope
of $n$ variables are System F types, with arrows read as implications. Assumptions form a
finite set, possibly empty. One may use any assumption, introduce an implication by adding
its antecedent to the assumptions for the premise, or apply an implication to its antecedent.
Universal introduction extends the scope by a fresh variable, shifting every assumption.
Universal elimination substitutes any formula of this fragment, even a quantified one, for
the bound variable without capture. These are the only rules. -/
inductive DerivesAllImp : {n : ℕ} → Finset (Ty n) → Ty n → Prop where
  | ax {n : ℕ} {Δ : Finset (Ty n)} {A : Ty n} : A ∈ Δ → DerivesAllImp Δ A
  | impI {n : ℕ} {Δ : Finset (Ty n)} {A B : Ty n} :
      DerivesAllImp (insert A Δ) B → DerivesAllImp Δ (.arr A B)
  | impE {n : ℕ} {Δ : Finset (Ty n)} {A B : Ty n} :
      DerivesAllImp Δ (.arr A B) → DerivesAllImp Δ A → DerivesAllImp Δ B
  | allI {n : ℕ} {Δ : Finset (Ty n)} {P : Ty (n + 1)} :
      DerivesAllImp (Δ.image (Ty.rename Fin.succ)) P → DerivesAllImp Δ (.all P)
  | allE {n : ℕ} {Δ : Finset (Ty n)} {P : Ty (n + 1)} (A : Ty n) :
      DerivesAllImp Δ (.all P) → DerivesAllImp Δ (P.instantiate A)

private theorem toFormula_rename {k : ℕ} (A : Ty n) (ρ : Fin n → Fin k) :
    (A.rename ρ).toFormula = A.toFormula.rename ρ := by
  induction A generalizing k with
  | var => rfl
  | arr A B ihA ihB => simp only [Ty.rename, Ty.toFormula, Formula.rename, ihA, ihB]
  | all P ih => simp only [Ty.rename, Ty.toFormula, Formula.rename, ih]

private theorem toFormula_subst {k : ℕ} (A : Ty n) (σ : Fin n → Ty k) :
    (A.subst σ).toFormula = A.toFormula.subst (fun i => (σ i).toFormula) := by
  induction A generalizing k with
  | var => rfl
  | arr A B ihA ihB => simp only [Ty.subst, Ty.toFormula, Formula.subst, ihA, ihB]
  | all P ih =>
    simp only [Ty.subst, Ty.toFormula, Formula.subst, ih]
    congr 2
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact toFormula_rename (σ i) Fin.succ

private theorem toFormula_instantiate (P : Ty (n + 1)) (A : Ty n) :
    (P.instantiate A).toFormula = P.toFormula.instantiate A.toFormula := by
  rw [Ty.instantiate, toFormula_subst, Formula.instantiate_eq_subst]
  congr 1
  funext i
  induction i using Fin.cases <;> rfl

/-- **Inclusion of the universal and implicational fragment.** For a finite set of assumptions
$Δ$ and a conclusion $A$ in the same scope, if $Δ$ proves $A$ using only assumption, implication
and universal quantification, the corresponding formulas give a valid sequent in full
second-order intuitionistic propositional logic. -/
theorem DerivesAllImp.toDerives {Δ : Finset (Ty n)} {A : Ty n} (h : DerivesAllImp Δ A) :
    Derives (Δ.image Ty.toFormula) A.toFormula := by
  induction h with
  | ax ha => exact .ax (Finset.mem_image_of_mem _ ha)
  | impI _ ih =>
    rw [Finset.image_insert] at ih
    exact .impI ih
  | impE _ _ ihf iha => exact .impE ihf iha
  | allI _ ih =>
    apply Derives.allI
    simpa only [Finset.image_image, Function.comp_def, toFormula_rename] using ih
  | allE A _ ih =>
    rw [toFormula_instantiate]
    exact .allE A.toFormula ih

private theorem image_cases (Γ : Ctx n m) (A : Ty n) :
    Finset.univ.image (Fin.cases A Γ) = insert A (Finset.univ.image Γ) := by
  ext B
  simp [Fin.exists_fin_succ, eq_comm]

private theorem realize {Δ : Finset (Ty n)} {A : Ty n} (h : DerivesAllImp Δ A) :
    ∀ {m : ℕ} (Γ : Ctx n m), Finset.univ.image Γ = Δ → ∃ t, Typing Γ t A := by
  induction h with
  | ax ha =>
    intro m Γ e
    rw [← e] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, .var i⟩
  | @impI _ _ A _ _ ih =>
    intro m Γ e
    obtain ⟨b, hb⟩ := ih (Fin.cases A Γ) (by rw [image_cases, e])
    exact ⟨_, .lam hb⟩
  | impE _ _ ihf iha =>
    intro m Γ e
    obtain ⟨f, hf⟩ := ihf Γ e
    obtain ⟨a, ha⟩ := iha Γ e
    exact ⟨_, .app hf ha⟩
  | allI _ ih =>
    intro m Γ e
    obtain ⟨b, hb⟩ := ih (fun i => (Γ i).rename Fin.succ)
      (by rw [← e, Finset.image_image]; rfl)
    exact ⟨_, .tabs hb⟩
  | allE A _ ih =>
    intro m Γ e
    obtain ⟨f, hf⟩ := ih Γ e
    exact ⟨_, .tapp (A := A) hf⟩

/-- **Curry–Howard for second-order propositional logic.** For every Church-style System F
context $Γ$ and type $A$ in the same type-variable scope, some term has type $A$ in $Γ$ if
and only if the set of types in $Γ$ proves $A$ by intuitionistic natural deduction in the
fragment with only implication and universal quantification. Repeated types count once,
and an empty context gives the empty set of assumptions.

Source: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*,
University of Copenhagen lecture notes, May 1998, §12.3, Definitions 12.3.1 and 12.3.2 and
Theorem 12.3.5 (not read; unverified). -/
theorem curry_howard (Γ : Ctx n m) (A : Ty n) :
    (∃ t, Typing Γ t A) ↔ DerivesAllImp (Finset.univ.image Γ) A := by
  constructor
  · rintro ⟨t, ht⟩
    induction ht with
    | var i => exact .ax (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | lam _ ih =>
      rw [image_cases] at ih
      exact .impI ih
    | app _ _ ihf iha => exact .impE ihf iha
    | tabs _ ih =>
      apply DerivesAllImp.allI
      rw [Finset.image_image]
      exact ih
    | tapp _ ih => exact .allE _ ih
  · exact fun h => realize h Γ rfl

end Cslib.Languages.LambdaCalculus.SystemF
