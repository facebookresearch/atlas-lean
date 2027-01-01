/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.SystemF.Model
public import CSLibExt.Languages.LambdaCalculus.SystemF.Syntax

/-!
# System F erasure and closing environments

Erase types into CSLib's existing locally nameless untyped calculus. The bound
index shift only adapts scoped simultaneous environments to that existing
syntax; no new untyped term, beta relation, or local-closure predicate is used.
Type lambdas and type applications erase completely.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemF

open Cslib.LambdaCalculus.LocallyNameless.Untyped

/-- Shift free bound indices in CSLib syntax, preserving indices below `c`. -/
def shiftAt (c : Nat) : Term Nat → Term Nat
  | .bvar i => .bvar (if i < c then i else i + 1)
  | .fvar x => .fvar x
  | .app f a => .app (shiftAt c f) (shiftAt c a)
  | .abs b => .abs (shiftAt (c + 1) b)

/-- Lift a raw erasure environment beneath one scoped term binder. -/
def liftRaw {m : Nat} (σ : Fin m → Term Nat) :
    Fin (m + 1) → Term Nat :=
  Fin.cases (.bvar 0) (fun i => shiftAt 0 (σ i))

private theorem shiftAt_lcAt {c k : Nat} (t : Term Nat) (h : t.LcAt k) :
    (shiftAt c t).LcAt (k + 1) := by
  induction t generalizing c k <;>
    simp only [shiftAt, Term.LcAt, decide_eq_true_eq, Bool.and_eq_true] at *
  case bvar => split <;> omega
  case abs ih => exact ih h
  case app ihf iha => exact ⟨ihf h.1, iha h.2⟩

private theorem shiftAt_eq_self {c : Nat} (t : Term Nat) (h : t.LcAt c) :
    shiftAt c t = t := by
  induction t generalizing c <;>
    simp_all [shiftAt, Term.LcAt]

/-- Introducing a binder does not shift an already locally closed term. -/
theorem shiftAt_closed (c : Nat) (t : Term Nat) (h : t.LcAt 0) :
    shiftAt c t = t :=
  shiftAt_eq_self t (t.lcAt_le 0 c (Nat.zero_le c) h)

private theorem openRec_shiftAt (u : Term Nat) (hu : u.LcAt 0)
    {c k : Nat} (hck : c ≤ k) (t : Term Nat) :
    Term.openRec (k + 1) u (shiftAt c t) =
      shiftAt c (Term.openRec k u t) := by
  induction t generalizing c k <;>
    simp (disch := omega) only [shiftAt, Term.openRec, *]
  split_ifs <;> simp only [shiftAt, shiftAt_closed c u hu] <;> grind

private theorem shiftAt_comm {c d : Nat} (hcd : c ≤ d) (t : Term Nat) :
    shiftAt c (shiftAt d t) = shiftAt (d + 1) (shiftAt c t) := by
  induction t generalizing c d <;> simp (disch := omega) only [shiftAt, *]
  split_ifs <;> first | rfl | omega

namespace Tm

/-- Erase a scoped term under an arbitrary simultaneous untyped environment. -/
@[simp] def eraseWith {n m : Nat} (σ : Fin m → Term Nat) :
    Tm n m → Term Nat
  | .var i => σ i
  | .lam _ b => .abs (eraseWith (liftRaw σ) b)
  | .app f a => .app (eraseWith σ f) (eraseWith σ a)
  | .tabs b => eraseWith σ b
  | .tapp f _ => eraseWith σ f

/-- Type erasure into the existing untyped de Bruijn syntax. -/
def erase {n m : Nat} (t : Tm n m) : Term Nat :=
  eraseWith (fun i => .bvar i.val) t

/-- Erasure preserves the closure invariant of its environment images. -/
theorem eraseWith_lcAt {n m k : Nat} (σ : Fin m → Term Nat) (t : Tm n m)
    (hσ : ∀ i, (σ i).LcAt k) : (eraseWith σ t).LcAt k := by
  induction t generalizing k with
  | var i => exact hσ i
  | lam _ _ ih =>
    apply ih
    exact Fin.cases (by simp [liftRaw, Term.LcAt]) fun i => shiftAt_lcAt (σ i) (hσ i)
  | app _ _ ihf iha =>
    simp only [eraseWith, Term.LcAt, Bool.and_eq_true]
    exact ⟨ihf σ hσ, iha σ hσ⟩
  | tabs _ ih | tapp _ _ ih => exact ih σ hσ

/-- Close every scoped term variable with a locally closed model term. -/
def close {n m : Nat} (σ : Fin m → Model) (t : Tm n m) : Model :=
  ⟨eraseWith (fun i => (σ i).val) t,
    eraseWith_lcAt _ t (fun i => (σ i).property)⟩

/-- Erase a term with no free term variables into the existing term model. -/
def eraseModel {n : Nat} (t : Tm n 0) : Model := close Fin.elim0 t

/-- Opening an erased instance opens exactly its raw environment images. -/
theorem eraseWith_openRec {n m : Nat} (u : Term Nat) (hu : u.LcAt 0)
    (k : Nat) (σ : Fin m → Term Nat) (t : Tm n m) :
    Term.openRec k u (eraseWith σ t) =
      eraseWith (fun i => Term.openRec k u (σ i)) t := by
  induction t generalizing k <;> simp only [eraseWith, Term.openRec, *]
  congr 2
  exact funext (Fin.cases (by simp [liftRaw, Term.openRec]) fun i =>
    openRec_shiftAt u hu (Nat.zero_le k) (σ i))

/-- Type substitution changes no part of the erased untyped term. -/
theorem eraseWith_tySubst {n k m : Nat} (σ : Fin n → Ty k)
    (η : Fin m → Term Nat) (t : Tm n m) :
    eraseWith η (tySubst σ t) = eraseWith η t := by
  induction t generalizing k <;> simp only [tySubst, eraseWith, *]

/-- Closing a variable returns exactly its environment image. -/
@[simp] theorem close_var {n m : Nat} (σ : Fin m → Model) (i : Fin m) :
    close σ (.var i : Tm n m) = σ i := rfl

/-- Closing commutes with the upstream model's application. -/
@[simp] theorem close_app {n m : Nat} (σ : Fin m → Model) (f a : Tm n m) :
    close σ (.app f a) = Model.app (close σ f) (close σ a) := rfl

/-- A type lambda contributes no untyped binder. -/
@[simp] theorem close_tabs {n m : Nat} (σ : Fin m → Model)
    (b : Tm (n + 1) m) : close σ (.tabs b) = close σ b := rfl

/-- A type argument contributes no untyped application. -/
@[simp] theorem close_tapp {n m : Nat} (σ : Fin m → Model)
    (f : Tm n m) (A : Ty n) : close σ (.tapp f A) = close σ f := rfl

/-- Closing is independent of every type substitution. -/
@[simp] theorem close_tySubst {n k m : Nat} (σ : Fin n → Ty k)
    (η : Fin m → Model) (t : Tm n m) :
    close η (tySubst σ t) = close η t := by
  apply Subtype.ext
  exact eraseWith_tySubst σ (fun i => (η i).val) t

private theorem open_lift {n m : Nat} (σ : Fin m → Model)
    (b : Tm n (m + 1)) (a : Model) :
    Term.openRec 0 a.val (eraseWith (liftRaw (fun i => (σ i).val)) b) =
      (close (Fin.cases a σ) b).val := by
  rw [eraseWith_openRec a.val a.property]
  congr 1
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [liftRaw, Fin.cases_succ,
      shiftAt_closed 0 (σ i).val (σ i).property]
    exact Term.lcAt_openRec_above_lcAt (σ i).val a.val 0 0
      (Nat.le_refl 0) (σ i).property

/-- An erased lambda application beta-converts to its extended body instance. -/
theorem close_beta {n m : Nat} (σ : Fin m → Model) (A : Ty n)
    (b : Tm n (m + 1)) (a : Model) :
    BetaEq (Model.app (close σ (.lam A b)) a) (close (Fin.cases a σ) b) := by
  have hs : Term.FullBeta (Model.app (close σ (.lam A b)) a).val
      (Term.openRec 0 a.val (eraseWith (liftRaw (fun i => (σ i).val)) b)) :=
    Term.Xi.base (Term.Beta.beta (close σ (.lam A b)).lc a.lc)
  rw [open_lift] at hs
  exact Relation.EqvGen.rel _ _ hs

/-- Shifting an erased instance shifts exactly its raw environment images. -/
theorem eraseWith_shift {n m : Nat} (c : Nat) (σ : Fin m → Term Nat)
    (t : Tm n m) : shiftAt c (eraseWith σ t) =
      eraseWith (fun i => shiftAt c (σ i)) t := by
  induction t generalizing c <;> simp only [eraseWith, shiftAt, *]
  congr 2
  exact funext (Fin.cases (by simp [liftRaw, shiftAt]) fun i =>
    (shiftAt_comm (Nat.zero_le c) (σ i)).symm)

/-- Erasing a term-variable renaming precomposes the raw environment. -/
theorem eraseWith_rename {n m k : Nat} (η : Fin m → Fin k)
    (σ : Fin k → Term Nat) (t : Tm n m) :
    eraseWith σ (rename η t) = eraseWith (σ ∘ η) t := by
  induction t generalizing k <;> simp only [rename, eraseWith, Function.comp_apply, *]
  congr 2
  funext i
  induction i using Fin.cases <;> rfl

/-- Actual term substitution erases by composing raw environments. -/
theorem eraseWith_subst {n m k : Nat} (σ : Fin m → Tm n k)
    (η : Fin k → Term Nat) (t : Tm n m) :
    eraseWith η (subst σ t) =
      eraseWith (fun i => eraseWith η (σ i)) t := by
  induction t generalizing k <;> simp only [subst, eraseWith, tyRename, eraseWith_tySubst, *]
  congr 2
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    change eraseWith (liftRaw η) (rename Fin.succ (σ i)) = shiftAt 0 (eraseWith η (σ i))
    rw [eraseWith_rename]
    exact (eraseWith_shift 0 η (σ i)).symm

/-- Closing an actual substitution composes its model-valued environments. -/
theorem close_subst {n m k : Nat} (σ : Fin m → Tm n k)
    (η : Fin k → Model) (t : Tm n m) :
    close η (subst σ t) = close (fun i => close η (σ i)) t := by
  apply Subtype.ext
  exact eraseWith_subst σ (fun i => (η i).val) t

/-- Actual binder discharge agrees with extending the closing environment. -/
theorem close_instantiate {n m : Nat} (η : Fin m → Model)
    (b : Tm n (m + 1)) (a : Tm n m) :
    close η (instantiate b a) = close (Fin.cases (close η a) η) b := by
  rw [instantiate, close_subst]
  congr 1
  funext i
  induction i using Fin.cases <;> rfl

end Tm

end Cslib.Languages.LambdaCalculus.SystemF
