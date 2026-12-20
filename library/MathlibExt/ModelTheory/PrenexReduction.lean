/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Semantics

/-!
# Soundness of contextual prenex rewriting

The surface syntax retains the connectives occurring in the rewrite rules, even where Mathlib's
`BoundedFormula` treats one of them as an abbreviation. Terms and structures are still Mathlib's.
We represent a fresh bound variable by the last index in `Fin (n + 1)`; the operand over which a
binder moves is weakened without capturing any of its variables.

The result concerns every finite sequence of contextual rewrites, not a particular normalization
algorithm. It asserts semantic soundness, not termination or existence of a normalizing sequence.

## References

- U. Waldmann, *Automated Reasoning*, winter semester 2019/20, §3.5, p. 56, the rules for the
  reduction system `⇒ₚ` and Theorem 3.9(i).
-/

@[expose] public section

namespace FirstOrder.Language

/-- The two first-order quantifiers used in prenex rewriting. -/
inductive PrenexQuantifier
  | all
  | ex

namespace PrenexQuantifier

/-- The quantifier obtained when a binder passes through negation. -/
def dual : PrenexQuantifier → PrenexQuantifier
  | .all => .ex
  | .ex => .all

/-- Apply the indicated quantifier to a predicate on the universe. -/
def Holds {M : Type*} : PrenexQuantifier → (M → Prop) → Prop
  | .all, p => ∀ a, p a
  | .ex, p => ∃ a, p a

private theorem holds_congr {M : Type*} (q : PrenexQuantifier) {p r : M → Prop}
    (h : ∀ a, p a ↔ r a) : q.Holds p ↔ q.Holds r := by
  cases q
  · exact forall_congr' h
  · exact exists_congr h

end PrenexQuantifier

/-- Surface formulas for contextual prenex rewriting. `n` counts the bound variables already
in scope. Free variables are indexed by `α`, and quantification adds one bound index at the end. -/
inductive PrenexFormula (L : Language) (α : Type*) : ℕ → Type _
  | bot {n} : PrenexFormula L α n
  | equal {n} (s t : L.Term (α ⊕ Fin n)) : PrenexFormula L α n
  | rel {n k} (r : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) : PrenexFormula L α n
  | neg {n} (φ : PrenexFormula L α n) : PrenexFormula L α n
  | conj {n} (φ ψ : PrenexFormula L α n) : PrenexFormula L α n
  | disj {n} (φ ψ : PrenexFormula L α n) : PrenexFormula L α n
  | imp {n} (φ ψ : PrenexFormula L α n) : PrenexFormula L α n
  | iff {n} (φ ψ : PrenexFormula L α n) : PrenexFormula L α n
  | quant {n} (q : PrenexQuantifier) (φ : PrenexFormula L α (n + 1)) : PrenexFormula L α n

namespace PrenexFormula

variable {L : Language} {α M : Type*} {n m : ℕ}

open Structure

/-- Truth of a surface formula under assignments to its free and in-scope bound variables. -/
def Holds [L.Structure M] : ∀ {n}, PrenexFormula L α n → (α → M) → (Fin n → M) → Prop
  | _, .bot, _, _ => False
  | _, .equal s t, v, xs => s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs)
  | _, .rel r ts, v, xs => RelMap r fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, .neg φ, v, xs => ¬ φ.Holds v xs
  | _, .conj φ ψ, v, xs => φ.Holds v xs ∧ ψ.Holds v xs
  | _, .disj φ ψ, v, xs => φ.Holds v xs ∨ ψ.Holds v xs
  | _, .imp φ ψ, v, xs => φ.Holds v xs → ψ.Holds v xs
  | _, .iff φ ψ, v, xs => φ.Holds v xs ↔ ψ.Holds v xs
  | _, .quant q φ, v, xs => q.Holds fun a ↦ φ.Holds v (Fin.snoc xs a)

/-- Interpret the surface connectives as Mathlib bounded-formula connectives. -/
def toBoundedFormula : ∀ {n}, PrenexFormula L α n → L.BoundedFormula α n
  | _, .bot => ⊥
  | _, .equal s t => .equal s t
  | _, .rel r ts => .rel r ts
  | _, .neg φ => (toBoundedFormula φ).not
  | _, .conj φ ψ => toBoundedFormula φ ⊓ toBoundedFormula ψ
  | _, .disj φ ψ => toBoundedFormula φ ⊔ toBoundedFormula ψ
  | _, .imp φ ψ => (toBoundedFormula φ).imp (toBoundedFormula ψ)
  | _, .iff φ ψ => (toBoundedFormula φ).iff (toBoundedFormula ψ)
  | _, .quant .all φ => (toBoundedFormula φ).all
  | _, .quant .ex φ => (toBoundedFormula φ).ex

/-- The surface semantics agree with realization in Mathlib. -/
theorem realize_toBoundedFormula [L.Structure M] (φ : PrenexFormula L α n) (v : α → M) :
    ∀ xs : Fin n → M, φ.toBoundedFormula.Realize v xs ↔ φ.Holds v xs := by
  induction φ with
  | bot => intros; rfl
  | equal => intros; rfl
  | rel => intros; rfl
  | neg _ ih => simp only [toBoundedFormula, BoundedFormula.realize_not, Holds, ih, implies_true]
  | conj _ _ ih₁ ih₂ =>
    simp only [toBoundedFormula, BoundedFormula.realize_inf, Holds, ih₁, ih₂, implies_true]
  | disj _ _ ih₁ ih₂ =>
    simp only [toBoundedFormula, BoundedFormula.realize_sup, Holds, ih₁, ih₂, implies_true]
  | imp _ _ ih₁ ih₂ =>
    simp only [toBoundedFormula, BoundedFormula.realize_imp, Holds, ih₁, ih₂, implies_true]
  | iff _ _ ih₁ ih₂ =>
    simp only [toBoundedFormula, BoundedFormula.realize_iff, Holds, ih₁, ih₂, implies_true]
  | quant q φ ih =>
    cases q <;> simp only [toBoundedFormula, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, Holds, PrenexQuantifier.Holds, ih, implies_true]

/-- Extend a renaming of bound indices under a binder, which remains the last index. -/
def extendBoundRenaming (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.snoc (Fin.castSucc ∘ ρ) (Fin.last m)

/-- Rename in-scope bound indices, extending the renaming past any inner binders. -/
def renameBound : ∀ {n m}, (Fin n → Fin m) → PrenexFormula L α n → PrenexFormula L α m
  | _, _, _, .bot => .bot
  | _, _, ρ, .equal s t => .equal (s.relabel (Sum.map id ρ)) (t.relabel (Sum.map id ρ))
  | _, _, ρ, .rel r ts => .rel r fun i ↦ (ts i).relabel (Sum.map id ρ)
  | _, _, ρ, .neg φ => .neg (renameBound ρ φ)
  | _, _, ρ, .conj φ ψ => .conj (renameBound ρ φ) (renameBound ρ ψ)
  | _, _, ρ, .disj φ ψ => .disj (renameBound ρ φ) (renameBound ρ ψ)
  | _, _, ρ, .imp φ ψ => .imp (renameBound ρ φ) (renameBound ρ ψ)
  | _, _, ρ, .iff φ ψ => .iff (renameBound ρ φ) (renameBound ρ ψ)
  | _, _, ρ, .quant q φ => .quant q (renameBound (extendBoundRenaming ρ) φ)

private theorem assignment_comp (ρ : Fin n → Fin m) (v : α → M) (xs : Fin m → M) :
    Sum.elim v xs ∘ Sum.map id ρ = Sum.elim v (xs ∘ ρ) := by
  funext i
  cases i <;> rfl

private theorem snoc_comp_extend (ρ : Fin n → Fin m) (xs : Fin m → M) (a : M) :
    Fin.snoc xs a ∘ extendBoundRenaming ρ = Fin.snoc (xs ∘ ρ) a := by
  funext i
  cases i using Fin.lastCases <;> simp [Function.comp_def, extendBoundRenaming]

/-- Evaluating a renamed formula is equivalent to precomposing its bound assignment. -/
theorem holds_renameBound [L.Structure M] (φ : PrenexFormula L α n) (v : α → M) :
    ∀ {m : ℕ} (ρ : Fin n → Fin m) (xs : Fin m → M),
      (renameBound ρ φ).Holds v xs ↔ φ.Holds v (xs ∘ ρ) := by
  induction φ with
  | bot => intros; rfl
  | equal s t =>
    intros
    simp only [renameBound, Holds, Term.realize_relabel, assignment_comp]
  | rel r ts =>
    intros
    simp only [renameBound, Holds, Term.realize_relabel, assignment_comp]
  | neg φ ih =>
    intro m ρ xs
    exact not_congr (ih ρ xs)
  | conj φ ψ ih₁ ih₂ =>
    intro m ρ xs
    exact and_congr (ih₁ ρ xs) (ih₂ ρ xs)
  | disj φ ψ ih₁ ih₂ =>
    intro m ρ xs
    exact or_congr (ih₁ ρ xs) (ih₂ ρ xs)
  | imp φ ψ ih₁ ih₂ =>
    intro m ρ xs
    exact imp_congr (ih₁ ρ xs) (ih₂ ρ xs)
  | iff φ ψ ih₁ ih₂ =>
    intro m ρ xs
    exact iff_congr (ih₁ ρ xs) (ih₂ ρ xs)
  | quant q φ ih =>
    intro m ρ xs
    apply q.holds_congr
    intro a
    exact (ih (extendBoundRenaming ρ) (Fin.snoc xs a)).trans (by rw [snoc_comp_extend])

/-- Regard a formula as lying under a fresh binder that it does not use. -/
def weaken (φ : PrenexFormula L α n) : PrenexFormula L α (n + 1) :=
  renameBound Fin.castSucc φ

@[simp]
theorem holds_weaken [L.Structure M] (φ : PrenexFormula L α n) (v : α → M)
    (xs : Fin n → M) (a : M) : (weaken φ).Holds v (Fin.snoc xs a) ↔ φ.Holds v xs := by
  unfold weaken
  rw [holds_renameBound, Fin.snoc_comp_castSucc]

/-- A formula is quantifier-free if it contains no binder. -/
def IsQuantifierFree : ∀ {n}, PrenexFormula L α n → Prop
  | _, .bot | _, .equal _ _ | _, .rel _ _ => True
  | _, .neg φ => φ.IsQuantifierFree
  | _, .conj φ ψ | _, .disj φ ψ | _, .imp φ ψ | _, .iff φ ψ =>
    φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | _, .quant _ _ => False

/-- Prenex form consists of a (possibly empty) quantifier prefix and a quantifier-free matrix. -/
inductive IsPrenex : ∀ {n : ℕ}, PrenexFormula L α n → Prop
  | matrix {n : ℕ} {φ : PrenexFormula L α n} : φ.IsQuantifierFree → IsPrenex φ
  | quant {n : ℕ} {q : PrenexQuantifier} {φ : PrenexFormula L α (n + 1)} :
    IsPrenex φ → IsPrenex (.quant q φ)

/-- One contextual prenex rewrite. The root rules expand biimplication, move a binder through
negation, or move it out of either side of conjunction, disjunction or implication.
Moving out of an implication's antecedent flips the quantifier. The remaining constructors close
the rules under replacement at any formula position. -/
inductive Step : ∀ {n : ℕ}, PrenexFormula L α n → PrenexFormula L α n → Prop
  | expandIff {n : ℕ} (φ ψ : PrenexFormula L α n) :
    Step (.iff φ ψ) (.conj (.imp φ ψ) (.imp ψ φ))
  | pushNeg {n : ℕ} (q : PrenexQuantifier) (φ : PrenexFormula L α (n + 1)) :
    Step (.neg (.quant q φ)) (.quant q.dual (.neg φ))
  | conjLeft {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α (n + 1)) (ψ : PrenexFormula L α n) :
    Step (.conj (.quant q φ) ψ) (.quant q (.conj φ (weaken ψ)))
  | conjRight {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α n) (ψ : PrenexFormula L α (n + 1)) :
    Step (.conj φ (.quant q ψ)) (.quant q (.conj (weaken φ) ψ))
  | disjLeft {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α (n + 1)) (ψ : PrenexFormula L α n) :
    Step (.disj (.quant q φ) ψ) (.quant q (.disj φ (weaken ψ)))
  | disjRight {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α n) (ψ : PrenexFormula L α (n + 1)) :
    Step (.disj φ (.quant q ψ)) (.quant q (.disj (weaken φ) ψ))
  | impLeft {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α (n + 1)) (ψ : PrenexFormula L α n) :
    Step (.imp (.quant q φ) ψ) (.quant q.dual (.imp φ (weaken ψ)))
  | impRight {n : ℕ} (q : PrenexQuantifier)
      (φ : PrenexFormula L α n) (ψ : PrenexFormula L α (n + 1)) :
    Step (.imp φ (.quant q ψ)) (.quant q (.imp (weaken φ) ψ))
  | inNeg {n : ℕ} {φ ψ : PrenexFormula L α n} : Step φ ψ → Step (.neg φ) (.neg ψ)
  | inConjLeft {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.conj φ χ) (.conj ψ χ)
  | inConjRight {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.conj χ φ) (.conj χ ψ)
  | inDisjLeft {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.disj φ χ) (.disj ψ χ)
  | inDisjRight {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.disj χ φ) (.disj χ ψ)
  | inImpLeft {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.imp φ χ) (.imp ψ χ)
  | inImpRight {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.imp χ φ) (.imp χ ψ)
  | inIffLeft {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.iff φ χ) (.iff ψ χ)
  | inIffRight {n : ℕ} {φ ψ χ : PrenexFormula L α n} : Step φ ψ → Step (.iff χ φ) (.iff χ ψ)
  | inQuant {n : ℕ} {q : PrenexQuantifier} {φ ψ : PrenexFormula L α (n + 1)} :
    Step φ ψ → Step (.quant q φ) (.quant q ψ)

/-- Each allowed contextual step preserves truth over a nonempty first-order universe. -/
theorem Step.holds_iff [L.Structure M] [Nonempty M] {φ ψ : PrenexFormula L α n}
    (h : Step φ ψ) (v : α → M) : ∀ xs : Fin n → M, φ.Holds v xs ↔ ψ.Holds v xs := by
  classical
  induction h with
  | expandIff =>
    intro xs
    exact iff_def
  | pushNeg q φ =>
    intro xs
    cases q <;> simp [Holds, PrenexQuantifier.Holds, PrenexQuantifier.dual, not_forall]
  | conjLeft q φ ψ =>
    intro xs
    by_cases h : ψ.Holds v xs <;> cases q <;> simp [Holds, PrenexQuantifier.Holds, h]
  | conjRight q φ ψ =>
    intro xs
    by_cases h : φ.Holds v xs <;> cases q <;> simp [Holds, PrenexQuantifier.Holds, h]
  | disjLeft q φ ψ =>
    intro xs
    by_cases h : ψ.Holds v xs <;> cases q <;> simp [Holds, PrenexQuantifier.Holds, h]
  | disjRight q φ ψ =>
    intro xs
    by_cases h : φ.Holds v xs <;> cases q <;> simp [Holds, PrenexQuantifier.Holds, h]
  | impLeft q φ ψ =>
    intro xs
    by_cases h : ψ.Holds v xs <;> cases q <;>
      simp [Holds, PrenexQuantifier.Holds, PrenexQuantifier.dual, h, not_forall]
  | impRight q φ ψ =>
    intro xs
    by_cases h : φ.Holds v xs <;> cases q <;> simp [Holds, PrenexQuantifier.Holds, h]
  | inNeg _ ih => intro xs; exact not_congr (ih xs)
  | inConjLeft _ ih => intro xs; exact and_congr (ih xs) Iff.rfl
  | inConjRight _ ih => intro xs; exact and_congr Iff.rfl (ih xs)
  | inDisjLeft _ ih => intro xs; exact or_congr (ih xs) Iff.rfl
  | inDisjRight _ ih => intro xs; exact or_congr Iff.rfl (ih xs)
  | inImpLeft _ ih => intro xs; exact imp_congr (ih xs) Iff.rfl
  | inImpRight _ ih => intro xs; exact imp_congr Iff.rfl (ih xs)
  | inIffLeft _ ih => intro xs; exact iff_congr (ih xs) Iff.rfl
  | inIffRight _ ih => intro xs; exact iff_congr Iff.rfl (ih xs)
  | inQuant _ ih => intro xs; exact PrenexQuantifier.holds_congr _ fun a ↦ ih (Fin.snoc xs a)

/-- **Prenex transformation preserves equivalence.** Any finite contextual rewrite sequence
preserves truth under every assignment in every nonempty structure. In particular a sentence
and any prenex form reached from it are equivalent (Waldmann, Theorem 3.9(i)). -/
theorem holds_iff_of_prenex_reduction [L.Structure M] [Nonempty M] {φ ψ : PrenexFormula L α n}
    (h : Relation.ReflTransGen Step φ ψ) (v : α → M) (xs : Fin n → M) :
    φ.Holds v xs ↔ ψ.Holds v xs := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstep.holds_iff v xs)

/-- The same rewrite soundness result for Mathlib's realization of the translated formulas. -/
theorem realize_iff_of_prenex_reduction [L.Structure M] [Nonempty M]
    {φ ψ : PrenexFormula L α n} (h : Relation.ReflTransGen Step φ ψ)
    (v : α → M) (xs : Fin n → M) :
    φ.toBoundedFormula.Realize v xs ↔ ψ.toBoundedFormula.Realize v xs := by
  simpa only [realize_toBoundedFormula] using holds_iff_of_prenex_reduction h v xs

end PrenexFormula

end FirstOrder.Language
