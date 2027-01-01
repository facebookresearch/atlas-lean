/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerProofLengthDefs

/-!
# Translating proofs between languages

A partial map of symbols (`SymMap`) translates terms, formulas and proofs from one language to
another: a term whose head symbol has no image becomes a designated constant, and an atomic formula
whose relation symbol has no image becomes falsity. If the axioms translate into the target theory,
then the translation of a proof is a proof (`SymMap.isProof`).

Let the symbols of a language `L` have natural-number codes. Then `toRaw`, which replaces symbols by
their codes, translates formulas of `L` into formulas of `RawLang`, whose symbols are the codes
themselves. The return translation `ofRaw` uses a designated constant of `L` for the terms whose
head is no code; it undoes `toRaw` if the symbol codes are injective at each arity
(`ofRaw_form_toRaw`).
-/

@[expose] public section

namespace Cslib.Logic.PresburgerProofLength.Internal

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinWanted Cslib.Logic.PresburgerProofLengthWanted

/- A partial map from the symbols of `L` to those of `L'`; the constant `z` stands for the terms
whose head symbol has no image. -/
structure SymMap (L L' : Language) where
  fn : ∀ n, L.Functions n → Option (L'.Functions n)
  rl : ∀ n, L.Relations n → Option (L'.Relations n)
  z : L'.Functions 0

namespace SymMap

variable {L L' : Language} (θ : SymMap L L') {α β : Type*}

/- The translation of a term. -/
def term : L.Term β → L'.Term β
  | .var x => .var x
  | .func (l := k) f ts =>
    match θ.fn k f with
    | some g => .func g fun i => term (ts i)
    | none => .func θ.z Fin.elim0

/- The translation of a formula. -/
def form : ∀ {n : ℕ}, L.BoundedFormula α n → L'.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (θ.term s) (θ.term t)
  | _, .rel (l := k) r ts =>
    match θ.rl k r with
    | some r' => .rel r' fun i => θ.term (ts i)
    | none => .falsum
  | _, .imp φ ψ => .imp (form φ) (form ψ)
  | _, .all φ => .all (form φ)

private theorem term_relabel {γ : Type*} (g : β → γ) (t : L.Term β) :
    θ.term (t.relabel g) = (θ.term t).relabel g := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.relabel, term]
    split
    · simp only [Term.relabel, ih]
    · simp only [Term.relabel]
      exact congrArg _ (Subsingleton.elim _ _)

private theorem term_instantiateTerm (t : L.Term α) {m : ℕ} (s : L.Term (α ⊕ Fin (m + 1))) :
    θ.term (FOL.instantiateTerm t s) = FOL.instantiateTerm (θ.term t) (θ.term s) := by
  induction s with
  | var x =>
    rcases x with a | i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact θ.term_relabel _ t
      · rfl
  | func f ts ih =>
    simp only [FOL.instantiateTerm_func, term]
    split
    · simp only [FOL.instantiateTerm_func, ih]
    · simp only [FOL.instantiateTerm_func]
      exact congrArg _ (Subsingleton.elim _ _)

private theorem form_instantiate (t : L.Term α) {m : ℕ} (φ : L.BoundedFormula α (m + 1)) :
    θ.form (FOL.instantiate t φ) = FOL.instantiate (θ.term t) (θ.form φ) := by
  match m, φ with
  | _, .falsum => simp only [FOL.instantiate_falsum, form]
  | _, .equal s₁ s₂ => simp only [FOL.instantiate_equal, form, term_instantiateTerm]
  | _, .rel r ts =>
    simp only [FOL.instantiate_rel, form]
    split
    · simp only [FOL.instantiate_rel, term_instantiateTerm]
    · simp only [FOL.instantiate_falsum]
  | _, .imp φ ψ => simp only [FOL.instantiate_imp, form, form_instantiate t φ, form_instantiate t ψ]
  | _, .all φ => simp only [FOL.instantiate_all, form, form_instantiate t φ]

private theorem form_rename {γ : Type*} (g : α → γ) {n : ℕ} (φ : L.BoundedFormula α n) :
    θ.form (FOL.rename g φ) = FOL.rename g (θ.form φ) := by
  induction φ with
  | falsum => rfl
  | equal s t => simp only [FOL.rename_equal, form, FOL.renameTerm, term_relabel]
  | rel r ts =>
    simp only [FOL.rename_rel, form]
    split
    · simp only [FOL.rename_rel, FOL.renameTerm, term_relabel]
    · rfl
  | imp φ ψ hφ hψ => simp only [FOL.rename_imp, form, hφ, hψ]
  | all φ ih => simp only [FOL.rename_all, form, ih]

private theorem form_relabel (g : α → β) (φ : L.Formula α) :
    θ.form (φ.relabel g) = Formula.relabel g (θ.form φ) := by
  rw [FOL.formula_relabel_eq_rename, form_rename]
  exact (FOL.formula_relabel_eq_rename g (θ.form φ)).symm

private theorem varFinsetLeft_term_subset [DecidableEq α] {n : ℕ} (t : L.Term (α ⊕ Fin n)) :
    (θ.term t).varFinsetLeft ⊆ t.varFinsetLeft := by
  induction t with
  | var x => rcases x with a | i <;> exact Finset.Subset.refl _
  | func f ts ih =>
    simp only [term]
    split
    · simp only [Term.varFinsetLeft]
      exact Finset.biUnion_mono fun i _ => ih i
    · simp [Term.varFinsetLeft]

private theorem freeVarFinset_form_subset [DecidableEq α] {n : ℕ} (φ : L.BoundedFormula α n) :
    (θ.form φ).freeVarFinset ⊆ φ.freeVarFinset := by
  induction φ with
  | falsum => exact Finset.Subset.refl _
  | equal s t =>
    exact Finset.union_subset_union (θ.varFinsetLeft_term_subset s) (θ.varFinsetLeft_term_subset t)
  | rel r ts =>
    simp only [form]
    split
    · exact Finset.biUnion_mono fun i _ => θ.varFinsetLeft_term_subset (ts i)
    · exact Finset.empty_subset _
  | imp φ ψ hφ hψ => exact Finset.union_subset_union hφ hψ
  | all φ ih => exact ih

/- The translation of a rule. -/
def rule : ProofRule L → ProofRule L'
  | .hypothesis i => .hypothesis i
  | .theory σ => .theory (θ.form σ)
  | .impIntro φ ψ i => .impIntro (θ.form φ) (θ.form ψ) i
  | .impElim φ i j => .impElim (θ.form φ) i j
  | .reductio i => .reductio i
  | .allIntro φ x i => .allIntro (θ.form φ) x i
  | .allElim φ t i => .allElim (θ.form φ) (θ.term t) i
  | .reflexivity t => .reflexivity (θ.term t)
  | .substitution φ s t i j => .substitution (θ.form φ) (θ.term s) (θ.term t) i j

/- The translation of a line of a proof. -/
def line (l : ProofLine L) : ProofLine L' :=
  ⟨l.hypotheses.map θ.form, θ.form l.conclusion, θ.rule l.rule⟩

/- The translation of a sequent. -/
private def seq (s : List (L.Formula ℕ) × L.Formula ℕ) : List (L'.Formula ℕ) × L'.Formula ℕ :=
  (s.1.map θ.form, θ.form s.2)

variable {θ} {AX : L.Theory} {AX' : L'.Theory}

private theorem getElem?_seq {prev : List (List (L.Formula ℕ) × L.Formula ℕ)} {i : ℕ}
    {s : List (L.Formula ℕ) × L.Formula ℕ} (h : prev[i]? = some s) :
    (prev.map θ.seq)[i]? = some (θ.seq s) := by
  rw [List.getElem?_map, h]
  rfl

private theorem form_termEqual (s t : L.Term α) :
    θ.form (s.equal t) = (θ.term s).equal (θ.term t) := by
  simp only [Term.equal, Term.bdEqual, form, term_relabel]

private theorem valid_rule (hAX : ∀ σ ∈ AX, θ.form σ ∈ AX')
    {prev : List (List (L.Formula ℕ) × L.Formula ℕ)} {Γ : List (L.Formula ℕ)} {χ : L.Formula ℕ}
    {ρ : ProofRule L} (h : ρ.Valid AX prev Γ χ) :
    (θ.rule ρ).Valid AX' (prev.map θ.seq) (Γ.map θ.form) (θ.form χ) := by
  cases ρ with
  | hypothesis i =>
    change (Γ.map θ.form)[i]? = some _
    rw [List.getElem?_map, show Γ[i]? = some χ from h]
    rfl
  | theory σ =>
    obtain ⟨h1, rfl⟩ := h
    exact ⟨hAX σ h1, θ.form_relabel _ σ⟩
  | impIntro φ ψ i =>
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, getElem?_seq h⟩
  | impElim φ i j => exact ⟨getElem?_seq h.1, getElem?_seq h.2⟩
  | reductio i => exact getElem?_seq (θ := θ) (show prev[i]? = some _ from h)
  | allIntro φ x i =>
    obtain ⟨rfl, h1, h2, h3⟩ := h
    refine ⟨rfl, fun ψ hψ hx => ?_, fun hx => h2 (θ.freeVarFinset_form_subset φ hx), ?_⟩
    · obtain ⟨ψ, h4, rfl⟩ := List.mem_map.1 hψ
      exact h1 ψ h4 (θ.freeVarFinset_form_subset ψ hx)
    · refine (getElem?_seq h3).trans ?_
      rw [seq, form_instantiate]
      rfl
  | allElim φ t i =>
    obtain ⟨rfl, h⟩ := h
    exact ⟨θ.form_instantiate t φ, getElem?_seq h⟩
  | reflexivity t =>
    obtain rfl : χ = t.equal t := h
    exact form_termEqual t t
  | substitution φ s t i j =>
    obtain ⟨rfl, h1, h2⟩ := h
    refine ⟨θ.form_instantiate t φ, (getElem?_seq h1).trans ?_, (getElem?_seq h2).trans ?_⟩
    · rw [seq, form_termEqual]
    · rw [seq, form_instantiate]

private theorem validProof (hAX : ∀ σ ∈ AX, θ.form σ ∈ AX') {p : List (ProofLine L)}
    (h : ValidProof AX p) : ValidProof AX' (p.map θ.line) := by
  induction p with
  | nil => trivial
  | cons l p ih =>
    refine ⟨?_, ih h.2⟩
    have h1 := valid_rule hAX h.1
    rw [List.map_map] at h1 ⊢
    exact h1

/- If the axioms translate into the target theory, then the translation of a proof is a proof. -/
theorem isProof (hAX : ∀ σ ∈ AX, θ.form σ ∈ AX') {σ : L.Sentence} {p : List (ProofLine L)}
    (h : IsProof AX σ p) : IsProof AX' (θ.form σ) (p.map θ.line) := by
  refine ⟨validProof hAX h.1, ?_⟩
  have h1 := congrArg (Option.map θ.seq) h.2
  rw [Option.map_map] at h1
  rw [List.head?_map, Option.map_map]
  refine h1.trans ?_
  rw [Option.map_some, seq, form_relabel]
  rfl

end SymMap

/-! ### The language of codes -/

/- The language whose function and relation symbols of each arity are the natural numbers. -/
abbrev RawLang : Language.{0, 0} := ⟨fun _ => ℕ, fun _ => ℕ⟩

/- The codes of the symbols of `RawLang`. -/
abbrev rawCode : ∀ _ : ℕ, ℕ → ℕ := fun _ c => c

variable {L : Language} (fc : ∀ n, L.Functions n → ℕ) (rc : ∀ n, L.Relations n → ℕ)

/- Replacing the symbols of `L` by their codes. -/
def toRaw : SymMap L RawLang := ⟨fun n f => some (fc n f), fun n r => some (rc n r), (0 : ℕ)⟩

/- Replacing codes by the symbols they stand for, and the terms whose head is no code by the
constant `z`. -/
noncomputable def ofRaw (z : L.Functions 0) : SymMap RawLang L :=
  ⟨fun n => Function.partialInv (fc n), fun n => Function.partialInv (rc n), z⟩

private theorem encodeExtendedTerm_toRaw {n : ℕ} (t : L.Term (ℕ ⊕ Fin n)) :
    encodeExtendedTerm (L := RawLang) rawCode ((toRaw fc rc).term t) = encodeExtendedTerm fc t := by
  induction t with
  | var x => rcases x with x | i <;> rfl
  | func f ts ih =>
    simp only [SymMap.term, toRaw, encodeExtendedTerm] at ih ⊢
    simp only [ih]

private theorem encodeExtendedFormula_toRaw {n : ℕ} (φ : L.BoundedFormula ℕ n) :
    encodeExtendedFormula (L := RawLang) rawCode rawCode ((toRaw fc rc).form φ) =
      encodeExtendedFormula fc rc φ := by
  induction φ with
  | falsum => rfl
  | equal s t => simp only [SymMap.form, encodeExtendedFormula, encodeExtendedTerm_toRaw]
  | rel r ts =>
    have h := fun i => encodeExtendedTerm_toRaw fc rc (ts i)
    simp only [toRaw] at h
    simp only [SymMap.form, toRaw, encodeExtendedFormula, h]
  | imp φ ψ hφ hψ => simp only [SymMap.form, encodeExtendedFormula, hφ, hψ]
  | all φ ih => simp only [SymMap.form, encodeExtendedFormula, ih]

theorem encodeExtendedSentence_toRaw (σ : L.Sentence) :
    encodeExtendedSentence (L := RawLang) rawCode rawCode ((toRaw fc rc).form σ) =
      encodeExtendedSentence fc rc σ := by
  rw [encodeExtendedSentence, ← SymMap.form_relabel, encodeExtendedFormula_toRaw]
  rfl

private theorem encodeFreeTerm_toRaw (t : L.Term ℕ) :
    encodeFreeTerm (L := RawLang) rawCode ((toRaw fc rc).term t) = encodeFreeTerm fc t := by
  rw [encodeFreeTerm, ← SymMap.term_relabel, encodeExtendedTerm_toRaw]
  rfl

private theorem encodeProofRule_toRaw (ρ : ProofRule L) :
    encodeProofRule (L := RawLang) rawCode rawCode ((toRaw fc rc).rule ρ) =
      encodeProofRule fc rc ρ := by
  cases ρ <;> simp only [SymMap.rule, encodeProofRule, encodeExtendedFormula_toRaw,
    encodeExtendedSentence_toRaw, encodeFreeTerm_toRaw]

theorem proofLength_toRaw (p : List (ProofLine L)) :
    proofLength (L := RawLang) rawCode rawCode (p.map (toRaw fc rc).line) =
      proofLength fc rc p := by
  have h : ∀ l : ProofLine L,
      encodeProofLine (L := RawLang) rawCode rawCode ((toRaw fc rc).line l) =
        encodeProofLine fc rc l := fun l => by
    simp only [encodeProofLine, SymMap.line, List.length_map, List.flatMap_map,
      encodeExtendedFormula_toRaw, encodeProofRule_toRaw]
  simp only [proofLength, List.length_map, List.flatMap_map, h]

/- The map from the symbols of `L₀` to the codes of their images in `L`. -/
def codeHom {L₀ : Language} (ι : L₀ →ᴸ L) : L₀ →ᴸ RawLang :=
  ⟨fun {n} f => fc n (ι.onFunction f), fun {n} r => rc n (ι.onRelation r)⟩

private theorem toRaw_onTerm {L₀ : Language} (ι : L₀ →ᴸ L) {β : Type*} (t : L₀.Term β) :
    (toRaw fc rc).term (ι.onTerm t) = (codeHom fc rc ι).onTerm t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [toRaw] at ih
    simp only [LHom.onTerm, SymMap.term, toRaw, ih]
    rfl

theorem toRaw_onBoundedFormula {L₀ : Language} (ι : L₀ →ᴸ L) {α : Type*} {n : ℕ}
    (φ : L₀.BoundedFormula α n) :
    (toRaw fc rc).form (ι.onBoundedFormula φ) = (codeHom fc rc ι).onBoundedFormula φ := by
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, SymMap.form, toRaw_onTerm]
  | rel r ts =>
    have h := fun i => toRaw_onTerm fc rc ι (ts i)
    simp only [toRaw] at h
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, SymMap.form, toRaw,
      Function.comp_apply, h]
    rfl
  | imp φ ψ hφ hψ => simp only [LHom.onBoundedFormula, SymMap.form, hφ, hψ]
  | all φ ih => simp only [LHom.onBoundedFormula, SymMap.form, ih]

variable {fc rc}

private theorem ofRaw_term_toRaw (hfc : ∀ n, Function.Injective (fc n)) (z : L.Functions 0)
    {β : Type*} (t : L.Term β) : (ofRaw fc rc z).term ((toRaw fc rc).term t) = t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [SymMap.term, toRaw, ofRaw] at ih ⊢
    rw [Function.partialInv_left (hfc _)]
    simp only [ih]

theorem ofRaw_form_toRaw (hfc : ∀ n, Function.Injective (fc n))
    (hrc : ∀ n, Function.Injective (rc n)) (z : L.Functions 0) {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : (ofRaw fc rc z).form ((toRaw fc rc).form φ) = φ := by
  induction φ with
  | falsum => rfl
  | equal s t => simp only [SymMap.form, ofRaw_term_toRaw hfc]
  | rel r ts =>
    have h := fun i => ofRaw_term_toRaw (rc := rc) hfc z (ts i)
    simp only [toRaw, ofRaw] at h
    simp only [SymMap.form, toRaw, ofRaw]
    rw [Function.partialInv_left (hrc _)]
    simp only [h]
  | imp φ ψ hφ hψ => simp only [SymMap.form, hφ, hψ]
  | all φ ih => simp only [SymMap.form, ih]

end Cslib.Logic.PresburgerProofLength.Internal
