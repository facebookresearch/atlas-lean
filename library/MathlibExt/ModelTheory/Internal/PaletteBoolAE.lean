/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.PaletteTraces
import Mathlib.Basic.Finite.Sum

/-! # Traces for Boolean combinations of universal-existential formulas -/

@[expose] public section

namespace Palette
open FirstOrder Language
attribute [local instance] groupLanguageStructure
variable {r n : ℕ} {β : Type}

/-- Formulas with at most `k` universal quantifiers in front of an existential formula. -/
inductive IsAEBlock : ℕ → ∀ {n}, groupLanguage.BoundedFormula β n → Prop
  | ex {k n : ℕ} {φ : groupLanguage.BoundedFormula β n} (h : φ.IsExistential) : IsAEBlock k φ
  | all {k n : ℕ} {φ : groupLanguage.BoundedFormula β (n + 1)} (h : IsAEBlock k φ) :
      IsAEBlock (k + 1) φ.all

/-- Formulas built by implication from those of a class `C`; if falsity lies in `C`, these are the
Boolean combinations of formulas of `C`. -/
inductive BoolOf (C : ∀ n, groupLanguage.BoundedFormula β n → Prop) :
    ∀ {n}, groupLanguage.BoundedFormula β n → Prop
  | base {n : ℕ} {φ : groupLanguage.BoundedFormula β n} (h : C n φ) : BoolOf C φ
  | imp {n : ℕ} {φ ψ : groupLanguage.BoundedFormula β n} (h₁ : BoolOf C φ) (h₂ : BoolOf C ψ) :
      BoolOf C (φ.imp ψ)

end Palette

namespace Palette.Internal
open FirstOrder Language Merz
attribute [local instance] groupLanguageStructure
variable {r n : ℕ} {β : Type}

/-- Falsity has finite traces. -/
private lemma trace_falsum :
    Trace r (BoundedFormula.falsum : groupLanguage.BoundedFormula β n) := by
  intro ι _
  refine ⟨ι → Prop, inferInstance, fun u i => u i = 1, ?_⟩
  intro u v h p w hp hw
  have hz : ∀ i, u i = 1 ↔ v i = 1 := fun i => iff_of_eq (congrFun h i)
  exact ⟨fun h => h.elim, fun i => val_label hz _ (hp i), fun i => val_label hz _ (hw i)⟩

/-- Finite traces are kept by implication. -/
private lemma trace_imp {φ ψ : groupLanguage.BoundedFormula β n} (h₁ : Trace r φ) (h₂ : Trace r ψ) :
    Trace r (φ.imp ψ) := by
  intro ι _
  obtain ⟨D₁, hD₁, c₁, e₁⟩ := h₁ ι
  obtain ⟨D₂, hD₂, c₂, e₂⟩ := h₂ ι
  refine ⟨D₁ × D₂, inferInstance, fun u => (c₁ u, c₂ u), ?_⟩
  intro u u' he p v hp hv
  obtain ⟨g, hp', hv'⟩ := e₂ u u' (congrArg Prod.snd he) p v hp hv
  refine ⟨?_, hp', hv'⟩
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
  exact fun ht ha => g (ht ((e₁ u' u (congrArg Prod.fst he.symm) p v hp' hv').1 ha))

/-- For `r ≥ 1`, quantifier-free formulas have finite traces. -/
private lemma trace_qf [Nonempty (Fin r)] {φ : groupLanguage.BoundedFormula β n} (h : φ.IsQF) :
    Trace r φ := by
  induction h with
  | falsum => exact trace_falsum
  | of_isAtomic h =>
    cases h with
    | equal s t => exact trace_eq s t
    | rel R _ => exact nomatch R
  | imp _ _ ih₁ ih₂ => exact trace_imp ih₁ ih₂

/-- Short counterexamples depend only on the truth values of the formula. -/
lemma short_congr {φ ψ : groupLanguage.BoundedFormula β (n + 1)}
    (h : ∀ (p : β → F r) (v : Fin (n + 1) → F r), φ.Realize p v ↔ ψ.Realize p v)
    (hs : Short r φ) : Short r ψ := by
  intro ι _
  obtain ⟨k, hk⟩ := hs ι
  refine ⟨k, fun u p v hp hv hn => ?_⟩
  have hn' : ¬ φ.all.Realize p v := by
    rw [BoundedFormula.realize_all] at hn ⊢
    exact fun ha => hn fun y => (h p _).1 (ha y)
  obtain ⟨y, z, hc, hy⟩ := hk u p v hp hv hn'
  exact ⟨y, z, hc, fun hy' => hy ((h p _).2 hy')⟩

/-- The negation of an existential formula is equivalent to a universal formula. -/
private lemma exists_univ_of_ex {φ : groupLanguage.BoundedFormula β n} (h : φ.IsExistential) :
    ∃ ψ : groupLanguage.BoundedFormula β n, ψ.IsUniversal ∧
      ∀ (p : β → F r) (v : Fin n → F r), ψ.Realize p v ↔ ¬ φ.Realize p v := by
  induction h with
  | of_isQF h => exact ⟨_, .of_isQF h.not, fun p v => BoundedFormula.realize_not⟩
  | ex _ ih =>
    obtain ⟨ψ, hψ, he⟩ := ih
    refine ⟨ψ.all, hψ.all, fun p v => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_ex, not_exists]
    exact forall_congr' fun y => he p _

/-- For `r ≥ 1`, existential formulas have finite traces. -/
lemma trace_ex [Nonempty (Fin r)] {φ : groupLanguage.BoundedFormula β n}
    (h : φ.IsExistential) : Trace r φ := by
  induction h with
  | of_isQF h => exact trace_qf h
  | @ex m χ hχ ih =>
    obtain ⟨ψ, hψ, he⟩ := exists_univ_of_ex (r := r) hχ
    have hs : Short r χ.not :=
      short_congr (fun p v => (he p v).trans BoundedFormula.realize_not.symm) (short_universal hψ)
    exact trace_imp (trace_all (trace_imp ih trace_falsum) hs) trace_falsum

/-- For `r ≥ 2`, formulas with at most one universal quantifier over an existential one have finite
traces. -/
lemma trace_ae1 (hr : 2 ≤ r) [Finite β] {φ : groupLanguage.BoundedFormula β n} (h : IsAEBlock 1 φ) :
    Trace r φ := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  cases h with
  | ex h => exact trace_ex h
  | all h =>
    cases h with
    | ex h => exact trace_all (trace_ex h) (short_existential hr h)

/-- Finite traces pass from a class to its Boolean combinations. -/
lemma trace_boolOf {C : ∀ n, groupLanguage.BoundedFormula β n → Prop}
    (hC : ∀ n (φ : groupLanguage.BoundedFormula β n), C n φ → Trace r φ)
    {φ : groupLanguage.BoundedFormula β n} (h : BoolOf C φ) : Trace r φ := by
  induction h with
  | base h => exact hC _ _ h
  | imp _ _ ih₁ ih₂ => exact trace_imp ih₁ ih₂

/-- For `r ≥ 2`, a formula with finite traces does not define the derived subgroup, whatever its
finitely many parameters `q`. -/
theorem not_defines_of_trace (hr : 2 ≤ r) [Finite β] (q : β → F r)
    {φ : groupLanguage.Formula (β ⊕ Fin 1)} (hT : Trace r φ) :
    ¬ ∀ g : F r, φ.Realize (Sum.elim q fun _ => g) ↔ g ∈ commutator (F r) := by
  classical
  intro hφ
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨ι, hf, u, hu⟩ := common_palette q
  choose p hp he using hu
  obtain ⟨D, hD, c, hc⟩ := hT (Plus ι)
  have htest : ∀ m n : ℕ,
      φ.Realize (ev (pal u n) ∘ Sum.elim (fixed ∘ p) (fun _ => test a b (m + 1))) ↔ m = n := by
    intro m n
    have e : ev (pal u n) ∘ Sum.elim (fixed ∘ p) (fun _ : Fin 1 => test a b (m + 1)) =
        Sum.elim q (fun _ => ev (pal u n) (test a b (m + 1))) := by
      funext x
      rcases x with i | i
      · simp only [Function.comp_apply, Sum.elim_inl, pal, fixed, ev_extend, he]
      · rfl
    rw [e]
    exact (hφ _).trans (test_comm u hab m n)
  have hinj : Function.Injective (fun m => c (pal u m)) := by
    intro m n hm
    apply (htest m n).mp
    have good := (hc _ _ hm (Sum.elim (fixed ∘ p) (fun _ => test a b (m + 1))) Fin.elim0 (by
      rintro (i | i)
      · simp only [Sum.elim_inl, Function.comp_apply, fixed, pal, label_extend, hp]
      · exact test_valid u hab _ _) (fun i => Fin.elim0 i)).1
    have source := (htest m m).mpr rfl
    unfold Formula.Realize at source ⊢
    convert good (by convert source using 1) using 1
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

end Palette.Internal
