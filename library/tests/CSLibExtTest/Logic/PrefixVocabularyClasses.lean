/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.PrefixVocabularyClasses

/-!
# Tests for prefix decomposition and coded satisfiability

Concrete classes test finite vocabulary bounds, repeated symbols, nullary symbols, equality,
quantifier order and empty starred blocks. A corollary tests the coded-satisfiability equivalence
of `FirstOrder.Language.prefixVocabularyClass_characterization`.

## References

- Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997,
  pp. 6–8, Definition 1.3.1, doi:10.1007/978-3-642-59207-2; Grädel, *Decidable fragments of
  first-order and fixed-point logic*, slide “Prefix-vocabulary classes”.
-/

namespace CSLibExtTest.Logic.PrefixVocabularyClasses

open FirstOrder FirstOrder.Language

private def restricted : PrefixVocabularyClass where
  prefixBlocks := some [.one .all, .anyNumber .ex]
  relationBound := fun _ => 1
  functionBound := fun _ => 1
  allowsEquality := false

private def matrix : PrenexFormula prefixVocabularyLanguage Empty 2 :=
  .conj (.rel (k := 1) (4 : ℕ) (fun _ => .func (l := 1) (2 : ℕ) (fun _ => .var (.inr 0))))
    (.conj (.rel (k := 1) (4 : ℕ) (fun _ => .var (.inr 1)))
      (.conj (.rel (k := 1) (4 : ℕ) (fun _ => .func (l := 0) (2 : ℕ) Fin.elim0))
        (.rel (k := 0) (4 : ℕ) Fin.elim0)))

private theorem symbols_conj {L : Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    Cslib.Logic.FOL.formulaSymbols (φ ⊓ ψ) =
      Cslib.Logic.FOL.formulaSymbols φ ∪ Cslib.Logic.FOL.formulaSymbols ψ := by
  change (Cslib.Logic.FOL.formulaSymbols φ ∪
    (Cslib.Logic.FOL.formulaSymbols ψ ∪ ∅)) ∪ ∅ = _
  simp only [Set.union_empty]

private theorem matrix_symbols : Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula =
    {Sum.inr ⟨1, (4 : ℕ)⟩, Sum.inr ⟨0, (4 : ℕ)⟩, Sum.inl ⟨1, (2 : ℕ)⟩, Sum.inl ⟨0, (2 : ℕ)⟩} := by
  ext s
  simp [matrix, PrenexFormula.toBoundedFormula, symbols_conj,
    Cslib.Logic.FOL.formulaSymbols, Cslib.Logic.FOL.termSymbols,
    or_assoc, or_comm, or_left_comm]

private theorem matrix_relation_bound (n : ℕ) :
    {r : Σ k, prefixVocabularyLanguage.Relations k |
      Sum.inr r ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ r.1 = n}.encard ≤ 1 := by
  rw [Set.encard_le_one_iff]
  intro r s hr hs
  simp only [matrix_symbols, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sum.inr.injEq, Sum.inr_ne_inl, or_false] at hr hs
  rcases hr with ⟨hr | hr, hn⟩ <;> rcases hs with ⟨hs | hs, hm⟩ <;> subst r <;> subst s <;>
    subst n <;> simp_all

private theorem matrix_function_bound (n : ℕ) :
    {f : Σ k, prefixVocabularyLanguage.Functions k |
      Sum.inl f ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ f.1 = n}.encard ≤ 1 := by
  rw [Set.encard_le_one_iff]
  intro r s hr hs
  simp only [matrix_symbols, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Sum.inl.injEq, Sum.inl_ne_inr, false_or] at hr hs
  rcases hr with ⟨hr | hr, hn⟩ <;> rcases hs with ⟨hs | hs, hm⟩ <;> subst r <;> subst s <;>
    subst n <;> simp_all

private theorem restricted_contains :
    restricted.Contains (matrix.quantifyPrefix [.all, .ex] (n := 0)) := by
  apply (prefixVocabularyClass_characterization restricted).1 _ _ |>.mpr
  refine ⟨[.all, .ex], matrix, rfl, ?_, ?_, ?_, matrix_relation_bound, matrix_function_bound⟩
  · simp [matrix, PrenexFormula.IsQuantifierFree]
  · exact ⟨[.ex], rfl, 1, [], rfl, rfl⟩
  · simp [matrix, PrenexFormula.UsesEquality]

example : restricted.Contains
    ((PrenexFormula.rel (L := prefixVocabularyLanguage) (α := Empty) (n := 1)
      (k := 1) (4 : ℕ) (fun _ => .var (.inr 0))).quantifyPrefix [.all] (n := 0)) := by
  apply (prefixVocabularyClass_characterization restricted).1 _ _ |>.mpr
  refine ⟨[.all], _, rfl, trivial, ?_, ?_, ?_, ?_⟩
  · exact ⟨[], rfl, 0, [], rfl, rfl⟩
  · simp [PrenexFormula.UsesEquality]
  · intro n
    have hs : {r : Σ k, prefixVocabularyLanguage.Relations k |
        Sum.inr r ∈ Cslib.Logic.FOL.formulaSymbols
          (PrenexFormula.rel (L := prefixVocabularyLanguage) (α := Empty) (n := 1)
            (k := 1) (4 : ℕ) (fun _ => .var (.inr 0))).toBoundedFormula ∧
          r.1 = n} ⊆ {⟨1, (4 : ℕ)⟩} := by
      intro r hr
      simpa [PrenexFormula.toBoundedFormula, Cslib.Logic.FOL.formulaSymbols,
        Cslib.Logic.FOL.termSymbols] using hr.1
    exact (Set.encard_le_encard hs).trans (by simp [restricted])
  · intro n
    simp [PrenexFormula.toBoundedFormula, Cslib.Logic.FOL.formulaSymbols,
      Cslib.Logic.FOL.termSymbols]

example : ¬restricted.Contains (matrix.quantifyPrefix [.ex, .all] (n := 0)) := by
  intro h
  have hp := h.2.1
  simp [restricted, PrefixVocabularyClass.AllowsPrefix, PrefixBlock.Matches,
    PrenexFormula.quantifyPrefix, PrenexFormula.outerPrefix, matrix] at hp

private def equalityMatrix : PrenexFormula prefixVocabularyLanguage Empty 2 :=
  .equal (.var (.inr 0)) (.var (.inr 1))

example : ¬restricted.Contains (equalityMatrix.quantifyPrefix [.all, .ex] (n := 0)) := by
  intro h
  have he := h.2.2.1
  simp [restricted, equalityMatrix, PrenexFormula.quantifyPrefix, PrenexFormula.UsesEquality] at he

private def twoRelations : PrenexFormula prefixVocabularyLanguage Empty 2 :=
  .conj (.rel (k := 1) (4 : ℕ) (fun _ => .var (.inr 0)))
    (.rel (k := 1) (5 : ℕ) (fun _ => .var (.inr 1)))

example : ¬restricted.Contains (twoRelations.quantifyPrefix [.all, .ex] (n := 0)) := by
  intro h
  have hr := Set.encard_le_one_iff.mp (h.2.2.2.1 1)
  have h4 : Sum.inr ⟨1, (4 : ℕ)⟩ ∈ Cslib.Logic.FOL.formulaSymbols
      (twoRelations.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula := by
    simp [twoRelations, PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
      BoundedFormula.ex, BoundedFormula.not, symbols_conj, Cslib.Logic.FOL.formulaSymbols,
      Cslib.Logic.FOL.termSymbols]
  have h5 : Sum.inr ⟨1, (5 : ℕ)⟩ ∈ Cslib.Logic.FOL.formulaSymbols
      (twoRelations.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula := by
    simp [twoRelations, PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
      BoundedFormula.ex, BoundedFormula.not, symbols_conj, Cslib.Logic.FOL.formulaSymbols,
      Cslib.Logic.FOL.termSymbols]
  have he := hr ⟨1, (4 : ℕ)⟩ ⟨1, (5 : ℕ)⟩ ⟨h4, rfl⟩ ⟨h5, rfl⟩
  have hn : (⟨1, (4 : ℕ)⟩ : Σ k, prefixVocabularyLanguage.Relations k) ≠ ⟨1, (5 : ℕ)⟩ := by
    change (⟨1, 4⟩ : Σ _ : ℕ, ℕ) ≠ ⟨1, 5⟩
    decide
  exact hn he

private def twoFunctions : PrenexFormula prefixVocabularyLanguage Empty 2 :=
  .rel (k := 2) (4 : ℕ) (fun i =>
    .func (l := 1) (if i = 0 then (2 : ℕ) else (3 : ℕ)) (fun _ => .var (.inr i)))

example : ¬restricted.Contains (twoFunctions.quantifyPrefix [.all, .ex] (n := 0)) := by
  intro h
  have hf := Set.encard_le_one_iff.mp (h.2.2.2.2 1)
  have h2 : Sum.inl ⟨1, (2 : ℕ)⟩ ∈ Cslib.Logic.FOL.formulaSymbols
      (twoFunctions.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula := by
    simp [twoFunctions, PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
      BoundedFormula.ex, BoundedFormula.not, Cslib.Logic.FOL.formulaSymbols,
      Cslib.Logic.FOL.termSymbols]
  have h3 : Sum.inl ⟨1, (3 : ℕ)⟩ ∈ Cslib.Logic.FOL.formulaSymbols
      (twoFunctions.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula := by
    simp [twoFunctions, PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
      BoundedFormula.ex, BoundedFormula.not, Cslib.Logic.FOL.formulaSymbols,
      Cslib.Logic.FOL.termSymbols]
  have he := hf ⟨1, (2 : ℕ)⟩ ⟨1, (3 : ℕ)⟩ ⟨h2, rfl⟩ ⟨h3, rfl⟩
  have hn : (⟨1, (2 : ℕ)⟩ : Σ k, prefixVocabularyLanguage.Functions k) ≠ ⟨1, (3 : ℕ)⟩ := by
    change (⟨1, 2⟩ : Σ _ : ℕ, ℕ) ≠ ⟨1, 3⟩
    decide
  exact hn he

private def noConstants : PrefixVocabularyClass :=
  { restricted with functionBound := fun n => if n = 0 then 0 else 1 }

example : ¬noConstants.Contains (matrix.quantifyPrefix [.all, .ex] (n := 0)) := by
  intro h
  have hf := h.2.2.2.2 0
  have hp : 1 ≤ {f : Σ k, prefixVocabularyLanguage.Functions k |
      Sum.inl f ∈ Cslib.Logic.FOL.formulaSymbols
        (matrix.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula ∧ f.1 = 0}.encard := by
    apply Set.one_le_encard_iff_nonempty.mpr
    refine ⟨⟨0, (2 : ℕ)⟩, ?_, rfl⟩
    simp [PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
      BoundedFormula.ex, BoundedFormula.not, Cslib.Logic.FOL.formulaSymbols, matrix_symbols]
  have hn := hp.trans hf
  simp [noConstants] at hn

example (h : restricted.HasDecidableSatisfiability) :
    ∃ accepts : ℕ → Prop, Cslib.Decidability.TM2Decidable accepts ∧
      (accepts (matrix.quantifyPrefix [.all, .ex] (n := 0)).prefixVocabularyCode ↔
        ({(matrix.quantifyPrefix [.all, .ex] (n := 0)).toBoundedFormula} :
          prefixVocabularyLanguage.Theory).IsSatisfiable) := by
  obtain ⟨accepts, hdec, hcorrect⟩ :=
    (prefixVocabularyClass_characterization.{0, 0} restricted).2.mp h
  refine ⟨accepts, hdec, hcorrect [.all, .ex] matrix ?_ restricted_contains⟩
  simp [matrix, PrenexFormula.IsQuantifierFree]

private def unrestricted : PrefixVocabularyClass where
  prefixBlocks := none
  relationBound := fun _ => ⊤
  functionBound := fun _ => ⊤
  allowsEquality := true

example : unrestricted.Contains
    ((PrenexFormula.conj equalityMatrix matrix).quantifyPrefix [.ex, .all] (n := 0)) := by
  apply (prefixVocabularyClass_characterization unrestricted).1 _ _ |>.mpr
  refine ⟨[.ex, .all], _, rfl, ?_, trivial, ?_, ?_, ?_⟩
  · simp [equalityMatrix, matrix, PrenexFormula.IsQuantifierFree]
  · intro _
    rfl
  · intro n
    exact le_top
  · intro n
    exact le_top

example : ¬unrestricted.Contains
    (.conj (L := prefixVocabularyLanguage)
      (.quant .all (.rel (k := 1) (4 : ℕ) (fun _ => .var (.inr 0))))
      (.rel (k := 0) (4 : ℕ) Fin.elim0)) := by
  intro h
  cases h.1 with
  | matrix h => simp [PrenexFormula.IsQuantifierFree] at h

end CSLibExtTest.Logic.PrefixVocabularyClasses
