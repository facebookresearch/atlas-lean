/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphic

/-!
# Undecidability of equality of order types of context-free lexicographic orders

The undecided question has both answers on infinite languages: the languages `1*0` and `0*` are
different and both ordered like the natural numbers, while `0*1` has no least word and so is not
isomorphic to `1*0`. The theorem then gives that every machine that halts on all pairs of grammars
answers wrongly on some pair, that no computable Boolean function decides the question, and that
non-isomorphism is undecidable as well.
-/

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphic

open Cslib.Decidability Cslib.Language

/-! ### Grammars whose lexicographic orders are, and are not, isomorphic -/

/-- The grammar with the productions `S → t` and `S → b S`. -/
private def repeatGrammar (b : Bool) (t : List Bool) : EncodedCFG Bool :=
  ⟨0, [(0, t.map Sum.inr), (0, [Sum.inr b, Sum.inl 0])]⟩

/-- The words `bⁿt`. -/
private def repeatLang (b : Bool) (t : List Bool) : Language Bool :=
  {w | ∃ n, w = List.replicate n b ++ t}

private theorem decode_tail (t : List Bool) :
    (EncodedCFG.decodeRule (0, t.map Sum.inr)).output = t.map Symbol.terminal := by
  simp [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol, Function.comp_def]

/-- The grammar with the productions `S → t` and `S → b S` generates the words `bⁿt`. -/
private theorem mem_repeatGrammar {b : Bool} {t w : List Bool} :
    w ∈ (repeatGrammar b t).language ↔ ∃ n, w = List.replicate n b ++ t := by
  constructor
  · refine fun hw ↦ language_le_of_valuation (V := fun _ ↦ repeatLang b t) ?_ hw
    intro r hr w hw
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
    simp only [repeatGrammar, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [decode_tail, evalForm_map_terminal] at hw
      exact ⟨0, hw⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨z, ⟨n, rfl⟩, v, rfl, rfl⟩ := Language.mem_mul.mp hy
      obtain rfl : x = [b] := hx
      exact ⟨n + 1, by simp [List.replicate_succ]⟩
  · rintro ⟨n, rfl⟩
    have hval := isValuation_languageFrom (g := (repeatGrammar b t).toCFG)
    induction n with
    | zero =>
      refine hval (EncodedCFG.decodeRule (0, t.map Sum.inr))
        (EncodedCFG.mem_toCFG_rules.mpr ⟨_, by simp [repeatGrammar], rfl⟩) ?_
      rw [decode_tail, evalForm_map_terminal]
      rfl
    | succ n ih =>
      exact hval (EncodedCFG.decodeRule (0, [Sum.inr b, Sum.inl 0]))
        (EncodedCFG.mem_toCFG_rules.mpr ⟨_, by simp [repeatGrammar], rfl⟩)
        (Language.mem_mul.mpr ⟨[b], rfl, _, Language.mem_mul.mpr
          ⟨_, ih, [], Language.nil_mem_one, List.append_nil _⟩, rfl⟩)

/-- If the words `bⁿt` increase with `n`, they are ordered like the natural numbers. -/
private theorem nonempty_orderIso_nat {b : Bool} {t : List Bool}
    (h : ∀ n, List.replicate n b ++ t < List.replicate (n + 1) b ++ t) :
    Nonempty (ℕ ≃o {w // w ∈ (repeatGrammar b t).language}) := by
  let f (n : ℕ) : {w // w ∈ (repeatGrammar b t).language} :=
    ⟨List.replicate n b ++ t, mem_repeatGrammar.mpr ⟨n, rfl⟩⟩
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun n ↦ Subtype.coe_lt_coe.mp (h n)
  refine ⟨hf.orderIsoOfSurjective f fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := mem_repeatGrammar.mp hw
  exact ⟨n, rfl⟩

private theorem replicate_append_lt {b : Bool} {t t' : List Bool} (h : t < b :: t') (n : ℕ) :
    List.replicate n b ++ t < List.replicate (n + 1) b ++ t' := by
  rw [List.replicate_succ', List.append_assoc]
  exact List.append_left_lt h

/-- The languages `1*0` and `0*` have the same order type. -/
private theorem lexIsomorphic_onesZero_zeros :
    LexIsomorphic (repeatGrammar true [false]).language (repeatGrammar false []).language := by
  obtain ⟨e⟩ := nonempty_orderIso_nat (b := true) (t := [false])
    (replicate_append_lt (by decide))
  obtain ⟨e'⟩ := nonempty_orderIso_nat (b := false) (t := []) (replicate_append_lt (by decide))
  exact ⟨e.symm.trans e'⟩

/-- The languages `1*0` and `0*` are different. -/
example : (repeatGrammar true [false]).language ≠ (repeatGrammar false []).language := by
  intro h
  have hw : [true, false] ∈ (repeatGrammar false []).language :=
    h ▸ mem_repeatGrammar.mpr ⟨1, rfl⟩
  obtain ⟨n, hn⟩ := mem_repeatGrammar.mp hw
  have : true ∈ List.replicate n false ++ [] := hn ▸ List.mem_cons_self
  simp at this

/-- The infinite languages `1*0` and `0*1` have different order types: only the first has a least
word. -/
private theorem not_lexIsomorphic_onesZero_zerosOne :
    ¬LexIsomorphic (repeatGrammar true [false]).language
      (repeatGrammar false [true]).language := by
  rintro ⟨e⟩
  obtain ⟨i⟩ := nonempty_orderIso_nat (b := true) (t := [false])
    (replicate_append_lt (by decide))
  obtain ⟨n, hn⟩ := mem_repeatGrammar.mp (e (i 0)).2
  let w : {w // w ∈ (repeatGrammar false [true]).language} :=
    ⟨List.replicate (n + 1) false ++ [true], mem_repeatGrammar.mpr ⟨n + 1, rfl⟩⟩
  have hw : w < e (i 0) := by
    refine Subtype.coe_lt_coe.mp ?_
    rw [hn]
    change List.replicate (n + 1) false ++ [true] < _
    rw [List.replicate_succ', List.append_assoc]
    exact List.append_left_lt (by decide)
  have h := (i.symm.lt_iff_lt.mpr (e.symm.lt_iff_lt.mpr hw))
  simp at h

/-! ### Consequences of undecidability -/

/-- Every question about pairs of grammars that a machine decides differs from isomorphism of the
lexicographic orders on some pair. -/
private theorem exists_wrong_answer {q : EncodedCFG Bool × EncodedCFG Bool → Prop}
    (hq : TM2Decidable q) :
    ∃ g g' : EncodedCFG Bool, ¬(q (g, g') ↔ LexIsomorphic g.language g'.language) := by
  by_contra! h
  refine not_tm2Decidable_lexIsomorphic ?_
  have hq' : q = fun p : EncodedCFG Bool × EncodedCFG Bool ↦
      LexIsomorphic p.1.language p.2.language := funext fun p ↦ propext (h p.1 p.2)
  exact hq' ▸ hq

/-- No computable Boolean function decides isomorphism of the lexicographic orders. -/
example : ¬∃ d : EncodedCFG Bool × EncodedCFG Bool → Bool, Computable d ∧
    ∀ g g', d (g, g') = true ↔ LexIsomorphic g.language g'.language := by
  rintro ⟨d, hd, h⟩
  obtain ⟨g, g', hne⟩ := exists_wrong_answer (q := fun p ↦ d p = true)
    (tm2Decidable_iff_computablePred.mpr (ComputablePred.computable_iff.mpr ⟨d, hd, rfl⟩))
  exact hne (h g g')

/-- Non-isomorphism of the lexicographic orders is undecidable. -/
example : ¬TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦
    ¬LexIsomorphic p.1.language p.2.language := fun h ↦
  not_tm2Decidable_lexIsomorphic (by simpa only [not_not] using h.not)

/-- A decided question that answers correctly on `(1*0, 0*)` and on `(1*0, 0*1)` is still wrong on
another pair of grammars. -/
example {q : EncodedCFG Bool × EncodedCFG Bool → Prop} (hq : TM2Decidable q)
    (h₁ : q (repeatGrammar true [false], repeatGrammar false []))
    (h₂ : ¬q (repeatGrammar true [false], repeatGrammar false [true])) :
    ∃ p : EncodedCFG Bool × EncodedCFG Bool,
      p ≠ (repeatGrammar true [false], repeatGrammar false []) ∧
      p ≠ (repeatGrammar true [false], repeatGrammar false [true]) ∧
      ¬(q p ↔ LexIsomorphic p.1.language p.2.language) := by
  obtain ⟨g, g', h⟩ := exists_wrong_answer hq
  refine ⟨(g, g'), ?_, ?_, h⟩
  · rintro ⟨⟩
    exact h (iff_of_true h₁ lexIsomorphic_onesZero_zeros)
  · rintro ⟨⟩
    exact h (iff_of_false h₂ not_lexIsomorphic_onesZero_zerosOne)

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphic
