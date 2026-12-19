/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.LexOrder

/-!
# Tests for lexicographic orders of languages

Words over `{0,1}` are lists of booleans, `0` being `false` and `1` being `true`.

* The order `<` of `List Bool` is the lexicographic order: a proper prefix comes first, and
  otherwise the first differing letter decides.
* The words ending with `1` form a language whose lexicographic order has order type `η`, hence
  is dense; prefixing `1` to them gives an isomorphic lexicographic order.
* A two-word language is not dense, the empty language does not have order type `η`, and a
  one-word and a two-word language are not isomorphic.
-/

@[expose] public section

open Cslib.Language

namespace CSLibExtTest.Computability.Languages.LexOrder

example : ([] : List Bool) < [false] := by decide

example : ([false] : List Bool) < [false, false] := by decide

example : ([false, true] : List Bool) < [true] := by decide

example : ¬([true] : List Bool) < [false, true] := by decide

/-- `10 < 11`, read off `lex_lt_iff` at the first differing letter. -/
example : ([true, false] : List Bool) < [true, true] :=
  lex_lt_iff.2 (Or.inr ⟨[true], [], [], false, true, by decide, rfl, rfl⟩)

/-- `0 < 01`, read off `lex_lt_iff` as a proper prefix. -/
example : ([false] : List Bool) < [false, true] :=
  lex_lt_iff.2 (Or.inl ⟨[true], by simp, rfl⟩)

/-- The words over `{0,1}` that end with `1`. -/
def endsWithOne : Language Bool :=
  {w | w.getLast? = some true}

theorem mem_endsWithOne {w : List Bool} : w ∈ endsWithOne ↔ w.getLast? = some true :=
  Iff.rfl

theorem lt_append_of_ne_nil {u z : List Bool} (hz : z ≠ []) : u < u ++ z :=
  lex_lt_iff.2 (Or.inl ⟨z, hz, rfl⟩)

theorem false_cons_lt {z : List Bool} (hz : true ∈ z) : false :: z < z := by
  induction z with
  | nil => simp at hz
  | cons b z ih =>
    cases b with
    | true => exact List.cons_lt_cons_of_lt (by decide)
    | false => exact List.cons_lt_cons_self.2 (ih (by simpa using hz))

theorem endsWithOne_dense (a b : {w // w ∈ endsWithOne}) (hab : a < b) :
    ∃ c, a < c ∧ c < b := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  rw [Subtype.mk_lt_mk] at hab
  rcases lex_lt_iff.1 hab with ⟨z, hz, rfl⟩ | ⟨x, y, z, c, d, hcd, rfl, rfl⟩
  · have hz₁ : z.getLast? = some true := by
      simpa [mem_endsWithOne, List.getLast?_append, List.getLast?_eq_none_iff, hz] using hv
    refine ⟨⟨u ++ false :: z, ?_⟩, ?_, ?_⟩
    · simp [mem_endsWithOne, List.getLast?_append, List.getLast?_cons, hz₁]
    · exact Subtype.mk_lt_mk.2 (lt_append_of_ne_nil (by simp))
    · exact Subtype.mk_lt_mk.2 (List.append_left_lt (false_cons_lt (List.mem_of_getLast? hz₁)))
  · obtain ⟨rfl, rfl⟩ : c = false ∧ d = true := by
      cases c <;> cases d <;> first | exact ⟨rfl, rfl⟩ | exact absurd hcd (by decide)
    refine ⟨⟨x ++ false :: y ++ [true], by simp [mem_endsWithOne, List.getLast?_cons]⟩, ?_, ?_⟩
    · exact Subtype.mk_lt_mk.2 (lt_append_of_ne_nil (by simp))
    · refine Subtype.mk_lt_mk.2 ?_
      rw [List.append_assoc]
      exact List.append_left_lt (List.cons_lt_cons_of_lt (by decide))

theorem endsWithOne_exists_lt (a : {w // w ∈ endsWithOne}) : ∃ b, b < a := by
  obtain ⟨u, hu⟩ := a
  refine ⟨⟨u.dropLast ++ [false, true], by simp [mem_endsWithOne]⟩, Subtype.mk_lt_mk.2 ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast? true hu]
  exact List.append_left_lt (by decide)

theorem endsWithOne_exists_gt (a : {w // w ∈ endsWithOne}) : ∃ b, a < b := by
  obtain ⟨u, hu⟩ := a
  exact ⟨⟨u ++ [true], by simp [mem_endsWithOne]⟩,
    Subtype.mk_lt_mk.2 (lt_append_of_ne_nil (by simp))⟩

/-- The words ending with `1` have lexicographic order type `η`. -/
theorem hasLexOrderTypeEta_endsWithOne : HasLexOrderTypeEta endsWithOne :=
  hasLexOrderTypeEta_iff.2 ⟨⟨⟨[true], rfl⟩⟩, inferInstance, endsWithOne_dense,
    endsWithOne_exists_lt, endsWithOne_exists_gt⟩

/-- Hence their lexicographic order is dense. -/
example : IsLexDense endsWithOne :=
  hasLexOrderTypeEta_endsWithOne.isLexDense

/-- The words `1w` with `w` ending with `1`. -/
def oneThenEndsWithOne : Language Bool :=
  {w | ∃ u ∈ endsWithOne, w = true :: u}

/-- Prefixing `1` is an isomorphism of lexicographic orders. -/
theorem lexIsomorphic_endsWithOne : LexIsomorphic endsWithOne oneThenEndsWithOne := by
  refine lexIsomorphic_iff_exists_bijective_strictMono.2
    ⟨fun u ↦ ⟨true :: u.1, u.1, u.2, rfl⟩, ⟨fun u v h ↦ ?_, ?_⟩, fun u v h ↦ ?_⟩
  · simpa [Subtype.ext_iff] using h
  · rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  · exact Subtype.mk_lt_mk.2 (List.cons_lt_cons_self.2 h)

/-- So the words `1w` with `w` ending with `1` have lexicographic order type `η` too. -/
example : HasLexOrderTypeEta oneThenEndsWithOne :=
  lexIsomorphic_endsWithOne.hasLexOrderTypeEta_iff.1 hasLexOrderTypeEta_endsWithOne

/-- Any two lexicographic orders of type `η` are isomorphic. -/
example : LexIsomorphic oneThenEndsWithOne endsWithOne :=
  (lexIsomorphic_endsWithOne.hasLexOrderTypeEta_iff.1 hasLexOrderTypeEta_endsWithOne).lexIsomorphic
    hasLexOrderTypeEta_endsWithOne

/-- The language `{ε, 0}`. -/
def emptyOrZero : Language Bool :=
  {w | w = [] ∨ w = [false]}

theorem mem_emptyOrZero {w : List Bool} : w ∈ emptyOrZero ↔ w = [] ∨ w = [false] :=
  Iff.rfl

/-- The language `{ε, 0}` is not dense: nothing lies between `ε` and `0`. -/
theorem not_isLexDense_emptyOrZero : ¬IsLexDense emptyOrZero := by
  rintro ⟨-, hd⟩
  obtain ⟨⟨c, hc⟩, h₁, h₂⟩ := hd.dense ⟨[], mem_emptyOrZero.2 (Or.inl rfl)⟩
    ⟨[false], mem_emptyOrZero.2 (Or.inr rfl)⟩ (Subtype.mk_lt_mk.2 (by decide))
  rcases mem_emptyOrZero.1 hc with rfl | rfl
  · exact absurd (Subtype.mk_lt_mk.1 h₁) (by decide)
  · exact absurd (Subtype.mk_lt_mk.1 h₂) (by decide)

/-- So `{ε, 0}` does not have lexicographic order type `η`. -/
example : ¬HasLexOrderTypeEta emptyOrZero :=
  fun h ↦ not_isLexDense_emptyOrZero h.isLexDense

/-- The empty language does not have lexicographic order type `η`. -/
example : ¬HasLexOrderTypeEta (0 : Language Bool) :=
  fun ⟨e⟩ ↦ Language.notMem_zero _ (e.symm 0).2

/-- The language `{0}`. -/
def onlyZero : Language Bool :=
  {w | w = [false]}

/-- The language `{0, 1}`. -/
def zeroOrOne : Language Bool :=
  {w | w = [false] ∨ w = [true]}

theorem mem_zeroOrOne {w : List Bool} : w ∈ zeroOrOne ↔ w = [false] ∨ w = [true] :=
  Iff.rfl

/-- A one-word and a two-word language have nonisomorphic lexicographic orders. -/
example : ¬LexIsomorphic onlyZero zeroOrOne := by
  rintro ⟨e⟩
  let a : {w // w ∈ zeroOrOne} := ⟨[false], mem_zeroOrOne.2 (Or.inl rfl)⟩
  let b : {w // w ∈ zeroOrOne} := ⟨[true], mem_zeroOrOne.2 (Or.inr rfl)⟩
  have h : e.symm a = e.symm b := Subtype.ext ((e.symm a).2.trans (e.symm b).2.symm)
  exact absurd (congrArg Subtype.val (e.symm.injective h)) (by decide)

/-- The lexicographic order of a language is isomorphic to itself. -/
example : LexIsomorphic endsWithOne endsWithOne :=
  LexIsomorphic.refl _

end CSLibExtTest.Computability.Languages.LexOrder
