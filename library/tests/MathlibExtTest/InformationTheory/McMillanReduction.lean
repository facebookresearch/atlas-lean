/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.McMillanReduction
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators
open MathlibExt.InformationTheory.KraftMcMillan

namespace MathlibExtTest.InformationTheory.McMillanReductionTests

/-! The code `false ↦ 0`, `true ↦ 01` is the test that matters here: `0` is a prefix of
`01`, so it is not prefix-free, but a `1` can only belong to the second codeword, so no
concatenation is ambiguous. -/

private def code : Bool → List Bool
  | false => [false]
  | true => [false, true]

/-- A concatenation of `0` and `01` never starts with `1`. -/
private theorem flatten_ne_cons_true {words : List (List Bool)}
    (h : ∀ word ∈ words, word ∈ ({[false], [false, true]} : Set (List Bool)))
    (rest : List Bool) : words.flatten ≠ true :: rest := by
  cases words with
  | nil => simp
  | cons word words =>
      have hword := h word List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hword
      rcases hword with rfl | rfl <;> simp

private theorem uniquelyDecodable_pair :
    InformationTheory.IsUniquelyDecodable ({[false], [false, true]} : Set (List Bool)) := by
  intro first
  induction first with
  | nil =>
      intro second _ hsecond hflat
      cases second with
      | nil => rfl
      | cons word _ =>
          have hword := hsecond word List.mem_cons_self
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hword
          rcases hword with rfl | rfl <;> simp at hflat
  | cons word first ih =>
      intro second hfirst hsecond hflat
      cases second with
      | nil =>
          have hword := hfirst word List.mem_cons_self
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hword
          rcases hword with rfl | rfl <;> simp at hflat
      | cons other second =>
          have hword := hfirst word List.mem_cons_self
          have hother := hsecond other List.mem_cons_self
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hword hother
          have hfirst' : ∀ w ∈ first, w ∈ ({[false], [false, true]} : Set (List Bool)) :=
            fun w hw => hfirst w (List.mem_cons_of_mem _ hw)
          have hsecond' : ∀ w ∈ second, w ∈ ({[false], [false, true]} : Set (List Bool)) :=
            fun w hw => hsecond w (List.mem_cons_of_mem _ hw)
          simp only [List.flatten_cons] at hflat
          rcases hword with rfl | rfl <;> rcases hother with rfl | rfl
          · congr 1
            exact ih second hfirst' hsecond' (List.append_cancel_left hflat)
          · exact absurd (List.append_cancel_left hflat) (flatten_ne_cons_true hfirst' _)
          · exact absurd (List.append_cancel_left hflat.symm) (flatten_ne_cons_true hsecond' _)
          · congr 1
            exact ih second hfirst' hsecond' (List.append_cancel_left hflat)

private theorem range_code : Set.range code = {[false], [false, true]} := by
  ext word
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp [code]
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

private theorem code_injective : Function.Injective code := by
  intro first second h
  cases first <;> cases second <;> simp [code] at h ⊢

example : ¬ MathlibExt.InformationTheory.IsPrefixFree code :=
  fun h => h (a₁ := false) (a₂ := true) (by decide) ⟨[true], rfl⟩

/-- McMillan's reduction on a code that is not already prefix-free: some prefix-free binary
code keeps the lengths `1` and `2` at the symbols that had them. -/
example : ∃ code' : Bool → List Bool,
    MathlibExt.InformationTheory.IsPrefixFree code' ∧
      (code' false).length = 1 ∧ (code' true).length = 2 := by
  obtain ⟨code', hprefixFree, hlength⟩ :=
    exists_prefixFree_sameLengths_of_uniquelyDecodable_bool code code_injective
      (range_code ▸ uniquelyDecodable_pair)
  exact ⟨code', hprefixFree, hlength false, hlength true⟩

/-- The lengths of that code satisfy Kraft's inequality, summed over symbols. -/
example : ∑ b : Bool, (1 : ℝ) / (Fintype.card Bool : ℝ) ^ (code b).length ≤ 1 :=
  sum_one_div_card_pow_length_le_one_of_uniquelyDecodable code (by decide) code_injective
    (range_code ▸ uniquelyDecodable_pair)

/-! Injectivity cannot be dropped. Three symbols sharing the codeword `0` have a uniquely
decodable range, since the range is a singleton, but three binary codewords of length one
are never prefix-free. -/

example : InformationTheory.IsUniquelyDecodable (Set.range fun _ : Fin 3 => [false]) := by
  have hrange : Set.range (fun _ : Fin 3 => [false]) = {[false]} := by
    ext word
    simp
  rw [hrange]
  have hpf : InformationTheory.IsPrefixFree ({[false]} : Set (List Bool)) := by
    intro x hx y hy _
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  exact hpf.isUniquelyDecodable (by simp)

example : ¬ ∃ code' : Fin 3 → List Bool,
    MathlibExt.InformationTheory.IsPrefixFree code' ∧ ∀ a, (code' a).length = 1 := by
  intro h
  have hle := (kraft_mcmillan_lengths (α := Fin 3) (β := Bool) (fun _ => 1) (by decide)).mp h
  rw [Fin.sum_univ_three] at hle
  norm_num at hle

/-- The reduction is not specific to binary codes, and the source alphabet only has to be
finite. -/
example {α β : Type*} [Finite α] [Fintype β] (c : α → List β) (hq : 2 ≤ Fintype.card β)
    (hinj : Function.Injective c)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range c)) :
    ∃ c' : α → List β,
      MathlibExt.InformationTheory.IsPrefixFree c' ∧
        ∀ a, (c' a).length = (c a).length :=
  exists_prefixFree_sameLengths_of_uniquelyDecodable c hq hinj hud

end MathlibExtTest.InformationTheory.McMillanReductionTests
