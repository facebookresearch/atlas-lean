/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanUniquelyDecodable
public meta import CSLibExt.Algorithms.Lean.Greedy.HuffmanUniquelyDecodable
import Mathlib.InformationTheory.Coding.PrefixFree

public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.privateModule false

namespace Cslib.Algorithms.Lean.HuffmanUniquelyDecodableTests

/-! The competitor `false ↦ 0`, `true ↦ 01` is uniquely decodable but not prefix-free, so
`huffman_optimal_prefixFree` cannot compare Huffman against it. -/

private def competitor : Bool → List Bool
  | false => [false]
  | true => [false, true]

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

private theorem competitor_injective : Function.Injective competitor := by
  intro first second h
  cases first <;> cases second <;> simp [competitor] at h ⊢

private theorem range_competitor : Set.range competitor = {[false], [false, true]} := by
  ext word
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp [competitor]
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- Restricting a globally injective, uniquely decodable code to the input symbols keeps
both properties. -/
private theorem injective_on_input {α : Type*} {input : List (α × Nat)}
    {code : α → List Bool} (h : Function.Injective code) :
    Function.Injective fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1 :=
  fun _ _ hEq => Subtype.ext (h hEq)

private theorem uniquelyDecodable_on_input {α : Type*} {input : List (α × Nat)}
    {code : α → List Bool}
    (h : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    InformationTheory.IsUniquelyDecodable
      (Set.range fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) := by
  intro first second hfirst hsecond hflat
  refine h first second (fun w hw => ?_) (fun w hw => ?_) hflat
  · obtain ⟨symbol, rfl⟩ := hfirst w hw
    exact ⟨symbol.1, rfl⟩
  · obtain ⟨symbol, rfl⟩ := hsecond w hw
    exact ⟨symbol.1, rfl⟩

private def skewed : List (Bool × Nat) := [(false, 1), (true, 10)]

#guard (huffman skewed).map HuffmanTree.encodedLength == some 11

#guard (skewed.map fun pair => pair.2 * (competitor pair.1).length).sum == 21

example : ¬ MathlibExt.InformationTheory.IsPrefixFree competitor :=
  fun h => h (a₁ := false) (a₂ := true) (by decide) ⟨[true], rfl⟩

example {tree : HuffmanTree Bool} (h : huffman skewed = some tree) :
    tree.weightedPathLength ≤
      (skewed.map fun pair => pair.2 * (competitor pair.1).length).sum :=
  huffman_optimal_uniquelyDecodable h (injective_on_input competitor_injective)
    (uniquelyDecodable_on_input (range_competitor ▸ uniquelyDecodable_pair))

example {tree : HuffmanTree Bool} (h : huffman skewed = some tree) :
    tree.encodedLength ≤
      (skewed.map fun pair => pair.2 * (competitor pair.1).length).sum :=
  huffman_encodedLength_optimal_uniquelyDecodable h
    (injective_on_input competitor_injective)
    (uniquelyDecodable_on_input (range_competitor ▸ uniquelyDecodable_pair))

/-- Zero weights need no special case. -/
example {tree : HuffmanTree Bool} (h : huffman [(false, 0), (true, 0)] = some tree) :
    tree.encodedLength ≤
      ([(false, 0), (true, 0)].map fun pair => pair.2 * (competitor pair.1).length).sum :=
  huffman_encodedLength_optimal_uniquelyDecodable h
    (injective_on_input competitor_injective)
    (uniquelyDecodable_on_input (range_competitor ▸ uniquelyDecodable_pair))

/-! One symbol. The encoded-length bound needs no nonemptiness hypothesis here, unlike the
prefix-free version, because a uniquely decodable code never contains the empty word. -/

private theorem uniquelyDecodable_singleton (word : List Bool) (h : word ≠ []) :
    InformationTheory.IsUniquelyDecodable ({word} : Set (List Bool)) := by
  have hpf : InformationTheory.IsPrefixFree ({word} : Set (List Bool)) := by
    intro x hx y hy _
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  exact hpf.isUniquelyDecodable (by simpa using h)

example {tree : HuffmanTree Unit} (h : huffman [((), 5)] = some tree) :
    tree.encodedLength ≤
      ([((), 5)].map fun pair => pair.2 * [false, false].length).sum := by
  refine huffman_encodedLength_optimal_uniquelyDecodable (code := fun _ => [false, false])
    h (fun a b _ => Subtype.ext (Subsingleton.elim a.1 b.1)) ?_
  have hrange : (Set.range fun _ : {a // a ∈ [((), 5)].map Prod.fst} => [false, false]) =
      {[false, false]} := by
    ext word
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · intro h
      exact ⟨⟨(), by simp⟩, h.symm⟩
  rw [hrange]
  exact uniquelyDecodable_singleton _ (by simp)

/-! Injectivity on the input symbols cannot be dropped. Three symbols sharing the codeword
`0` have a uniquely decodable range and cost three, while every Huffman tree for them has
encoded length five. -/

example : ∃ tree : HuffmanTree (Fin 3),
    huffman [(0, 1), (1, 1), (2, 1)] = some tree ∧
      InformationTheory.IsUniquelyDecodable
        (Set.range fun _ : {a // a ∈ [(0, 1), (1, 1), (2, 1)].map Prod.fst} => [false]) ∧
      ([(0, 1), (1, 1), (2, 1)].map fun pair : Fin 3 × Nat => pair.2 * [false].length).sum <
        tree.encodedLength := by
  obtain ⟨tree, htree⟩ :=
    Option.isSome_iff_exists.mp
      (huffman_isSome (input := ([(0, 1), (1, 1), (2, 1)] : List (Fin 3 × Nat)))
        (by decide) (by decide))
  have henc : (huffman ([(0, 1), (1, 1), (2, 1)] : List (Fin 3 × Nat))).map
        HuffmanTree.encodedLength = some 5 := by
    decide +kernel
  rw [htree] at henc
  simp only [Option.map_some, Option.some.injEq] at henc
  refine ⟨tree, htree, ?_, by rw [henc]; decide⟩
  have hrange :
      (Set.range fun _ : {a // a ∈ [(0, 1), (1, 1), (2, 1)].map Prod.fst} => [false]) =
        {[false]} := by
    ext word
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · intro h
      exact ⟨⟨0, by simp⟩, h.symm⟩
  rw [hrange]
  exact uniquelyDecodable_singleton _ (by simp)

/-! The theorems hold in every universe, and for a competitor that is injective and uniquely
decodable on all of `α`. -/
section

universe v

example {α : Type v} [DecidableEq α] {input : List (α × Nat)} {tree : HuffmanTree α}
    (h : huffman input = some tree) {code : α → List Bool}
    (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    tree.encodedLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum :=
  huffman_encodedLength_optimal_uniquelyDecodable h (injective_on_input hinj)
    (uniquelyDecodable_on_input hud)

end

end Cslib.Algorithms.Lean.HuffmanUniquelyDecodableTests
