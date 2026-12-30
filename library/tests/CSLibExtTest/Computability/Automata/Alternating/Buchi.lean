/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Alternating.Buchi

/-! # Tests for alternating Büchi runs and disjunctive transitions -/

namespace AlternatingBuchiTest

open Cslib Cslib.Automata AlternatingFinite Filter

private def word : ωSequence Unit := ωSequence.const ()

private def stop : AlternatingFinite Bool Unit :=
  ⟨false, ∅, fun _ _ => .const true⟩

private theorem acceptsWithoutFinals : word ∈ stop.buchiLanguage :=
  stop.mem_buchiLanguage_of_true word rfl

private def both : AlternatingFinite Bool Unit :=
  ⟨false, {true}, fun _ _ => .and (.var false) (.var true)⟩

private def binary : Descriptive.tree ℕ :=
  ⟨{t | ∀ i ∈ t, i ≤ 1}, fun _ _ ht i hi => ht i (List.mem_append_left _ hi)⟩

private theorem append_bit {t : List ℕ} (ht : t ∈ binary) {i : ℕ} (hi : i ≤ 1) :
    t ++ [i] ∈ binary := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · exact ht j h
  · rwa [List.mem_singleton.mp h]

private def split : both.BuchiRun word where
  nodes := binary
  root _ h := False.elim (List.not_mem_nil h)
  label t := t.getLast? == some 1
  init := rfl
  rule t ht :=
    ⟨⟨0, append_bit ht (by decide), by simp⟩, ⟨1, append_bit ht (by decide), by simp⟩⟩

private theorem bit_branch (i : ℕ) (hi : i ≤ 1) (n : ℕ) :
    (ωSequence.const i).take n ∈ split.nodes := by
  induction n with
  | zero => exact split.root
  | succ n ih =>
    rw [ωSequence.take_succ']
    exact append_bit ih hi

private theorem oneGoodBranchDoesNotSuffice :
    (∃ a : ωSequence ℕ, (∀ n, a.take n ∈ split.nodes) ∧
      ∃ᶠ n in atTop, split.label (a.take n) ∈ both.final) ∧ ¬split.Accepting := by
  constructor
  · refine ⟨ωSequence.const 1, bit_branch 1 le_rfl, frequently_atTop.mpr fun k =>
      ⟨k + 1, Nat.le_succ k, ?_⟩⟩
    simp [split, both, ωSequence.take_succ', ωSequence.const]
  · intro h
    obtain ⟨_ | n, hn, hf⟩ :=
      frequently_atTop'.mp (h (ωSequence.const 0) (bit_branch 0 (by decide))) 0
    · exact (Nat.not_lt_zero _ hn).elim
    simp [split, both, ωSequence.take_succ', ωSequence.const] at hf

private def loops (s : Set Bool) : NA.Buchi Bool Unit where
  start := s
  Tr p _ q := p = q
  accept := {true}

private def nfa (s : Set Bool) := NA.FinAcc.toNFA ⟨(loops s).toNA, (loops s).accept⟩

private theorem singleStart : word ∈ (ofNFAFrom (nfa {true}) true).buchiLanguage := by
  rw [nfa, buchiLanguage_ofNFAFrom (loops {true}) true rfl]
  exact ⟨ωSequence.const true, ⟨rfl, fun _ => rfl⟩, frequently_atTop.mpr fun k => ⟨k, le_rfl, rfl⟩⟩

private theorem twoStarts : word ∈ (ofNFA (nfa Set.univ)).buchiLanguage := by
  rw [nfa, buchiLanguage_ofNFA (loops Set.univ)]
  exact ⟨ωSequence.const true, ⟨Set.mem_univ _, fun _ => rfl⟩,
    frequently_atTop.mpr fun k => ⟨k, le_rfl, rfl⟩⟩

private theorem noStarts : word ∉ (ofNFA (nfa ∅)).buchiLanguage := by
  rw [nfa, buchiLanguage_ofNFA (loops ∅)]
  rintro ⟨_, run, _⟩
  exact run.start

end AlternatingBuchiTest
