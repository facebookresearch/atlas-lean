/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The size of grammars under recompression
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Round
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The size of grammars under recompression

`symCount G` counts the symbols of `G` and `ntCount G` its nonterminal symbols. A phase of
recompression never increases the number of nonterminal symbols and adds at most two symbols per
nonterminal symbol, so a round adds at most four.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-- The number of nonterminal symbols of a body. -/
def ntBody (b : List Sym) : ℕ := b.countP fun s => s.2 = 0

/-- **The number of nonterminal symbols of a grammar.** -/
def ntCount (G : Grammar) : ℕ := (G.map ntBody).sum

private theorem ntCount_snoc (G : Grammar) (b : List Sym) :
    ntCount (G ++ [b]) = ntCount G + ntBody b := by simp [ntCount]

theorem ntCount_le_symCount (G : Grammar) : ntCount G ≤ symCount G :=
  List.sum_le_sum fun _ _ => List.countP_le_length

private theorem ntBody_append (b c : List Sym) : ntBody (b ++ c) = ntBody b + ntBody c :=
  List.countP_append

private theorem ntBody_letters {b : List Sym} (h : ∀ s ∈ b, s.2 ≠ 0) : ntBody b = 0 :=
  List.countP_eq_zero.mpr fun s hs => by simpa using h s hs

/-! ### Moving letters out of rules -/

private theorem expandSym_counts {acc : List PopData} (hacc : ∀ x ∈ acc, SmallEnds x) (s : Sym) :
    (expandSym acc s).length ≤ 1 + 2 * ntBody [s] ∧ ntBody (expandSym acc s) ≤ ntBody [s] := by
  unfold expandSym
  by_cases h0 : s.2 = 0
  · have e : ntBody [s] = 1 := by simp [ntBody, h0]
    rw [ite_eq_left h0]
    by_cases hx : s.1 < acc.length
    · obtain ⟨p₁, p₂, p₃⟩ := hacc _ (List.getD_eq_getElem acc ([], [], []) hx ▸
        List.getElem_mem hx)
      have h₁ := ntBody_letters fun t ht => p₃ t (List.mem_append_left _ ht)
      have h₂ := ntBody_letters fun t ht => p₃ t (List.mem_append_right _ ht)
      rw [ite_eq_left hx, List.length_append, List.length_append, ntBody_append, ntBody_append, h₁,
        h₂, e]
      split_ifs
      · exact ⟨by simp only [List.length_nil]; omega, by simp [ntBody]⟩
      · exact ⟨by simp only [List.length_singleton]; omega, by simp [e]⟩
    · rw [ite_eq_right hx]
      exact ⟨Nat.zero_le _, by simp [ntBody]⟩
  · simp [h0]

private theorem expand_counts {acc : List PopData} (hacc : ∀ x ∈ acc, SmallEnds x) :
    ∀ b : List Sym, (b.flatMap (expandSym acc)).length ≤ b.length + 2 * ntBody b ∧
      ntBody (b.flatMap (expandSym acc)) ≤ ntBody b
  | [] => by simp [ntBody]
  | s :: b => by
    obtain ⟨ih₁, ih₂⟩ := expand_counts hacc b
    obtain ⟨k₁, k₂⟩ := expandSym_counts hacc s
    have e : ntBody (s :: b) = ntBody [s] + ntBody b := ntBody_append [s] b
    rw [List.flatMap_cons, List.length_append, ntBody_append, List.length_cons, e]
    omega

/-- **Moving letters out of rules adds at most two symbols per nonterminal and no nonterminal.** -/
theorem counts_popGrammar {S : Scheme} (hS : S.pre.Proper) (R : ℕ) (G : Grammar) :
    symCount (popGrammar S R G) ≤ symCount G + 2 * ntCount G ∧
      ntCount (popGrammar S R G) ≤ ntCount G := by
  induction G using List.reverseRecOn with
  | nil => simp [popGrammar, popData, ruleRec, symCount, ntCount]
  | append_singleton G b ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    obtain ⟨e₁, e₂⟩ := expand_counts (smallEnds_popData S R G) b
    have h := allSyms_popRule S R (popData S R G) b
    have j₁ := length_joinAll_le S.pre (b.flatMap (expandSym (popData S R G)))
    have j₂ : ntBody _ ≤ _ := countP_joinAll_le hS (b.flatMap (expandSym (popData S R G)))
    change _ ≤ ntBody _ at j₂
    rw [← h, allSyms, List.length_append, List.length_append] at j₁
    rw [← h, allSyms, ntBody_append, ntBody_append] at j₂
    rw [popGrammar, popData_snoc, List.map_append, List.map_singleton, ← popGrammar, symCount_snoc,
      symCount_snoc, ntCount_snoc, ntCount_snoc]
    constructor <;> omega

/-! ### Phases and rounds -/

private theorem counts_compress {j : Joiner} (hj : j.Proper) (G : Grammar) :
    symCount (compress j G) ≤ symCount G ∧ ntCount (compress j G) ≤ ntCount G := by
  have h : ∀ b : List Sym, ntBody (b.map nameSym) = ntBody b := fun b => by
    rw [ntBody, ntBody, List.countP_map]
    exact List.countP_congr fun s _ => by by_cases h : s.2 = 0 <;> simp [nameSym, h]
  constructor
  · rw [symCount, symCount, compress, List.map_map]
    exact List.sum_le_sum fun b _ => by simpa using length_joinAll_le j b
  · rw [ntCount, ntCount, compress, List.map_map]
    exact List.sum_le_sum fun b _ => (h _).trans_le (countP_joinAll_le hj b)

private theorem counts_rename (G : Grammar) :
    symCount (rename G) = symCount G ∧ ntCount (rename G) = ntCount G := by
  constructor
  · simp [symCount, rename, renameWith, Function.comp_def]
  · rw [ntCount, ntCount, rename, renameWith, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, ntBody, List.countP_map]
    exact List.countP_congr fun s _ => by by_cases h : s.2 = 0 <;> simp [renameSym, h]

/-- **The size of a phase.** A phase with renaming adds at most two symbols per nonterminal symbol
and no nonterminal symbol. -/
theorem counts_rename_phase {S : Scheme} (hS : S.Sound) (R : ℕ) (G : Grammar) :
    symCount (rename (phase S R G)) ≤ symCount G + 2 * ntCount G ∧
      ntCount (rename (phase S R G)) ≤ ntCount G := by
  obtain ⟨p₁, p₂⟩ := counts_popGrammar hS.pre.toProper R G
  obtain ⟨c₁, c₂⟩ := counts_compress hS.join (popGrammar S R G)
  rw [(counts_rename _).1, (counts_rename _).2, phase]
  omega

/-- **The size of a round.** A round adds at most four symbols per nonterminal symbol and no
nonterminal symbol. -/
theorem counts_round (R : ℕ) (G : Grammar) :
    symCount (round R G) ≤ symCount G + 4 * ntCount G ∧ ntCount (round R G) ≤ ntCount G := by
  obtain ⟨b₁, b₂⟩ := counts_rename_phase sound_blockScheme R G
  obtain ⟨p₁, p₂⟩ := counts_rename_phase (sound_pairScheme
    (bitPart (bestPart R (blockHalf R G)).1 (bestPart R (blockHalf R G)).2)) R (blockHalf R G)
  rw [round, pairHalf]
  rw [← blockHalf] at b₁ b₂
  omega

theorem length_letterList_le (G : Grammar) : (letterList G).length ≤ symCount G := by
  induction G using List.reverseRecOn with
  | nil => simp [letterList, symCount]
  | append_singleton G b ih =>
    simp only [letterList, List.flatMap_append, List.flatMap_singleton, List.length_append,
      symCount_snoc] at ih ⊢
    have := List.length_filterMap_le (fun s : Sym => if s.2 = 0 then none else some s.1) b
    omega

end Cslib.Complexity.StraightLine.Recompression
