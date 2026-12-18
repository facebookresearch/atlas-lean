/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPatternEnumeration
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestTypedWorklist
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSearchBounds

@[expose] public section

/-! # Visit bounds for the search after choosing a support pattern -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function
open Cslib.Complexity.DepthFirst.Typed

variable {n k : ℕ}

/- A subproblem stores only the partial labeling and the remaining rank. -/
abbrev PatternNode (n k : ℕ) := ℕ × Partial n k

/- Exactly the local decisions made by `finitePatternSearch`. -/
def patternClassify (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (x : PatternNode n k) : Outcome (PatternNode n k) :=
  if (fillIncreasing n (partialValues x.2) 0).isSome then
    match (qs.map extendTarget).find? (fun B => decide (rad < tableCost a x.2 B)) with
    | none => .yes
    | some B => match x.1 with
      | 0 => .skip
      | f+1 => .children ((realChoices x.2 B).map fun (i,v) => (f,update x.2 i (some v)))
  else .skip

private lemma classify_value (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (x : PatternNode n k) :
    match patternClassify a rad qs x with
    | .yes => finitePatternSearch a rad qs x.1 x.2 = true
    | .skip => finitePatternSearch a rad qs x.1 x.2 = false
    | .children cs => finitePatternSearch a rad qs x.1 x.2 =
        cs.any fun z => finitePatternSearch a rad qs z.1 z.2 := by
  rcases x with ⟨f,p⟩
  unfold patternClassify
  dsimp only
  by_cases hc : (fillIncreasing n (partialValues p) 0).isSome = true
  · rw [ite_eq_left hc]
    cases hf : (qs.map extendTarget).find? (fun B => decide (rad < tableCost a p B)) with
    | none =>
      change finitePatternSearch a rad qs f p = true
      rw [finitePatternSearch, patternSearch, ite_eq_left hc, hf]
    | some B =>
      cases f with
      | zero =>
        change finitePatternSearch a rad qs 0 p = false
        rw [finitePatternSearch, patternSearch, ite_eq_left hc, hf]
      | succ f =>
        change finitePatternSearch a rad qs (f+1) p = _
        rw [finitePatternSearch, patternSearch, ite_eq_left hc, hf, List.any_map]
        rfl
  · rw [ite_eq_right hc]
    change finitePatternSearch a rad qs f p = false
    rw [finitePatternSearch, patternSearch, ite_eq_right hc]

private lemma classify_child_bound (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) (x : PatternNode n k)
    (cs : List (PatternNode n k)) (h : patternClassify a rad qs x = .children cs) :
    cs.length ≤ 8*rad^2 ∧ ∀ y ∈ cs, y.1 < x.1 := by
  rcases x with ⟨f,p⟩
  unfold patternClassify at h
  split at h
  · rename_i hcomp
    cases hfind : (qs.map extendTarget).find? (fun B => decide (rad < tableCost a p B)) with
    | none => rw [hfind] at h; cases h
    | some B =>
      rw [hfind] at h
      cases f with
      | zero => cases h
      | succ f =>
        obtain rfl := Outcome.children.inj h.symm
        have hB : moveCount B ≤ 2*rad := by
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
          rw [extendTarget,sumCongr_refl_eq_viaEmbedding,moveCount_viaEmbedding]
          exact hqs q hq
        constructor
        · rw [List.length_map]
          refine (length_realChoices_le _ _).trans ?_
          calc
            _ ≤ (2*rad)*(2*(2*rad)) := Nat.mul_le_mul hk (Nat.mul_le_mul_left 2 hB)
            _ = 8*rad^2 := by ring
        · intro y hy
          obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp hy
          exact Nat.lt_succ_self f
  · cases h

/- The concrete support-labeling search admits a left-to-right worklist with a checked visit
bound. The two-radius filter supplies `hqs` before any subtree is explored. -/
lemma pattern_visits (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (hk : k ≤ 2 * rad) (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) :
    ∃ log, Visits (patternClassify a rad qs) [(k,fun _ => none)]
      (finitePatternSearch a rad qs k (fun _ => none)) log ∧
      log.length ≤ (8*rad^2+1)^k := by
  obtain ⟨log,hvis,hbound⟩ :=
    exists_visits (patternClassify a rad qs) (fun z => finitePatternSearch a rad qs z.1 z.2)
      Prod.fst (8*rad^2) (fun x => by
        cases he : patternClassify a rad qs x <;>
          simpa only [he] using classify_value a rad qs x)
      (classify_child_bound a rad qs hk hqs) [(k,fun _ => none)]
  exact ⟨log,by simpa only [List.any_cons,List.any_nil,Bool.or_false] using hvis,
    by simpa only [potential_cons,potential_nil,Prod.fst,Nat.add_zero] using hbound⟩

/- Combining pattern enumeration and per-pattern visits gives a uniform bound for both modes.
The block case has `rad=2*d`, and the swap case `rad=d`. -/
lemma pattern_outer_bound (n d rad : ℕ) (h : rad ≤ 2 * d) :
    (slotPatterns n (2*rad)).length * (8*rad^2+1)^(2*rad) ≤ (d+2)^(44*(d+1)) := by
  have h2 : 2*rad ≤ 4*d := by omega
  have h8 : 8*rad^2+1 ≤ 32*d^2+1 := by
    calc
      _ ≤ 8*(2*d)^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 2)) _
      _ = _ := by ring
  refine (Nat.mul_le_mul (length_slotPatterns_le n (2*rad)) le_rfl).trans ?_
  refine (Nat.mul_le_mul ?_ ?_).trans (pattern_search_bound d)
  · exact (Nat.pow_le_pow_left (Nat.succ_le_succ h2) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h2))
  · exact (Nat.pow_le_pow_left h8 _).trans (Nat.pow_le_pow_right (by omega) h2)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
