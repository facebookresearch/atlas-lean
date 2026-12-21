/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPatternEnumeration

/-! # Closest Relative Solver -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

def hasOneOrbit {n : ℕ} (p : Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => (orbitPrefix p i).contains j

lemma hasOneOrbit_iff {n : ℕ} (p : Perm (Fin n)) :
    hasOneOrbit p = true ↔ p.IsCycleOn Set.univ := by
  simp only [hasOneOrbit,List.all_eq_true,List.mem_finRange,true_implies, List.contains_iff_mem,
    mem_orbitPrefix, IsCycleOn, Set.mem_univ, Set.bijOn_univ, p.bijective, true_and]

def shapeCheck {k : ℕ} (block : Bool) (a : Perm (Fin k)) : Bool :=
  if block then hasOneOrbit (finRotate k * a) else true

lemma shapeCheck_iff {n k : ℕ} (block : Bool) (a : Perm (Fin k)) (e : Fin k ↪o Fin n) :
    shapeCheck block a = true ↔
      (block = true → (finRotate n * a.viaEmbedding e.toEmbedding).IsCycleOn Set.univ) := by
  cases block with
  | false => simp [shapeCheck]
  | true =>
    simp only [shapeCheck, ite_true, true_implies, hasOneOrbit_iff]
    cases k with
    | zero =>
      have h : a.viaEmbedding e.toEmbedding = 1 := by
        apply Equiv.ext
        intro x
        exact viaEmbedding_apply_of_notMem _ _ _ (fun ⟨i,_⟩ => i.elim0)
      rw [h,mul_one]
      exact ⟨fun _ => finRotate_isCycleOn_univ n, fun _ => by
        refine ⟨Set.bijOn_univ.mpr (finRotate 0 * a).bijective, ?_⟩
        intro x
        exact x.elim0⟩
    | succ k =>
      cases n with
      | zero => exact (e 0).elim0
      | succ n => exact (full_cycle_of_ordered_pattern_iff a e).symm

-- For swaps there is no additional shape restriction. For block exchanges,
-- the alphabet is the circular reference order and the center must remain a
-- single successor cycle. The shape test is independent of gap lengths.
def solveRelative {n : ℕ} (block : Bool) (rad : ℕ) (qs : List (Perm (Fin n))) : Bool :=
  (qs.all fun q => decide (executableMoveCount q ≤ 2*rad)) &&
    (slotPatterns n (2*rad)).any fun ⟨k,a⟩ =>
      ((List.finRange k).all fun i => decide (a i ≠ i)) &&
        decide (executableMoveCount a ≤ rad) && shapeCheck block a &&
        finitePatternSearch a rad qs k (fun _ => none)

lemma solveRelative_correct {n : ℕ} (block : Bool) (rad : ℕ) (qs : List (Perm (Fin n))) :
    solveRelative block rad qs = true ↔
      ∃ s : Perm (Fin n), moveCount s ≤ rad ∧
        (block = true → (finRotate n * s).IsCycleOn Set.univ) ∧
        ∀ q ∈ qs, moveCount (s⁻¹*q) ≤ rad := by
  have hf (k : ℕ) : (freeSlots (β := Fin k) (α := Fin n) (fun _ => none)).card ≤ k := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (freeSlots (fun _ : Fin k =>
      (none : Option (Fin n))))
  simp only [solveRelative, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    executableMoveCount_eq]
  constructor
  · rintro ⟨_,⟨⟨k,a⟩,_,⟨⟨⟨_,ha⟩,hb⟩,hs⟩⟩⟩
    obtain ⟨e,_,hall⟩ := (finitePatternSearch_eq_true_iff a rad qs k _ (hf k)).mp hs
    exact ⟨a.viaEmbedding e.toEmbedding,by rwa [moveCount_viaEmbedding],
      (shapeCheck_iff block a e).mp hb,hall⟩
  · rintro ⟨s,hs,hc,hall⟩
    refine ⟨pairwise_reference_bound rad s qs hs hall, ?_⟩
    obtain ⟨k,a,e,hk,ha,he,hcost⟩ := ordered_support_pattern_of_radius s hs
    have hkle : k ≤ n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
    have hshape : shapeCheck block a = true := (shapeCheck_iff block a e).mpr (by rwa [he])
    refine ⟨⟨k,a⟩, (mem_slotPatterns_iff a).mpr ⟨hkle,hk⟩, ?_⟩
    refine ⟨⟨⟨fun i _ => ha i, hcost⟩, hshape⟩, ?_⟩
    exact (finitePatternSearch_eq_true_iff a rad qs k _ (hf k)).mpr
      ⟨e, (by intro _ _ h; cases h), by rw [he]; exact hall⟩

end Cslib.Complexity.PermutationConsensus.ClosestSearch
