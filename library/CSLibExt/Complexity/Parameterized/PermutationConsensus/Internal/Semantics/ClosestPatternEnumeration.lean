/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestFinitePatternSearch
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapCorrect
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCyclicOrder

/-! # Closest Pattern Enumeration -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

-- The inverse of a tabulated permutation is the position of the given
-- value; the nodup and membership proofs play no role in evaluation.
def permOfTable {n : ℕ} (xs : List (Fin n)) (hx : xs.Perm (List.finRange n)) : Perm (Fin n) := by
  have len : xs.length = n := hx.length_eq.trans List.length_finRange
  have bound (i : Fin n) : i.val < xs.length := by rw [len]; exact i.isLt
  have mem (x : Fin n) : x ∈ xs := hx.mem_iff.mpr (List.mem_finRange x)
  have hindex (x : Fin n) : xs.idxOf x < xs.length := List.idxOf_lt_length_iff.mpr (mem x)
  refine ⟨fun i => xs[i.val]'(bound i), fun x => ⟨xs.idxOf x,by have h := hindex x; omega⟩, ?_, ?_⟩
  · intro a
    apply Fin.ext
    have hn := hx.symm.nodup (List.nodup_finRange n)
    exact hn.getElem_inj_iff.mp (List.getElem_idxOf (hindex _))
  · intro a
    exact List.getElem_idxOf (hindex a)

private lemma ofFn_perm_finRange {n : ℕ} (p : Perm (Fin n)) :
    (List.ofFn p).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr p.injective) (List.nodup_finRange n)).mpr
  intro i
  rw [List.mem_ofFn]
  exact ⟨fun _ => List.mem_finRange i, fun _ => p.surjective i⟩

def permTables (n : ℕ) : List (Perm (Fin n)) :=
  (List.finRange n).permutations.attach.map fun xs =>
    permOfTable xs.val (List.mem_permutations.mp xs.property)

lemma mem_permTables {n : ℕ} (p : Perm (Fin n)) : p ∈ permTables n := by
  apply List.mem_map.mpr
  refine ⟨⟨List.ofFn p,List.mem_permutations.mpr (ofFn_perm_finRange p)⟩, by simp, ?_⟩
  apply Equiv.ext
  intro i
  change (List.ofFn p)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) = p i
  rw [List.getElem_ofFn]

lemma length_permTables (n : ℕ) : (permTables n).length = n.factorial := by
  simp only [permTables, List.length_map,List.length_attach,List.length_permutations,
    List.length_finRange]

-- All possible slot counts are capped by the degree; even an oversized
-- binary threshold does not create extra patterns in the alphabet.
def slotPatterns (n cap : ℕ) : List (Σ k, Perm (Fin k)) :=
  (List.range (min n cap + 1)).flatMap fun k => (permTables k).map fun a => ⟨k,a⟩

lemma mem_slotPatterns_iff {n cap k : ℕ} (a : Perm (Fin k)) :
    (⟨k,a⟩ : Σ k, Perm (Fin k)) ∈ slotPatterns n cap ↔ k ≤ n ∧ k ≤ cap := by
  simp only [slotPatterns,List.mem_flatMap,List.mem_range,List.mem_map,Nat.lt_succ_iff]
  constructor
  · rintro ⟨j,hj,b,_,he⟩
    have h := congrArg Sigma.fst he
    change j = k at h
    subst j
    exact ⟨hj.trans (min_le_left _ _), hj.trans (min_le_right _ _)⟩
  · rintro ⟨hn,hcap⟩
    exact ⟨k, le_min hn hcap, a, mem_permTables a,rfl⟩

private lemma length_flatMap_le_mul {α β : Type*} (xs : List α) (f : α → List β) (L : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ L) : (xs.flatMap f).length ≤ xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm ((f x).length)]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h x List.mem_cons_self)

lemma length_slotPatterns_le (n cap : ℕ) :
    (slotPatterns n cap).length ≤ (cap+1)^(cap+1) := by
  have h := length_flatMap_le_mul (List.range (min n cap+1))
    (fun k => (permTables k).map (fun a => (⟨k,a⟩ : Σ j, Perm (Fin j)))) ((cap+1)^cap)
    (fun k hk => by
      rw [List.length_map,length_permTables]
      have hcap := (Nat.lt_succ_iff.mp (List.mem_range.mp hk)).trans (min_le_right _ _)
      exact (Nat.factorial_le_pow k).trans ((Nat.pow_le_pow_left (by omega) k).trans
        (Nat.pow_le_pow_right (by omega) hcap)))
  simp only [List.length_range] at h
  calc
    (slotPatterns n cap).length ≤ (min n cap+1)*((cap+1)^cap) := h
    _ ≤ (cap+1)*((cap+1)^cap) := Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_right _ _))
    _ = (cap+1)^(cap+1) := by rw [pow_succ,Nat.mul_comm]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
