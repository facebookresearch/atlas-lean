/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockRelative

@[expose] public section

/-! # Relabeling between-word block distance to identity distance -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

private lemma neighbors_map (f : ℕ → ℕ) (m : Move) (x : List ℕ) :
    neighbors m (x.map f) = (neighbors m x).map (List.map f) := by
  unfold neighbors
  simp only [List.bind_eq_flatMap,List.length_map,List.map_flatMap,List.pure_def,
    apply_ite (List.map (List.map f)),List.map_cons,List.map_nil,List.map_append,
    ← List.map_take,← List.map_drop]

private lemma within_map (f : ℕ → ℕ) (m : Move) {x y : List ℕ} {d : ℕ}
    (h : within (.moves m) x y d = true) :
    within (.moves m) (x.map f) (y.map f) d = true := by
  induction d generalizing x with
  | zero =>
    have he : x = y := by simpa only [within, beq_iff_eq] using h
    exact (beq_iff_eq).mpr (congrArg (List.map f) he)
  | succ d ih =>
    have hs : x = y ∨ ∃ z ∈ neighbors m x, within (.moves m) z y d = true := by
      simpa only [within,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] using h
    rw [within, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    obtain he | ⟨z,hz,hz'⟩ := hs
    · exact Or.inl (congrArg (List.map f) he)
    · refine Or.inr ⟨z.map f,?_,ih hz'⟩
      rw [neighbors_map]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩

/- Relabel the letters of a canonical row; its anchor and outside values stay intact. -/
def relabelNat {n : ℕ} (p : Perm (Fin n)) (a : ℕ) : ℕ :=
  if ha : 0 < a ∧ a ≤ n then (p ⟨a-1,by omega⟩).val+1 else a

lemma map_permWord {n : ℕ} (p q : Perm (Fin n)) :
    (permWord q).map (relabelNat p) = permWord (p*q) := by
  rw [permWord, List.map_ofFn]
  congr 1
  funext i
  change relabelNat p ((q i).val+1) = (p (q i)).val+1
  have h := (q i).isLt
  rw [relabelNat,dite_eq_left (by omega)]
  congr 2

lemma within_permWord_relabel {n : ℕ} (m : Move) (p x y : Perm (Fin n)) (d : ℕ) :
    within (.moves m) (permWord (p*x)) (permWord (p*y)) d = true ↔
      within (.moves m) (permWord x) (permWord y) d = true := by
  constructor
  · intro h
    have hh := within_map (relabelNat p⁻¹) m h
    simpa only [map_permWord,inv_mul_cancel_left] using hh
  · intro h
    have hh := within_map (relabelNat p) m h
    simpa only [map_permWord] using hh

lemma anchored_mul {n : ℕ} (p q : Perm (Fin n)) : anchored (p*q) = anchored p*anchored q := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [anchored_zero, anchored_succ, Perm.mul_apply]

@[simp] lemma anchored_one (n : ℕ) : anchored (1 : Perm (Fin n)) = 1 := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [anchored_zero,anchored_succ,Perm.one_apply]

lemma anchored_inv {n : ℕ} (p : Perm (Fin n)) : anchored p⁻¹ = (anchored p)⁻¹ := by
  calc
    _ = (anchored p)⁻¹ * (anchored p * anchored p⁻¹) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [← anchored_mul,mul_inv_cancel,anchored_one,mul_one]

lemma referenceOrder_successor {n : ℕ} (p x : Perm (Fin n)) :
    referenceOrder p (successor x) = successor (p⁻¹*x) := by
  apply Equiv.ext
  intro i
  change ((anchored p).symm.permCongr ((anchored x).permCongr (finRotate (n+1)))) i = _
  simp only [successor,anchored_mul,anchored_inv,permCongr_apply,symm_symm,Perm.mul_apply]
  rfl

@[simp] lemma successor_one (n : ℕ) : successor (1 : Perm (Fin n)) = referenceCycle n := by
  apply Equiv.ext
  intro i
  simp only [successor,anchored_one,permCongr_apply,Perm.one_apply]
  rfl

/- The identity-distance version of Christie's formula suffices for arbitrary pairs.
This lemma uses only relabeling and the exact anchored-cycle representation. -/
lemma block_pair_metric_of_identity {n : ℕ} (d : ℕ)
    (hIdentity : ∀ x : Perm (Fin n),
      within (.moves .blockInterchange) (permWord x) (permWord (1 : Perm (Fin n))) d = true ↔
        moveCount ((successor x)⁻¹*referenceCycle n) ≤ 2*d) (x y : Perm (Fin n)) :
    within (.moves .blockInterchange) (permWord x) (permWord y) d = true ↔
      moveCount ((successor x)⁻¹*successor y) ≤ 2*d := by
  have hnorm := within_permWord_relabel .blockInterchange y⁻¹ x y d
  rw [inv_mul_cancel] at hnorm
  rw [← hnorm,hIdentity,← relativeBlockTable_distance y x y,relativeBlockTable_base,mul_one,
    relativeBlockTable,referenceOrder_successor,mul_inv_rev,inv_inv]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
