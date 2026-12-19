/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestRelativeDriver
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSizeTrialEnvelope

@[expose] public section

/-! # Use the checked concrete size trial in the relative driver -/

namespace Cslib.Complexity.ClosestRelativeDriver

open Equiv Equiv.Perm _root_.Turing Computability MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open Cslib.Complexity.ClosestSizeTrial

/- Uniform bound on the actual complete leaf, before charging candidate-enumeration visits. -/
def LeafBound (b : Bool) (C e : ℕ) : Prop :=
  ∀ {n : ℕ} (qs : List (Perm (Fin n))) (r k : ℕ) (row : List (Fin k)), row.length=k →
    let c := (ClosestRelativePrep.sharedCtx (PermutationTwoRadiusFilter.family qs) n r).length
    CompletePatternCall.time b k r qs (bitEncode (row.map Fin.val)) ≤
      C*(c+r+k+1)^e*(8*r^2+1)^k

noncomputable def sizeCoeff (b : Bool) (C : ℕ) : ℕ :=
  staticPush b * (22000001*3^6+C) + 43*3^6 + 1403

private lemma staticBound_le (b : Bool) (target : List Bool) (n k r C e : ℕ) :
    let c := (ClosestSizeKRoot.sharedContext target n r).length
    let S := c+r+k+1
    let U := C*S^e*(8*r^2+1)^k
    staticBound b target n k r U ≤ sizeCoeff b C * S^(e+6)*(k*k+1)^k*(8*r^2+1)^k := by
  intro c S U
  let s := size (ClosestSizeKRoot.leafContext target n k r) k
  let w := ClosestSizeKRoot.wireSize target n k r
  let X := (k*k+1)^k
  let Y := (8*r^2+1)^k
  let Q := staticPush b
  have hS : 1≤S := by dsimp [S]; omega
  have hn : 2*n+1≤c := by
    simp only [c,ClosestSizeKRoot.sharedContext,List.length_append,length_delimit,
      List.length_replicate]
    omega
  have hLeaf : (ClosestSizeKRoot.leafContext target n k r).length = c+2*(n+k)+1 := by
    simp only [c,ClosestSizeKRoot.leafContext,ClosestSizeKRoot.sharedContext,List.length_append,
      length_delimit,List.length_replicate]
    omega
  have hs : s≤3*S := by
    dsimp only [s,size,S]
    rw [hLeaf]
    omega
  have hw : w≤2*S := by
    have hk : k.size≤k := Nat.size_le.mpr Nat.lt_two_pow_self
    change c+k.size+k+1 ≤ 2*(c+r+k+1)
    omega
  have hY : 1≤Y := Nat.pow_pos (by omega)
  have hX : 1≤X := Nat.pow_pos (by omega)
  have hPow (i : ℕ) (hi : i≤e+6) : S^i ≤ S^(e+6)*Y := by
    exact (Nat.pow_le_pow_right hS hi).trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (S^(e+6)) hY)
  have h6 : s^6 ≤ 3^6*(S^(e+6)*Y) := by
    calc
      _ ≤ (3*S)^6 := Nat.pow_le_pow_left hs 6
      _ = 3^6*S^6 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (hPow 6 (by omega))
  have hU : U≤C*(S^(e+6)*Y) := by
    dsimp only [U]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hS (by omega)))
  have hRoot : 350*w^2+3 ≤ 1403*(S^(e+6)*Y) := by
    have hw2 : w^2≤4*S^2 := by
      simpa only [mul_pow,Nat.reducePow] using (Nat.pow_le_pow_left hw 2)
    have h2 := hPow 2 (by omega : 2≤e+6)
    have h0 : 1 ≤ S^(e+6)*Y := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  have hD : (Q*(22000001*s^6+U)+43*s^6) ≤
      (Q*(22000001*3^6+C)+43*3^6)*(S^(e+6)*Y) := by
    calc
      _ ≤ Q*(22000001*(3^6*(S^(e+6)*Y))+C*(S^(e+6)*Y)) +43*(3^6*(S^(e+6)*Y)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h6) hU))
          (Nat.mul_le_mul_left _ h6)
      _ = _ := by ring
  change 350*w^2+(Q*(22000001*s^6+U)+43*s^6)*X+3 ≤ _
  calc
    _ = (Q*(22000001*s^6+U)+43*s^6)*X+(350*w^2+3) := by omega
    _ ≤ (Q*(22000001*3^6+C)+43*3^6)*(S^(e+6)*Y)*X+1403*(S^(e+6)*Y) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hD) hRoot
    _ ≤ (Q*(22000001*3^6+C)+43*3^6)*(S^(e+6)*Y)*X+1403*(S^(e+6)*Y)*X :=
      Nat.add_le_add_left (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1403 * (S ^ (e + 6) * Y)) hX) _
    _ = _ := by unfold sizeCoeff; change _ = (Q*(22000001*3^6+C)+43*3^6+1403)*S^(e+6)*X*Y; ring

private lemma root_answer {n : ℕ} (b : Bool) (r k : ℕ) (qs : List (Perm (Fin n))) :
    enumSearch (leafTest b r qs) k (rootNode k).2 = sizeAnswer b r qs k := by
  have hn : (freeSlots (α := Fin k) (β := Fin k) (rootNode k).2).card = k := by
    simp [rootNode,freeSlots]
  apply Bool.eq_iff_iff.mpr
  rw [enumSearch_correct _ (goodPattern b r qs) (leafTest_correct b r qs) _ _ hn]
  rw [sizeAnswer,List.any_eq_true]
  constructor
  · rintro ⟨a,_,ha⟩
    exact ⟨a,mem_permTables a,ha⟩
  · rintro ⟨a,_,ha⟩
    have he : Compatible (rootNode k).2 a.toEmbedding := by
      intro _ _ h
      cases h
    exact ⟨a,he,ha⟩

/- The actual blinded-input trial has fixed finite control and meets the driver contract. -/
noncomputable def concreteSolver (b : Bool) (C e : ℕ) (hLeaf : LeafBound b C e) :
    SizeSolver b (ClosestSizeTrial.K ClosestSizeKRoot.K (DfsK CompletePatternCall.K))
      (ClosestSizeTrial.Lab ClosestSizeKRoot.Lab (DfsLab CompletePatternCall.Lab)) where
  trial := staticTrial b
  cost := fun c r k => sizeCoeff b C*(c+r+k+1)^(e+6)*(k*k+1)^k*(8*r^2+1)^k
  run := by
    intro n qs r k hqs hk
    let target := PermutationTwoRadiusFilter.family qs
    let c := (ClosestRelativePrep.sharedCtx target n r).length
    let U := C*(c+r+k+1)^e*(8*r^2+1)^k
    have hT (row : List (Fin k)) (hl : row.length=k) :
        CompletePatternCall.time b k r qs (bitEncode (row.map Fin.val)) ≤ U :=
      hLeaf qs r k row hl
    have h := static_run_bounded b r k U qs (hk.trans (min_le_right _ _)) hqs hT
    rw [root_answer] at h
    exact h.mono (staticBound_le b target n k r C e)

end Cslib.Complexity.ClosestRelativeDriver
