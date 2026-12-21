/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Four-square orbits at five marked levels -/

namespace MetaMathlibExt
open Finset
private abbrev V := Fin 4 → ℤ
private def levels : Fin 5 → ℕ := ![2,7,15,23,65]
private def firstRows : Fin 4 → Fin 4 → ℕ :=
  ![![0,0,1,1],![1,1,1,2],![1,1,2,3],![1,2,3,3]]
private def largeRows : Fin 4 → Fin 4 → ℕ :=
  ![![0,0,1,8],![0,0,4,7],![0,2,5,6],![2,3,4,6]]
private def orig (j : Fin 5) (v : Fin 4 → ℕ) :=
  if h : j.val<4 then v=firstRows ⟨j.val,h⟩ else ∃ t, v=largeRows t
private instance fsoatsfttasfInst1 (j : Fin 5) (v : Fin 4 → ℕ) : Decidable (orig j v) := by
  unfold orig; split <;> infer_instance
set_option maxRecDepth 32768 in
private lemma sorted (j : Fin 5) (v : Fin 4 → ℕ) (mono : Monotone v) :
    (∑ i, v i^2)=levels j ↔ orig j v := by
  have cert : ∀ j : Fin 5, ∀ a b c d : Fin 9, a≤b → b≤c → c≤d →
      (a.val^2+b.val^2+c.val^2+d.val^2=levels j ↔ orig j ![a.val,b.val,c.val,d.val]) :=
    by decide +kernel
  constructor
  · intro H; have small (i : Fin 4) : v i<9 := by
      have le := Finset.single_le_sum (s:=univ) (f:=fun i ↦ v i^2) (fun i _ ↦ Nat.zero_le _)
        (mem_univ i); rw [H] at le
      have B := (show ∀ j : Fin 5, levels j≤65 by decide) j; nlinarith [sq_nonneg (v i)]
    let w (i : Fin 4) : Fin 9 := ⟨v i,small i⟩
    have C := cert j (w 0) (w 1) (w 2) (w 3) (mono (by decide : (0:Fin 4)≤1))
      (mono (by decide : (1:Fin 4)≤2)) (mono (by decide : (2:Fin 4)≤3))
    have E : ![(w 0).val,(w 1).val,(w 2).val,(w 3).val]=v := by
      funext i; fin_cases i <;> rfl
    rw [E] at C; apply C.mp; simpa only [w,Fin.sum_univ_four,add_assoc] using H
  · unfold orig; split_ifs with h
    · rintro rfl; exact (show ∀ j : Fin 5, ∀ h : j.val<4,
        (∑ i, firstRows ⟨j.val,h⟩ i^2)=levels j by decide +kernel) j h
    · rintro ⟨t,rfl⟩; exact (show ∀ j : Fin 5, ¬j.val<4 → ∀ t,
        (∑ i, largeRows t i^2)=levels j by decide +kernel) j h t
private def orb (v : Fin 4 → ℕ) : Finset V :=
  (univ : Finset (Equiv.Perm (Fin 4) × (Fin 4 → Bool))).image fun (σ,s) i ↦
    if s i then -((v (σ i)):ℤ) else ((v (σ i)):ℤ)
private lemma orbitIff (x : V) (v : Fin 4 → ℕ) : x ∈ orb v ↔
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, (x i).natAbs=v (σ i) := by
  simp only [orb,mem_image,mem_univ,true_and,Prod.exists]; constructor
  · rintro ⟨σ,s,rfl⟩; refine ⟨σ,fun i ↦ ?_⟩; cases h : s i <;> simp [h]
  · rintro ⟨σ,h⟩; refine ⟨σ,fun i ↦ decide (x i<0),funext fun i ↦ ?_⟩
    rw [← h i]; by_cases H : x i<0
    · simp [H,abs_of_neg H]
    · simp [H,abs_of_nonneg (le_of_not_gt H)]
private lemma unionEq (x : V) :
    (∑ i, x i^2) = 65 ↔ x ∈ univ.biUnion (fun j ↦ orb (largeRows j)) := by
  let v (i : Fin 4) := (x i).natAbs
  have S : (∑ i, x i^2)=65 ↔ (∑ i, v i^2)=65 := by
    have J : ((∑ i, v i^2 : ℕ):ℤ)=∑ i, x i^2 := by
      rw [Nat.cast_sum]; simp only [v,Nat.cast_pow,Int.natAbs_sq]
    rw [← J]; exact_mod_cast Iff.rfl
  rw [S]; simp only [mem_biUnion,mem_univ,true_and,orbitIff]
  constructor
  · intro h; let σ := Tuple.sort v
    have H : orig 4 (v ∘ σ) := (sorted 4 _ (Tuple.monotone_sort v)).mp (by
      change (∑ i, (fun k ↦ v k^2) (σ i))=65; exact (Equiv.sum_comp σ (fun k ↦ v k^2)).trans h)
    change ∃ j, v ∘ σ=largeRows j at H
    obtain ⟨j,J⟩ := H; exact ⟨j,σ.symm,fun i ↦ by simpa [v] using congrFun J (σ.symm i)⟩
  · rintro ⟨j,σ,h⟩; change (∑ i, (x i).natAbs^2)=65
    simp_rw [h]; exact (Equiv.sum_comp σ (fun k ↦ largeRows j k^2)).trans
      ((show ∀ t, (∑ i, largeRows t i^2)=65 by decide +kernel) j)

private def code (v : V) : ℤ × ℤ × ℤ × ℤ := (v 0,v 1,v 2,v 3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
-- Compare the 384 signed permutations for each of the four marked rows.
private lemma cardOrb (j : Fin 4) : (orb (largeRows j)).card=(![48,48,192,384] : Fin 4 → ℕ) j := by
  have inj : Function.Injective code := by
    intro a b h; obtain ⟨A,B,C,D⟩ := (by simpa only [code,Prod.mk.injEq] using h :
      a 0=b 0 ∧ a 1=b 1 ∧ a 2=b 2 ∧ a 3=b 3); funext i; fin_cases i <;> assumption
  rw [← card_image_of_injOn (s:=orb (largeRows j)) inj.injOn,orb,image_image]
  revert j; decide +kernel
private lemma distinct : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
    (fun j ↦ orb (largeRows j)) := by
  intro i _ j _ ne; apply disjoint_left.mpr; intro v I J
  obtain ⟨p,P⟩ := (orbitIff ..).mp I; obtain ⟨q,Q⟩ := (orbitIff ..).mp J
  have H := calc (∑ k, largeRows i k) = ∑ k, (v k).natAbs := by
                   simp_rw [P]; exact (Equiv.sum_comp p (largeRows i)).symm
                 _ = ∑ k, largeRows j k := by simp_rw [Q]; exact Equiv.sum_comp q _
  exact ne ((show Function.Injective (fun i : Fin 4 ↦ ∑ k, largeRows i k) by decide +kernel) H)

set_option maxRecDepth 32768 in
/-- **Sixty-five has four unordered four-square representations; 2, 7, 15 and 23 have one each.**
At levels $2,7,15,23$ there is only one nondecreasing nonnegative quadruple each. At $65$
permutations and independent signs give $48,48,192,384$ tuples from the four listed rows.

Source: K. Conrad, [*Proofs by descent*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/descent.pdf),
§6, Example 6.1, p. 14. Exhaustiveness at 65 and its signed orbit sizes are derived here. -/
public theorem four_square_orbits_at_two_seven_fifteen_twenty_three_and_sixty_five :
    let N : Fin 5 → ℕ := ![2,7,15,23,65]
    let A : Fin 4 → Fin 4 → ℕ := ![![0,0,1,1],![1,1,1,2],![1,1,2,3],![1,2,3,3]]
    let B : Fin 4 → Fin 4 → ℕ := ![![0,0,1,8],![0,0,4,7],![0,2,5,6],![2,3,4,6]]
    let orbit (v : Fin 4 → ℕ) :=
      (univ : Finset (Equiv.Perm (Fin 4) × (Fin 4 → Bool))).image fun (σ,s) i ↦
        if s i then -((v (σ i)):ℤ) else ((v (σ i)):ℤ)
    (∀ j (v : Fin 4 → ℕ), Monotone v → ((∑ i, v i^2)=N j ↔
      if h : j.val<4 then v=A ⟨j.val,h⟩ else ∃ t, v=B t)) ∧
    (∀ j : Fin 4, (orbit (B j)).card=(![48,48,192,384] : Fin 4 → ℕ) j) ∧
    Nat.card {v : Fin 4 → ℤ // (∑ i, v i^2)=65}=672 := by
  refine ⟨sorted,cardOrb,?_⟩
  let T := univ.biUnion (fun j ↦ orb (largeRows j))
  let e := Equiv.subtypeEquivRight unionEq
  rw [Nat.card_congr e,Nat.card_eq_finsetCard]; change T.card=672
  dsimp only [T]; rw [card_biUnion distinct]; simp_rw [cardOrb]; decide +kernel

end MetaMathlibExt
