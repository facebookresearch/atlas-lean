/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Distance between centered unanimity readout tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan amplifies algorithms with independent repeated
answers. The three-bank unanimity comparison code and its sharp distance are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CenteredUnanimityPanelDistance
open Finset

/-- **Number of changed three-bank log-unanimity odds.** Here $x,y,z$ are changes in
voter log odds. Independent voters give a panel unanimity odds ratio equal to the
product of the three individual odds; its logarithm changes by their sum. Every
ordered cross-bank panel receives one unit of weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan uses independent repetitions of binary answers.
The distance for three named voter banks with centered log-odds changes is defined here. -/
noncomputable def dist {I : Type*} [Fintype I] (x y z : I → ℝ) : ℕ :=
  ∑ i,∑ j,∑ k,if x i+y j+z k=0 then 0 else 1

private def varies {I : Type*} (x : I → ℝ) := ∃ i j,x i≠x j

private theorem mixed {I : Type*} [Fintype I] (x y : I → ℝ) (t : ℝ)
    (hx : varies x) (hy : varies y) :
    2*(Fintype.card I-1)≤∑ i,∑ j,(if x i+y j+t=0 then 0 else 1 : ℕ) := by
  classical
  obtain ⟨a,b,ab⟩ := hx; obtain ⟨c,d,cd⟩ := hy
  have ne : b≠a := fun e ↦ ab (congrArg x e.symm)
  let hit := fun i j ↦ if x i+y j+t=0 then 0 else 1
  let row := fun i ↦ ∑ j,hit i j
  have live i : 1≤row i := by
    have f (j : I) (h : x i+y j+t≠0) : 1≤row i := by
      have e := single_le_sum (s:=univ) (fun j _ ↦ Nat.zero_le (hit i j)) (mem_univ j)
      simpa only [hit,ite_eq_right h] using e
    by_cases e : x i+y c+t=0
    · apply f d; intro v; apply cd; linarith only [e,v]
    · exact f c e
  have each j : 1≤hit a j+hit b j := by
    dsimp [hit]; split_ifs with e f f <;> first | omega | exfalso; apply ab; linarith only [e,f]
  have both := sum_le_sum (s:=univ) (fun j _ ↦ each j)
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib] at both
  let rem := (univ.erase a).erase b
  have others := sum_le_sum (s:=rem) (fun i _ ↦ live i)
  simp only [sum_const,smul_eq_mul,mul_one] at others
  have sz : rem.card=Fintype.card I-1-1 := by simp [rem,card_erase_of_mem,ne]
  have A := sum_erase_add univ row (mem_univ a)
  have B := sum_erase_add (univ.erase a) row (mem_erase.mpr ⟨ne,mem_univ b⟩)
  change _≤row a+row b at both; change rem.sum row+row b=_ at B
  change rem.card≤rem.sum row at others
  change (univ.erase a).sum row+row a=univ.sum row at A
  change Fintype.card I≤row a+row b at both
  have join : rem.sum row+(row a+row b)=univ.sum row := by
    calc rem.sum row+(row a+row b) = (rem.sum row+row b)+row a := by omega
         _ = _ := by rw [B]; exact A
  change _≤univ.sum row; rw [←join]; rw [sz] at others; omega

/-- **The minimum centered three-bank panel distance is $2N(N-1)$.** There are
$N=n+2$ voters per bank. An array of changes is centered separately in each bank.
Every nonzero centered array changes at least $2N(N-1)$ panel readings, even when
all three banks may vary simultaneously. The bound is attained by opposite centered
spikes in two banks, with the third unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetition, pp. 22–23. Vadhan amplifies a binary answer by independent votes.
The exact distance for these centered mixed-bank unanimity tables is derived here. -/
theorem minimum (n : ℕ) : let N := n+2; let I := Fin (n+2)
    let ok := fun x y z : I → ℝ ↦ (∑ i,x i)=0 ∧ (∑ i,y i)=0 ∧ (∑ i,z i)=0 ∧
      ∃ i,x i≠0 ∨ y i≠0 ∨ z i≠0
    IsLeast {d | ∃ x y z,ok x y z ∧ d=dist x y z} (2*N*(N-1)) := by
  classical
  intro N I ok; let o : I := 0
  have bound (x y z : I → ℝ) (vx : varies x) (vy : varies y) : 2*N*(N-1)≤dist x y z := by
    let f := fun (i j k : I) ↦ if x i+y j+z k=0 then 0 else 1
    have h (k : I) : 2*(N-1)≤∑ i,∑ j,f i j k := by
      simpa only [I,Fintype.card_fin,N,f] using mixed x y (z k) vx vy
    have e := sum_le_sum (s:=univ) (fun k _ ↦ h k)
    rw [sum_const,card_univ,show Fintype.card I=N by simp [I,N],smul_eq_mul] at e
    calc 2*N*(N-1) = N*(2*(N-1)) := by ring
         _ ≤ ∑ k,∑ i,∑ j,f i j k := e
         _ = ∑ i,∑ k,∑ j,f i j k := sum_comm
         _ = dist x y z := sum_congr rfl (fun i _ ↦ sum_comm)
  have swap (x y z : I → ℝ) : dist x y z=dist y x z := by
    unfold dist; rw [sum_comm]; simp_rw [add_comm (x _) (y _)]
  have flip (x y z : I → ℝ) : dist x y z=dist x z y := by
    unfold dist; apply sum_congr rfl; intro i _; rw [sum_comm]; simp_rw [add_right_comm (x _)]
  have vanish (x : I → ℝ) (h : ¬varies x) (s : (∑ i,x i)=0) : x=0 := by
    have c i : x i=x o := by by_contra e; exact h ⟨i,o,e⟩
    simp only [c,sum_const,card_univ,show Fintype.card I=N by simp [I,N],nsmul_eq_mul] at s
    have nz : ((n+2:ℕ):ℝ)≠0 := by positivity
    funext i; exact (c i).trans ((mul_eq_zero.mp s).resolve_left nz)
  have alone (x : I → ℝ) (vx : varies x) (sx : (∑ i,x i)=0) : 2*N*(N-1)≤dist x 0 0 := by
    obtain ⟨a,b,d⟩ := vx
    obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! h; exact d ((h a).trans (h b).symm)
    have s := sum_erase_add univ x (mem_univ i)
    obtain ⟨j,hj,ne⟩ : ∃ j∈univ.erase i,x j≠0 := by
      by_contra! u; rw [sum_eq_zero u,zero_add,sx] at s; contradiction
    let f := fun i ↦ if x i=0 then 0 else 1
    have rem := single_le_sum (s:=univ.erase i) (fun j _ ↦ Nat.zero_le (f j)) hj
    have u := sum_erase_add univ f (mem_univ i)
    have two : 2≤∑ i,f i := by
      have a : f i=1 := ite_eq_right hi
      have b : f j=1 := ite_eq_right ne; rw [a] at u; rw [b] at rem; omega
    have e : dist x 0 0=(∑ i,f i)*N*N := by
      unfold dist; simp only [Pi.zero_apply,add_zero,sum_const,card_univ,
        show Fintype.card I=N by simp [I,N],smul_eq_mul]
      change (∑ i,N*(N*f i))=_; rw [←mul_sum,←mul_sum]; ring
    rw [e]; calc 2*N*(N-1) ≤ 2*N*N := Nat.mul_le_mul_left _ (Nat.sub_le ..)
              _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ two)
  constructor
  · let x : I → ℝ := fun i ↦ (if i=o then (N:ℝ) else 0)-1
    have sumx : (∑ i,x i)=0 := by simp [x,sum_sub_distrib,N,I]
    refine ⟨x,fun i ↦ -x i,0,⟨sumx,by simp [sumx],by simp, o,.inl ?_⟩,?_⟩
    · dsimp [x,N]; simp only [Nat.cast_add,Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · let f := fun i j : I ↦ if x i=x j then 0 else 1
      have nd : (N:ℝ)≠0 := by dsimp [N]; positivity
      have row i : (∑ j,f i j)=if i=o then N-1 else 1 := by
        by_cases e : i=o
        · subst i; have h j : f o j=if j=o then 0 else 1 := by by_cases z : j=o <;> simp [f,x,z,nd]
          simp only [h,ite_true]; rw [←sum_erase_add _ _ (mem_univ o)]
          simp only [ite_true,add_zero]
          rw [sum_const_nat (fun j hj ↦ ite_eq_right (mem_erase.mp hj).1)]
          simp [I,N]
        · have h j : f i j=if j=o then 1 else 0 := by by_cases z : j=o <;> simp [f,x,z,e,Ne.symm nd]
          simp [h,e]
      unfold dist; simp only [Pi.zero_apply,add_zero,add_neg_eq_zero,sum_const,card_univ,
        show Fintype.card I=N by simp [I,N],smul_eq_mul]; change _=∑ i,∑ j,N*f i j
      simp_rw [←mul_sum,row]
      have value : (∑ i : I,if i=o then N-1 else 1)=2*(N-1) := by
        rw [←sum_erase_add _ _ (mem_univ o)]
        have h : ∀ i∈univ.erase o,(if i=o then N-1 else 1)=1 :=
          fun i hi ↦ ite_eq_right (mem_erase.mp hi).1
        rw [sum_const_nat h]; simp [I,N]; omega
      rw [value]; ring
  · rintro _ ⟨x,y,z,⟨sx,sy,sz,i,live⟩,rfl⟩
    by_cases vx : varies x
    · by_cases vy : varies y
      · exact bound x y z vx vy
      · by_cases vz : varies z
        · rw [flip]; exact bound x z y vx vz
        · rw [vanish y vy sy,vanish z vz sz]; exact alone x vx sx
    · by_cases vy : varies y
      · by_cases vz : varies z
        · rw [swap,flip]; exact bound y z x vy vz
        · rw [vanish x vx sx,vanish z vz sz,swap]; exact alone y vy sy
      · by_cases vz : varies z
        · rw [vanish x vx sx,vanish y vy sy,flip,swap]; exact alone z vz sz
        · rw [vanish x vx sx,vanish y vy sy,vanish z vz sz] at live; simp at live

end MathlibExt.Probability.CenteredUnanimityPanelDistance
