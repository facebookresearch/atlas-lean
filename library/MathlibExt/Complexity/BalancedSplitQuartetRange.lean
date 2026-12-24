/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **Quartet agreement of pair-calibrated balanced eight-name splits ranges from 67/280 to 1/4.**
A split puts four of eight names on either side; exchanging the sides changes nothing.
Two independent splits of the same law classify four independent uniform names. Agreement
means every sampled pair has the same same-side relation under both splits. Require that
against each fixed split the corresponding two-name test agrees with probability $4/7$.
Every quartet probability between the stated endpoints is attained. Only the uniform law
on all 35 splits attains the minimum. A law attains the maximum exactly when every positive
weight is $1/7$; its seven supported splits then intersect pairwise in two names, choosing
the side containing the first name. Here the masks enumerate precisely those sides, and
$K$ is four times squared sign correlation, so pair calibration is a row sum of $4/7$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite sampling. The
calibration constraint and quartet extrema are derived here. -/
theorem balanced_split_quartet_range :
    let mask : Fin 35 → ℕ := ![15, 23, 39, 71, 135, 27, 43, 75, 139, 51,
        83, 147, 99, 163, 195, 29, 45, 77, 141, 53,
        85, 149, 101, 165, 197, 57, 89, 153, 105, 169,
        201, 113, 177, 209, 225]
    let overlap := fun i j => ∑ k∈range 8,if (mask i &&& mask j).testBit k then 1 else 0
    let K := fun i j => if i=j then 4 else if overlap i j=2 then 0 else 1
    let fair := fun (w : Fin 35 → ℝ) => (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      ∀ i,(∑ j,w j*(K i j:ℕ))=4/7
    let Q := fun (w : Fin 35 → ℝ) => ∑ i,w i*∑ j,w j*
      ((1+6*((K i j:ℕ):ℝ)/4+(((K i j:ℕ):ℝ)/4)^2)/8)
    (∀ w,fair w → 67/280≤Q w ∧ Q w≤1/4 ∧ (Q w=67/280 ↔ ∀ i,w i=1/35) ∧
      (Q w=1/4 ↔ ∀ i,w i=0 ∨ w i=1/7) ∧
      (Q w=1/4 → ∀ i j,i≠j → w i≠0 → w j≠0 → overlap i j=2)) ∧
      ∀ v : ℝ,(∃ w,fair w ∧ Q w=v) ↔ v∈Set.Icc (67/280) (1/4) := by
  classical
  intro mask overlap K fair Q
  let basis : Finset (Fin 35) := {20, 9, 27, 0, 23, 14, 28}
  have cnt : basis.card=7 := by decide
  have allK (i : Fin 35) : (∑ j,K i j)=20 := by fin_cases i <;> decide
  have basK (i : Fin 35) : (∑ j∈basis,K i j)=4 := by fin_cases i <;> decide
  let score := fun (w : Fin 35 → ℝ) => ∑ i,(w i)^2
  have exactQ w (F : fair w) : Q w=53/224+3/32*score w := by
    obtain ⟨_,mass,row⟩ := F
    have point i j : (1+6*((K i j:ℕ):ℝ)/4+(((K i j:ℕ):ℝ)/4)^2)/8=
        1/8+25/128*(K i j:ℕ)+(if i=j then 3/32 else 0) := by
      by_cases e : i=j
      · simp [K,e]; norm_num
      · dsimp only [K]; rw [ite_eq_right e,ite_eq_right e]; split <;> norm_num
    have val i : (∑ j,w j*((1+6*((K i j:ℕ):ℝ)/4+(((K i j:ℕ):ℝ)/4)^2)/8))=
        53/224+3/32*w i := by
      simp_rw [point,mul_add]; rw [sum_add_distrib,sum_add_distrib]
      have one : (∑ j,w j*(1/8))=1/8 := by rw [←sum_mul,mass,one_mul]
      have two : (∑ j,w j*(25/128*(K i j:ℕ)))=25/128*(4/7) := by
        rw [←row i,mul_sum]; apply sum_congr rfl; intros; ring
      rw [one,two]; simp [mul_ite]; ring
    dsimp only [Q]; simp_rw [val,mul_add]; rw [sum_add_distrib,←sum_mul,mass,one_mul]
    dsimp only [score]; rw [mul_sum]; apply congrArg ((53/224:ℝ)+·)
    apply sum_congr rfl; intros; ring
  have cap w (F : fair w) i : w i≤1/7 := by
    have sub := single_le_sum (f:=fun j => w j*(K i j:ℕ))
      (fun j _ => mul_nonneg (F.1 j) (Nat.cast_nonneg _)) (mem_univ i)
    rw [F.2.2 i] at sub; simp only [K,ite_eq_left rfl,Nat.cast_ofNat] at sub; linarith only [sub]
  have bounds w (F : fair w) : 67/280≤Q w ∧ Q w≤1/4 ∧
      (Q w=67/280 ↔ ∀ i,w i=1/35) ∧ (Q w=1/4 ↔ ∀ i,w i=0 ∨ w i=1/7) ∧
      (Q w=1/4 → ∀ i j,i≠j → w i≠0 → w j≠0 → overlap i j=2) := by
    have fm := F.2.1; have e := exactQ w F
    have L : (∑ i,(w i-1/35)^2)=score w-1/35 := by
      simp_rw [show ∀ i,(w i-1/35)^2=(w i)^2-2/35*w i+1/35^2 by intro i; ring]
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,fm]; dsimp only [score]; norm_num; ring
    have U : (∑ i,w i*(1/7-w i))=1/7-score w := by
      simp_rw [show ∀ i,w i*(1/7-w i)=w i*(1/7)-(w i)^2 by intro i; ring]
      rw [sum_sub_distrib,←sum_mul,fm,one_mul]
    have L0 i : 0≤(w i-1/35)^2 := sq_nonneg _
    have U0 i : 0≤w i*(1/7-w i) := mul_nonneg (F.1 i) (sub_nonneg.mpr (cap w F i))
    have low := sum_nonneg fun i (_ : i∈Finset.univ) => L0 i
    have up := sum_nonneg fun i (_ : i∈Finset.univ) => U0 i
    have maxEq : Q w=1/4 ↔ ∀ i,w i=0 ∨ w i=1/7 := by
      constructor
      · intro q i; have z : (∑ i,w i*(1/7-w i))=0 := by linarith only [q,e,U]
        have h := (sum_eq_zero_iff_of_nonneg (fun i _ => U0 i)).mp z i (mem_univ _)
        exact (mul_eq_zero.mp h).imp_right fun h => (sub_eq_zero.mp h).symm
      · intro all; have z : (∑ i,w i*(1/7-w i))=0 := sum_eq_zero fun i _ => by
                     rcases all i with h|h <;> rw [h] <;> ring
        linarith only [e,U,z]
    refine ⟨by linarith only [L,e,low],by linarith only [U,e,up],?_,maxEq,?_⟩
    · constructor
      · intro q i; have z : (∑ i,(w i-1/35)^2)=0 := by linarith only [q,e,L]
        have h := (sum_eq_zero_iff_of_nonneg (fun i _ => L0 i)).mp z i (mem_univ _)
        nlinarith only [h]
      · intro all; have z : (∑ i,(w i-1/35)^2)=0 := sum_eq_zero fun i _ => by simp [all i]
        linarith only [L,e,z]
    · intro q i j ne pi pj; have wi := (maxEq.mp q i).resolve_left pi
      have piece k : 0≤w k*(K i k:ℕ) := mul_nonneg (F.1 k) (Nat.cast_nonneg _)
      have rest := sum_erase_add univ (fun k => w k*(K i k:ℕ)) (mem_univ i)
      rw [F.2.2 i,wi] at rest; simp only [K,ite_eq_left rfl,Nat.cast_ofNat] at rest
      have z : ∑ k∈univ.erase i,w k*(K i k:ℕ)=0 := by linarith only [rest]
      have cell := (sum_eq_zero_iff_of_nonneg (fun k _ => piece k)).mp z j
        (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)
      by_contra n; apply pj; simpa only [K,ite_eq_right ne,ite_eq_right n,
        Nat.cast_one,mul_one] using cell
  refine ⟨bounds,?_⟩; intro v; constructor
  · rintro ⟨w,h,rfl⟩; exact ⟨(bounds w h).1,(bounds w h).2.1⟩
  · intro hv; let t := √((v-67/280)*(280/3)); have pt : 0≤t := Real.sqrt_nonneg _
    have ts : t^2=(v-67/280)*(280/3) :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hv.1) (by norm_num))
    have ht : t≤1 := by nlinarith only [ts,pt,hv.2]
    let w := fun i => (1-t)/35+(if i∈basis then t/7 else 0)
    have F : fair w := by
      refine ⟨fun i => add_nonneg (by positivity [sub_nonneg.mpr ht])
        (by split <;> positivity),?_,?_⟩
      · dsimp only [w]; rw [sum_add_distrib]; simp [cnt]; ring
      · intro i; dsimp only [w]; simp_rw [add_mul]; rw [sum_add_distrib,←mul_sum]
        have ak : (∑ j,((K i j:ℕ):ℝ))=20 := by exact_mod_cast allK i
        have bk : (∑ j∈basis,((K i j:ℕ):ℝ))=4 := by exact_mod_cast basK i
        rw [ak]; simp [ite_mul,←mul_sum,bk]; ring
    have z : score w=(1+4*t^2)/35 := by
      have sq i : (w i)^2=((1-t)/35)^2 +
          (if i∈basis then ((1-t)/35+t/7)^2-((1-t)/35)^2 else 0) := by
        by_cases h : i∈basis <;> simp [w,h]
      dsimp only [score]; simp_rw [sq]; rw [sum_add_distrib]; simp [cnt]; ring
    exact ⟨w,F,by rw [exactQ w F,z]; linarith only [ts]⟩

end MathlibExt.Probability
