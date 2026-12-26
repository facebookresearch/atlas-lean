/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Uniform fixed-size retention uniquely minimizes one-step chi-square distance.**
From the all-plus input retain exactly $r$ of the $n$ bits, redrawing the rest independently
and fairly. The chi-square distance of the resulting row from uniform exceeds that for the
uniform $r$-set design by the sum, over all coordinate subsets, of squared differences of
inclusion probabilities. In particular the excess dominates the sum of squared differences
of individual mask masses, so equality requires the uniform design. This includes retaining
no bits and retaining all bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.24, p. 49, describes fair coordinate averaging. The
optimal random block design and its quantitative chi-square gap are proved here. -/
theorem fixed_size_refresh_design {n r : ℕ} (hr : r ≤ n) (p : Finset (Fin n) → ℝ) :
    let B := (univ : Finset (Fin n)).powersetCard r
    let u := fun _ : Finset (Fin n) => ((B.card:ℝ))⁻¹
    let c := fun (w : Finset (Fin n) → ℝ) S => ∑ U∈B,if S⊆U then w U else 0
    let row := fun (w : Finset (Fin n) → ℝ) (x : BoolCube n) => ∑ U∈B,w U*∏ i∈U,(1+cubeVal (x i))
    let loss := fun w => 𝔼 x,(row w x-1)^2
    (∀ U∈B,0≤p U) → (∑ U∈B,p U)=1 → (∀ x,0≤row p x) ∧
      loss p=loss u+∑ S,(c p S-c u S)^2 ∧
      (∑ U∈B,(p U-u U)^2)≤loss p-loss u ∧ (loss p=loss u ↔ ∀ U∈B,p U=u U) := by
  classical
  intro B u c row loss pos mass
  have Bne : B.Nonempty := powersetCard_nonempty.mpr (by simpa using hr)
  have nz : (B.card:ℝ)≠0 := Nat.cast_ne_zero.mpr Bne.card_pos.ne'
  have um : (∑ U∈B,u U)=1 := by simp [u,nz]
  have shape w x : row w x=∑ S,c w S*cubeChi n S x := by
    dsimp only [row,c]; simp_rw [prod_one_add,mul_sum,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro U hU
    simp_rw [ite_mul,zero_mul]; rw [←sum_filter]; apply sum_congr ?_ (fun S _ => rfl); ext S; simp
  have coef w S : boolFourierCoeff n (row w) S=c w S := by
    rw [funext (shape w),boolFourierCoeff_sum_mul_cubeChi]
  have base S : c u S=if S.card≤r then
      (((n-S.card).choose (r-S.card):ℝ))*((B.card:ℝ))⁻¹ else 0 := by
    change (∑ U∈B,if S⊆U then ((B.card:ℝ))⁻¹ else 0)=_; rw [←sum_filter,sum_const,nsmul_eq_mul]
    by_cases small : S.card≤r
    · rw [ite_eq_left small]; dsimp only [B]
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) small]; simp
    · rw [ite_eq_right small]; have empty : B.filter (S⊆·)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro U h; obtain ⟨hU,sub⟩ := mem_filter.mp h
        exact small ((card_le_card sub).trans_eq (mem_powersetCard.mp hU).2)
      simp [empty]
  have inner w (sw : (∑ U∈B,w U)=1) : (∑ S,c w S*c u S)=∑ j∈range (r+1),
      (r.choose j:ℝ)*((n-j).choose (r-j):ℝ)*((B.card:ℝ))⁻¹ := by
    let v := fun j : ℕ => if j≤r then ((n-j).choose (r-j):ℝ)*((B.card:ℝ))⁻¹ else 0
    have con U (hU : U∈B) : (∑ S∈U.powerset,c u S)=
        ∑ j∈range (r+1),(r.choose j:ℝ)*((n-j).choose (r-j):ℝ)*((B.card:ℝ))⁻¹ := by
      have hu := (mem_powersetCard.mp hU).2
      rw [sum_powerset]; simp_rw [base]; apply sum_congr (by rw [hu])
      intro j hj; have jr : j≤r := by simpa [hu] using Nat.le_of_lt_succ (mem_range.mp hj)
      change (∑ S∈U.powersetCard j,v S.card)=_
      have eq : (∑ S∈U.powersetCard j,v S.card)=∑ _∈U.powersetCard j,v j :=
        sum_congr rfl fun S h => congrArg v (mem_powersetCard.mp h).2
      rw [eq,sum_const,nsmul_eq_mul,card_powersetCard,hu]; dsimp only [v]; rw [ite_eq_left jr]; ring
    change (∑ S,(∑ U∈B,if S⊆U then w U else 0)*c u S)=_; simp_rw [sum_mul]; rw [sum_comm]
    have cell U : (∑ S,(if S⊆U then w U else 0)*c u S)=w U*∑ S∈U.powerset,c u S := by
      simp_rw [ite_mul,zero_mul]; rw [←sum_filter,mul_sum]; apply sum_congr ?_ (fun S _ => rfl)
      ext S; simp
    simp_rw [cell]; rw [sum_congr rfl (fun U h => by rw [con U h]),←sum_mul,sw,one_mul]
  have spec w (sw : (∑ U∈B,w U)=1) : loss w=(∑ S,(c w S)^2)-1 := by
    have expan x : (row w x-1)^2=(row w x)^2-2*row w x+1 := by ring
    dsimp only [loss]; simp_rw [expan]
    rw [expect_add_distrib,expect_sub_distrib,←mul_expect,
      expect_sq_eq_sum_boolFourierCoeff_sq,expect_eq_boolFourierCoeff_empty]
    simp_rw [coef]; have ec : c w ∅=1 := by simpa [c] using sw
    rw [ec]; simp; ring
  have cross := (inner p mass).trans (inner u um).symm
  have gap : loss p=loss u+∑ S,(c p S-c u S)^2 := by
    rw [spec p mass,spec u um]
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc (2:ℝ),←mul_sum]
    simp only [←sq] at cross; linarith only [cross]
  have exactMass w U (hu : U∈B) : c w U=w U := by
    dsimp only [c]; rw [sum_eq_single U]; · simp
    · intro T ht ne; rw [ite_eq_right (fun sub => ne (eq_of_subset_of_card_le sub
        (le_of_eq ((mem_powersetCard.mp ht).2.trans (mem_powersetCard.mp hu).2.symm))).symm)]
    · simp [hu]
  have lb : (∑ U∈B,(p U-u U)^2)≤loss p-loss u := by
    rw [gap,add_sub_cancel_left]
    calc _ = ∑ U∈B,(c p U-c u U)^2 :=
           sum_congr rfl fun U h => by rw [exactMass _ U h,exactMass _ U h]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine ⟨fun x => sum_nonneg (fun U h => mul_nonneg (pos U h)
    (prod_nonneg (fun i _ => by cases e : x i <;> norm_num [e]))),gap,lb,⟨?_,?_⟩⟩
  · intro eq U h; have top := single_le_sum (fun U (_ : U∈B) => sq_nonneg (p U-u U)) h
    nlinarith only [top,lb,eq]
  · intro eq; have id : row p=row u := by funext x; exact sum_congr rfl fun U h => by rw [eq U h]
    dsimp only [loss]; rw [id]

end BooleanCube
