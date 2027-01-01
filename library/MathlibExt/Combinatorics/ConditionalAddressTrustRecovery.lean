/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Latent bucket recovery from noisy replicas conditionally independent given the hidden bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random addresses and collisions, pp. 64–67; §6.1.2, source masses, pp. 171–173.
Vadhan studies random address maps and finite sources. The two replicas, label-dependent trust and
exact recovery threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ConditionalAddressTrustRecovery
open Finset
variable {I : Type*} [Fintype I]

/-- **Joint test moment of two noisy reports of one address.** Draw a hidden
bucket from $p$. Independently in each replica keep that bucket with its own trust chance
$t_i$, otherwise redraw from baseline $r$. Multiply scores $f,g$ applied to the two reports.
Knowing the labeled joint table gives all these moments by summing the scored cells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random addresses and collisions, pp. 64–67; §6.1.2, source masses, pp. 171–173.
Vadhan studies address laws and finite source masses. The two-replica channel is defined here. -/
def test (r p t f g : I → ℝ) :=
  let a := ∑ i,r i*f i; let b := ∑ i,r i*g i
  ∑ i,p i*(t i*f i+(1-t i)*a)*(t i*g i+(1-t i)*b)

/-- **Three or more named buckets identify a source and its local trust rates.**
Assume strictly positive normalized source and baseline masses and positive trust in each
bucket. Contrasts eliminating the known baseline identify each squared-trust mass on its
own; combining the ordinary marginal contrasts and normalization then identifies both
unknown tables. With two buckets distinct strictly interior models can produce all the
same joint moments. Trust rates are at most one for the probabilistic interpretation;
the algebraic uniqueness only uses positivity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, random addresses and collisions, pp. 64–67; §6.1.2, source masses, pp. 171–173.
Vadhan treats address collisions and finite sources. The calibrated-background identification and
binary failure example are proved here. -/
theorem recover (r p q t u : I → ℝ) (three : 3 ≤ Fintype.card I)
    (rp : ∀ i, 0 < r i) (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (tp : ∀ i, 0 < t i) (up : ∀ i, 0 < u i)
    (sr : (∑ i, r i) = 1) (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    ((∀ f g,test r p t f g=test r q u f g) ↔ p=q ∧ t=u) ∧
      ∃ P Q T U : Bool → ℝ,P≠Q ∧ (∑ i,P i)=1 ∧ (∑ i,Q i)=1 ∧
        (∀ i,0 < P i ∧ 0 < Q i ∧ T i∈Set.Ioo (0:ℝ) 1 ∧ U i∈Set.Ioo (0:ℝ) 1) ∧
        ∀ f g,test (fun _ ↦ 1/2) P T f g=test (fun _ ↦ 1/2) Q U f g := by
  classical
  let c := fun i j k : I ↦ (if k=i then (1:ℝ) else 0)-(if k=j then r i/r j else 0)
  have sumTest (v : I → ℝ) i j : (∑ k,v k*c i j k)=v i-v j*(r i/r j) := by
    dsimp [c]
    simp only [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  have zero i j : (∑ k,r k*c i j k)=0 := by rw [sumTest]; field_simp [(rp j).ne']; ring
  have unit : (∑ i,r i*(1:ℝ))=1 := by simpa using sr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro same; have second i : p i*t i^2=q i*u i^2 := by
      have size : 2 ≤ ((univ : Finset I).erase i).card := by
        rw [card_erase_of_mem (mem_univ _),card_univ]; omega
      obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp size
      have ji := (mem_erase.mp hj).1; have ki := (mem_erase.mp hk).1
      have read (v z : I → ℝ) : test r v z (c i j) (c i k)=v i*z i^2 := by
        dsimp only [test]; rw [zero,zero]; simp only [mul_zero,add_zero]
        rw [sum_eq_single_of_mem i (mem_univ i)]
        · simp [c,ji.symm,ki.symm,pow_two,mul_assoc]
        · intro b _ bi; by_cases bj : b=j
          · subst b; simp [c,ji,jk]
          · simp [c,bi,bj]
      have e := same (c i j) (c i k); rwa [read,read] at e
    have first (i j : I) : p i*t i-p j*t j*(r i/r j)=q i*u i-q j*u j*(r i/r j) := by
      have obs (a z : I → ℝ) : test r a z (c i j) (fun _ ↦ 1)=a i*z i-a j*z j*(r i/r j) := by
        dsimp only [test]; rw [zero,unit]; simp only [mul_zero,add_zero,mul_one]
        have f k : a k*(z k*c i j k)*(z k+(1-z k))=(a k*z k)*c i j k := by ring
        simp_rw [f]; exact sumTest (fun k ↦ a k*z k) i j
      have e := same (c i j) (fun _ ↦ 1); rwa [obs,obs] at e
    have orient i : p i < q i ↔ p i*t i < q i*u i := by
      have z := second i; have pos := mul_pos (pp i) (sq_pos_of_pos (tp i))
      have id : (q i*u i)^2-(p i*t i)^2=(q i-p i)*(p i*t i^2) := by linear_combination -q i*z
      rw [← sq_lt_sq₀ (mul_pos (pp i) (tp i)).le (mul_pos (qp i) (up i)).le]
      constructor
      · intro h; linarith only [id,mul_pos (sub_pos.mpr h) pos]
      · intro h; exact sub_pos.mp ((mul_pos_iff_of_pos_right pos).mp (by linarith only [h,id]))
    have eq : p=q := by
      by_contra ne; obtain ⟨i,lt⟩ : ∃ i,p i < q i := by
        by_contra! le; have e := (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ le j)).mp
          (sq.trans sp.symm)
        exact ne (funext (fun i ↦ (e i (mem_univ i)).symm))
      obtain ⟨j,gt⟩ : ∃ j,q j < p j := by
        by_contra! le; have e := (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ le j)).mp
          (sp.trans sq.symm)
        exact ne (funext (fun i ↦ e i (mem_univ i)))
      have a := (orient i).mp lt
      have b : q j*u j ≤ p j*t j := le_of_not_gt (fun z ↦ gt.not_gt ((orient j).mpr z))
      have e := first i j
      linarith only [e,a,mul_le_mul_of_nonneg_right b (div_pos (rp i) (rp j)).le]
    refine ⟨eq,?_⟩; funext i; have e := second i; rw [← eq] at e
    exact (sq_eq_sq₀ (tp i).le (up i).le).mp (mul_left_cancel₀ (pp i).ne' e)
  · rintro ⟨rfl,rfl⟩ _ _; rfl
  · let P := fun _ : Bool ↦ (1/2:ℝ); let Q := fun i : Bool ↦ if i then (1/5:ℝ) else 4/5
    let T := fun _ : Bool ↦ (1/4:ℝ); let U := fun i : Bool ↦ if i then (1/2:ℝ) else 1/8
    refine ⟨P,Q,T,U,?_,?_,?_,?_,?_⟩
    · intro e; have z := congrFun e false; norm_num [P,Q] at z
    · norm_num [P,Fintype.sum_bool]
    · norm_num [Q,Fintype.sum_bool]
    · intro i; cases i <;> norm_num [P,Q,T,U]
    · intro f g; simp [test,P,Q,T,U]; ring

end MathlibExt.Combinatorics.ConditionalAddressTrustRecovery
