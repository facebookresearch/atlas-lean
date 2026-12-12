/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real Filter
open scoped BigOperators Topology

/-- **The logarithm of a Walsh multiplier decides whether its power family is nonnegative.** Given
strictly positive multipliers normalized to one at the empty label, form the translation-invariant
cube kernel at time $t$ as the inverse Walsh sum of their $t$-th powers divided by $2^n$. It is a
nonnegative probability law for every $t\ge0$ exactly when the inverse Walsh sum of the log
multipliers, also divided by $2^n$, is nonnegative away from the identity. If this sign test holds,
the off-identity entries are the unique nonnegative rates of an invariant jump representation (with
zero rate assigned to the identity); if it fails, no such rates exist. Positivity of the multipliers
alone is not a substitute for the rate condition.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the Fourier rule for cube convolution. The
inverse semigroup criterion and uniqueness of jump rates are proved here. -/
theorem cube_jump_logarithm_criterion (n : ℕ) (m : Finset (Fin n) → ℝ)
    (pm : ∀ S, 0 < m S) (norm : m ∅ = 1) :
    let e : BoolCube n := fun _ => true
    let N := (2:ℝ)^n
    let r := fun x => (∑ S,log (m S)*cubeChi n S x)/N
    let K := fun t x => (∑ S,exp (t*log (m S))*cubeChi n S x)/N
    let represents := fun (w : BoolCube n → ℝ) => w e=0 ∧ (∀ x,0≤w x) ∧
      ∀ S,m S=exp (∑ x,w x*(cubeChi n S x-1))
    (∀ t,(∑ x,K t x)=1) ∧ ((∀ t,0≤t → ∀ x,0≤K t x) ↔ ∀ x,x≠e → 0≤r x) ∧
      ((∃ w,represents w) ↔ ∀ x,x≠e → 0≤r x) ∧
      ∀ w,represents w → ∀ x,x≠e → w x=r x := by
  classical
  intro e N r K represents
  have pn : 0<N := pow_pos two_pos _
  have ch S : cubeChi n S e=1 := by simp [cubeChi,e]
  have ort x : (∑ S,cubeChi n S x)=if x=e then N else 0 := by
    simpa only [ch,mul_one] using sum_cubeChi_apply_mul_cubeChi_apply_eq_ite x e
  have inv (g : Finset (Fin n) → ℝ) S : (∑ x,((∑ T,g T*cubeChi n T x)/N)*cubeChi n S x)=g S := by
    simp_rw [div_mul_eq_mul_div,sum_mul]; rw [←sum_div,sum_comm]
    simp_rw [mul_assoc,←mul_sum,sum_cubeChi_mul_cubeChi_eq_ite,mul_ite,mul_zero]; simp [N]
  have ls S : (∑ x,r x*cubeChi n S x)=log (m S) := inv _ _
  have mass : (∑ x,r x)=0 := by simpa [norm] using ls ∅
  have back S : (∑ x,r x*(cubeChi n S x-1))=log (m S) := by
    simp_rw [mul_sub,mul_one,sum_sub_distrib,ls,mass,sub_zero]
  let w := fun x => if x=e then 0 else r x
  have rate S : (∑ x,w x*(cubeChi n S x-1))=log (m S) := by
    rw [←back]; apply sum_congr rfl; intro x _; by_cases h : x=e <;> simp [w,h,ch]
  have uniq a (rep : represents a) x (ne : x≠e) : a x=r x := by
    have eq S : log (m S)=(∑ y,a y*cubeChi n S y)-(∑ y,a y) := by
      rw [rep.2.2 S,log_exp]; simp only [mul_sub,mul_one,sum_sub_distrib]
    let c := ∑ y,a y
    have term S : log (m S)*cubeChi n S x=(∑ y,
      a y*(cubeChi n S y*cubeChi n S x))-c*cubeChi n S x := by
      rw [eq,sub_mul,sum_mul]; simp only [mul_assoc,c]
    dsimp only [r]; simp_rw [term,sum_sub_distrib]
    rw [sum_comm,←mul_sum,ort,ite_eq_right ne,mul_zero,sub_zero]
    simp_rw [←mul_sum,sum_cubeChi_apply_mul_cubeChi_apply_eq_ite,mul_ite,mul_zero]; simp [N]
  have iffR : (∃ a,represents a) ↔ ∀ x,x≠e → 0≤r x := by
    constructor
    · rintro ⟨a,h⟩ x ne; rw [←uniq a h x ne]; exact h.2.1 x
    · intro h; refine ⟨w,by simp [w],fun x => ?_,fun S => ?_⟩
      · by_cases eq : x=e <;> simp [w,eq,h]
      · rw [rate,exp_log (pm S)]
  refine ⟨?_,⟨?_,?_⟩,iffR,uniq⟩
  · intro t; dsimp only [K]; rw [←sum_div,sum_comm]
    simp only [←mul_sum,sum_cubeChi_eq_ite,mul_ite,mul_zero]; simp [norm,N]
  · intro pos x ne; have z : K 0 x=0 := by simp [K,ort,ne]
    have d : HasDerivAt (fun t => K t x) (r x) 0 := by
      apply ((HasDerivAt.fun_sum (u := univ) (fun S _ => (((hasDerivAt_id (0:ℝ)).mul_const (log (m
        S))).exp).mul_const (cubeChi n S x))).div_const N).congr_deriv; simp [r]
    apply ge_of_tendsto d.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht; change 0<t at ht
    simpa [z] using (mul_nonneg (inv_nonneg.mpr ht.le) (pos t ht.le x))
  · intro pos t pt x; obtain ⟨a,rep⟩ := iffR.mpr pos
    let F := fun (U : Finset (BoolCube n)) S => exp (t*∑ y∈U,a y*(cubeChi n S y-1))
    have good (U : Finset (BoolCube n)) (x : BoolCube n) : 0≤∑ S,F U S*cubeChi n S x := by
      induction U using Finset.induction_on generalizing x with
      | empty => simp only [F,sum_empty,mul_zero,exp_zero,one_mul,ort]; split_ifs <;> positivity
      | @insert y U hy ih =>
        let h := exp (-2*t*a y); let α := (1+h)/2; let β := (1-h)/2
        have ph : h≤1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg pt (rep.2.1 y)])
        have plus : 0≤α := by dsimp [α,h]; positivity
        have minus : 0≤β := by dsimp [β]; linarith only [ph]
        have fact S : F (insert y U) S=F U S*(α+β*cubeChi n S y) := by
          dsimp only [F]; rw [sum_insert hy,mul_add,exp_add]; rw [mul_comm]; congr 1
          have sign := cubeChi_eq_one_or_neg_one S y
          rcases sign with z|z <;> rw [z] <;> dsimp only [α,β,h] <;> ring_nf; simp
        have cell S : F (insert y U) S*cubeChi n S x=α*(F U S*cubeChi n S x)+β*(F U S*cubeChi n S
          (cubeMul x y)) := by rw [fact,cubeChi_cubeMul]; ring
        simp_rw [cell,sum_add_distrib,←mul_sum]
        exact add_nonneg (mul_nonneg plus (ih x)) (mul_nonneg minus (ih _))
    dsimp only [K]; apply div_nonneg _ pn.le
    have eq S : log (m S)=∑ y,a y*(cubeChi n S y-1) := by rw [rep.2.2 S,log_exp]
    simpa only [eq,F] using good univ x

end BooleanCube
