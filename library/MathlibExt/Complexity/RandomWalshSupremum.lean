/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma signedTail {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℝ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) {t : ℝ} (ht : 0 < t) :
    let m := Fintype.card I
    let H := fun v : I → Bool => ∑ i,a i*cubeVal (v i)
    ((univ.filter (fun v => (m:ℝ)*t ≤ H v)).card:ℝ) ≤ 2^m * exp (-(m:ℝ)*t^2/2) := by
  classical
  intro m H
  have mgf : (∑ v : I → Bool,exp (t*H v)) = (2*cosh t)^m := by
    have factor v : exp (t*H v)=∏ i,exp (t*(a i*cubeVal (v i))) := by
      rw [← exp_sum]; simp [H,mul_sum]
    simp_rw [factor]; rw [← Fintype.prod_sum (fun i (b : Bool) => exp (t*(a i*cubeVal b)))]
    have each i : (∑ b : Bool, exp (t*(a i*cubeVal b)))=2*cosh t := by
      rcases ha i with h|h <;> simp [h,cosh_eq,cubeVal] <;> ring
    simp_rw [each]; simp [m]
  let B := univ.filter (fun v => (m:ℝ)*t≤H v)
  have lower : (B.card:ℝ)*exp (m*t^2) ≤ ∑ v : I → Bool, exp (t*H v) := by
    rw [← nsmul_eq_mul,← sum_const]; apply (sum_le_sum _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _ => (exp_pos (t*H i)).le))
    intro v hv; apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 ht.le]
  have ub := pow_le_pow_left₀ (mul_nonneg (by norm_num) (cosh_pos t).le)
    (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (by norm_num : (0:ℝ)≤2)) m
  rw [mgf] at lower; have total := lower.trans ub
  rw [mul_pow,← exp_nat_mul] at total
  have h := (le_div_iff₀ (exp_pos _)).mpr total
  apply h.trans_eq; rw [mul_div_assoc,← exp_sub]; congr 2; ring

/-- **The maximum Walsh coefficient of a random sign table obeys a simultaneous tail bound.**
Choose every table entry independently as a fair sign. For $m=2^n$ inputs, the chance that
some normalized coefficient has magnitude at least $t>0$ is at most $2m e^{-mt^2/2}$.
In particular, at $2\sqrt n/\sqrt m$ the chance is at most $2^{-n}$ for $n\ge2$.
Coefficients need not be independent. Probability here is the fraction of all sign tables.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.8, p. 135, which asks for a high-probability maximum Fourier
coefficient bound for a uniformly random sign table. The finite threshold tail estimate and its
simultaneous specialization for n≥2 are proved here. No independence among distinct coefficients
is assumed. -/
theorem random_walsh_supremum (n : ℕ) :
    let m : ℕ := 2^n
    let C := fun (v : BoolCube n → Bool) S => boolFourierCoeff n (fun x => cubeVal (v x)) S
    let P := fun t : ℝ => ((univ.filter (fun v => ∃ S, t≤|C v S|)).card:ℝ)/2^m
    (∀ t>0, P t ≤ 2*m*exp (-(m:ℝ)*t^2/2)) ∧
      (2≤n → P (2*sqrt n/sqrt m) ≤ 1/(2:ℝ)^n) := by
  classical
  intro m C P
  have pos : 0<(m:ℝ) := by dsimp [m]; positivity
  have main t (ht : 0 < t) : P t≤2*m*exp (-(m:ℝ)*t^2/2) := by
    let T (S : Finset (Fin n)) (b : Bool) := univ.filter fun v : BoolCube n → Bool =>
      (m:ℝ)*t ≤ ∑ x,(if b then cubeChi n S x else -cubeChi n S x)*cubeVal (v x)
    have each S b : ((T S b).card:ℝ) ≤ 2^m*exp (-(m:ℝ)*t^2/2) := by
      let w x := if b then cubeChi n S x else -cubeChi n S x
      have hw x : w x=1 ∨ w x= -1 := by
        rcases cubeChi_eq_one_or_neg_one S x with h|h <;> cases b <;> simp [w,h]
      have z := signedTail w hw ht
      simpa only [T,w,card_boolCube,m] using z
    have sub : univ.filter (fun v => ∃ S,t≤|C v S|) ⊆
        univ.biUnion (fun S => T S true ∪ T S false) := by
      intro v hv; obtain ⟨S,h⟩ := (mem_filter.mp hv).2; apply mem_biUnion.mpr
      refine ⟨S,mem_univ _,?_⟩
      dsimp only [C] at h; rw [boolFourierCoeff_eq_sum_div_two_pow] at h
      have mm : (2:ℝ)^n=(m:ℝ) := by simp [m]
      rw [mm,abs_div,abs_of_pos pos,le_div_iff₀ pos,le_abs ] at h
      rcases h with h|h
      · apply mem_union_left; apply mem_filter.mpr
        simpa [T,mul_comm] using And.intro (mem_univ v) h
      · apply mem_union_right; apply mem_filter.mpr
        simpa [T,mul_comm,← sum_neg_distrib] using And.intro (mem_univ v) h
    have size := (card_le_card sub).trans (card_biUnion_le ..)
    dsimp only [P]; apply (div_le_iff₀ (by positivity)).mpr
    have sizeR : ((univ.filter (fun v => ∃ S,t≤|C v S|)).card:ℝ) ≤
        ∑ S : Finset (Fin n), ((T S true ∪ T S false).card:ℝ) := by exact_mod_cast size
    apply sizeR.trans
    calc
      _ ≤ ∑ S : Finset (Fin n),((T S true).card+(T S false).card:ℝ) := by
        apply sum_le_sum; intro S _; exact_mod_cast card_union_le (T S true) (T S false)
      _ ≤ ∑ _S : Finset (Fin n),(2*(2:ℝ)^m)*exp (-(m:ℝ)*t^2/2) :=
        sum_le_sum fun S _ => by linarith only [each S true,each S false]
      _ = _ := by simp [m]; ring
  refine ⟨main,?_⟩; intro hn
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have t := main (2*sqrt n/sqrt m) (by positivity)
  have E : -(m:ℝ)*(2*sqrt n/sqrt m)^2/2= -(2*n:ℝ) := by
    rw [div_pow,mul_pow,sq_sqrt pos.le,sq_sqrt np.le]; field_simp
  rw [E] at t; apply t.trans; dsimp [m]; push_cast; rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) (by positivity)).mpr
  have l : log 2 < 0.7 := lt_trans log_two_lt_d9 (by norm_num)
  have k : 2^(2*n+1)=(2:ℝ)*2^n*2^n := by rw [pow_succ,two_mul,pow_add]; ring
  rw [← k,show (2:ℝ)^(2*n+1)=exp ((2*n+1:ℕ)*log 2) by rw [exp_nat_mul,exp_log (by norm_num)],
    one_mul,exp_le_exp]; push_cast
  nlinarith only [l,mul_le_mul_of_nonneg_left l.le np.le,show (2:ℝ)≤n by exact_mod_cast hn]

end BooleanCube
