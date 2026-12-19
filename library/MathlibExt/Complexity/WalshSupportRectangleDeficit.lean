/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

/-!
# Exact deficit in the Walsh support-product bound

The inequality `0 ≤ gap` is the Boolean-cube counterpart of the finite-group concentration bound
`sum_norm_sq_dftFun_le_of_eq_zero_of_notMem` in
`MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty`. The new results here are the exact
sum-of-squares formula for the gap and the characterisation of a zero gap by alignment of each
modulated score on all of the prescribed set $A$, including any padding.
-/

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma scatter {I : Type*} (s : Finset I) (h : I → ℝ) :
    (∑ x∈s,∑ y∈s,(h x-h y)^2)=2*((s.card:ℝ)*(∑ x∈s,h x^2)-(∑ x∈s,h x)^2) := by
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  simp_rw [← sum_mul,← mul_sum]; ring

/-- **The support-product uncertainty bound has an exact sum-of-squares deficit.**
Let $f$ be a real function on the uniform $n$-cube that vanishes outside a set $A$, and let $B$
be a set of frequencies; $A$ or $B$ may be empty and $f$ may be zero. Write $E=E_x[f(x)^2]$ and
let the band energy be $\sum_{S\in B}\hat f(S)^2$, where $\hat f(S)=E_x[f(x)\chi_S(x)]$ is the
uniformly normalised Walsh coefficient. The gap, defined as $|A||B|E/2^n$ minus the band
energy, equals the sum of $(f(x)\chi_S(x)-f(y)\chi_S(y))^2$ over $S\in B$ and ordered pairs
$(x,y)\in A\times A$, divided by $2\cdot 2^{2n}$. Hence the gap is nonnegative, and it is zero
if and only if, for each $S\in B$, the modulated score $f\chi_S$ is constant on $A$. If the band
energy equals $E$ and $E>0$, then $|A||B|\ge 2^n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.15(a–d), pp. 86–87, which asks for an uncertainty bound for
the supports of a nonzero function and its Walsh transform, and for the equality cases. The
exact energy defect on an arbitrary frequency set for a table supported on a prescribed input
set is proved here, with equality by alignment rather than a classification of subspaces. -/
theorem walsh_support_rectangle_deficit {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (BoolCube n))
    (B : Finset (Finset (Fin n))) (sup : ∀ x, x ∉ A → f x = 0) :
    let N := (2:ℝ)^n; let E := 𝔼 x,f x^2
    let band := ∑ S∈B,(boolFourierCoeff n f S)^2
    let gap := (A.card:ℝ)*B.card*E/N-band
    let h := fun S x => f x*cubeChi n S x
    gap=(∑ S∈B,∑ x∈A,∑ y∈A,(h S x-h S y)^2)/(2*N^2) ∧ 0≤gap ∧
      (gap=0 ↔ ∀ S∈B,∀ x∈A,∀ y∈A,h S x=h S y) ∧ (band=E → 0<E → N≤A.card*B.card) := by
  classical
  intro N E band gap h
  have np : 0<N := by dsimp [N]; positivity
  have restrict (v : BoolCube n → ℝ) (zero : ∀ x,x∉A → v x=0) : (∑ x∈A,v x)=∑ x,v x :=
    sum_subset (subset_univ _) (fun x _ hx => zero x hx)
  have energy S : (∑ x∈A,h S x^2)=E*N := by
    have t x : h S x^2=f x^2 := by dsimp [h]; rw [mul_pow, sq (cubeChi ..),cubeChi_mul_self,mul_one]
    simp_rw [t]; rw [restrict _ (fun x hx => by simp [sup x hx])]; dsimp only [E]
    rw [expect_eq_sum_div_two_pow,div_mul_cancel₀ _ np.ne']
  have coef S : (∑ x∈A,h S x)=boolFourierCoeff n f S*N := by
    rw [restrict _ (fun x hx => by simp [h,sup x hx]),boolFourierCoeff_eq_sum_div_two_pow,
      div_mul_cancel₀ _ np.ne']
  let d S := ∑ x∈A,∑ y∈A,(h S x-h S y)^2
  have dn S : 0≤d S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have exactGap : gap=(∑ S∈B,d S)/(2*N^2) := by
    apply (eq_div_iff (by positivity)).mpr
    have e S : d S=2*((A.card:ℝ)*(E*N)-(boolFourierCoeff n f S)^2*N^2) := by
      dsimp [d]; rw [scatter,energy,coef,mul_pow]
    simp_rw [e,← mul_sum,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul]
    dsimp only [gap,band]; field_simp
  have nonneg := exactGap.trans_ge (div_nonneg (sum_nonneg fun S _ => dn S) (by positivity))
  refine ⟨exactGap,nonneg,?_,?_⟩
  · rw [exactGap,div_eq_zero_iff]; simp only [show 2*N^2≠0 by positivity,or_false]
    rw [sum_eq_zero_iff_of_nonneg fun S _ => dn S]; apply forall_congr'; intro S
    apply forall_congr'; intro _; dsimp only [d]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _]
    simp_rw [sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _,sq_eq_zero_iff,sub_eq_zero]
  · intro all ep; dsimp only [gap] at nonneg; rw [all] at nonneg
    have e := (le_div_iff₀ np).mp (sub_nonneg.mp nonneg); nlinarith only [e,ep]

end BooleanCube
