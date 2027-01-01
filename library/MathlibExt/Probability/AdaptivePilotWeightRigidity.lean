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
# Pilot weight rigidity under outcome-dependent sample size

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle average and independent samples, pp. 24–25; §3.5.4, variance of an average, pp.
68–69. Vadhan averages independent oracle scores and computes sampling variances. The block sizes
are given inputs, not a proved allocation rule. For scores with at least two distinct values, the
universal unbiasedness criterion and optimal retained pilot weight are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdaptivePilotWeightRigidity
open Finset
variable {I : Type*} [Fintype I]

/-- **Conditional mean of a pilot blend.** At a pilot label, give its observed score
a label-dependent weight and give the rest to a fresh block mean with the true source mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle average and independent samples, pp. 24–25; §3.5.4, variance of an average, pp.
68–69. Vadhan estimates an oracle mean from independent samples. This adaptive pilot blend is
defined here. -/
noncomputable def blend (w x : I → ℝ) (m : ℝ) (i : I) := w i*x i+(1-w i)*m

/-- **For nonconstant scores a distribution-free unbiased pilot weight cannot vary.** On a finite
label set with at least two different score values, a weighting rule is unbiased for every
probability law if and only if it is constant, including across labels with the same score. For a
fixed law suppose the fresh block, given the pilot, has the true mean and variance equal to the
source variance divided by its positive block size. Among universally unbiased weights the minimum
mean squared error uses $H/(1+H)$ on the pilot, where $H$ is the mean reciprocal block size. The
exact excess is quadratic and determines uniqueness at positive variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle average and independent samples, pp. 24–25; §3.5.4, variance of an average, pp.
68–69. Vadhan averages independent bounded oracle scores. The rigidity for adaptive weights and
the harmonic block-size optimum are proved here. -/
theorem optimal {J : Type*} [Fintype J] (x w : I → ℝ) (different : ∃ i j, x i ≠ x j)
    (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) (n : I → ℕ) (size : ∀ i, 0 < n i)
    (v y : I → J → ℝ) (norm : ∀ i, (∑ j, v i j) = 1) :
    let E := fun (q f : I → ℝ) ↦ ∑ i,q i*f i; let m := E p x
    let V := E p (fun i ↦ (x i-m)^2); let H := E p (fun i ↦ (n i:ℝ)⁻¹); let c := H/(1+H)
    let risk := fun b : ℝ ↦ E p (fun i ↦ ∑ j,v i j*(b*x i+(1-b)*y i j-m)^2)
    ((∀ q,(∀ i,0≤q i) → (∑ i,q i)=1 → E q (blend w x (E q x))=E q x) ↔ ∃ b,∀ i,w i=b) ∧
      ((∀ i,(∑ j,v i j*y i j)=m) → (∀ i,(∑ j,v i j*(y i j-m)^2)=V/(n i:ℝ)) →
        ∀ b,risk b=V*c+V*(1+H)*(b-c)^2 ∧ (0<V → (risk b=risk c ↔ b=c))) := by
  classical
  intro E m V H c risk; constructor
  · constructor
    · intro all; let q := fun (i j k : I) ↦ ((if k=i then 1 else 0)+(if k=j then 1 else 0):ℝ)/2
      have pair i j (f : I → ℝ) : E (q i j) f=(f i+f j)/2 := by
        dsimp [E,q]
        simp_rw [div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,← sum_div,
          sum_add_distrib]; simp
      have eq i j (ne : x i≠x j) : w i=w j := by
        have law := all (q i j) (fun k ↦ by dsimp [q]; split_ifs <;> norm_num)
          (by simpa only [E,mul_one,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0)] using
            pair i j (fun _ ↦ 1))
        rw [pair,pair] at law; dsimp [blend] at law
        have z : (w i-w j)*(x i-x j)=0 := by linarith only [law]
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne))
      obtain ⟨i,j,ne⟩ := different; refine ⟨w i,fun k ↦ ?_⟩
      by_cases e : x k=x i; · exact (eq k j (e ▸ ne)).trans (eq i j ne).symm
      exact eq k i e
    · rintro ⟨b,h⟩ q _ one; dsimp [E,blend]; simp_rw [h,mul_add,mul_left_comm (q _) b _,
        sum_add_distrib,← mul_sum,← sum_mul,one,one_mul]; ring
  · intro avg sqr
    have hp : ∃ i, 0 < p i := by
      by_contra! no
      have zero i := le_antisymm (no i) (nn i)
      simp [zero] at unit
    obtain ⟨j,hj⟩ := hp
    have hn : 0 < H := sum_pos' (fun i _ ↦ mul_nonneg (nn i) (by positivity))
      ⟨j,mem_univ _,mul_pos hj (inv_pos.mpr (by exact_mod_cast size j))⟩
    have den : 1+H≠0 := by linarith
    have form b : risk b=V*c+V*(1+H)*(b-c)^2 := by
      have cell i j : v i j*(b*x i+(1-b)*y i j-m)^2=v i j*(b^2*(x i-m)^2)+
          2*b*(1-b)*(x i-m)*(v i j*(y i j-m))+(1-b)^2*(v i j*(y i j-m)^2) := by ring
      have centered i : (∑ j,v i j*(y i j-m))=0 := by
        simp_rw [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul,avg,sub_self]
      dsimp only [risk,E]; simp_rw [cell,sum_add_distrib,← sum_mul,← mul_sum,norm,one_mul,centered,
        mul_zero,add_zero,sqr]; have scale i : p i*(b^2*(x i-m)^2+(1-b)^2*(V/(n i:ℝ)))=
          b^2*(p i*(x i-m)^2)+((1-b)^2*V)*(p i*(n i:ℝ)⁻¹) := by rw [div_eq_mul_inv]; ring
      simp_rw [scale,sum_add_distrib,← mul_sum]; change b^2*V+((1-b)^2*V)*H=_
      dsimp only [c]; field_simp [den]; ring
    intro b; refine ⟨form b,fun pos ↦ ?_⟩
    rw [form b,form c,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    have vp : V*(1+H)≠0 := mul_ne_zero pos.ne' den; simp [vp,sub_eq_zero]

end MathlibExt.Probability.AdaptivePilotWeightRigidity
