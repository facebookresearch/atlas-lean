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

namespace MathlibExt.Complexity
open Real Finset

/-- **Excess collision energy controls distance from the uniform conditional density.**
Let $w$ be a probability law on a finite alphabet, $A$ an event of mass $d>0$, and $f$
a probability density supported there. Its excess second moment above $1/d$ equals
its squared distance in $L^2(w)$ to the density $1_A/d$. The excess vanishes precisely
at equality on positive-mass atoms. Total variation from the conditional law is at most
one half of $\sqrt{d e}$, with $e$ the excess. The algebra also covers signed $f$ of mean one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.24, p. 38, which asks for a lower bound on squared density
over a cube event and equality for its uniform density. The exact excess, uniqueness on
positive-mass atoms, and the total-variation estimate for finite reference laws (even allowing
signed f with mean one) are proved here. -/
theorem supported_density_excess {I : Type*} [Fintype I] [DecidableEq I] (w f : I → ℝ)
    (A : Finset I) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (norm : ∑ i, w i * f i = 1) (supp : ∀ i ∉ A, f i = 0) (pos : 0 < ∑ i ∈ A, w i) :
    let d := ∑ i ∈ A,w i
    let e := (∑ i,w i*f i^2)-1/d
    let g := fun i => if i∈A then 1/d else 0
    d ≤ 1 ∧ e = (∑ i,w i*(f i-g i)^2) ∧ 0 ≤ e ∧
      (e=0 ↔ ∀ i, 0 < w i → f i=g i) ∧ (∑ i, |w i*f i-w i*g i|)/2 ≤ sqrt (d*e)/2 := by
  intro d e g
  have normA : (∑ i∈A,w i*f i)=1 := by
    rw [← norm]; apply sum_subset (subset_univ _); intro i _ hi; simp [supp i hi]
  have onlyA (h : I → ℝ) (hz : ∀ i ∉ A,h i=0) : (∑ i,h i)=∑ i∈A,h i :=
    (sum_subset (subset_univ _) fun i _ hi => hz i hi).symm
  have gap : e=(∑ i,w i*(f i-g i)^2) := by
    dsimp only [e]; rw [onlyA (fun i => w i*f i^2) (by intro i hi; simp [supp i hi]),
      onlyA (fun i => w i*(f i-g i)^2) (by intro i hi; simp [supp i hi,g,hi])]
    have T i (hi : i∈A) : w i*(f i-g i)^2 = w i*f i^2-(2/d)*(w i*f i)+(1/d)^2*w i := by
      simp [g,hi]; ring
    rw [sum_congr rfl T,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,normA]; change _=_+_*d
    field_simp [show d≠0 from pos.ne']; ring
  have nn i : 0≤w i*(f i-g i)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have var : 0≤e := by rw [gap]; exact sum_nonneg fun i _ => nn i
  have wle := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hw i)
  refine ⟨wle.trans_eq mass,gap,var,?_,?_⟩
  · rw [gap,sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]; constructor
    · intro z i wi; exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
        ((mul_eq_zero.mp (z i (mem_univ _))).resolve_left wi.ne'))
    · intro z i _; rcases (hw i).eq_or_lt with h|h
      · simp [← h]
      · simp [z i h]
  · let u i := sqrt (w i); let v i := u i*|f i-g i|
    have uu i : u i^2=w i := sq_sqrt (hw i)
    have vv i : v i^2=w i*(f i-g i)^2 := by dsimp [v]; rw [mul_pow,uu,sq_abs]
    have h := sum_mul_le_sqrt_mul_sqrt A u v
    simp_rw [uu,vv] at h
    have a i : u i*v i=|w i*f i-w i*g i| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i),← uu]; dsimp [v]; ring
    simp_rw [a] at h
    have E := onlyA _ (show ∀ i∉A,w i*(f i-g i)^2=0 by intro i hi; simp [g,hi,supp i hi])
    rw [← E,← gap] at h
    rw [onlyA _ (show ∀ i∉A,|w i*f i-w i*g i|=0 by intro i hi; simp [g,hi,supp i hi]),
      sqrt_mul (show 0≤d from pos.le)]
    linarith only [h]

end MathlibExt.Complexity
