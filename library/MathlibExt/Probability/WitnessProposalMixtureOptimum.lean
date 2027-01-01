/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Variance-optimal mixtures of two counting proposals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witnessed union counting, pp. 29–30; §3.5.4, variance of sampled scores, pp. 68–69. Vadhan
samples clause-assignment witnesses for union counting. The two-proposal design and its exact
optimality conditions are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.WitnessProposalMixtureOptimum
open Finset Set
variable {X : Type*} [Fintype X]

/-- **Second moment for a mixed counting proposal.** A sampled item carries its
target weight divided by its mixed proposal probability. The displayed sum is the raw
second moment when the two positive proposal tables are normalized probability laws and
$0\le t\le1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witnessed union counting, pp. 29–30; §3.5.4, variance of sampled scores, pp. 68–69.
Vadhan samples from a witness set to count a union. Here the sampling law can mix two supplied
positive proposals. -/
noncomputable def moment (a b w : X → ℝ) (t : ℝ) :=
  ∑ x,(w x)^2/((1-t)*a x+t*b x)

/-- **Optimal mixture including boundary designs.** Assume both proposal tables are strictly
positive, with arbitrary real target weights and mixture parameter in the closed unit interval. The
excess second moment is a tangent term plus a nonnegative second-order remainder, which need not be
a quadratic polynomial in the mixture parameter. A mixture minimizes the second moment exactly when
its slope has nonnegative product with every feasible displacement, a condition tested just at the
two endpoints. The optimum is strict if the proposals differ at a nonzero target. For normalized
proposals the estimator mean is independent of the mixture, hence the same criterion minimizes
variance. Normalization is not needed for the algebraic criterion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witnessed union counting, pp. 29–30; §3.5.4, variance of sampled scores, pp. 68–69.
Vadhan uses witness sampling for approximate counting. The variance comparison and design
criterion for a two-proposal family are proved here. -/
theorem optimum (a b w : X → ℝ) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    let q := fun (t : ℝ) x ↦ (1-t)*a x+t*b x
    let d := fun x ↦ b x-a x
    let g := ∑ x,-(w x)^2*d x/(q s x)^2
    let rem := fun t ↦ ∑ x,(w x*d x)^2/((q s x)^2*q t x)
    (∀ t ∈ Icc (0:ℝ) 1,moment a b w t=moment a b w s+(t-s)*g+(t-s)^2*rem t) ∧
      (IsMinOn (moment a b w) (Icc 0 1) s ↔ 0≤(0-s)*g ∧ 0≤(1-s)*g) ∧
      (IsMinOn (moment a b w) (Icc 0 1) s → (∃ x,w x≠0 ∧ a x≠b x) →
        ∀ t ∈ Icc (0:ℝ) 1,t≠s → moment a b w s<moment a b w t) := by
  intro q d g rem
  have pos t (ht : t ∈ Icc (0:ℝ) 1) x : 0<q t x := by
    dsimp [q]; rcases lt_or_eq_of_le ht.1 with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha x).le)
        (mul_pos h (hb x))
    · rw [← h]; simpa using ha x
  have diff t x : q t x=q s x+(t-s)*d x := by dsimp [q,d]; ring
  have gap t (ht : t ∈ Icc (0:ℝ) 1) : moment a b w t=moment a b w s+(t-s)*g+(t-s)^2*rem t := by
    dsimp only [moment,g,rem]; change (∑ x,(w x)^2/q t x)=_
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]; apply sum_congr rfl; intro x _
    change (w x)^2/q t x=(w x)^2/q s x+_+_
    field_simp [(pos s hs x).ne',(pos t ht x).ne']; rw [diff t x]; ring
  have slope : HasDerivAt (moment a b w) g s := by
    change HasDerivAt (fun t ↦ ∑ x,(w x)^2/q t x) (∑ x,-(w x)^2*d x/(q s x)^2) s
    apply HasDerivAt.fun_sum; intro x _
    have lin : HasDerivAt (fun t ↦ q t x) (d x) s := by
      rw [show d x=(0-1)*a x+1*b x by dsimp [d]; ring]
      exact (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul_const (a x)).add
        ((hasDerivAt_id s).mul_const (b x))
    convert (hasDerivAt_const s ((w x)^2)).fun_div lin (pos s hs x).ne' using 1; ring
  have directional (h : IsMinOn (moment a b w) (Icc 0 1) s) t (ht : t ∈ Icc (0:ℝ) 1) :
      0≤(t-s)*g := by
    have tang := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0:ℝ) 1).segment_subset hs ht)
    simpa using h.isLocalMinOn.hasFDerivWithinAt_nonneg slope.hasFDerivAt.hasFDerivWithinAt tang
  have test : IsMinOn (moment a b w) (Icc 0 1) s ↔ 0≤(0-s)*g ∧ 0≤(1-s)*g := by
    constructor
    · intro h; exact ⟨directional h 0 ⟨le_rfl,zero_le_one⟩,directional h 1 ⟨zero_le_one,le_rfl⟩⟩
    · intro h t ht; have gt : 0≤(t-s)*g := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) h.1,mul_nonneg ht.1 h.2]
      have rn : 0≤rem t := sum_nonneg (fun x _ ↦
        div_nonneg (sq_nonneg _) (mul_pos (sq_pos_of_pos (pos s hs x)) (pos t ht x)).le)
      change moment a b w s≤moment a b w t
      rw [gap t ht]; nlinarith [mul_nonneg (sq_nonneg (t-s)) rn]
  refine ⟨gap,test,?_⟩; intro h ⟨x,wx,dx⟩ t ht ne
  have e (i : X) : 0≤(w i*d i)^2/((q s i)^2*q t i) := by positivity [pos s hs i,pos t ht i]
  have rp : 0<rem t := sum_pos' (fun i _ ↦ e i) ⟨x,mem_univ _,div_pos
    (sq_pos_of_ne_zero (mul_ne_zero wx (sub_ne_zero.mpr (Ne.symm dx))))
    (mul_pos (sq_pos_of_pos (pos s hs x)) (pos t ht x))⟩
  rw [gap t ht]; linarith [directional h t ht,mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) rp]

end MathlibExt.Probability.WitnessProposalMixtureOptimum
