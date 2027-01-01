/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Price all departures from two proposed selection cutoffs at fixed population coverage.**
Draw an upper cutoff independently of the pair consisting of the subject's ordered stratum
and score. For each cutoff
record its coverage and retained score mass. Two proposed cutoffs bracket the required
coverage strictly. Interpolate their score masses there, and extend the same line to
all coverages. A constant is a valid lower bound on the score lost per unit probability
assigned outside the proposed pair exactly when it does not exceed *any* other cutoff's
vertical shortfall from that line. In particular, a negative shortfall witnesses an
improvement. The pair itself attains the interpolated score with zero outside mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, evaluates expectations using a density on the sign
cube. The sharp cost of moving probability away from two specified selection cutoffs at fixed
coverage is proved here. -/
theorem monotone_selection_two_cuts (n : ℕ) (p x : Fin (n + 1) → ℝ) (t : ℝ)
    (l h : Fin (n + 2)) :
    let C := fun c : Fin (n+2) => ∑ i : Fin (n+1),if c.val ≤ i.val then p i else 0
    let V := fun c : Fin (n+2) => ∑ i : Fin (n+1),if c.val ≤ i.val then p i*x i else 0
    C l<t → t<C h → let fit := fun w : Fin (n+2) → ℝ =>
      (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*C i)=t
    let score := fun w : Fin (n+2) → ℝ => ∑ i,w i*V i
    let m := (V h-V l)/(C h-C l); let line := fun z => V l+m*(z-C l)
    let gap := fun i => line (C i)-V i
    let out := fun i => if i=l ∨ i=h then (0:ℝ) else 1
    let outside := fun w : Fin (n+2) → ℝ => ∑ i,w i*out i
    (∃ w,fit w ∧ outside w=0 ∧ score w=line t) ∧ ∀ d : ℝ,
      (∀ w,fit w → d*outside w≤line t-score w) ↔ ∀ i,i≠l → i≠h → d≤gap i := by
  classical
  intro C V low high fit score m line gap out outside
  have span := low.trans high
  have gl : gap l=0 := by simp [gap,line]
  have gh : gap h=0 := by dsimp only [gap,line,m]; field_simp [sub_ne_zero.mpr span.ne']; ring
  have ol : out l=0 := by simp [out]
  have oh : out h=0 := by simp [out]
  have loss w (ok : fit w) : line t-score w=∑ i,w i*gap i := by
    have eq i : w i*gap i=w i*V l+m*(w i*C i)-w i*(m*C l)-w i*V i := by
      dsimp only [gap,line]; ring
    simp_rw [eq,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,ok.2.1,ok.2.2]
    dsimp only [line,score]; ring
  let mix := fun a b (z : ℝ) (i : Fin (n+2)) => (if i=a then 1-z else 0)+(if i=b then z else 0)
  have lin a b z (f : Fin (n+2) → ℝ) : (∑ i,mix a b z i*f i)=(1-z)*f a+z*f b := by
    dsimp only [mix]; simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib]; simp
  have feasible a b (lo : C a≤t) (hi : t≤C b) (sp : C a<C b) :
      fit (mix a b ((t-C a)/(C b-C a))) := by
    let z := (t-C a)/(C b-C a); have diff := sub_pos.mpr sp
    have z0 : 0≤z := div_nonneg (sub_nonneg.mpr lo) diff.le
    have z1 : z≤1 := (div_le_one diff).mpr (by linarith only [hi])
    refine ⟨fun i =>
      add_nonneg (ite_nonneg (sub_nonneg.mpr z1) le_rfl) (ite_nonneg z0 le_rfl),?_,?_⟩
    · have v := lin a b z (fun _ => 1); simpa using v
    · rw [lin]; field_simp [diff.ne']; ring
  constructor
  · let z := (t-C l)/(C h-C l); let w := mix l h z
    have good : fit w := feasible _ _ low.le high.le span
    refine ⟨w,good,?_,?_⟩
    · change (∑ i,mix l h z i*out i)=0; rw [lin,ol,oh]; ring
    · have v := loss w good; change line t-score w=∑ i,mix l h z i*gap i at v
      rw [lin,gl,gh] at v; linarith only [v]
  · intro d; constructor
    · intro bound i il ih; have oi : out i=1 := by simp [out,il,ih]
      have price a b z (ok : fit (mix a b z)) :
          d*((1-z)*out a+z*out b)≤(1-z)*gap a+z*gap b := by
        have v := bound _ ok; rw [loss _ ok] at v; dsimp only [outside] at v; rwa [lin,lin] at v
      by_cases small : C i≤t
      · let z := (t-C i)/(C h-C i); have hi := small.trans_lt high
        have v := price i h z (feasible i h small high.le hi); rw [oi,oh,gh] at v
        have pos : 0<1-z :=
          sub_pos.mpr ((div_lt_one (sub_pos.mpr hi)).mpr (by linarith only [high]))
        apply (mul_le_mul_iff_right₀ pos).mp; linarith only [v]
      · have gt := lt_of_not_ge small; let z := (t-C l)/(C i-C l)
        have v := price l i z (feasible l i low.le gt.le (low.trans gt)); rw [ol,gl,oi] at v
        have pos : 0<z := div_pos (sub_pos.mpr low) (sub_pos.mpr (low.trans gt))
        apply (mul_le_mul_iff_right₀ pos).mp; linarith only [v]
    · intro bound w good; rw [loss _ good]; dsimp only [outside]; rw [mul_sum]
      apply sum_le_sum; intro i _; rw [mul_left_comm]; apply mul_le_mul_of_nonneg_left _ (good.1 i)
      by_cases il : i=l; · rw [il,ol,gl,mul_zero]
      by_cases ih : i=h; · rw [ih,oh,gh,mul_zero]
      simpa only [out,ite_eq_right (not_or.mpr ⟨il,ih⟩),mul_one] using bound i il ih

end MathlibExt.Probability
