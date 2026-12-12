/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stopping a vote on the first adjacent agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes majority amplification by independent
repetitions. The adjacent-agreement stopping rule and its exact read and success laws are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstConsecutiveAgreementVote
open Filter Topology

/-- **Unresolved mass by last vote.** After the first bit, grouped pairs of fresh
independent votes are read only until the next vote equals the previous one. A pair of
new bits can leave the procedure unresolved only by alternating twice, in which case
the last bit returns to its earlier value. The pair records unresolved mass ending in
true and false, in that order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan uses independent repeated votes to reduce error. The
consecutive-agreement rule is defined separately here. -/
noncomputable def live (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (p,1-p)
  | n+1 => let u := live p n; (u.1*(1-p)*p,u.2*p*(1-p))

/-- **Winning bit, geometric survival and latency of consecutive agreement.** Let
independent bits have true probability $p\in[0,1]$ and put $q=1-p$. Stop on the first
pair of equal consecutive bits. After the first read, group further reads into blocks
of at most two. Reaching block $n$ has probability $(pq)^n$ for zero-based $n$; its true
winning mass is $(pq)^np^2(1+q)$. The total true probability exceeds $p$ exactly when
$p$ lies strictly between one half and one. The expected read count, including the first
read, is $(2+pq)/(1-pq)$. Constant bits therefore require exactly two reads. The series
statements express actual total winning mass and expected latency, not just fixed points.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Proposition 2.22, pp. 22–23. Vadhan analyzes majority voting over independent
repetitions. These stopping probabilities, expected length and bias comparison for consecutive
agreement are proved here. -/
theorem law (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let q := 1-p; let c := p*q
    let win := fun n ↦ (live p n).1*p+(live p n).2*p^2
    let cost := fun n ↦ (live p n).1*(1+q)+(live p n).2*(1+p)
    let prob := p^2*(1+q)/(1-c)
    (∀ n,live p n=(c^n*p,c^n*q)) ∧ (∀ n,win n=c^n*p^2*(1+q)) ∧
      HasSum win prob ∧ HasSum cost ((2+c)/(1-c)-1) ∧ (p<prob ↔ 1/2<p ∧ p<1) := by
  intro q c win cost prob
  have qp : 0≤q := sub_nonneg.mpr hp.2
  have nn : 0≤c := mul_nonneg hp.1 qp
  have lt : c<1 := by dsimp [c,q]; nlinarith [sq_nonneg (p-1/2)]
  have pos : 0<1-c := sub_pos.mpr lt
  have geo := hasSum_geometric_of_lt_one nn lt
  have forms n : live p n=(c^n*p,c^n*q) := by
    induction n with
    | zero => simp [live,q]
    | succ n ih => simp only [live,ih,pow_succ]; dsimp [c,q]; apply Prod.ext <;> dsimp <;> ring
  have w n : win n=c^n*p^2*(1+q) := by dsimp [win]; rw [forms]; ring
  have co n : cost n=c^n*(1+2*c) := by dsimp [cost]; rw [forms]; dsimp [q,c]; ring
  have sumW : HasSum win prob := by
    have h := geo.mul_right (p^2*(1+q)); convert h using 1
    · funext n; rw [w]; ring
    · dsimp [prob]; ring
  have sumC : HasSum cost ((2+c)/(1-c)-1) := by
    have h := geo.mul_right (1+2*c); convert h using 1
    · funext n; exact co n
    · field_simp; ring
  refine ⟨forms,w,sumW,sumC,?_⟩; dsimp only [prob]; rw [lt_div_iff₀ pos]
  have id : p^2*(1+q)-p*(1-c)=p*(1-p)*(2*p-1) := by dsimp [c,q]; ring
  constructor
  · intro h; have z : 0<p*(1-p)*(2*p-1) := by linarith
    have pp := pos_of_mul_pos_right z (mul_nonneg hp.1 qp)
    have bound : p<1 := by
      by_contra! top; have one : p=1 := le_antisymm hp.2 top; rw [one] at z; norm_num at z
    exact ⟨by linarith,bound⟩
  · rintro ⟨lo,hi⟩
    have z := mul_pos (mul_pos (by linarith : 0<p) (sub_pos.mpr hi)) (by linarith : 0<2*p-1)
    linarith

end MathlibExt.Probability.FirstConsecutiveAgreementVote
