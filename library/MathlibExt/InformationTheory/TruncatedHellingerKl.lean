/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

private lemma xLogBound {x : ℝ} (hx : 0 < x) : 0 ≤ x*log x-x+1 := by
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx) hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne'] at h; linarith

private lemma coefTwo {B : ℝ} (hb : 1 < B) : 2 ≤ 2*B^2*log B/(B-1)^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb))).mpr
  have h := mul_nonneg (zero_le_one.trans hb.le) (xLogBound (by linarith : (0:ℝ) < B)); nlinarith

private lemma ratioBound {t B : ℝ} (ht : 0 < t) (hb : 1 < B) (hle : t ≤ B) :
    2*t^2*log t-t^2+1 ≤ (2*B^2*log B/(B-1)^2)*(t-1)^2 := by
  let U := fun x : ℝ => 2*x^2*log x-x^2+1
  let F := fun x : ℝ => U x/(x-1)^2
  have derU x (hx : 0<x) : HasDerivAt U (4*x*log x) x := by
    dsimp [U]; convert (((((hasDerivAt_id x).pow 2).const_mul 2).mul (hasDerivAt_log hx.ne')).sub
      ((hasDerivAt_id x).pow 2)).add_const 1 using 1 <;> dsimp; field_simp; ring
  have aux x (hx : 0<x) : 0≤x*log x-x+1 := xLogBound hx
  have hi : 2≤2*B^2*log B/(B-1)^2 := coefTwo hb
  rcases le_or_gt t 1 with small|large
  · let H := fun x : ℝ => 2*(x-1)^2-U x
    have mono : AntitoneOn H (Ioi 0) := by
      have der x (hx : 0<x) : HasDerivAt H (4*(x-1)-4*x*log x) x := by
        dsimp only [H]
        convert ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 2).sub
          (derU x hx) using 1
        · rfl
        · simp;ring
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun x hx => (der x hx).continuousAt.continuousWithinAt)
        (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      intro x hx; rw [(der x (interior_subset hx)).deriv]; linarith [aux x (interior_subset hx)]
    have h := mono ht (by norm_num : (1:ℝ) ∈ Set.Ioi 0) small
    simp [H,U] at h; nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (t-1))]
  · let J := fun x : ℝ => x^2-1-2*x*log x
    have jder x (hx : 0<x) : HasDerivAt J (2*(x-1-log x)) x := by
      dsimp only [J]; convert ((((hasDerivAt_id x).pow 2).sub_const 1).sub
        (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_log hx.ne'))) using 1
      · rfl
      · dsimp;field_simp;ring
    have jm : MonotoneOn J (Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx => (jder x hx).continuousAt.continuousWithinAt)
        (fun x hx => (jder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      intro x hx; rw [(jder x (interior_subset hx)).deriv]
      linarith [log_le_sub_one_of_pos (interior_subset hx)]
    have fder x (hx : 1<x) : HasDerivAt F (2*J x/(x-1)^3) x := by
      have ne := (sub_pos.mpr hx).ne';dsimp only [F];convert (derU x (by linarith)).div
        (((hasDerivAt_id x).sub_const 1).pow 2) (pow_ne_zero 2 ne) using 1
      · rfl
      · dsimp [U,J];field_simp [ne];ring
    have fm : MonotoneOn F (Ioi 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
        (fun x hx => (fder x hx).continuousAt.continuousWithinAt)
        (fun x hx => (fder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      intro x hx; have big : 1<x := interior_subset hx;rw [(fder x big).deriv]
      have val := jm (by norm_num : (1:ℝ)∈Set.Ioi 0) (by exact lt_trans zero_lt_one big) big.le
      have pos : 0≤J x := by simpa [J] using val
      positivity
    have key := fm large hb hle
    have cmp : F B ≤ 2*B^2*log B/(B-1)^2 := by
      dsimp only [F,U]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [sq_nonneg (B-1)]
    exact (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr large))).mp (key.trans cmp)

/-- **Splitting off the high likelihood tail bounds KL by squared Hellinger distance.**
Let $p,q$ be probability laws on a finite alphabet: nonnegative real masses, each summing to
$1$, with $p_i=0$ whenever $q_i=0$. Let $b>1$ and write $H^2=\sum_i(\sqrt{p_i}-\sqrt{q_i})^2$.
Then the relative entropy in nats, the real sum $\sum_i p_i\log(p_i/q_i)$ (a term with $p_i=0$
counts as $0$), is at most $b\log b\,H^2/(\sqrt b-1)^2$ plus the sum of $p_i\log(p_i/q_i)$ over
the $i$ with $p_i>bq_i$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.59(b), p. 189, asks for the threshold inequality with
this coefficient. The finite version in nats, under support inclusion, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem truncated_hellinger_kl {X : Type*} [Fintype X] (p q : X → ℝ)
    (pp : ∀ i, 0 ≤ p i) (qp : ∀ i, 0 ≤ q i) (hpq : ∀ i, q i = 0 → p i = 0)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) (b : ℝ) (hb : 1 < b) :
    (∑ i, p i * log (p i / q i)) ≤ b * log b / (√b - 1)^2 * ∑ i, (√(p i) - √(q i))^2 +
      ∑ i, if b * q i < p i then p i * log (p i / q i) else 0 := by
  let C := b*log b/(√b-1)^2
  have bp : 0<b := by linarith
  have B : 1<√b := by nlinarith [sq_sqrt bp.le,sqrt_nonneg b]
  have cp : 0 ≤ C := div_nonneg (mul_nonneg bp.le (log_pos hb).le) (sq_nonneg _)
  have atom i : p i*log (p i/q i)-p i+q i ≤ C*(√(p i)-√(q i))^2 +
      (if b*q i<p i then p i*log (p i/q i) else 0) := by
    rcases (pp i).eq_or_lt with p0|ppi
    · -- A zero mass of `p`: the left side is `q i`, the squared Hellinger term is `q i`.
      have hi : 1 ≤ C := by
        have e : C = 2*√b^2*log √b/(√b-1)^2 := by
          rw [sq_sqrt bp.le, log_sqrt bp.le]; ring
        linarith [coefTwo B]
      have nh : ¬ b*q i < 0 := by linarith [mul_nonneg bp.le (qp i)]
      have hq : (0-√(q i))^2 = q i := by rw [zero_sub, neg_sq, sq_sqrt (qp i)]
      rw [← p0, sqrt_zero, hq]; simp only [nh, ↓reduceIte, zero_mul, zero_sub, add_zero]
      nlinarith [qp i]
    have qpi : 0 < q i := (qp i).lt_of_ne fun h => ppi.ne' (hpq i h.symm)
    split_ifs with high
    · have z := (lt_mul_of_one_lt_left qpi hb).trans high
      linarith [mul_nonneg cp (sq_nonneg (√(p i)-√(q i)))]
    · let t := √(p i/q i)
      have rp := div_pos ppi qpi
      have sqt : t^2=p i/q i := sq_sqrt rp.le
      have eq : q i*t^2=p i := by rw [sqt]; field_simp [qpi.ne']
      have z := ratioBound (sqrt_pos.mpr rp) B
        (sqrt_le_sqrt ((div_le_iff₀ qpi).mpr (le_of_not_gt high)))
      rw [sq_sqrt bp.le,log_sqrt bp.le,log_sqrt rp.le] at z
      have h := mul_le_mul_of_nonneg_left z qpi.le
      have k : (√(p i)-√(q i))^2=q i*(t-1)^2 := by
        have e : √(p i)=√(q i)*t := by
          dsimp [t];rw [← sqrt_mul qpi.le];congr 1;field_simp [qpi.ne']
        rw [e]; nlinarith [sq_sqrt qpi.le,show (√(q i)*t-√(q i))^2=(√(q i))^2*(t-1)^2 by ring]
      change _ ≤ C*_+0;rw [k];dsimp only [C];change q i*(2*t^2*(log (p i/q i)/2)-t^2+1)≤_ at h
      have coef : 2*b*(log b/2)/(√b-1)^2=b*log b/(√b-1)^2 := by ring
      rw [coef] at h; nlinarith [congrArg (fun x => x*log (p i/q i)) eq]
  have z := sum_le_sum (s := univ) fun i _ => atom i
  simpa only [sum_add_distrib,sum_sub_distrib,pn,qn,sub_add_cancel,← mul_sum,C] using z

end InformationTheory
