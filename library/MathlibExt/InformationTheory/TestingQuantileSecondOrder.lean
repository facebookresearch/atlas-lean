/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.InformationTheory.LikelihoodThresholdAchievability

namespace InformationTheory

open Real Finset Filter Set
open scoped Topology

-- The upper bound is `likelihood_threshold_achievability` under counting measure: its strict
-- acceptance set is the complement of the `≤` event counted by `C`.
open MeasureTheory in
private lemma test_sandwich {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1)
    (e z : ℝ) (he : 0 ≤ e) :
    let A := fun f : X → ℝ => ∑ x, p x * f x
    let B := fun f : X → ℝ => ∑ x, q x * f x
    let opts := {b | ∃ f, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ 1-e ≤ A f ∧ B f = b}
    let C := ∑ x, if log (p x/q x) ≤ z then p x else 0
    (C-e)*exp (-z) ≤ sInf opts ∧ (C ≤ e → sInf opts ≤ exp (-z)) := by
  classical
  intro A B opts C
  let f := fun x => if log (p x/q x) ≤ z then (0:ℝ) else 1
  have nonempty : opts.Nonempty := ⟨_,fun _ => 1,by simp,by simpa [A,pn] using he,rfl⟩
  have bd : BddBelow opts := ⟨0,fun _ ⟨u,hu,_,h⟩ => h ▸ sum_nonneg fun x _ =>
    mul_nonneg (hq x).le (hu x).1⟩
  have scale x : exp (-z)*p x ≤ q x ↔ log (p x/q x) ≤ z := by
    rw [log_le_iff_le_exp (div_pos (hp x) (hq x)),div_le_iff₀ (hq x),exp_neg]
    rw [← div_eq_inv_mul,div_le_iff₀ (exp_pos z),mul_comm]
  have af : A f = 1-C := by
    rw [← pn,← sum_sub_distrib];apply sum_congr rfl;intro x _;dsimp only [f]
    split <;> simp_all
  constructor
  · apply le_csInf nonempty
    rintro _ ⟨u,hu,ha,rfl⟩
    have h : exp (-z) * (A u + C - 1) ≤ B u := by
      dsimp only [A,B,C];rw [← pn,← sum_add_distrib,← sum_sub_distrib,mul_sum]
      apply sum_le_sum;intro x _;split_ifs with h
      · have v := mul_le_mul_of_nonneg_right ((scale x).mpr h) (hu x).1
        linarith only [v]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by
          have v := mul_le_mul_of_nonneg_left (hu x).2 (hp x).le;linarith))
          (mul_nonneg (hq x).le (hu x).1)
    nlinarith only [h,mul_nonneg (exp_pos (-z)).le (sub_nonneg.mpr ha)]
  · intro c
    have feas : B f ∈ opts := ⟨f,fun x => by dsimp only [f];split <;> norm_num,
      by rw [af];linarith,rfl⟩
    refine (csInf_le bd feas).trans ?_
    let _ : MeasurableSpace X := ⊤
    have h := likelihood_threshold_achievability Measure.count p q .of_finite .of_finite
      .of_discrete .of_discrete (fun x => (hp x).le) (by simp [integral_fintype, pn]) z
    have thr x : exp z * q x < p x ↔ ¬ log (p x/q x) ≤ z := by
      rw [log_le_iff_le_exp (div_pos (hp x) (hq x)),div_le_iff₀ (hq x),not_le]
    have sum (r : X → ℝ) :
        ∫ x in {x | exp z * q x < p x}, r x ∂Measure.count = ∑ x, r x * f x := by
      rw [← integral_indicator h.1,integral_fintype .of_finite]
      apply sum_congr rfl;intro x _;dsimp only [f]
      by_cases l : log (p x/q x) ≤ z <;> simp [Set.indicator_apply,thr,l]
    dsimp only at h;rw [sum,sum] at h
    exact h.2.1.trans h.2.2

/-- **A likelihood quantile determines the second-order term in binary testing.**
For each $n$, let $P_n,Q_n$ be probability mass functions with positive masses on a finite
alphabet $X_n$ (the alphabets may vary with $n$). Fix real numbers $D$, $t$ and
$0<\epsilon<1$, and a function $F:\mathbb R\to\mathbb R$ (not necessarily a CDF) with
$F(x)<\epsilon$ for $x<t$ and $F(x)>\epsilon$ for $x>t$. Suppose that for every $u\ne t$ the
$P_n$-mass of $\{x : \log(P_n(x)/Q_n(x))\le nD+\sqrt n\,u\}$ tends to $F(u)$; nothing is
assumed at $u=t$. Let $\beta_n$ be the infimum of $\sum_x Q_n(x)f(x)$ over randomized tests
$f:X_n\to[0,1]$ with $\sum_x P_n(x)f(x)\ge1-\epsilon$. Then $0<\beta_n\le1$ for every $n$,
and $(-\log\beta_n-nD)/\sqrt n$ tends to $t$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.10, (III.2), p. 331, asks for a second-order iid
testing expansion. The transfer from a limiting likelihood CDF to the optimal test is proved
here in nats; this statement assumes the distributional limit instead of asserting a CLT.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem testing_quantile_second_order (X : ℕ → Type*) [∀ n, Fintype (X n)]
    (p q : (n : ℕ) → X n → ℝ) (hp : ∀ n x, 0 < p n x) (hq : ∀ n x, 0 < q n x)
    (pn : ∀ n, ∑ x, p n x = 1) (qn : ∀ n, ∑ x, q n x = 1)
    (D e t : ℝ) (he : 0 < e ∧ e < 1) (F : ℝ → ℝ)
    (cross : (∀ x < t, F x < e) ∧ (∀ x > t, e < F x))
    (cdf : ∀ u : ℝ, u ≠ t → Tendsto (fun n : ℕ => ∑ x, if log (p n x/q n x) ≤
      n*D+sqrt n*u then p n x else 0) atTop (𝓝 (F u))) :
    let β := fun n => sInf {b | ∃ f : X n → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      1-e ≤ ∑ x,p n x*f x ∧ (∑ x,q n x*f x) = b}
    (∀ n, 0 < β n ∧ β n ≤ 1) ∧
      Tendsto (fun n : ℕ => (-log (β n)-n*D)/sqrt n) atTop (𝓝 t) := by
  classical
  intro β
  let C := fun n (u : ℝ) => ∑ x, if log (p n x/q n x) ≤ n*D+sqrt n*u then p n x else 0
  have br n u := test_sandwich (p n) (q n) (hp n) (hq n) (pn n) e (n*D+sqrt n*u) he.1.le
  have pos n : 0 < β n ∧ β n ≤ 1 := by
    have non : Nonempty (X n) := by by_contra! h; simpa using pn n
    let _ := non
    let s := (univ : Finset (X n)).image (fun x => log (p n x/q n x))
    let z := s.max' (univ_nonempty.image _)
    have cz : (∑ x, if log (p n x/q n x) ≤ z then p n x else 0) = 1 := by
      rw [← pn n];apply sum_congr rfl;intro x _
      exact ite_eq_left (le_max' s _ (mem_image_of_mem _ (mem_univ _)))
    have h := (test_sandwich (p n) (q n) (hp n) (hq n) (pn n) e z he.1.le).1
    dsimp only at h;rw [cz] at h
    refine ⟨(mul_pos (sub_pos.mpr he.2) (exp_pos _)).trans_le h,?_⟩
    apply csInf_le (a := 1)
    · exact ⟨0, fun _ ⟨f,hf,_,h⟩ => h ▸ sum_nonneg fun x _ => mul_nonneg (hq n x).le (hf x).1⟩
    · exact ⟨fun _ => 1,by simp,by simp [pn,he.1.le],by simp [qn]⟩
  refine ⟨pos,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    let u := (a+t)/2
    have ut : u < t := by dsimp [u];linarith
    have cut := (cdf u ut.ne).eventually_lt_const (cross.1 u ut)
    filter_upwards [cut,eventually_gt_atTop 0] with n hc hn
    have b := (br n u).2 hc.le
    have l := log_le_log (pos n).1 b
    rw [log_exp] at l
    apply (lt_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
    have le : a<u := by dsimp [u];linarith
    nlinarith [mul_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (sub_pos.mpr le)]
  · intro a ha
    let u := (t+a)/2
    have tu : t < u := by dsimp [u];linarith
    have ue : e < F u := cross.2 u tu
    let c := (F u-e)/2
    have cp : 0<c := by dsimp [c];linarith
    have cut := (cdf u tu.ne').eventually_const_lt (show e+c<F u by dsimp [c];linarith)
    have hs := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have small := hs.eventually_gt_atTop ((-log c)/(a-u))
    filter_upwards [cut,small,eventually_gt_atTop 0] with n hc hsmall hn
    have hl : c * exp (-(n*D+sqrt n*u)) ≤ β n := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (br n u).1
      linarith only [hc]
    have l := log_le_log (mul_pos cp (exp_pos _)) hl
    rw [log_mul cp.ne' (exp_ne_zero _),log_exp] at l
    apply (div_lt_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
    have v := (div_lt_iff₀ (show 0<a-u by dsimp [u];linarith)).mp hsmall
    change -log c < sqrt (n:ℝ)*(a-u) at v
    nlinarith only [v,l]

end InformationTheory
