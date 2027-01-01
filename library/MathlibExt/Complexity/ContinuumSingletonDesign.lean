/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real Filter Topology
open scoped BigOperators

/-- **Robust singleton inspection on a continuum of rates costs one logarithmic factor.**
For a time $t$ and unknown Poisson rate $s$, score the probability of one event.
For $L>0$ and each fixed finite lottery of nonnegative times, there is a rate
$1\le s\le e^L$ giving that lottery a score of at most $1/L$.
Conversely, a uniform lottery on $N$ geometrically spaced times with ratio $q$ has the
stated lower guarantee throughout a padded rate interval. Its leading constant relative to
the upper bound can be made arbitrarily close to one by choosing $q>1$ close to one
and the padding $M>1$ large, then increasing $N$; no rate prior is assumed for that guarantee.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product sampling. The
logarithmic minimax design for an interval of Poisson rates is proved here. -/
theorem continuum_singleton_design :
    let f := fun x : ℝ => x*exp (-x)
    (∀ (I : Type) [Fintype I] (p t : I → ℝ),(∀ i,0≤p i ∧ 0≤t i) → (∑ i,p i)=1 →
      ∀ L : ℝ,0<L → ∃ s∈Icc (1:ℝ) (exp L),(∑ i,p i*f (s*t i))≤1/L) ∧
      (∀ (N : ℕ) (q M : ℝ),0<N → 1<q → 1<M → ∀ s∈Icc (1:ℝ) (q^N/M^2),
        (exp (-(1/M))-exp (-M))/((q-1)*N)≤
          (∑ i∈range N,f (s*(M/q^N*q^i)))/N) ∧
      ∀ ε : ℝ,0<ε → ∃ q M : ℝ,1<q ∧ 1<M ∧
        1-ε<(log q/(q-1))*(exp (-(1/M))-exp (-M)) := by
  intro f; refine ⟨?_,?_,?_⟩
  · intro I _ p t nn unit L pL
    let G := fun x : ℝ => ∑ i,p i*exp (-(exp x*t i))
    let F := fun x : ℝ => ∑ i,p i*f (exp x*t i)
    have deriv x : HasDerivAt G (-F x) x := by
      have cell i : HasDerivAt (fun x => p i*exp (-(exp x*t i))) (-(p i*f (exp x*t i))) x := by
        convert (((((hasDerivAt_exp x).mul_const (t i)).neg).exp).const_mul (p i)) using 1
        dsimp only [f,Pi.neg_apply,Function.comp_apply]; ring
      simpa only [G,F,sum_neg_distrib] using HasDerivAt.fun_sum (u := univ) (fun i _ => cell i)
    obtain ⟨x,hx,sec⟩ := exists_deriv_eq_slope G pL
      (fun x _ => (deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (deriv x).differentiableAt.differentiableWithinAt)
    refine ⟨exp x,⟨one_le_exp_iff.mpr hx.1.le,exp_le_exp.mpr hx.2.le⟩,?_⟩
    have lo : 0≤G L := sum_nonneg fun i _ => mul_nonneg (nn i).1 (exp_pos _).le
    have hi : G 0≤1 := by
      rw [←unit]; apply sum_le_sum; intro i _; apply mul_le_of_le_one_right (nn i).1
      apply exp_le_one_iff.mpr; exact neg_nonpos.mpr (mul_nonneg (exp_pos _).le (nn i).2)
    rw [(deriv x).deriv,sub_zero,eq_div_iff pL.ne'] at sec
    change F x≤1/L; apply (le_div_iff₀ pL).mpr; linarith only [sec,lo,hi]
  · intro N q M hN hq hM s hs
    have Np : 0<(N:ℝ) := by exact_mod_cast hN
    have pq := zero_lt_one.trans hq; have pM := zero_lt_one.trans hM
    let x := fun i : ℕ => s*(M/q^N*q^i)
    have step i : x (i+1)=x i*q := by dsimp only [x]; rw [pow_succ]; ring
    have bound i : exp (-x i)-exp (-x (i+1))≤(q-1)*f (x i) := by
      have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-(q-1)*x i)) (exp_pos (-x i)).le
      rw [←exp_add,show -x i+ -(q-1)*x i= -(x i*q) by ring,←step] at a
      dsimp only [f]; linarith only [a]
    have telescope (n : ℕ) : (∑ i∈range n,(exp (-x i)-exp (-x (i+1))))=exp (-x 0)-exp (-x n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; ring
    have all := sum_le_sum (s := range N) fun i _ => bound i
    rw [telescope,←mul_sum] at all
    have x0 : x 0≤1/M := by
      dsimp only [x,pow_zero,mul_one]; have t := (le_div_iff₀ (sq_pos_of_pos pM)).mp hs.2
      field_simp; linarith only [t]
    have xN : M≤x N := by
      dsimp only [x]; rw [div_mul_cancel₀ _ (pow_ne_zero _ pq.ne')]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) pM.le]
    have gap := exp_le_exp.mpr (neg_le_neg x0); have tail := exp_le_exp.mpr (neg_le_neg xN)
    rw [←div_div]; apply div_le_div_of_nonneg_right _ Np.le
    apply (div_le_iff₀ (sub_pos.mpr hq)).mpr; linarith only [gap,tail,all]
  · intro ε pε
    have reci : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have e1 : Tendsto (fun x : ℝ => exp (-(1/x))) atTop (𝓝 1) := by
      simpa only [Function.comp_def,neg_zero,exp_zero] using
        (continuous_exp.tendsto (-(0:ℝ))).comp reci.neg
    have e2 := tendsto_exp_neg_atTop_nhds_zero
    have left : Tendsto (fun x : ℝ => 1/(1+1/x)) atTop (𝓝 1) := by
      have one : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa [Pi.div_def] using one.div (one.add reci) (by norm_num : (1:ℝ)+0≠0)
    have close : ∀ᶠ x : ℝ in atTop,1-ε<1/(1+1/x)*(exp (-(1/x))-exp (-x)) :=
      (left.mul (e1.sub e2)).eventually_const_lt (by linarith only [pε])
    obtain ⟨x,top,above⟩ := ((eventually_gt_atTop (1:ℝ)).and close).exists
    have px := zero_lt_one.trans top; have v := one_div_pos.mpr px; let q := 1+1/x
    have pq : 1<q := by dsimp only [q]; linarith only [v]
    have rate : 1/q≤log q/(q-1) := by
      apply (le_div_iff₀ (sub_pos.mpr pq)).mpr
      have h := log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans pq)); rw [log_inv] at h
      have eq : 1/q*(q-1)=1-q⁻¹ := by field_simp [(zero_lt_one.trans pq).ne']
      rw [eq]; linarith only [h]
    have good : 0≤exp (-(1/x))-exp (-x) := by
      apply sub_nonneg.mpr; apply exp_le_exp.mpr
      have small := (div_lt_one px).mpr top; linarith only [small,top]
    have mul := mul_le_mul_of_nonneg_right rate good
    exact ⟨q,x,pq,top,above.trans_le mul⟩

end MathlibExt.Probability
