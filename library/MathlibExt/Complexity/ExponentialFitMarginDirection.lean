/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators InnerProductSpace

/-- **Exponential-loss fits approach the unique maximum-margin direction at a controlled rate.**
Let $N>0$ signed feature vectors be strictly separable in a finite-dimensional real Euclidean
space. Among directions of norm at most one, exactly one maximizes the smallest signed
inner product; write $g>0$ for that margin. At scale $R>0$ the exponential loss attains a
minimum on the same ball. Every direction whose loss is at most the loss of the maximum-
margin direction has margin at least $g-\log(N)/R$ and squared distance to that direction
at most $4\log(N)/(Rg)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Section 5.1, pp. 113–114, discusses strict separation for threshold
labels. The exponential-loss direction estimate and its norm bound are proved here. -/
theorem exponential_fit_margin_direction {d : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (z : I → EuclideanSpace ℝ (Fin d))
    (sep : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ ∀ i, 0 < ⟪z i, u⟫_ℝ) :
    let ball := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    let m := fun (u : EuclideanSpace ℝ (Fin d)) => univ.inf' univ_nonempty (fun i => ⟪z i, u⟫_ℝ)
    let loss := fun (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) => ∑ i,exp (-R*⟪z i, u⟫_ℝ)
    ∃ w∈ball, 0<m w ∧ (∀ u∈ball,m u≤m w ∧ (m u=m w ↔ u=w)) ∧ ∀ R : ℝ,0<R →
      (∃ u∈ball,∀ v∈ball,loss R u≤loss R v) ∧ ∀ u∈ball,loss R u≤loss R w →
        m w-log (Fintype.card I)/R≤m u ∧ ‖u-w‖^2≤4*log (Fintype.card I)/(R*m w) := by
  classical
  intro ball m loss
  have inside u : u∈ball ↔ ‖u‖≤1 := by simp [ball,Metric.mem_closedBall]
  obtain ⟨s,ss,spos⟩ := sep
  have mc : Continuous m := Continuous.finset_inf'_apply _ fun i _ =>
    continuous_const.inner continuous_id
  have compact := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have ne : ball.Nonempty := ⟨s,(inside s).mpr ss⟩
  obtain ⟨w,wi,best⟩ := compact.exists_isMaxOn ne mc.continuousOn
  have att u : ∃ i,m u=⟪z i, u⟫_ℝ := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fun i => ⟪z i, u⟫_ℝ); exact ⟨i,h⟩
  have lower u i : m u≤⟪z i, u⟫_ℝ := inf'_le _ (mem_univ i)
  obtain ⟨i,e⟩ := att s; have g : 0<m w := (e ▸ spos i : 0<m s).trans_le (best ((inside s).mpr ss))
  have hom u : m u≤‖u‖*m w := by
    by_cases h : u=0
    · subst u; simp [m]
    have nu := norm_pos_iff.mpr h
    have on : ‖(‖u‖⁻¹:ℝ) • u‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nu),inv_mul_cancel₀ nu.ne']
    obtain ⟨j,eq⟩ := att ((‖u‖⁻¹:ℝ) • u)
    have b : m ((‖u‖⁻¹:ℝ) • u)≤m w := best ((inside _).mpr on); rw [eq,real_inner_smul_right] at b
    exact (lower u j).trans (by calc
      _ = ‖u‖*(‖u‖⁻¹*⟪z j,u⟫_ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b nu.le)
  have dist u (mem : u∈ball) (a : ℝ) (low : m w-a≤m u) : ‖u-w‖^2*m w≤4*a := by
    obtain ⟨j,eq⟩ := att (u+w)
    have sumlow := hom (u+w); rw [eq,inner_add_right] at sumlow
    have lowerNorm : 2*m w-a≤‖u+w‖*m w := by linarith only [sumlow,lower u j,lower w j,low]
    have wn := (inside _).mp wi; have un := (inside _).mp mem
    have sn := (norm_add_le u w).trans (add_le_add un wn)
    have para := parallelogram_law_with_norm ℝ u w
    have quad : ‖u-w‖^2≤(2-‖u+w‖)*4 := by
      nlinarith only [para,mul_nonneg (sub_nonneg.mpr un) (show 0≤1+‖u‖ by positivity),
        mul_nonneg (sub_nonneg.mpr wn) (show 0≤1+‖w‖ by positivity),sq_nonneg (2-‖u+w‖)]
    nlinarith only [mul_le_mul_of_nonneg_right quad g.le,lowerNorm]
  refine ⟨w,wi,g,?_,?_⟩
  · intro u mem; refine ⟨best mem,⟨?_,fun e => e ▸ rfl⟩⟩; intro eq
    have b := dist u mem 0 (by linarith); have d0 : ‖u-w‖=0 := by
      by_contra ne; nlinarith only [b,mul_pos (sq_pos_of_ne_zero ne) g]
    exact sub_eq_zero.mp (norm_eq_zero.mp d0)
  · intro R pR; have lc : Continuous (loss R) := by dsimp only [loss]; fun_prop
    obtain ⟨v,mem,fit⟩ := compact.exists_isMinOn ne lc.continuousOn
    refine ⟨⟨v,mem,fit⟩,?_⟩; intro u mu better; obtain ⟨j,eq⟩ := att u
    have single : exp (-R*m u)≤loss R u := eq ▸
      single_le_sum (fun i _ => (exp_pos (-R*⟪z i, u⟫_ℝ)).le) (mem_univ j)
    have upper : loss R w≤(Fintype.card I:ℝ)*exp (-R*m w) := by
      calc _ ≤ ∑ _ : I, exp (-R*m w) := sum_le_sum fun i _ =>
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lower w i) (neg_nonpos.mpr pR.le))
           _ = _ := by simp
    have logs := log_le_log (exp_pos _) (single.trans (better.trans upper))
    rw [log_exp,log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (exp_ne_zero _),log_exp] at logs
    have gap : m w-m u≤log (Fintype.card I)/R := (le_div_iff₀ pR).mpr (by linarith only [logs])
    have low : m w-log (Fintype.card I)/R≤m u := by linarith only [gap]
    refine ⟨low,(le_div_iff₀ (mul_pos pR g)).mpr ?_⟩; have h := dist u mu _ low
    have hh := mul_le_mul_of_nonneg_right h pR.le; field_simp [pR.ne'] at hh; linarith only [hh]

end MathlibExt.Probability
