/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real Set Causality.MissingData

/-- **Least favorable gap and unique minimax threshold for Gaussian sign decisions.**
The observed difference has standard deviation $s>0$ and mean either $d$ or $-d$,
where $d\ge0$. Predict the positive sign above threshold $a$; each sign mistake costs
$d$. At the zero threshold the largest expected cost occurs at exactly one gap $sz$,
where $z>0$ uniquely solves $z\phi(-z)=\Phi(-z)$. Its value is $sz\Phi(-z)$.
Every nonzero threshold has strictly larger worst-sign cost already at that same gap.
Consequently zero is the only threshold keeping regret at or below the stated bound for
all magnitudes and both signs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, defines the Gaussian density and complementary
distribution function. The least favorable gap and minimax threshold for magnitude-weighted sign
mistakes are proved here. -/
theorem gaussian_sign_regret_saddle (s : ℝ) (ps : 0 < s) :
    let F := fun x => cdf (gaussianReal 0 1) x
    let f := gaussianPDFReal 0 1
    let risk := fun a d : ℝ => max (d*F ((a-d)/s)) (d*F ((-a-d)/s))
    ∃ z,0<z ∧ (∀ u≥0,u*f (-u)=F (-u) ↔ u=z) ∧
      (∀ d≥0,risk 0 d≤s*z*F (-z) ∧ (risk 0 d=s*z*F (-z) ↔ d=s*z)) ∧
      (∀ a,a≠0 → s*z*F (-z)<risk a (s*z)) ∧
      ∀ a,(∀ d≥0,risk a d≤s*z*F (-z)) ↔ a=0 := by
  intro F f risk
  let M := fun x => inverseMillsRatio (-x)
  let V := fun x => x*M x
  let R := fun x => x*F (-x)
  have pm x : 0<M x := inverseMillsRatio_pos _
  have pf x : 0<F (-x) := by
    have n : 0≤F (-x) := cdf_nonneg _ _
    apply n.lt_of_ne; intro eq; have v := pm x
    dsimp only [M,inverseMillsRatio] at v; change 0<f (-x)/F (-x) at v
    rw [←eq,div_zero] at v; exact lt_irrefl _ v
  have vform x : V x*F (-x)=x*f (-x) := by
    change x*(f (-x)/F (-x))*F (-x)=_; field_simp [(pf x).ne']
  have inc : StrictMonoOn V (Ici 0) := by
    intro u hu v _ lt; change u*M u<v*M v
    exact (mul_le_mul_of_nonneg_left (strictAnti_inverseMillsRatio (neg_lt_neg lt)).le hu).trans_lt
      (mul_lt_mul_of_pos_right lt (pm v))
  have cont : Continuous V := by
    apply continuous_id.mul; dsimp only [M,inverseMillsRatio]
    apply Continuous.div
    · unfold gaussianPDFReal; fun_prop
    · exact (continuous_cdf_gaussianReal 0 one_ne_zero).comp continuous_neg
    · exact fun x => (pf x).ne'
  let H := 1/M 0
  have ph : 0<H := one_div_pos.mpr (pm 0)
  have vh : 1≤V H := by
    have gt := strictAnti_inverseMillsRatio (neg_lt_neg ph); change M 0<M H at gt
    have z : H*M 0=1 := by dsimp only [H]; field_simp [(pm 0).ne']
    exact z.ge.trans (mul_le_mul_of_nonneg_left gt.le ph.le)
  have zero : V 0=0 := zero_mul _
  obtain ⟨z,hz,one⟩ := intermediate_value_Icc ph.le cont.continuousOn
    (show (1:ℝ)∈Icc (V 0) (V H) from ⟨zero.trans_le zero_le_one,vh⟩)
  have pz : 0<z := hz.1.lt_of_ne (fun e => by rw [←e,zero] at one; norm_num at one)
  have der x : HasDerivAt R (F (-x)-x*f (-x)) x := by
    have d := (hasDerivAt_stdNormal_cdf (-x)).comp x (hasDerivAt_id x).neg
    convert (hasDerivAt_id x).mul d using 1 <;> first | rfl | (simp; ring)
  have up : StrictMonoOn R (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]; have lo := inc hx.1.le pz.le hx.2
    rw [one] at lo; nlinarith only [vform x,mul_lt_mul_of_pos_right lo (pf x)]
  have down : StrictAntiOn R (Ici z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici ..)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(der x).deriv]
    have hi := inc pz.le (pz.trans hx).le hx
    rw [one] at hi; nlinarith only [vform x,mul_lt_mul_of_pos_right hi (pf x)]
  have root u (hu : 0≤u) : u*f (-u)=F (-u) ↔ u=z := by
    rw [←vform]; constructor
    · intro h; apply inc.injOn hu pz.le; rw [one]; apply mul_right_cancel₀ (pf u).ne'; simpa using h
    · rintro rfl; rw [one,one_mul]
  have base d : risk 0 d=s*R (d/s) := by
    dsimp only [risk,R]; simp only [neg_zero,zero_sub,max_self,neg_div]; field_simp [ps.ne']
  have opt d (hd : 0≤d) : risk 0 d≤s*z*F (-z) ∧ (risk 0 d=s*z*F (-z) ↔ d=s*z) := by
    rw [base,mul_assoc]; change s*R (d/s)≤s*R z ∧ (s*R (d/s)=s*R z ↔ _)
    have nn := div_nonneg hd ps.le; rcases lt_trichotomy (d/s) z with lt|e|gt
    · have l := mul_lt_mul_of_pos_left (up ⟨nn,lt.le⟩ ⟨pz.le,le_rfl⟩ lt) ps
      refine ⟨l.le,⟨fun h => (l.ne h).elim,?_⟩⟩
      intro h; rw [h,mul_div_cancel_left₀ _ ps.ne'] at lt; exact (lt_irrefl _ lt).elim
    · have q := (div_eq_iff ps.ne').mp e; rw [e]; exact ⟨le_rfl,by simp [q,mul_comm]⟩
    · have l := mul_lt_mul_of_pos_left (down le_rfl gt.le gt) ps
      refine ⟨l.le,⟨fun h => (l.ne h).elim,?_⟩⟩
      intro h; rw [h,mul_div_cancel_left₀ _ ps.ne'] at gt; exact (lt_irrefl _ gt).elim
  have worse a (ne : a≠0) : s*z*F (-z)<risk a (s*z) := by
    have mon : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
    have shift u (pu : 0<u) : s*z*F (-z)<s*z*F ((u-s*z)/s) := by
      apply mul_lt_mul_of_pos_left (mon _) (mul_pos ps pz)
      apply (lt_div_iff₀ ps).mpr; linarith only [pu]
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (shift (-a) (neg_pos.mpr lt)).trans_le (le_max_right ..)
    · exact (shift a gt).trans_le (le_max_left ..)
  refine ⟨z,pz,root,opt,worse,fun a => ⟨?_,fun h d hd => h ▸ (opt d hd).1⟩⟩
  intro h; by_contra ne; exact (worse a ne).not_ge (h _ (mul_pos ps pz).le)

end MathlibExt.Probability
