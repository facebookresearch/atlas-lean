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
open ProbabilityTheory MeasureTheory Real Set Causality.MissingData

/-- **A left-censored Gaussian location likelihood has a sharp quadratic gap.** For independent
Gaussian observations with common mean and variance one, censored below a fixed threshold $t$,
suppose $k>0$ observations are reported exactly with average $y$ and $c$ further observations are
reported only as lying below $t$. The maximizing mean $m$ is the unique solution of
$k(y-m)=c\,\phi(t-m)/\Phi(t-m)$. It lies between $y-(c/k)\phi(t-y)/\Phi(t-y)$ and $y$, strictly
below $y$ if $c>0$. Moving to any other mean $s$ loses at least $k(s-m)^2/2$ in log likelihood. With
positive censor count and no exact observations the likelihood is strictly decreasing and has no
finite maximum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density and CDF.
The left-censored location likelihood, its finite maximizer and quadratic gap are proved here. -/
theorem censored_gaussian_location_fit (k c : ℕ) (t y : ℝ) :
    let F := cdf (gaussianReal 0 1); let R := fun x => gaussianPDFReal 0 1 x/F x
    let ell := fun m => (k:ℝ)*(y*m-m^2/2)+(c:ℝ)*log (F (t-m))
    let score := fun m => (k:ℝ)*(y-m)-(c:ℝ)*R (t-m)
    (0<k → ∃ m,score m=0 ∧ (∀ s,score s=0 ↔ s=m) ∧
      m∈Icc (y-(c:ℝ)/k*R (t-y)) y ∧ (m<y ↔ 0<c) ∧
      (∀ s,ell s+(k:ℝ)/2*(s-m)^2≤ell m) ∧ (∀ s,(∀ u,ell u≤ell s) ↔ s=m)) ∧
      (k=0 → 0<c → StrictAnti ell ∧ ¬∃ m,∀ s,ell s≤ell m) := by
  intro F R ell score
  have pf a : 0<F a := (cdf_nonneg _ (a-1)).trans_lt
    (strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith : a-1<a))
  have anti : StrictAnti R := strictAnti_inverseMillsRatio
  have rp a : 0<R a := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (pf a)
  have co : Continuous R := by
    apply Continuous.div _ (continuous_cdf_gaussianReal 0 one_ne_zero) (fun a => (pf a).ne')
    rw [gaussianPDFReal_def]; fun_prop
  have der a : HasDerivAt ell (score a) a := by
    have f := ((hasDerivAt_stdNormal_cdf (t-a)).comp a
      ((hasDerivAt_id a).const_sub t)).log (pf _).ne'
    have q := (((hasDerivAt_id a).const_mul y).sub
      (((hasDerivAt_id a).pow 2).div_const 2)).const_mul (k:ℝ)
    convert q.add (f.const_mul (c:ℝ)) using 1 <;> first | rfl | (dsimp [score,R]; ring)
  constructor
  · intro pk; have pk' : (0:ℝ)<k := by exact_mod_cast pk
    let l := y-(c:ℝ)/k*R (t-y)
    have low : l≤y := sub_le_self _ (mul_nonneg (by positivity) (rp _).le)
    have lower : 0≤score l := by
      have cmp := anti.antitone (sub_le_sub_left low t); change R (t-l)≤R (t-y) at cmp
      have e : (k:ℝ)*(y-l)=(c:ℝ)*R (t-y) := by dsimp only [l]; field_simp; ring
      dsimp only [score]; rw [e]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _))
    have upper : score y≤0 := by dsimp only [score]; simp [mul_nonneg (Nat.cast_nonneg c) (rp _).le]
    have cont : Continuous score := by dsimp only [score]; fun_prop
    obtain ⟨m,mem,eq⟩ := intermediate_value_Icc' low cont.continuousOn ⟨upper,lower⟩
    have st : StrictAnti score := by
      intro a b h; dsimp only [score]; have r := anti.antitone (sub_le_sub_left h.le t)
      linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg c),mul_pos pk' (sub_pos.mpr h)]
    refine ⟨m,eq,fun s => ⟨fun z => st.injective (z.trans eq.symm),fun z => z ▸ eq⟩,mem,?_,?_,?_⟩
    · by_cases z : c=0
      · have e := st.injective (eq.trans (show score y=0 by simp [score,z]).symm); simp [z,e]
      · have cy : score y<0 := by
          have pos : (0:ℝ)<c := by exact_mod_cast Nat.pos_of_ne_zero z
          dsimp only [score]; simpa using (mul_pos pos (rp (t-y)))
        exact ⟨fun _ => Nat.pos_of_ne_zero z,fun _ => mem.2.lt_of_ne (fun e => cy.ne (e ▸ eq))⟩
    all_goals
      let G := fun s => ell s+(k:ℝ)/2*(s-m)^2
      have root : (k:ℝ)*(y-m)=(c:ℝ)*R (t-m) := sub_eq_zero.mp eq
      have d s : HasDerivAt G ((c:ℝ)*(R (t-m)-R (t-s))) s := by
        apply ((der s).add
          ((((hasDerivAt_id s).sub_const m).pow 2).const_mul ((k:ℝ)/2))).congr_deriv
        dsimp only [score,id_eq]; linear_combination root
      have gap s : G s≤ell m := by
        have center : G m=ell m := by simp [G]
        rw [←center]; rcases le_total s m with le|le
        · apply (monotoneOn_of_deriv_nonneg (convex_Iic m)
            (fun x _ => (d x).continuousAt.continuousWithinAt)
            (fun x _ => (d x).differentiableAt.differentiableWithinAt) ?_) le le_rfl le
          intro x hx; rw [interior_Iic] at hx; rw [(d x).deriv]
          apply mul_nonneg (Nat.cast_nonneg _)
          exact sub_nonneg.mpr (anti.antitone (sub_le_sub_left (le_of_lt hx) _))
        · apply (antitoneOn_of_deriv_nonpos (convex_Ici m)
            (fun x _ => (d x).continuousAt.continuousWithinAt)
            (fun x _ => (d x).differentiableAt.differentiableWithinAt) ?_) le_rfl le le
          intro x hx; rw [interior_Ici] at hx; rw [(d x).deriv]
          apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          exact sub_nonpos.mpr (anti.antitone (sub_le_sub_left (le_of_lt hx) _))
    · exact gap
    · intro s; constructor
      · intro best; by_contra ne; have h := gap s; dsimp only [G] at h
        nlinarith only [h,best m,mul_pos pk' (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · intro same u; rw [same]; have h := gap u; dsimp only [G] at h
        nlinarith only [h,mul_nonneg pk'.le (sq_nonneg (u-m))]
  · rintro rfl pc; have dec : StrictAnti ell := strictAnti_of_deriv_neg fun s => by
      rw [(der s).deriv]; dsimp only [score]
      simpa using mul_pos (show (0:ℝ)<c by exact_mod_cast pc) (rp (t-s))
    refine ⟨dec,?_⟩; rintro ⟨m,max⟩; exact (dec (show m-1<m by linarith)).not_ge (max _)

end MathlibExt.Probability
