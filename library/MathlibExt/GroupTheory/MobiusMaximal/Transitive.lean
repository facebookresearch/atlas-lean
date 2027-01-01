/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Rigidity of an affine relation

A continuous function satisfying the same nontrivial linear relation on every positive affine
copy of a finite configuration is constant or diverges at the right end. Averaging the relation
first recovers differentiability, then varying the scale eliminates one of its terms.
-/

open Set Filter Topology intervalIntegral
open MeasureTheory (volume)

noncomputable section

namespace MobiusMaximal

private lemma growing {v u : ℝ → ℝ} (hd : ∀ x, HasDerivAt v (u x) x)
    {c : ℝ} (hc : 0 < c) (hu : ∀ᶠ x in atTop, c ≤ u x) : Tendsto v atTop atTop := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp hu
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right _ (v x - c * x) (tendsto_id.const_mul_atTop hc))
  filter_upwards [eventually_gt_atTop x] with y hy
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope v u hy
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  have h := hx z hz.1.le
  rw [he, le_div_iff₀ (sub_pos.mpr hy)] at h
  change c * y + (v x - c * x) ≤ v y
  linarith

private lemma growth_of_deriv {v u : ℝ → ℝ} (hd : ∀ x, HasDerivAt v (u x) x)
    (hu : (∃ c, ∀ x, u x = c) ∨ Tendsto u atTop atTop ∨ Tendsto u atTop atBot) :
    (∃ c, ∀ x, v x = c) ∨ Tendsto v atTop atTop ∨ Tendsto v atTop atBot := by
  have neg {c : ℝ} (hc : c < 0) (h : ∀ᶠ x in atTop, u x ≤ c) : Tendsto v atTop atBot := by
    have ht := growing (u := fun x => -u x) (fun x => (hd x).fun_neg) (neg_pos.mpr hc)
      (h.mono fun _ hi => neg_le_neg hi)
    simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp ht
  rcases hu with ⟨c, he⟩ | ht | ht
  · rcases lt_trichotomy c 0 with hc | hc | hc
    · exact .inr (.inr (neg hc (Eventually.of_forall fun x => (he x).le)))
    · exact .inl ⟨v 0, fun x => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
        (fun y => (hd y).deriv.trans ((he y).trans hc)) x 0⟩
    · exact .inr (.inl (growing hd hc (Eventually.of_forall fun x => (he x).ge)))
  · exact .inr (.inl (growing hd zero_lt_one (ht.eventually (eventually_ge_atTop 1))))
  · exact .inr (.inr (neg neg_one_lt_zero (ht.eventually (eventually_le_atBot (-1)))))

variable {ι : Type*} {s : Finset ι} {q w : ι → ℝ} {j : ι} {v : ℝ → ℝ}

private lemma smooth_average (hv : Continuous v) {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => ∫ t in (1 : ℝ)..2, v (d * t + y))
      (d⁻¹ * (v (d * 2 + x) - v (d * 1 + x))) x := by
  let V (y : ℝ) := ∫ t in (0 : ℝ)..y, v t
  have hV (y : ℝ) : HasDerivAt V (v y) y :=
    integral_hasDerivAt_right (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _)
      hv.continuousAt
  have hs (r : ℝ) : HasDerivAt (fun y => V (d * r + y)) (v (d * r + x)) x := by
    simpa [Function.comp_def] using (hV (d * r + x)).comp (h := fun y => d * r + y) x
      ((hasDerivAt_id' x).const_add (d * r))
  refine (((hs 2).fun_sub (hs 1)).const_mul d⁻¹).congr_of_eventuallyEq ?_
  filter_upwards with y
  simp only [integral_comp_mul_add v hd, smul_eq_mul, V,
    integral_interval_sub_left (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]

private lemma relation_deriv (hv : Continuous v) (hq : Function.Injective q) (hj : j ∈ s)
    (hw : w j ≠ 0) (h : ∀ x a : ℝ, 0 < a → ∑ i ∈ s, w i * v (q i * a + x) = 0) :
    ∃ u : ℝ → ℝ, Continuous u ∧ ∀ x, HasDerivAt v (u x) x := by
  classical
  let d (i : ι) := q i - q j
  let r := s.erase j
  let F (i : ι) (x : ℝ) := w i * ∫ t in (1 : ℝ)..2, v (d i * t + x)
  let U (i : ι) (x : ℝ) := w i * ((d i)⁻¹ * (v (d i * 2 + x) - v (d i * 1 + x)))
  have he (x : ℝ) : v x = -(∑ i ∈ r, F i x) / w j := by
    have heq : (∑ i ∈ s, F i x) = 0 := by
      have hi (i : ι) (_ : i ∈ s) : IntervalIntegrable
          (fun t => w i * v (d i * t + x)) volume 1 2 := by
        exact (show Continuous (fun t => w i * v (d i * t + x)) by fun_prop).intervalIntegrable _ _
      simp only [F, ← integral_const_mul, ← integral_finsetSum hi]
      have hzero : EqOn (fun t => ∑ i ∈ s, w i * v (d i * t + x)) (fun _ => 0)
          (uIcc (1 : ℝ) 2) := by
        intro a ha
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ha
        have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha.1
        simp only [d, sub_mul, sub_add_eq_add_sub]
        convert h (x - q j * a) a ha' using 2
        ring_nf
      rw [integral_congr hzero]
      simp
    rw [← Finset.sum_erase_add _ _ hj,
      show F j x = w j * v x by norm_num [F, d, integral_const]] at heq
    apply (eq_div_iff hw).mpr
    change (∑ i ∈ r, F i x) + w j * v x = 0 at heq
    linarith
  refine ⟨fun x => -(∑ i ∈ r, U i x) / w j, by unfold U; fun_prop, fun x => ?_⟩
  have hs : HasDerivAt (fun y => ∑ i ∈ r, F i y) (∑ i ∈ r, U i x) x := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hn : d i ≠ 0 := sub_ne_zero.mpr (hq.ne (Finset.mem_erase.mp hi).1)
    exact (smooth_average hv hn x).const_mul _
  exact (hs.fun_neg.div_const _).congr_of_eventuallyEq (Eventually.of_forall he)

/-- A continuous real function satisfying a nonzero homogeneous linear relation on all
translates of all positive dilates of a fixed finite set of distinct real points is constant or
diverges to one of the two infinities as its argument tends to positive infinity. -/
public theorem growth_of_affine_relation (hv : Continuous v) (hq : Function.Injective q)
    (hj : j ∈ s) (hw : w j ≠ 0)
    (h : ∀ x a : ℝ, 0 < a → ∑ i ∈ s, w i * v (q i * a + x) = 0) :
    (∃ c, ∀ x, v x = c) ∨ Tendsto v atTop atTop ∨ Tendsto v atTop atBot := by
  classical
  induction s using Finset.strongInductionOn generalizing v w with
  | _ s ih =>
    obtain ⟨u, hu, hd⟩ := relation_deriv hv hq hj hw h
    apply growth_of_deriv hd
    by_cases hk : ∃ k ∈ s, k ≠ j
    · obtain ⟨k, hks, hkj⟩ := hk
      let W (i : ι) := w i * (q i - q k)
      apply ih _ (Finset.erase_ssubset hks) hu (Finset.mem_erase.mpr ⟨hkj.symm, hj⟩)
        (show W j ≠ 0 from mul_ne_zero hw (sub_ne_zero.mpr (hq.ne hkj.symm)))
      intro x a ha
      let F (i : ι) (t : ℝ) := w i * v ((q i - q k) * t + (q k * a + x))
      have hs : HasDerivAt (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, W i * u (q i * a + x)) a := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have he : q i * a + x = (q i - q k) * a + (q k * a + x) := by ring
        have hi := (hd (q i * a + x)).comp_of_eq a
          (((hasDerivAt_id' a).const_mul (q i - q k)).add_const (q k * a + x)) he
        refine (hi.const_mul (w i)).congr_deriv ?_
        dsimp [W]; ring
      have h0 : HasDerivAt (fun _ => (0 : ℝ)) (∑ i ∈ s, W i * u (q i * a + x)) a := by
        apply hs.congr_of_eventuallyEq
        filter_upwards [eventually_gt_nhds ha] with t ht
        rw [← h (q k * a + x - q k * t) t ht]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [F]; ring_nf
      have he := h0.unique (hasDerivAt_const a 0)
      rw [← Finset.sum_erase_add _ _ hks] at he
      simpa only [W, sub_self, mul_zero, zero_mul, add_zero] using he
    · have hj' : s = {j} := by
        ext i
        simp only [Finset.mem_singleton]
        exact ⟨fun hi => by_contra fun hn => hk ⟨i, hi, hn⟩, fun he => he.symm ▸ hj⟩
      subst s
      have hv0 : v = fun _ => 0 := by
        funext x
        have he := h (x - q j) 1 zero_lt_one
        simpa [hw, mul_eq_zero] using he
      subst v
      exact .inl ⟨0, fun x => (hd x).unique (hasDerivAt_const x 0)⟩

end MobiusMaximal
