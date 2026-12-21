/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.InfectionRateFeedback
import MathlibExt.Analysis.ODE.BarrierDissipation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local stability of infection-rate feedback with a constant delay

Write `x` for the deviation from equilibrium. Near zero, `x'(t) = -a(t) x(t-d)`
with `a` close to `γ`. Choose `k > γ` with `k d < π / 2`. A square completion
on `[t-d,t]` bounds the cross term in `(x²)'` by a difference of integrals of
`x²` over successive delay intervals. Integrating that moving window once more
gives a nonnegative correction to `x²` whose derivative cancels the difference.
-/

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback
open MathlibExt.Analysis.ODE.BarrierDissipation

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

noncomputable section

private def window (d : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in t - d..t, f s

private lemma window_deriv {f : ℝ → ℝ} (hf : Continuous f) (d t : ℝ) :
    HasDerivAt (window d f) (f t - f (t - d)) t := by
  let F (u : ℝ) := ∫ s in (0 : ℝ)..u, f s
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : window d f = fun u => F u - F (u - d) := by
    funext u
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  rw [he]
  simpa only [mul_one, id_eq, Function.comp_def] using!
    (hF t).sub ((hF (t - d)).comp t ((hasDerivAt_id t).sub_const d))

private lemma window_le {d t M : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hf : Continuous f)
    (h : ∀ s ∈ Icc (t - d) t, f s ≤ M) : window d f t ≤ d * M := by
  have hm := intervalIntegral.integral_mono_on (show t - d ≤ t by linarith)
    (hf.intervalIntegrable (μ := MeasureTheory.volume) _ _) (intervalIntegrable_const (c := M)) h
  simpa [window, smul_eq_mul] using hm

private lemma drop_on {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt f v (Ici t) t ∧ v ≤ -c) :
    f b ≤ f a - c * (b - a) := by
  choose! v hv hle using h
  exact image_le_of_deriv_right_le_deriv_boundary hf hv
    (B := fun t => f a - c * (t - a)) (B' := fun _ => -c) (by simp)
    (by fun_prop) (fun t _ => by
      simpa using ((((hasDerivAt_id t).sub_const a).const_mul c).const_sub (f a)).hasDerivWithinAt)
    hle ⟨hab, le_rfl⟩

-- A quadratic boundary term with a free parameter `b`, later chosen as `x t`.
private def boundary (k a b : ℝ) (x : ℝ → ℝ) (s : ℝ) :=
  k * ((2 * b * x s - sin (k * (s - a)) * (x s ^ 2 + b ^ 2)) / cos (k * (s - a)))

private lemma boundary_identity {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) (hc : C ≠ 0)
    (k b x v : ℝ) :
    k * (((2 * b * v - (C * k * (x ^ 2 + b ^ 2) + S * (2 * x * v))) * C -
      (2 * b * x - S * (x ^ 2 + b ^ 2)) * (-S * k)) / C ^ 2) =
      v ^ 2 - k ^ 2 * x ^ 2 - (v - k * (b - S * x) / C) ^ 2 := by
  field_simp
  linear_combination -k ^ 2 * b ^ 2 * h

private lemma boundary_deriv {x : ℝ → ℝ} {k a b s v : ℝ}
    (hv : HasDerivWithinAt x v (Ici s) s) (hc : cos (k * (s - a)) ≠ 0) :
    HasDerivWithinAt (boundary k a b x)
      (v ^ 2 - k ^ 2 * x s ^ 2 - (v - k * (b - sin (k * (s - a)) * x s) /
        cos (k * (s - a))) ^ 2) (Ici s) s := by
  have hu : HasDerivWithinAt (fun z => k * (z - a)) k (Ici s) s := by
    simpa using (((hasDerivAt_id s).sub_const a).const_mul k).hasDerivWithinAt
  rw [← boundary_identity (sin_sq_add_cos_sq _) hc]
  simpa only [boundary, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.div_apply,
    Pi.sub_apply, Pi.mul_apply, Function.comp_def] using!
    (((hv.const_mul (2 * b)).sub (hu.sin.mul ((hv.pow 2).add_const (b ^ 2)))).div
      hu.cos hc).const_mul k

-- On the window ending at `t`, the boundary term plus `k²` times the moving
-- integral has nonpositive derivative. Compare its endpoint values.
private lemma cross_term {x : ℝ → ℝ} {k d t : ℝ} (hx : Continuous x) (hk : 0 < k)
    (hd : 0 < d) (hkd : k * d < π / 2)
    (hv : ∀ s ∈ Ico (t - d) t, ∃ v, HasDerivWithinAt x v (Ici s) s ∧ |v| ≤ k * |x (s - d)|) :
    2 * ((1 - sin (k * d)) / cos (k * d)) * x t ^ 2 +
      k * (window d (fun z => x z ^ 2) t - window d (fun z => x z ^ 2) (t - d)) ≤
        2 * x t * x (t - d) := by
  let H := window d (fun z => x z ^ 2)
  have hH (s : ℝ) : HasDerivAt H (x s ^ 2 - x (s - d) ^ 2) s := window_deriv (hx.pow 2) d s
  have hc (s : ℝ) (hs : s ∈ Icc (t - d) t) : cos (k * (s - (t - d))) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨lt_of_lt_of_le (by linarith [pi_pos]) (mul_nonneg hk.le (sub_nonneg.mpr hs.1)),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hk.le) hkd⟩
  let B := boundary k (t - d) (x t) x
  have hB : ContinuousOn B (Icc (t - d) t) := by
    unfold B boundary
    exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hc)
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt
  have hdrop : B t + k ^ 2 * H t ≤ B (t - d) + k ^ 2 * H (t - d) - 0 * (t - (t - d)) := by
    refine drop_on (f := fun s => B s + k ^ 2 * H s) (by linarith)
      (hB.add (hHc.continuousOn.const_mul _)) ?_
    intro s hs
    obtain ⟨v, hvs, hvb⟩ := hv s hs
    have hb := boundary_deriv (b := x t) hvs (hc s ⟨hs.1, hs.2.le⟩)
    refine ⟨_, hb.add ((hH s).const_mul (k ^ 2)).hasDerivWithinAt, ?_⟩
    have hv2 := sq_le_sq₀ (abs_nonneg v) (by positivity) |>.mpr hvb
    rw [sq_abs, mul_pow, sq_abs] at hv2
    linarith [sq_nonneg (v - k * (x t - sin (k * (s - (t - d))) * x s) /
      cos (k * (s - (t - d))))]
  have ht : B t = k * (2 * ((1 - sin (k * d)) / cos (k * d)) * x t ^ 2) := by
    simp only [B, boundary, sub_sub_cancel]
    ring
  have ha : B (t - d) = k * (2 * x t * x (t - d)) := by simp [B, boundary]
  rw [ht, ha] at hdrop
  apply le_of_mul_le_mul_left _ hk
  change k * (_ + k * (H t - H (t - d))) ≤ _
  linarith

private def energy (γ k d c : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  x t ^ 2 + γ * k * window d (window d (fun z => x z ^ 2)) t +
    c * window d (fun z => x z ^ 2) t

private lemma window_continuous {f : ℝ → ℝ} (hf : Continuous f) (d : ℝ) :
    Continuous (window d f) :=
  continuous_iff_continuousAt.mpr fun t => (window_deriv hf d t).continuousAt

private lemma energy_continuous {x : ℝ → ℝ} (hx : Continuous x) (γ k d c : ℝ) :
    Continuous (energy γ k d c x) := by
  have h := window_continuous (hx.pow 2) d
  exact ((hx.pow 2).add ((window_continuous h d).const_mul _)).add (h.const_mul _)

private lemma sq_le_energy {γ k d c : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (x : ℝ → ℝ) (t : ℝ) : x t ^ 2 ≤ energy γ k d c x t := by
  have hh (s : ℝ) : 0 ≤ window d (fun z => x z ^ 2) s :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have h2 : 0 ≤ window d (window d (fun z => x z ^ 2)) t :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) hh
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (mul_pos hγ hk).le h2))
    (le_add_of_nonneg_right (mul_nonneg hc.le (hh t)))

private def gainBound (γ k d c : ℝ) (x : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a, HasDerivWithinAt x (-a * x (t - d)) (Ici t) t ∧ |a| ≤ k ∧ |γ - a| ≤ c / 2

private lemma gainBound.slope {γ k d c t : ℝ} {x : ℝ → ℝ} (h : gainBound γ k d c x t) :
    ∃ v, HasDerivWithinAt x v (Ici t) t ∧ |v| ≤ k * |x (t - d)| := by
  obtain ⟨a, ha, hak, _⟩ := h
  refine ⟨_, ha, ?_⟩
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right hak (abs_nonneg _)

private lemma gain_error {γ a c : ℝ} (hc : 0 < c) (ha : |γ - a| ≤ c / 2) (u v : ℝ) :
    2 * u * ((γ - a) * v) ≤ c / 2 * (u ^ 2 + v ^ 2) := by
  calc
    _ ≤ |2 * u * ((γ - a) * v)| := le_abs_self _
    _ = |γ - a| * (2 * |u| * |v|) := by
      simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring
    _ ≤ c / 2 * (2 * |u| * |v|) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]) (by positivity)

private lemma energy_decay {γ k d c t : ℝ} {x : ℝ → ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hd : 0 < d) (hkd : k * d < π / 2) (hc : 0 < c)
    (hcoef : c = γ * ((1 - sin (k * d)) / cos (k * d))) (hx : Continuous x)
    (h : ∀ s ∈ Icc (t - d) t, gainBound γ k d c x s) :
    ∃ v, HasDerivWithinAt (energy γ k d c x) v (Ici t) t ∧ v ≤ -(c / 2 * x t ^ 2) := by
  have hcross := cross_term hx hk hd hkd (t := t) fun s hs =>
    (h s ⟨hs.1, hs.2.le⟩).slope
  obtain ⟨a, ha, _, he⟩ := h t ⟨by linarith, le_rfl⟩
  have hx2 : Continuous (fun z => x z ^ 2) := hx.pow 2
  have hH := window_deriv hx2 d t
  have hJ := window_deriv (window_continuous hx2 d) d t
  refine ⟨_, ((ha.pow 2).add (hJ.const_mul (γ * k)).hasDerivWithinAt).add
    (hH.const_mul c).hasDerivWithinAt, ?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith only [mul_le_mul_of_nonneg_left hcross hγ.le, gain_error hc he (x t) (x (t - d)),
    congrArg (fun z => 2 * z * x t ^ 2) hcoef, mul_nonneg hc.le (sq_nonneg (x (t - d)))]

private lemma step_bound {γ k d c s t M : ℝ} {x : ℝ → ℝ} (hk : 0 < k) (hx : Continuous x)
    (hst : s ≤ t) (hg : ∀ u ∈ Ico s t, gainBound γ k d c x u)
    (hb : ∀ u ∈ Ico s t, |x (u - d)| ≤ M) : |x t| - |x s| ≤ k * M * (t - s) := by
  choose! v hv hle using fun u hu => (hg u hu).slope
  have hM (u : ℝ) (hu : u ∈ Ico s t) : ‖v u‖ ≤ k * M := by
    rw [Real.norm_eq_abs]
    exact (hle u hu).trans (mul_le_mul_of_nonneg_left (hb u hu) hk.le)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hx.continuousOn hv hM t ⟨hst, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  exact (abs_sub_abs_le_abs_sub _ _).trans h

private lemma initial_energy {γ k d c M : ℝ} {x : ℝ → ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hd : 0 < d) (hc : 0 < c) (hx : Continuous x) (hb : ∀ s ∈ Icc (-d) d, |x s| ≤ M) :
    energy γ k d c x d ≤ M ^ 2 + γ * k * (d * (d * M ^ 2)) + c * (d * M ^ 2) := by
  have hs (s : ℝ) (h : s ∈ Icc (-d) d) : x s ^ 2 ≤ M ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb s h) 2
  have hH (s : ℝ) (h : s ∈ Icc (d - d) d) : window d (fun z => x z ^ 2) s ≤ d * M ^ 2 := by
    refine window_le hd (hx.pow 2) fun u hu => hs u ⟨?_, hu.2.trans h.2⟩
    linarith [h.1, hu.1]
  exact add_le_add (add_le_add (hs d ⟨by linarith, le_rfl⟩)
    (mul_le_mul_of_nonneg_left (window_le hd (window_continuous (hx.pow 2) d) hH)
      (mul_pos hγ hk).le)) (mul_le_mul_of_nonneg_left (hH d ⟨by linarith, le_rfl⟩) hc.le)

section Stability

variable {γ k d c : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hd : 0 < d) (hkd : k * d < π / 2)
  (hc : 0 < c) (hcoef : c = γ * ((1 - sin (k * d)) / cos (k * d)))
  {x : ℝ → ℝ} (hx : Continuous x)

include hγ hk hd hkd hc hcoef hx

private lemma energy_drop {s t r : ℝ} (hs : d ≤ s) (hst : s ≤ t)
    (hg : ∀ u ∈ Ico 0 t, gainBound γ k d c x u) (hr : ∀ u ∈ Icc s t, r ≤ x u ^ 2) :
    energy γ k d c x t ≤ energy γ k d c x s - c / 2 * r * (t - s) := by
  refine drop_on hst (energy_continuous hx γ k d c).continuousOn fun u hu => ?_
  have hgu : ∀ z ∈ Icc (u - d) u, gainBound γ k d c x z := fun z hz =>
    hg z ⟨by linarith [hu.1, hz.1], hz.2.trans_lt hu.2⟩
  obtain ⟨v, hv, hvle⟩ := energy_decay hγ hk hd hkd hc hcoef hx hgu
  exact ⟨v, hv, hvle.trans (neg_le_neg (mul_le_mul_of_nonneg_left (hr u ⟨hu.1, hu.2.le⟩)
    (by positivity)))⟩

-- Up to the first possible exit, the initial history controls the first delay
-- interval directly. From then on it suffices to bound the energy at time `d`.
private lemma trap {R η M : ℝ} (hη : 0 < η) (hM : M = η + k * η * d) (hMR : M < R)
    (hsmall : M ^ 2 + γ * k * (d * (d * M ^ 2)) + c * (d * M ^ 2) < R ^ 2)
    (hinit : ∀ s ∈ Icc (-d) 0, |x s| ≤ η)
    (hg : ∀ t, 0 ≤ t → |x t| < R → |x (t - d)| < R → gainBound γ k d c x t) :
    ∀ t, -d ≤ t → |x t| < R := by
  intro T hT
  by_contra! h
  have hcomp : IsCompact (Icc (-d) T ∩ {u | R ≤ |x u|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hx.abs)
  obtain ⟨t, ht, hleast⟩ := hcomp.exists_isLeast ⟨T, ⟨hT, le_rfl⟩, h⟩
  have hexit : R ≤ |x t| := ht.2
  have hbefore (u : ℝ) (hu : -d ≤ u) (hut : u < t) : |x u| < R :=
    lt_of_not_ge fun hr => hut.not_ge (hleast ⟨⟨hu, hut.le.trans ht.1.2⟩, hr⟩)
  have hg' (u : ℝ) (hu : u ∈ Ico 0 t) : gainBound γ k d c x u :=
    hg u hu.1 (hbefore u (by linarith [hu.1]) hu.2)
      (hbefore _ (by linarith [hu.1]) (by linarith [hu.2]))
  have hηM : η ≤ M := by rw [hM]; exact le_add_of_nonneg_right (by positivity)
  have hfirst (u : ℝ) (hu : u ∈ Icc (-d) d) (hut : u ≤ t) : |x u| ≤ M := by
    rcases le_total u 0 with hu0 | hu0
    · exact (hinit u ⟨hu.1, hu0⟩).trans hηM
    have hl := step_bound (M := η) hk hx hu0
      (fun z hz => hg' z ⟨hz.1, hz.2.trans_le hut⟩)
      (fun z hz => hinit _ ⟨by linarith [hz.1], by linarith [hz.2, hu.2]⟩)
    linarith [hinit 0 ⟨by linarith, le_rfl⟩, mul_le_mul_of_nonneg_left hu.2 (mul_pos hk hη).le]
  rcases le_total t d with htd | htd
  · exact hMR.not_ge (hexit.trans (hfirst t ⟨ht.1.1, htd⟩ le_rfl))
  have h0 := initial_energy hγ hk hd hc hx (M := M) fun u hu => hfirst u hu (hu.2.trans htd)
  have h1 := energy_drop hγ hk hd hkd hc hcoef hx le_rfl htd hg' (fun u _ => sq_nonneg _)
  have h2 := sq_le_energy hγ hk hd hc x t
  have h3 := pow_le_pow_left₀ (hη.le.trans (hηM.trans hMR.le)) hexit 2
  rw [sq_abs] at h3
  linarith

private lemma decay {R : ℝ} (hb : ∀ u, -d ≤ u → |x u| < R)
    (hg : ∀ u, 0 ≤ u → gainBound γ k d c x u) : Tendsto (fun t => |x t|) atTop (𝓝 0) := by
  refine tendsto_zero_of_dissipation (W := energy γ k d c x) (t₀ := d) (m := 0) (M := k * R)
    ?_ (fun t _ => (sq_nonneg _).trans (sq_le_energy hγ hk hd hc x t))
    (fun t _ => abs_nonneg _) ?_ ?_
  · intro s hs t _ hst
    simpa using energy_drop hγ hk hd hkd hc hcoef hx hs hst (fun u hu => hg u hu.1)
      (fun u _ => sq_nonneg _)
  · intro s t hs hst
    exact step_bound hk hx hst (fun u hu => hg u (by linarith [hu.1]))
      (fun u hu => (hb _ (by linarith [hu.1])).le)
  · intro ε hε
    refine ⟨c / 2 * ε ^ 2, by positivity, fun s t hs hst hεx =>
      energy_drop hγ hk hd hkd hc hcoef hx hs hst (fun u hu => hg u hu.1) ?_⟩
    intro u hu
    simpa using pow_le_pow_left₀ hε.le (hεx u hu) 2

end Stability

-- Within this radius the maximum in the restriction selects its second branch.
-- The effective gain `γ I(t) / I(t-d)` is then uniformly close to `γ`.
private lemma feedback_radius {γ R0 σ lamC k c : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hk : γ < k) (hc : 0 < c) :
    ∃ r > 0, ∀ u v : ℝ, |u - feedbackEquilibrium R0 σ lamC| < r →
      |v - feedbackEquilibrium R0 σ lamC| < r →
      ∃ a, γ * (R0 / delayedRestriction σ lamC v - 1) * u =
        -a * (v - feedbackEquilibrium R0 σ lamC) ∧ |a| ≤ k ∧ |γ - a| ≤ c / 2 := by
  let E := feedbackEquilibrium R0 σ lamC
  have hE : lamC / σ < E := by
    unfold E feedbackEquilibrium
    rw [div_lt_div_iff_of_pos_right hσ]
    nlinarith
  have hE0 : 0 < E := lt_trans (by positivity) hE
  let f (p : ℝ × ℝ) := γ * p.1 / p.2
  have hf : ContinuousAt f (E, E) :=
    (continuousAt_const.mul continuousAt_fst).div continuousAt_snd hE0.ne'
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf (min (k - γ) (c / 2))
    (lt_min (sub_pos.mpr hk) (by positivity))
  refine ⟨min δ (E - lamC / σ), lt_min hδ (sub_pos.mpr hE), fun u v hu hv => ?_⟩
  have hv' : lamC / σ < v := by
    have := (abs_lt.mp (lt_min_iff.mp hv).2).1
    change -(E - lamC / σ) < v - E at this
    linarith
  have hv0 : 0 < v := lt_trans (by positivity) hv'
  have h1 : 1 ≤ σ * v / lamC := by
    rw [one_le_div hlam]
    linarith [(div_lt_iff₀ hσ).mp hv']
  have hp : dist (u, v) (E, E) < δ := by
    change max (dist u E) (dist v E) < δ
    rw [Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_min_iff.mp hu).1 (lt_min_iff.mp hv).1
  have hfe : f (E, E) = γ := mul_div_cancel_right₀ γ hE0.ne'
  have h := hclose hp
  rw [hfe, Real.dist_eq, lt_min_iff] at h
  refine ⟨f (u, v), ?_, ?_, ?_⟩
  · simp only [delayedRestriction, max_eq_right h1, f, feedbackEquilibrium]
    field_simp
    ring
  · exact abs_le.mpr ⟨by linarith [(abs_lt.mp h.1).1], by linarith [(abs_lt.mp h.1).2]⟩
  · rw [abs_sub_comm]
    exact h.2.le

private lemma small_history {R : ℝ} (hR : 0 < R) (γ k d c : ℝ) :
    ∃ η > 0, ∃ M, M = η + k * η * d ∧ M < R ∧
      M ^ 2 + γ * k * (d * (d * M ^ 2)) + c * (d * M ^ 2) < R ^ 2 := by
  let m (u : ℝ) := u + k * u * d
  let F (v : ℝ) := v ^ 2 + γ * k * (d * (d * v ^ 2)) + c * (d * v ^ 2)
  have hm : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    have hm0 : m 0 = 0 := by simp [m]
    have hmc : ContinuousWithinAt m (Ioi 0) 0 :=
      (show Continuous m by unfold m; fun_prop).continuousWithinAt
    simpa only [hm0] using hmc.tendsto
  have hF : Continuous F := by unfold F; fun_prop
  have h1 := hm.eventually (gt_mem_nhds hR)
  have h2 := (hF.continuousAt.tendsto.comp hm).eventually
    (gt_mem_nhds (show F 0 < R ^ 2 by simpa [F] using sq_pos_of_pos hR))
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hη₁, hη₂⟩ := (hp.and (h1.and h2)).exists
  exact ⟨η, hη, m η, rfl, hη₁, hη₂⟩

end

/-- **Local asymptotic stability under a constant feedback delay (Theorem 1).** Let `γ > 0`,
`R₀ > 1`, `σ > 0`, `λ_C > 0`, `d > 0` and `γ d < π / 2`. For every `ε > 0` there is `η > 0`
such that every solution `Ĩ` of the delayed feedback equation whose history stays within `η`
of `Ĩ⋆ = R₀ λ_C / σ` on `[-d, 0]` stays within `ε` of `Ĩ⋆` on `[-d, ∞)` and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (8)–(10). -/
public theorem delayedFeedback_locallyStable {γ R0 σ lamC d : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hd : 0 < d) (hγd : γ * d < π / 2) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDelayedFeedbackSolution γ R0 σ lamC d φ I →
      (∀ s ∈ Icc (-d) 0, |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, -d ≤ t → |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC)) := by
  intro ε hε
  obtain ⟨k, hγk, hkd⟩ := exists_between ((lt_div_iff₀ hd).mpr hγd)
  rw [lt_div_iff₀ hd] at hkd
  have hk := hγ.trans hγk
  have hcos : 0 < cos (k * d) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos, mul_pos hk hd], hkd⟩
  have hsin : sin (k * d) < 1 := by
    nlinarith [sin_sq_add_cos_sq (k * d), sq_pos_of_pos hcos]
  let c := γ * ((1 - sin (k * d)) / cos (k * d))
  have hc : 0 < c := mul_pos hγ (div_pos (sub_pos.mpr hsin) hcos)
  obtain ⟨r, hr, hgain⟩ := feedback_radius hγ hR0 hσ hlam hγk hc
  obtain ⟨η, hη, M, hM, hMR, hsmall⟩ := small_history (lt_min hε hr) γ k d c
  refine ⟨η, hη, fun φ I hI hinit => ?_⟩
  let E := feedbackEquilibrium R0 σ lamC
  -- Extend constantly on the left so that the moving integrals are defined everywhere.
  let x (s : ℝ) := I (max s (-d)) - E
  have hx : Continuous x :=
    (hI.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun _ => le_max_right _ _)).sub continuous_const
  have heq (s : ℝ) (hs : -d ≤ s) : x s = I s - E := by simp [x, max_eq_left hs]
  have hg (t : ℝ) (ht : 0 ≤ t) (hu : |x t| < min ε r) (hv : |x (t - d)| < min ε r) :
      gainBound γ k d c x t := by
    rw [heq t (by linarith)] at hu
    rw [heq (t - d) (by linarith)] at hv
    obtain ⟨a, ha, hak, hac⟩ := hgain _ _ (lt_min_iff.mp hu).2 (lt_min_iff.mp hv).2
    refine ⟨a, ?_, hak, hac⟩
    rw [heq (t - d) (by linarith), ← ha]
    exact ((hI.hasDerivWithinAt t ht).sub_const E).congr
      (fun s hs => heq s (by linarith [show t ≤ s from hs])) (heq t (by linarith))
  have hhist (s : ℝ) (hs : s ∈ Icc (-d) 0) : |x s| ≤ η := by
    rw [heq s hs.1, hI.eqOn_history hs]
    exact hinit s hs
  have hb := trap hγ hk hd hkd hc rfl hx hη hM hMR hsmall hhist hg
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [← heq t ht]
    exact (lt_min_iff.mp (hb t ht)).1.le
  · have hlim := decay hγ hk hd hkd hc rfl hx hb fun t ht =>
      hg t ht (hb t (by linarith)) (hb (t - d) (by linarith))
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop (-d)] with t ht htd
    rw [Real.dist_eq, ← heq t htd]
    exact ht

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
