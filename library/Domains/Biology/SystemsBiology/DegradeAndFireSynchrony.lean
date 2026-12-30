/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.DegradeAndFireSynchrony.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Delay-dependent stability of synchrony in degrade-and-fire oscillators

For positive $R, β, ν$ with $ν < β$, the scalar return map has a fixed point that attracts every
initial value `A ≥ Alow β τ` when $0 ≤ τ < R$, $R_τ > 0$, and $ν_τ < β$. If also $ν < β/(1 + βR)$,
synchrony is unstable at zero delay and locally asymptotically stable for all sufficiently small
positive delays, with the same delay bound for every population of at least two oscillators.

## References

* [B. Fernandez and M. Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits
  in populations of degrade-and-fire oscillators with common activator* (Proposition 3.1,
  §§2.2.4, 3.1–3.3)][fernandezTanzi2025FeedbackDelay].
* [B. Fernandez and M. Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits
  in populations of degrade-and-fire oscillators with common activator*
  (preprint, abstract)][fernandezTanzi2024FeedbackDelay].
-/

namespace WantedExt.Biology.DegradeAndFireSynchronyWanted

open Filter Topology Set Function

-- Use dimensionless activator values and firing times for the scalar estimates.
private noncomputable def curve (r v a : ℝ) : ℝ :=
  1 + (a - (r + v * a) - 1) * Real.exp (-(r + v * a))

private lemma curve_deriv (r v a : ℝ) :
    HasDerivAt (curve r v) ((1 + v * ((r + v * a) - a)) * Real.exp (-(r + v * a))) a := by
  have ht := ((hasDerivAt_id a).const_mul v).const_add r
  unfold curve
  convert ((((hasDerivAt_id a).sub ht).sub_const 1).mul ht.neg.exp).const_add 1 using 1
  · funext x
    dsimp
  · dsimp
    ring

-- The exponential times its first Taylor polynomial decreases on the positive ray.
private lemma exp_envelope {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + t) * Real.exp (-t) ≤ (1 + s) * Real.exp (-s) := by
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos t)]
  have h := Real.add_one_le_exp (t - s)
  have h' : 1 + t ≤ (1 + s) * Real.exp (t - s) := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hst),
      mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + s by linarith)]
  simpa [mul_left_comm, mul_assoc, ← Real.exp_add, sub_eq_add_neg, add_comm] using h'

private lemma curve_dist {r v x y : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |curve r v x - curve r v y| ≤ ((1 + r) * Real.exp (-r)) * |x - y| := by
  apply (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (curve_deriv r v a).differentiableAt) _ hy hx
  intro a ha
  change 0 ≤ a at ha
  let t := r + v * a
  have hrt : r ≤ t := le_add_of_nonneg_right (mul_nonneg hv ha)
  have ht : 0 ≤ t := hr.le.trans hrt
  rw [(curve_deriv r v a).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (show |1 + v * (t - a)| ≤ 1 + t from ?_)
    (Real.exp_pos _).le) (exp_envelope hr.le hrt)
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hv ht, show v * a ≤ t by dsimp [t]; linarith]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv') ht, mul_nonneg hv ha]

private lemma curve_nonneg {r v a : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    0 ≤ curve r v a := by
  have h := exp_envelope (s := 0) le_rfl (add_nonneg hr (mul_nonneg hv ha))
  simp only [neg_zero, Real.exp_zero, add_zero, mul_one] at h
  unfold curve
  nlinarith [mul_nonneg ha (Real.exp_pos (-(r + v * a))).le]

private lemma curve_converges {r v a p : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hfix : IsFixedPt (curve r v) p) :
    Tendsto (fun n : ℕ => (curve r v)^[n] a) atTop (𝓝 p) := by
  let q := (1 + r) * Real.exp (-r)
  have hq : 0 ≤ q := mul_nonneg (by linarith) (Real.exp_pos _).le
  have hq' : q < 1 := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos r)]
    simpa [add_comm] using Real.add_one_lt_exp hr.ne'
  have hm : MapsTo (curve r v) (Ici 0) (Ici 0) := fun _ hx => curve_nonneg hr.le hv hx
  have hb (n : ℕ) : |(curve r v)^[n] a - p| ≤ q ^ n * |a - p| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      calc
        _ = |curve r v ((curve r v)^[n] a) - curve r v p| := by rw [hfix.eq]
        _ ≤ q * |(curve r v)^[n] a - p| := curve_dist hr hv hv' (hm.iterate n ha) hp
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hq
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const |a - p|

-- The scalar return map crosses the diagonal between the two prescribed endpoints.
private lemma curve_fixed {r v d l u : ℝ} (hv' : v < 1)
    (hd : 0 ≤ d) (hl : l = 1 - (1 + d) * Real.exp (-d)) (hu : u = r / (1 - v))
    (hstart : d < r + v * l) : ∃ p ∈ Icc l u, IsFixedPt (curve r v) p := by
  have hl₀ : 0 ≤ l := by
    have := exp_envelope (s := 0) le_rfl hd
    simpa [hl] using sub_nonneg.mpr (show (1 + d) * Real.exp (-d) ≤ 1 by simpa using this)
  have hld : l ≤ d := by
    rw [hl]
    nlinarith [Real.add_one_le_exp (-d), mul_nonneg hd (Real.exp_pos (-d)).le]
  have hlu : l ≤ u := by
    rw [hu, le_div_iff₀ (sub_pos.mpr hv')]
    linarith
  have htu : r + v * u = u := by
    have := (eq_div_iff (sub_ne_zero.mpr hv'.ne')).mp hu
    linarith
  apply exists_mem_Icc_isFixedPt
    (fun a _ => (curve_deriv r v a).continuousAt.continuousWithinAt) hlu
  · have := exp_envelope hd hstart.le
    unfold curve
    nlinarith [mul_nonneg hl₀ (Real.exp_pos (-(r + v * l))).le]
  · simp only [curve, htu, sub_self, zero_sub, neg_mul, one_mul]
    linarith [Real.add_one_le_exp (-u)]

private lemma scale_curve (R β ν τ : ℝ) (hβ : 0 < β) :
    Semiconj (fun a : ℝ => β ^ 2 * a) (F1 R β ν τ)
      (curve (β * Rtau R β ν τ) (nutau β ν τ / β)) := by
  intro a
  dsimp [F1, curve]
  have h : β * Rtau R β ν τ + nutau β ν τ / β * (β ^ 2 * a) =
      β * (Rtau R β ν τ + nutau β ν τ * a) := by field_simp
  rw [h, neg_mul]
  field_simp
  ring

private lemma scalar_exists {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hτ : τ ∈ Ico 0 R)
    (hr : 0 < Rtau R β ν τ) (hv : nutau β ν τ < β) : ∃ p, IsF1FixedPoint R β ν τ p := by
  let r := β * Rtau R β ν τ
  let v := nutau β ν τ / β
  let l := β ^ 2 * Alow β τ
  let u := β ^ 2 * Ahigh R β ν τ
  have hb : 0 < β ^ 2 := sq_pos_of_pos hβ
  have hr' : 0 < r := mul_pos hβ hr
  have hv₀ : 0 ≤ v := (div_pos (mul_pos hν (Real.exp_pos _)) hβ).le
  have hv' : v < 1 := (div_lt_one hβ).mpr hv
  have hd := mul_nonneg hβ.le hτ.1
  have hl : l = 1 - (1 + β * τ) * Real.exp (-(β * τ)) := by dsimp [l, Alow]; field_simp
  have hl₀ : 0 ≤ l := by
    rw [hl]
    have := exp_envelope (s := 0) le_rfl hd
    simpa using this
  have hu : u = r / (1 - v) := by
    apply (eq_div_iff (sub_ne_zero.mpr hv'.ne')).mpr
    dsimp [u, r, v, Ahigh]
    field_simp [sub_ne_zero.mpr hv.ne']
  have hrl : r + v * l = β * R := by
    rw [hl, Real.exp_neg]
    dsimp [r, v, Rtau, nutau]
    field_simp
    ring
  obtain ⟨p, hp, hfix⟩ := curve_fixed hv' hd hl hu
    (hrl ▸ mul_lt_mul_of_pos_left hτ.2 hβ : β * τ < r + v * l)
  have hc := scale_curve R β ν τ hβ
  have hcancel : β ^ 2 * (p / β ^ 2) = p := by field_simp
  refine ⟨p / β ^ 2, ⟨(le_div_iff₀ hb).mpr (by simpa [l, mul_comm] using hp.1),
    (div_le_iff₀ hb).mpr (by simpa [u, mul_comm] using hp.2)⟩, ?_, ?_, ?_⟩
  · apply (mul_right_injective₀ hb.ne' : Injective (fun x : ℝ => β ^ 2 * x))
    change β ^ 2 * F1 R β ν τ (p / β ^ 2) = β ^ 2 * (p / β ^ 2)
    calc
      _ = curve r v (β ^ 2 * (p / β ^ 2)) := hc _
      _ = _ := by rw [hcancel]; exact hfix
  · intro a ha
    have h := curve_converges hr' hv₀ hv'.le
      (hl₀.trans (mul_le_mul_of_nonneg_left ha hb.le)) (hl₀.trans hp.1) hfix
    convert h.div_const (β ^ 2) using 1
    funext n
    rw [← hc.iterate_right n a]
    field_simp
  · intro b hB hBfix
    have h := curve_converges hr' hv₀ hv'.le
      (hl₀.trans (mul_le_mul_of_nonneg_left hB hb.le)) (hl₀.trans hp.1) hfix
    have he (n : ℕ) : (curve r v)^[n] (β ^ 2 * b) = β ^ 2 * b := by
      rw [← hc.iterate_right n b, (hBfix.iterate n).eq]
    simp_rw [he] at h
    apply (eq_div_iff hb.ne').mpr
    simpa [mul_comm] using tendsto_nhds_unique tendsto_const_nhds h

-- An affine forcing term gives explicit forward and backward activator flows.
private lemma integral_exp_affine {β : ℝ} (hβ : β ≠ 0) (m k t : ℝ) :
    (∫ s in (0)..t, Real.exp (β * s) * (m + k * s)) =
      Real.exp (β * t) * ((m + k * t) / β - k / β ^ 2) - (m / β - k / β ^ 2) := by
  let P (x : ℝ) := Real.exp (β * x) * ((m + k * x) / β - k / β ^ 2)
  have hd (s : ℝ) : HasDerivAt P (Real.exp (β * s) * (m + k * s)) s := by
    have he := ((hasDerivAt_id s).const_mul β).exp
    have hl := ((((hasDerivAt_id s).const_mul k).const_add m).div_const β).sub_const (k / β ^ 2)
    convert he.mul hl using 1
    · funext x
      dsimp [P]
    · dsimp
      field_simp
      ring
  simpa [P] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => hd x) ((show Continuous (fun x : ℝ => Real.exp (β * x) * (m + k * x)) by
      fun_prop).intervalIntegrable _ _)

private lemma back_formula {β : ℝ} (hβ : β ≠ 0) (m t a : ℝ) :
    flowBack m β t a = (a - m / β - 1 / β ^ 2) * Real.exp (β * t) + (m + t) / β + 1 / β ^ 2 := by
  have hi := integral_exp_affine (neg_ne_zero.mpr hβ) m 1 t
  simp only [one_mul] at hi
  rw [flowBack, hi, neg_mul, Real.exp_neg]
  field_simp
  ring

private lemma fwd_formula {β t : ℝ} (hβ : β ≠ 0) (ht : 0 ≤ t) {m : ℝ → ℝ} {c : ℝ}
    (hm : ∀ s ∈ Ioo 0 t, m s = c - s) (a : ℝ) :
    flowFwd m β t a = (a - c / β - 1 / β ^ 2) * Real.exp (-β * t) + (c - t) / β + 1 / β ^ 2 := by
  have hi := integral_exp_affine hβ c (-1) t
  have hc := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume) ht
    (f := fun s => Real.exp (β * s) * m s) (g := fun s => Real.exp (β * s) * (c + -1 * s))
    (fun s hs => by simp only [hm s hs, neg_one_mul, sub_eq_add_neg])
  rw [flowFwd, hc, hi]
  simp only [neg_mul, Real.exp_neg]
  field_simp
  ring

private lemma reset_spec {R β ν τ a : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (h : ∃ r, ∀ i, r i = R + ν * actVal β n x a r (x i - τ)) (i : Fin (n + 2)) :
    chosenResets R β ν τ n x a i =
      R + ν * actVal β n x a (chosenResets R β ν τ n x a) (x i - τ) := by
  classical
  simpa only [chosenResets, dite_eq_left h] using Classical.choose_spec h i

private lemma before_resets {R β ν τ a : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : ∀ i, x i ≤ τ) (i : Fin (n + 2)) :
    chosenResets R β ν τ n x a i =
      R + ν * flowBack ((∑ j, x j) / ((n : ℝ) + 2)) β (τ - x i) a := by
  have h (r : Fin (n + 2) → ℝ) (j : Fin (n + 2)) : actVal β n x a r (x j - τ) =
      flowBack ((∑ k, x k) / ((n : ℝ) + 2)) β (τ - x j) a := by
    simp [actVal, sub_nonpos.mpr (hx j)]
  rw [reset_spec ⟨_, fun j => (congrArg (fun y => R + ν * y) (h _ j)).symm⟩ i, h]

private lemma sync_reset {R β ν τ a : ℝ} (hβ : β ≠ 0) :
    R + ν * flowBack 0 β τ a = Rtau R β ν τ + nutau β ν τ * a := by
  rw [back_formula hβ]
  unfold Rtau nutau
  field_simp
  ring

private lemma return_sync {R β ν τ a : ℝ} (hβ : β ≠ 0) (hτ : 0 ≤ τ)
    (ht : 0 ≤ Rtau R β ν τ + nutau β ν τ * a) (n : ℕ) :
    returnMap R β ν τ n (syncFP n a) = syncFP n (F1 R β ν τ a) := by
  let t := Rtau R β ν τ + nutau β ν τ * a
  let z : Fin (n + 2) → ℝ := fun _ => 0
  have hr (i) : chosenResets R β ν τ n z a i = t := by
    rw [before_resets (fun _ => hτ)]
    simpa [z] using sync_reset (R := R) (ν := ν) (τ := τ) (a := a) hβ
  have hm (s) (hs : s ∈ Ioo 0 t) : meanTraj n z (chosenResets R β ν τ n z a) s = t - s := by
    simp [meanTraj, z, hr, hs.1, Nat.cast_add]
    field_simp
    ring
  have htime : R + ν * actVal β n z a (chosenResets R β ν τ n z a) (-τ) = t := by
    simpa [actVal, neg_nonpos.mpr hτ, z] using sync_reset (R := R) (ν := ν) (τ := τ) (a := a) hβ
  apply Prod.ext
  · funext i
    simp [returnMap, syncFP]
  · change flowFwd (meanTraj n z (chosenResets R β ν τ n z a)) β
      (R + ν * actVal β n z a (chosenResets R β ν τ n z a) (-τ)) a = F1 R β ν τ a
    rw [htime, fwd_formula hβ ht hm]
    dsimp [t, F1]
    ring

-- The zero-delay fixed point lies below half the firing period in normalized units.
private lemma exp_half_period {t : ℝ} (ht : 0 < t) : 0 < (t - 2) * Real.exp t + t + 2 := by
  let H (x : ℝ) := (x - 2) * Real.exp x + x + 2
  have hd (x : ℝ) : HasDerivAt H ((x - 1) * Real.exp x + 1) x := by
    convert (((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2) using 1
    · funext y
      dsimp [H]
    · dsimp
      ring
  have hmono : StrictMonoOn H (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (by
      intro x hx
      rw [interior_Ici] at hx
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr (mem_Ioi.mp hx).ne')
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at h
      rw [(hd x).deriv]
      linarith)
  simpa [H] using hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht

private lemma zero_transverse_sign {R β ν p : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hp : IsF1FixedPoint R β ν 0 p) : β * p < (R + ν * p) / 2 := by
  have hp₀ : 0 ≤ p := by simpa [Alow] using hp.1.1
  let t := β * (R + ν * p)
  let z := β ^ 2 * p
  have ht : 0 < t := mul_pos hβ (add_pos_of_pos_of_nonneg hR (mul_nonneg hν.le hp₀))
  have hsc := scale_curve R β ν 0 hβ p
  rw [hp.2.1.eq] at hsc
  have htime : β * Rtau R β ν 0 + nutau β ν 0 / β * z = t := by
    simp [z, t, Rtau, nutau]
    field_simp
  change z = 1 + (z - _ - 1) * Real.exp (-_) at hsc
  rw [htime, Real.exp_neg, ← div_eq_mul_inv] at hsc
  field_simp at hsc
  have he := Real.one_lt_exp_iff.mpr ht
  have hz : 2 * z < t := by
    by_contra! hn
    nlinarith [exp_half_period ht, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr he.le)]
  dsimp [t, z] at hz
  nlinarith [show 0 < β by exact hβ, (mul_lt_mul_iff_right₀ hβ).mp
    (show β * (2 * (β * p)) < β * (R + ν * p) by nlinarith)]

-- In the two-cluster perturbation only coordinate zero fires late.
private def late (n : ℕ) (u : ℝ) (i : Fin (n + 2)) : ℝ := if i = 0 then u else 0

private noncomputable def earlyMean (n : ℕ) (u T : ℝ) : ℝ :=
  (u + ((n : ℝ) + 1) * T) / ((n : ℝ) + 2)

private lemma late_mean {n : ℕ} {r : Fin (n + 2) → ℝ} {u T s : ℝ}
    (hs : s ∈ Ioo 0 u) (hr : ∀ i ≠ 0, r i = T) :
    meanTraj n (late n u) r s = earlyMean n u T - s := by
  classical
  have hf : Finset.univ.filter (fun j => late n u j < s) = Finset.univ.erase 0 := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    by_cases hj : j = 0 <;> simp [late, hj, hs.1, hs.2.not_gt]
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)), r j =
      ∑ _j ∈ Finset.univ.erase (0 : Fin (n + 2)), T :=
    Finset.sum_congr rfl (fun j hj => hr _ (Finset.ne_of_mem_erase hj))
  rw [meanTraj, hf, hsum]
  simp [earlyMean, late, Finset.card_erase_of_mem, Nat.cast_add]
  ring

private lemma advance_late {n : ℕ} {β R ν u a : ℝ} (hβ : β ≠ 0) (hu : 0 < u) :
    (returnMap R β ν 0 n (late n u, a)).1 = late n (u + ν *
      ((a - earlyMean n u (R + ν * a) / β - 1 / β ^ 2) * Real.exp (-β * u) +
        (earlyMean n u (R + ν * a) - u) / β + 1 / β ^ 2 - a)) := by
  let x := late n u
  let T := R + ν * a
  let c := earlyMean n u T
  let b := (a - c / β - 1 / β ^ 2) * Real.exp (-β * u) + (c - u) / β + 1 / β ^ 2
  have hzero (r : Fin (n + 2) → ℝ) : actVal β n x a r 0 = a := by simp [actVal, flowBack]
  have hl (r : Fin (n + 2) → ℝ) (hr : ∀ i ≠ 0, r i = T) : actVal β n x a r u = b := by
    rw [actVal, ite_eq_right hu.not_ge]
    exact fwd_formula hβ hu.le (fun _ hs => late_mean hs hr) a
  let r (i : Fin (n + 2)) := if i = 0 then R + ν * b else T
  have hrest (i) (hi : i ≠ 0) : r i = T := ite_eq_right hi
  have hw : ∃ r, ∀ i, r i = R + ν * actVal β n x a r (x i - 0) := by
    refine ⟨r, fun i => ?_⟩
    by_cases hi : i = 0
    · simpa [r, x, late, hi] using congrArg (fun y => R + ν * y) (hl r hrest).symm
    · simpa [r, x, late, hi, T] using congrArg (fun y => R + ν * y) (hzero r).symm
  let chosen := chosenResets R β ν 0 n x a
  have hchosen (i) (hi : i ≠ 0) : chosen i = T := by
    have hx : x i = 0 := ite_eq_right hi
    simpa [hx, hzero, T, chosen] using reset_spec hw i
  funext i
  change (if i = Fin.last (n + 1) then 0 else x i + ν *
    (actVal β n x a chosen (x i - 0) - actVal β n x a chosen (-0))) = late n (u + ν * (b - a)) i
  by_cases hi : i = 0
  · subst i
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp
    simp only [ite_eq_right hne, sub_zero, neg_zero, hzero, show x 0 = u by simp [x, late],
      hl chosen hchosen, late, ite_true]
  · simp [show x i = 0 from ite_eq_right hi, late, hi, hzero]

-- The late coordinate grows by a factor strictly greater than one near synchrony.
private lemma late_growth {R β ν p : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hp : IsF1FixedPoint R β ν 0 p) (n : ℕ) :
    ∃ q > 1, ∃ ε > 0, ∀ u a : ℝ, 0 < u → dist (u, a) (0, p) < ε →
      ∃ w, q * u ≤ w ∧ (returnMap R β ν 0 n (late n u, a)).1 = late n w := by
  let C (s : ℝ × ℝ) := earlyMean n s.1 (R + ν * s.2) / β + 1 / β ^ 2 - s.2
  let g (s : ℝ × ℝ) := β * C s * Real.exp (-β * s.1) - 1 / β
  have hp₀ : 0 ≤ p := by simpa [Alow] using hp.1.1
  have hT : 0 ≤ R + ν * p := add_nonneg hR.le (mul_nonneg hν.le hp₀)
  have hm : (R + ν * p) / 2 ≤ earlyMean n 0 (R + ν * p) := by
    unfold earlyMean
    rw [le_div_iff₀ (show 0 < (n : ℝ) + 2 by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT]
  have hg : 0 < g (0, p) := by
    have hs := (zero_transverse_sign hR hβ hν hp).trans_le hm
    simp [g, C]
    field_simp at hs ⊢
    nlinarith [mul_pos hβ (sub_pos.mpr hs)]
  let L := g (0, p) / 2
  have hL : 0 < L := half_pos hg
  have hgcont : Continuous g := by unfold g C earlyMean; fun_prop
  have hnear : ∀ᶠ s in 𝓝 (0, p), L < g s :=
    hgcont.continuousAt (Ioi_mem_nhds (half_lt_self hg))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨1 + ν * L, by nlinarith [mul_pos hν hL], ε, hε, ?_⟩
  intro u a hu hdist
  let c := earlyMean n u (R + ν * a)
  let b := (a - c / β - 1 / β ^ 2) * Real.exp (-β * u) + (c - u) / β + 1 / β ^ 2
  refine ⟨u + ν * (b - a), ?_, advance_late hβ.ne' hu⟩
  have hd := he hdist
  change L < β * C (u, a) * Real.exp (-β * u) - 1 / β at hd
  have hC : 0 ≤ C (u, a) := by
    by_contra! hc
    linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ hc) (Real.exp_pos (-β * u)),
      one_div_pos.mpr hβ]
  have hpair := Real.add_one_le_exp (β * u)
  have hexp : (β * u + 1) * Real.exp (-β * u) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hpair
  have hb : b - a = C (u, a) * (1 - Real.exp (-β * u)) - u / β := by dsimp [b, c, C]; ring
  rw [hb]
  have hba : L * u ≤ C (u, a) * (1 - Real.exp (-β * u)) - u / β := by
    have h₁ := mul_le_mul_of_nonneg_left hexp hC
    have h₂ := (mul_lt_mul_of_pos_right hd hu).le
    simp only [div_eq_mul_inv, one_mul] at h₂ ⊢
    linarith only [h₁, h₂]
  nlinarith [mul_le_mul_of_nonneg_left hba hν.le]

private lemma zero_section {R β ν p u : ℝ} (hu : 0 ≤ u) (hR : u < R)
    (hp : IsF1FixedPoint R β ν 0 p) (n : ℕ) : (late n u, p) ∈ sectionSet R β ν 0 n := by
  have hp₀ : 0 ≤ p := by simpa [Alow] using hp.1.1
  have hp₁ : p ≤ Amax R β ν := by simpa [Ahigh, Amax, Rtau, nutau] using hp.1.2
  refine ⟨by simp [late], fun i => ?_, hp₀, by simpa using hp₀, ?_⟩
  · by_cases h : i = 0 <;> simp [late, h, hu, hR, hu.trans_lt hR]
  · intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    simpa [flowBack] using And.intro hp₀ hp₁

private lemma late_dist {u a p ε : ℝ} {n : ℕ} (hε : 0 < ε) :
    dist (late n u, a) (syncFP n p) < ε ↔ dist (u, a) (0, p) < ε := by
  simp only [syncFP, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]
  constructor
  · rintro ⟨h, ha⟩
    exact ⟨by simpa [late] using h 0, ha⟩
  · rintro ⟨hu, ha⟩
    refine ⟨fun i => ?_, ha⟩
    by_cases hi : i = 0
    · simpa [late, hi] using hu
    · simp [late, hi, hε]

private lemma zero_unstable {R β ν p : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hp : IsF1FixedPoint R β ν 0 p) (n : ℕ) :
    ¬ IsLyapunovStable (returnMap R β ν 0 n) (syncFP n p) (sectionSet R β ν 0 n) := by
  obtain ⟨q, hq, ε, hε, grow⟩ := late_growth hR hβ hν hp n
  intro stable
  obtain ⟨δ, hδ, hstay⟩ := stable ε hε
  obtain ⟨u, hu, hud⟩ := exists_between (lt_min hδ hR)
  let f := returnMap R β ν 0 n
  let y := (late n u, p)
  have stay (k : ℕ) : dist (f^[k] y) (syncFP n p) < ε := (hstay y
    (zero_section hu.le (hud.trans_le (min_le_right _ _)) hp n) ((late_dist hδ).mpr
      (by simp [Prod.dist_eq, abs_of_pos hu, hud.trans_le (min_le_left _ _), hδ])) k).2
  have lower (k : ℕ) : ∃ w, q ^ k * u ≤ w ∧ (f^[k] y).1 = late n w := by
    induction k with
    | zero => exact ⟨u, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw, hx⟩ := ih
      have hpair : f^[k] y = (late n w, (f^[k] y).2) := Prod.ext hx rfl
      obtain ⟨w', hw', hx'⟩ := grow w (f^[k] y).2
        ((mul_pos (pow_pos (zero_lt_one.trans hq) _) hu).trans_le hw)
        ((late_dist hε).mp (hpair ▸ stay k))
      refine ⟨w', ?_, ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hq.le)).trans hw'
      · rw [iterate_succ_apply', hpair]
        exact hx'
  have unbounded := (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hu
  obtain ⟨k, hk⟩ := (unbounded.eventually_ge_atTop ε).exists
  obtain ⟨w, hw, hx⟩ := lower k
  have hpair : f^[k] y = (late n w, (f^[k] y).2) := Prod.ext hx rfl
  have hsmall := (late_dist hε).mp (hpair ▸ stay k)
  have hw' := (max_lt_iff.mp (show max (dist w 0) (dist (f^[k] y).2 p) < ε from hsmall)).1
  simp only [Real.dist_eq, sub_zero] at hw'
  exact (not_lt_of_ge (hk.trans hw)) ((le_abs_self w).trans_lt hw')

private lemma f1_dist {R β ν τ a b : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hr : 0 < Rtau R β ν τ) (hv : nutau β ν τ < β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |F1 R β ν τ a - F1 R β ν τ b| ≤
      ((1 + β * Rtau R β ν τ) * Real.exp (-(β * Rtau R β ν τ))) * |a - b| := by
  have hc (x) : β ^ 2 * F1 R β ν τ x = curve (β * Rtau R β ν τ)
      (nutau β ν τ / β) (β ^ 2 * x) := scale_curve R β ν τ hβ x
  have h := curve_dist (v := nutau β ν τ / β) (mul_pos hβ hr)
    (div_nonneg (mul_pos hν (Real.exp_pos _)).le hβ.le)
    ((div_lt_one hβ).mpr hv).le (mul_nonneg (sq_nonneg β) ha) (mul_nonneg (sq_nonneg β) hb)
  rw [← hc a, ← hc b] at h
  simp only [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg β)] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ)).mp (by linarith only [h])

private noncomputable def backSlope (β m t a : ℝ) : ℝ :=
  β * (a - m / β - 1 / β ^ 2) * Real.exp (β * t) + 1 / β

private lemma back_deriv {β : ℝ} (hβ : β ≠ 0) (m a t : ℝ) :
    HasDerivAt (fun s => flowBack m β s a) (backSlope β m t a) t := by
  simp_rw [back_formula hβ]
  have he := (((hasDerivAt_id t).const_mul β).exp).const_mul (a - m / β - 1 / β ^ 2)
  have hl := ((hasDerivAt_id t).const_add m).div_const β
  convert (he.add hl).add_const (1 / β ^ 2) using 1
  · rfl
  · dsimp [backSlope]
    ring

private lemma zero_interior {R β ν p : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hv : ν < β) (ho : ν < β / (1 + β * R)) (hp : IsF1FixedPoint R β ν 0 p) :
    0 < p ∧ p < Amax R β ν ∧ 0 < 1 - ν * (β * p) := by
  have hp₀ : 0 ≤ p := by simpa [Alow] using hp.1.1
  have hp' : 0 < p := by
    apply hp₀.lt_of_ne
    rintro rfl
    have h := scale_curve R β ν 0 hβ 0
    rw [hp.2.1.eq] at h
    simp [curve, Rtau, nutau, Real.exp_neg] at h
    field_simp at h
    linarith [Real.add_one_lt_exp (mul_pos hβ hR).ne']
  have hs := zero_transverse_sign hR hβ hν hp
  have hpmax : p < Amax R β ν := (lt_div_iff₀ (sub_pos.mpr hv)).mpr (by nlinarith)
  have hνR := (lt_div_iff₀ (show 0 < 1 + β * R by positivity)).mp ho
  refine ⟨hp', hpmax, ?_⟩
  have hK : ν * β * Amax R β ν < 1 := by
    unfold Amax
    rw [← mul_div_assoc, div_lt_one (sub_pos.mpr hv)]
    linarith
  nlinarith [mul_lt_mul_of_pos_left hpmax (mul_pos hν hβ)]

-- Choose bounds on the backward history and its slope before choosing the population size.
private lemma history_box {R β ν p : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hp : 0 < p)
    (hpmax : p < Amax R β ν) (hprod : 0 < 1 - ν * (β * p)) :
    ∃ η > 0, ∃ q ∈ Ioo (0 : ℝ) 1, ∀ m t a : ℝ, |m| < η → |t| < η → |a - p| < η →
      flowBack m β t a ∈ Ioo 0 (Amax R β ν) ∧ 1 - ν * backSlope β m t a ∈ Ioo 0 q := by
  let q := 1 - ν * (β * p) / 2
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [q]; linarith, by dsimp [q]; nlinarith [mul_pos hν (mul_pos hβ hp)]⟩
  let B (s : ℝ × ℝ × ℝ) := flowBack s.1 β s.2.1 s.2.2
  let G (s : ℝ × ℝ × ℝ) := 1 - ν * backSlope β s.1 s.2.1 s.2.2
  have hb : Continuous B := by simp only [B, back_formula hβ.ne']; fun_prop
  have hg : Continuous G := by unfold G backSlope; fun_prop
  have hb0 : B (0, 0, p) = p := by simp [B, flowBack]
  have hg0 : G (0, 0, p) = 1 - ν * (β * p) := by
    dsimp [G, backSlope]
    simp only [mul_zero, Real.exp_zero, zero_div, sub_zero, mul_one]
    field_simp
    ring
  have hbn : ∀ᶠ s in 𝓝 (0, 0, p), B s ∈ Ioo 0 (Amax R β ν) :=
    hb.continuousAt (Ioo_mem_nhds (by rw [hb0]; exact hp) (by rw [hb0]; exact hpmax))
  have hgn : ∀ᶠ s in 𝓝 (0, 0, p), G s ∈ Ioo 0 q :=
    hg.continuousAt (Ioo_mem_nhds (hg0 ▸ hprod) (by
      rw [hg0]
      dsimp [q]
      nlinarith [mul_pos hν (mul_pos hβ hp)]))
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.mp (hbn.and hgn)
  exact ⟨η, hη, q, hq, fun m t a hm ht ha => @H (m, t, a) (by
    simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hm (And.intro ht ha))⟩

-- A common strict contraction bound controls the displacement of the scalar fixed point.
private lemma nearby_scalar {R β ν p : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hv : ν < β) (hfix : IsF1FixedPoint R β ν 0 p) {η : ℝ} (hη : 0 < η) :
    ∃ τ0 > 0, τ0 ≤ R ∧ τ0 ≤ η ∧ ∀ τ ∈ Ioo 0 τ0,
      0 < Rtau R β ν τ ∧ nutau β ν τ < β ∧ ∃ a, IsF1FixedPoint R β ν τ a ∧ |a - p| < η := by
  let r := β * R / 2
  let q := (1 + r) * Real.exp (-r)
  have hr : 0 < r := half_pos (mul_pos hβ hR)
  have hq : q < 1 := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    simpa [add_comm] using Real.add_one_lt_exp hr.ne'
  have hrt : Continuous (fun τ => β * Rtau R β ν τ) := by unfold Rtau; fun_prop
  have hvt : Continuous (nutau β ν) := by unfold nutau; fun_prop
  have hft : Continuous (fun τ => |F1 R β ν τ p - p|) := by unfold F1 Rtau nutau; fun_prop
  have hn₁ : ∀ᶠ τ in 𝓝 0, r < β * Rtau R β ν τ :=
    hrt.continuousAt (Ioi_mem_nhds (by simpa [r, Rtau] using half_lt_self (mul_pos hβ hR)))
  have hn₂ : ∀ᶠ τ in 𝓝 0, nutau β ν τ < β :=
    hvt.continuousAt (Iio_mem_nhds (by simpa [nutau] using hv))
  have hn₃ : ∀ᶠ τ in 𝓝 0, |F1 R β ν τ p - p| < (1 - q) * η :=
    hft.continuousAt (Iio_mem_nhds (by simpa [hfix.2.1.eq] using mul_pos (sub_pos.mpr hq) hη))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (hn₁.and (hn₂.and hn₃))
  refine ⟨min δ (min R η), lt_min hδ (lt_min hR hη), (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro τ hτ
  have hd := lt_min_iff.mp hτ.2
  obtain ⟨hrτ, hvτ, herr⟩ := @H τ (by simpa [Real.dist_eq, abs_of_pos hτ.1] using hd.1)
  have hrτ' : 0 < Rtau R β ν τ := pos_of_mul_pos_right (hr.trans hrτ) hβ.le
  obtain ⟨a, ha⟩ := scalar_exists hβ hν ⟨hτ.1.le, (lt_min_iff.mp hd.2).1⟩ hrτ' hvτ
  have hp₀ : 0 ≤ p := by simpa [Alow] using hfix.1.1
  have hlow : 0 ≤ Alow β τ := by
    have he := exp_envelope (s := 0) le_rfl (mul_nonneg hβ.le hτ.1.le)
    have h : (1 + β * τ) * Real.exp (-(β * τ)) ≤ 1 := by simpa using he
    simpa [Alow, neg_mul] using div_nonneg (sub_nonneg.mpr h) (sq_nonneg β)
  have hd' := f1_dist hβ hν hrτ' hvτ (hlow.trans ha.1.1) hp₀
  rw [ha.2.1.eq] at hd'
  have hc := hd'.trans (mul_le_mul_of_nonneg_right (exp_envelope hr.le hrτ.le) (abs_nonneg _))
  have htri := abs_sub_le a (F1 R β ν τ p) p
  refine ⟨hrτ', hvτ, a, ha, ?_⟩
  by_contra! hh
  change _ ≤ q * |a - p| at hc
  nlinarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq.le)]

open MeasureTheory

private noncomputable def meanX {n : ℕ} (x : Fin (n + 2) → ℝ) := (∑ i, x i) / ((n : ℝ) + 2)

private lemma meanX_bound {n : ℕ} (x : Fin (n + 2) → ℝ) : |meanX x| ≤ ‖x‖ := by
  rw [meanX, abs_div, abs_of_pos (show 0 < (n : ℝ) + 2 by positivity),
    div_le_iff₀ (show 0 < (n : ℝ) + 2 by positivity)]
  refine (Finset.abs_sum_le_sum_abs x _).trans ?_
  simpa [Real.norm_eq_abs, nsmul_eq_mul, mul_comm, Nat.cast_add] using Pi.sum_norm_apply_le_norm x

-- Each reset contributes only after its firing time.
private lemma step_integral {β t x : ℝ} (hβ : β ≠ 0) (hx : x ∈ Icc 0 t) (k : ℝ) :
    let g := (Ioi x).indicator (fun s => Real.exp (β * s) * k)
    IntervalIntegrable g volume 0 t ∧
      (∫ s in (0)..t, g s) = (Real.exp (β * t) - Real.exp (β * x)) * k / β := by
  have hc : Continuous (fun s : ℝ => Real.exp (β * s) * k) := by fun_prop
  have he : Ioi x ∩ Ioc 0 t = Ioc x t := by rw [inter_comm, Ioc_inter_Ioi, sup_eq_right.mpr hx.1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hx.1.trans hx.2),
      integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet, he]
    exact (hc.intervalIntegrable x t).1
  · rw [intervalIntegral.integral_of_le (hx.1.trans hx.2), integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, he, ← intervalIntegral.integral_of_le hx.2]
    have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (β * s) * k / β) (Real.exp (β * s) * k) s := by
      convert ((((hasDerivAt_id s).const_mul β).exp.mul_const k).div_const β) using 1
      · rfl
      · field_simp
        simp [mul_comm]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable x t)]
    ring

-- Smooth extension of the activator update from the positive-delay return section.
private noncomputable def smoothAct {n : ℕ} (R β ν τ : ℝ) (y : (Fin (n + 2) → ℝ) × ℝ) :=
  let m := meanX y.1
  let t := R + ν * flowBack m β τ y.2
  let r (i) := R + ν * flowBack m β (τ - y.1 i) y.2
  (y.2 + (Real.exp (β * t) * ((m - t) / β + 1 / β ^ 2) - (m / β + 1 / β ^ 2)) +
    ∑ i, (Real.exp (β * t) - Real.exp (β * y.1 i)) * (r i / ((n : ℝ) + 2)) / β) * Real.exp (-β * t)

private lemma smoothAct_eq {n : ℕ} {R β ν τ : ℝ} (hβ : β ≠ 0) (hτ : 0 ≤ τ)
    (x : Fin (n + 2) → ℝ) (a : ℝ) (hx : ∀ i, x i ∈ Icc 0 τ)
    (ht : τ ≤ R + ν * flowBack (meanX x) β τ a) :
    (returnMap R β ν τ n (x, a)).2 = smoothAct R β ν τ (x, a) := by
  let m := meanX x
  let t := R + ν * flowBack m β τ a
  let r := chosenResets R β ν τ n x a
  let g (i : Fin (n + 2)) :=
    (Ioi (x i)).indicator (fun s => Real.exp (β * s) * (r i / ((n : ℝ) + 2)))
  have hs (i) := step_integral hβ (show x i ∈ Icc 0 t from ⟨(hx i).1, (hx i).2.trans ht⟩)
    (r i / ((n : ℝ) + 2))
  have htime : R + ν * actVal β n x a r (-τ) = t := by simp [actVal, neg_nonpos.mpr hτ, t, m, meanX]
  have hsplit (s) : Real.exp (β * s) * meanTraj n x r s =
      Real.exp (β * s) * (m - s) + ∑ i, g i s := by
    classical
    simp only [meanTraj, Finset.sum_filter, m, meanX, mul_add, Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : x i < s <;> simp [g, mem_Ioi, h]
  change (a + ∫ s in (0)..(R + ν * actVal β n x a r (-τ)), Real.exp (β * s) * meanTraj n x r s) *
    Real.exp (-β * (R + ν * actVal β n x a r (-τ))) = _
  rw [htime]
  simp_rw [hsplit]
  have hc : Continuous (fun s : ℝ => Real.exp (β * s) * (m - s)) := by fun_prop
  have hg (i) (_ : i ∈ Finset.univ) : IntervalIntegrable (g i) volume 0 t := (hs i).1
  have hgs : IntervalIntegrable (fun s => ∑ i, g i s) volume 0 t := by
    convert IntervalIntegrable.sum _ hg using 1
    funext s
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) hgs,
    intervalIntegral.integral_finsetSum hg]
  have haff := integral_exp_affine hβ m (-1) t
  simp only [neg_one_mul, ← sub_eq_add_neg, neg_div, sub_neg_eq_add] at haff
  simp only [haff, show ∀ i, (∫ s in (0)..t, g i s) = _ from fun i => (hs i).2]
  simp only [smoothAct, r, before_resets (fun i => (hx i).2), t, m, meanX]
  ring

private lemma stable_of_decay {S : Type*} [MetricSpace S] {F : S → S} {p : S} {D : Set S}
    {E : S → ℝ} {cone : S → Prop} {K Q d : ℝ} (hK : 0 < K) (hQ : Q ∈ Ico 0 1) (hd : 0 < d)
    (hl : ∀ y, dist y p ≤ E y) (hu : ∀ y, E y ≤ K * dist y p)
    (hic : ∀ y ∈ D, cone y) (step : ∀ y, cone y → E y < d →
      y ∈ D ∧ cone (F y) ∧ E (F y) ≤ Q * E y) : IsLocallyAsymptoticallyStable F p D := by
  have run {y : S} (hy : y ∈ D) (he : E y < d) (k : ℕ) :
      F^[k] y ∈ D ∧ E (F^[k] y) ≤ Q ^ k * E y := by
    have hs (j : ℕ) : cone (F^[j] y) ∧ E (F^[j] y) < d ∧ E (F^[j] y) ≤ Q ^ j * E y := by
      induction j with
      | zero => exact ⟨hic y hy, he, by simp⟩
      | succ j ih =>
        obtain ⟨_, hc, h⟩ := step _ ih.1 ih.2.1
        rw [iterate_succ_apply', pow_succ', mul_assoc]
        refine ⟨hc, h.trans_lt (?_ : Q * E (F^[j] y) < d),
          h.trans (mul_le_mul_of_nonneg_left ih.2.2 hQ.1)⟩
        exact (mul_le_of_le_one_left (dist_nonneg.trans (hl _)) hQ.2.le).trans_lt ih.2.1
    exact ⟨(step _ (hs k).1 (hs k).2.1).1, (hs k).2.2⟩
  constructor
  · intro ε hε
    refine ⟨min ε d / K, div_pos (lt_min hε hd) hK, ?_⟩
    intro y hy hdist k
    have h : E y < min ε d :=
      (hu y).trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hK).mp hdist)
    obtain ⟨hk, hb⟩ := run hy (h.trans_le (min_le_right _ _)) k
    exact ⟨hk, (hl _).trans_lt ((hb.trans (mul_le_of_le_one_left (dist_nonneg.trans (hl y))
      (pow_le_one₀ hQ.1 hQ.2.le))).trans_lt (h.trans_le (min_le_left _ _)))⟩
  · refine ⟨d / K, div_pos hd hK, ?_⟩
    intro y hy hdist
    have he : E y < d := (hu y).trans_lt (by simpa [mul_comm] using (lt_div_iff₀ hK).mp hdist)
    refine ⟨fun k => (run hy he k).1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    apply squeeze_zero (fun _ => dist_nonneg) (fun k => (hl _).trans (run hy he k).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.1 hQ.2).mul_const (E y)

private def cone {n : ℕ} (y : (Fin (n + 2) → ℝ) × ℝ) :=
  y.1 (Fin.last (n + 1)) = 0 ∧ ∀ i, 0 ≤ y.1 i

private lemma sync_dist {n : ℕ} (y : (Fin (n + 2) → ℝ) × ℝ) (a : ℝ) :
    dist y (syncFP n a) = max ‖y.1‖ |y.2 - a| := by
  change max (dist y.1 0) (dist y.2 a) = _
  rw [dist_zero_right, Real.dist_eq]

-- Weight the repressor norm to absorb its contribution to the activator error.
private lemma population_decay {n : ℕ} {R β ν τ a q c M d : ℝ}
    (hq : q ∈ Ico 0 1) (hc : c ∈ Ico 0 1) (hM : 0 ≤ M) (hd : 0 < d)
    (localStep : ∀ y, cone y → dist y (syncFP n a) < d →
      let z := returnMap R β ν τ n y
      y ∈ sectionSet R β ν τ n ∧ cone z ∧ ‖z.1‖ ≤ q * ‖y.1‖ ∧
        |z.2 - a| ≤ M * ‖y.1‖ + c * |y.2 - a|) :
    IsLocallyAsymptoticallyStable (returnMap R β ν τ n) (syncFP n a) (sectionSet R β ν τ n) := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_between (max_lt hq.2 hc.2)
  obtain ⟨hqQ, hcQ⟩ := max_lt_iff.mp hQ
  let K := 1 + M / (Q - q)
  have hK : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hM (sub_pos.mpr hqQ).le)
  have hKM : K * q + M ≤ Q * K := by
    have h : M / (Q - q) * (Q - q) = M := div_mul_cancel₀ M (sub_ne_zero.mpr hqQ.ne')
    dsimp [K]; linarith
  let E (y : (Fin (n + 2) → ℝ) × ℝ) := K * ‖y.1‖ + |y.2 - a|
  have hl (y) : dist y (syncFP n a) ≤ E y := by
    rw [sync_dist]; apply max_le <;> dsimp [E]
    · nlinarith [abs_nonneg (y.2 - a), mul_le_mul_of_nonneg_right hK (norm_nonneg y.1)]
    · nlinarith [mul_nonneg (zero_le_one.trans hK) (norm_nonneg y.1)]
  apply stable_of_decay (cone := cone) (K := K + 1) (Q := Q) (d := d) (by linarith)
    ⟨hq.1.trans hqQ.le, hQ'⟩ hd hl
  · intro y
    rw [sync_dist]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hK))
      (le_max_right _ _)).trans_eq (by ring)
  · intro y hy
    exact ⟨hy.1, fun i => (hy.2.1 i).1⟩
  · intro y hcone he
    obtain ⟨hy, hz, hzx, hza⟩ := localStep y hcone ((hl y).trans_lt he)
    refine ⟨hy, hz, ?_⟩
    dsimp [E]
    linarith only [mul_le_mul_of_nonneg_left hzx (zero_le_one.trans hK), hza,
      mul_le_mul_of_nonneg_right hKM (norm_nonneg y.1),
      mul_le_mul_of_nonneg_right hcQ.le (abs_nonneg (y.2 - a))]

private lemma section_of_history {n : ℕ} {R β ν τ a : ℝ} {x : Fin (n + 2) → ℝ} (hτ : 0 ≤ τ)
    (hc : cone (x, a)) (hx : ∀ i, x i < R - τ)
    (hh : ∀ s ∈ Icc 0 τ, flowBack (meanX x) β s a ∈ Ioo 0 (Amax R β ν)) :
    (x, a) ∈ sectionSet R β ν τ n := by
  have ha := (hh 0 ⟨le_rfl, hτ⟩).1.le
  simp only [flowBack, intervalIntegral.integral_same, sub_zero, mul_zero,
    Real.exp_zero, mul_one] at ha
  refine ⟨hc.1, fun i => ⟨hc.2 i, hx i⟩, ha, ?_, fun s hs => Ioo_subset_Icc_self (hh s hs)⟩
  have hb := (hh τ ⟨hτ, le_rfl⟩).1
  exact (sub_pos.mp (pos_of_mul_pos_left hb (Real.exp_pos _).le)).le

-- The mean value theorem bounds each repressor by the same contraction factor.
private lemma transverse_step {n : ℕ} {R β ν τ q a : ℝ} (hβ : β ≠ 0) (hτ : 0 ≤ τ)
    {x : Fin (n + 2) → ℝ} (hx : ∀ i, x i ∈ Icc 0 τ) (hq : 0 ≤ q)
    (hder : ∀ t ∈ Icc 0 τ, 1 - ν * backSlope β (meanX x) t a ∈ Ioo 0 q) :
    let z := returnMap R β ν τ n (x, a)
    cone z ∧ ‖z.1‖ ≤ q * ‖x‖ := by
  let m := meanX x
  let f (s : ℝ) := s + ν * (flowBack m β (τ - s) a - flowBack m β τ a)
  have hd (s : ℝ) : HasDerivAt f (1 - ν * backSlope β m (τ - s) a) s := by
    have hc := (back_deriv hβ m a (τ - s)).comp s ((hasDerivAt_id s).const_sub τ)
    convert (hasDerivAt_id s).add ((hc.sub_const (flowBack m β τ a)).const_mul ν) using 1
    · rfl
    · ring
  have hf0 : f 0 = 0 := by simp [f]
  have bound (i) : f (x i) ∈ Icc 0 (q * x i) := by
    rcases (hx i).1.eq_or_lt with he | hi
    · simp [← he, hf0]
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f _ hi
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
    rw [hf0, sub_zero, sub_zero, eq_div_iff hi.ne'] at he
    have hh := hder (τ - s) ⟨by linarith [(hx i).2, hs.2], by linarith [hs.1]⟩
    rw [← he]
    exact ⟨mul_nonneg hh.1.le hi.le, mul_le_mul_of_nonneg_right hh.2.le hi.le⟩
  let z := returnMap R β ν τ n (x, a)
  have hz (i) : z.1 i = if i = Fin.last (n + 1) then 0 else f (x i) := by
    simp [z, returnMap, actVal, f, m, meanX, (hx i).2, neg_nonpos.mpr hτ]
  have hb (i) : z.1 i ∈ Icc 0 (q * ‖x‖) := by
    rw [hz]
    split_ifs
    · exact ⟨le_rfl, mul_nonneg hq (norm_nonneg _)⟩
    · exact ⟨(bound i).1, (bound i).2.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (norm_le_pi_norm x i)) hq)⟩
  change cone z ∧ ‖z.1‖ ≤ q * ‖x‖
  refine ⟨⟨by simp [z, returnMap], fun i => (hb i).1⟩,
    (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg x))).mpr ?_⟩
  intro i
  change |z.1 i| ≤ _
  rw [abs_of_nonneg (hb i).1]
  exact (hb i).2

private lemma positive_stable {R β ν τ p p₀ η q : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : τ ∈ Ioo 0 R) (hτη : τ < η) (hpη : |p - p₀| < η) (hq : q ∈ Ioo 0 1)
    (hist : ∀ m t a : ℝ, |m| < η → |t| < η → |a - p₀| < η →
      flowBack m β t a ∈ Ioo 0 (Amax R β ν) ∧ 1 - ν * backSlope β m t a ∈ Ioo 0 q)
    (hr : 0 < Rtau R β ν τ) (hv : nutau β ν τ < β) (hp : IsF1FixedPoint R β ν τ p) (n : ℕ) :
    syncFP n p ∈ sectionSet R β ν τ n ∧ IsFixedPt (returnMap R β ν τ n) (syncFP n p) ∧
    IsLocallyAsymptoticallyStable (returnMap R β ν τ n) (syncFP n p) (sectionSet R β ν τ n) := by
  let d := min (min τ (R - τ)) (η - |p - p₀|)
  have hd : 0 < d := lt_min (lt_min hτ.1 (sub_pos.mpr hτ.2)) (sub_pos.mpr hpη)
  have data (y : (Fin (n + 2) → ℝ) × ℝ) (hcone : cone y) (hdist : dist y (syncFP n p) < d) :
      y ∈ sectionSet R β ν τ n ∧ (∀ i, y.1 i ∈ Icc 0 τ) ∧
      τ ≤ R + ν * flowBack (meanX y.1) β τ y.2 ∧
      ∀ t ∈ Icc 0 τ, 1 - ν * backSlope β (meanX y.1) t y.2 ∈ Ioo 0 q := by
    rw [sync_dist] at hdist
    have hx := lt_min_iff.mp (max_lt_iff.mp hdist).1
    have ha := (lt_min_iff.mp (max_lt_iff.mp hdist).2).2
    have hx' := lt_min_iff.mp hx.1
    have hb (t) (ht : t ∈ Icc 0 τ) := hist (meanX y.1) t y.2
      ((meanX_bound y.1).trans_lt (hx'.1.trans hτη))
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hτη)
      ((abs_sub_le y.2 p p₀).trans_lt (by linarith : |y.2 - p| + |p - p₀| < η))
    have hi (i) : y.1 i ≤ ‖y.1‖ := (le_abs_self _).trans (norm_le_pi_norm y.1 i)
    refine ⟨section_of_history hτ.1.le hcone (fun i => (hi i).trans_lt hx'.2)
      (fun s hs => (hb s hs).1), fun i => ⟨hcone.2 i, (hi i).trans hx'.1.le⟩, ?_,
      fun s hs => (hb s hs).2⟩
    exact hτ.2.le.trans (le_add_of_nonneg_right (mul_nonneg hν.le (hb τ ⟨hτ.1.le, le_rfl⟩).1.1.le))
  have cone0 (a : ℝ) : cone (syncFP n a) := ⟨rfl, fun _ => le_rfl⟩
  have hs := (data _ (cone0 p) (by simpa using hd)).1
  have htpos (a : ℝ) (ha : 0 ≤ a) :=
    add_nonneg hr.le (mul_nonneg (mul_pos hν (Real.exp_pos (β * τ))).le ha)
  refine ⟨hs, ?_, ?_⟩
  · change returnMap R β ν τ n (syncFP n p) = _
    rw [return_sync hβ.ne' hτ.1.le (htpos p hs.2.2.1), hp.2.1.eq]
  let c := (1 + β * Rtau R β ν τ) * Real.exp (-(β * Rtau R β ν τ))
  have hrt := mul_pos hβ hr
  have hc : c ∈ Ico (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
    dsimp [c]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    simpa [add_comm] using Real.add_one_lt_exp hrt.ne'
  have hCD : ContDiff ℝ 1 (@smoothAct n R β ν τ) := by
    unfold smoothAct
    simp only [meanX, back_formula hβ.ne']
    fun_prop
  obtain ⟨M, V, hV, hLip⟩ := hCD.contDiffAt (x := syncFP n p) |>.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  apply population_decay ⟨hq.1.le, hq.2⟩ hc M.coe_nonneg (lt_min hd hδ)
  intro y hy hdist
  have hd' := lt_min_iff.mp hdist
  obtain ⟨hyD, hx, ht, hder⟩ := data y hy hd'.1
  obtain ⟨hz, hzx⟩ := transverse_step (R := R) hβ.ne' hτ.1.le hx hq.1.le hder
  refine ⟨hyD, hz, hzx, ?_⟩
  let s := syncFP n y.2
  have hsync : dist s (syncFP n p) ≤ dist y (syncFP n p) := by
    rw [sync_dist, sync_dist]
    change max ‖(0 : Fin (n + 2) → ℝ)‖ |y.2 - p| ≤ _
    rw [norm_zero, max_eq_right (abs_nonneg _)]
    exact le_max_right _ _
  obtain ⟨_, hxs, hts, _⟩ := data s (cone0 _) (hsync.trans_lt hd'.1)
  have hA : (returnMap R β ν τ n y).2 = smoothAct R β ν τ y := smoothAct_eq hβ.ne' hτ.1.le _ _ hx ht
  have hAs := smoothAct_eq hβ.ne' hτ.1.le _ _ hxs hts
  change (returnMap R β ν τ n (syncFP n y.2)).2 = smoothAct R β ν τ s at hAs
  rw [return_sync hβ.ne' hτ.1.le (htpos _ hyD.2.2.1)] at hAs
  have he := hLip.dist_le_mul y (hball hd'.2) s (hball (hsync.trans_lt hd'.2))
  rw [sync_dist, sub_self, abs_zero, max_eq_left (norm_nonneg _)] at he
  have hc' := f1_dist (b := p) hβ hν hr hv hyD.2.2.1 hs.2.2.1
  rw [hp.2.1.eq] at hc'
  have hAs' : F1 R β ν τ y.2 = smoothAct R β ν τ s := hAs
  change |smoothAct R β ν τ y - smoothAct R β ν τ s| ≤ _ at he
  rw [← hAs', ← hA] at he
  exact (abs_sub_le _ (F1 R β ν τ y.2) _).trans (add_le_add he hc')

/-- **Fernandez–Tanzi, Proposition 3.1.** For `R, β, ν > 0`, `ν < β`, and delay
`0 ≤ τ < R`, condition (C), `Rτ > 0` and `ντ < β`, gives a unique scalar fixed point
in `[A₀(τ), Aτ]` attracting the full domain `[A₀(τ), ∞)`.
Under (O), `ν < β / (1 + β * R)`, its synchronized population fixed point is unstable at
zero delay for every `N ≥ 2`. There is a single `τ₀ > 0`, chosen before both the delay and
population size, for which (C) and local asymptotic stability hold for every
`0 < τ < τ₀` and every `N ≥ 2`. Admissible section data and preservation of admissibility
follow the source's §2.2.4, its invariant-region `Q` convention from §2.2.2, and condition
(5), used in §3.3. These give a neighborhood of synchrony in the nonnegative orthant.

Source: B. Fernandez and M. Tanzi, "Feedback-delay dependence of the stability of cluster
periodic orbits in populations of degrade-and-fire oscillators with common activator",
Journal of Mathematical Biology 90 (2025), 27, Proposition 3.1 and §3.1–§3.3,
https://doi.org/10.1007/s00285-024-02169-7; preprint arXiv:2405.07752,
https://doi.org/10.48550/arXiv.2405.07752. The source's footnote 4 comments on robustness
to small additive reset noise in numerical experiments; it supplies no stochastic model
or quantified stochastic theorem beyond this deterministic proposition. -/
public theorem delay_dependent_stability_of_synchrony
    (R β ν : ℝ) (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) :
    (∀ τ ∈ Set.Ico (0 : ℝ) R, Rtau R β ν τ > 0 ∧ nutau β ν τ < β →
      ∃ AFP, IsF1FixedPoint R β ν τ AFP) ∧
    (ν < β / (1 + β * R) →
      (∃ AFP : ℝ, IsF1FixedPoint R β ν 0 AFP ∧
        ∀ n : ℕ,
          syncFP n AFP ∈ sectionSet R β ν 0 n ∧
          Function.IsFixedPt (returnMap R β ν 0 n) (syncFP n AFP) ∧
          ¬ IsLyapunovStable (returnMap R β ν 0 n) (syncFP n AFP)
            (sectionSet R β ν 0 n)) ∧
      ∃ τ0 : ℝ, 0 < τ0 ∧ τ0 ≤ R ∧
        ∀ τ' ∈ Set.Ioo (0 : ℝ) τ0,
          (Rtau R β ν τ' > 0 ∧ nutau β ν τ' < β) ∧
          ∃ AFP' : ℝ, IsF1FixedPoint R β ν τ' AFP' ∧
            ∀ n : ℕ,
              syncFP n AFP' ∈ sectionSet R β ν τ' n ∧
              Function.IsFixedPt (returnMap R β ν τ' n) (syncFP n AFP') ∧
              IsLocallyAsymptoticallyStable (returnMap R β ν τ' n) (syncFP n AFP')
                (sectionSet R β ν τ' n)) := by
  constructor
  · intro τ hτ hC
    exact scalar_exists hβ hν hτ hC.1 hC.2
  · intro ho
    have hr : 0 < Rtau R β ν 0 := by simpa [Rtau] using hR
    have hv : nutau β ν 0 < β := by simpa [nutau] using hνβ
    obtain ⟨p, hp⟩ := scalar_exists hβ hν (show (0 : ℝ) ∈ Set.Ico 0 R from ⟨le_rfl, hR⟩) hr hv
    have h0 := zero_interior hR hβ hν hνβ ho hp
    obtain ⟨η, hη, q, hq, hist⟩ := history_box hβ hν h0.1 h0.2.1 h0.2.2
    obtain ⟨τ0, hτ0, hτR, hτη, near⟩ := nearby_scalar hR hβ hν hνβ hp hη
    constructor
    · refine ⟨p, hp, fun n => ⟨?_, ?_, zero_unstable hR hβ hν hp n⟩⟩
      · have hz : late n 0 = fun _ => 0 := by funext i; simp [late]
        simpa only [hz, syncFP] using zero_section (u := 0) le_rfl hR hp n
      · change returnMap R β ν 0 n (syncFP n p) = syncFP n p
        have ht : 0 ≤ Rtau R β ν 0 + nutau β ν 0 * p :=
          add_nonneg hr.le (mul_nonneg (mul_pos hν (Real.exp_pos _)).le h0.1.le)
        rw [return_sync hβ.ne' le_rfl ht, hp.2.1.eq]
    · refine ⟨τ0, hτ0, hτR, fun τ hτ => ?_⟩
      obtain ⟨hr', hv', a, ha, hap⟩ := near τ hτ
      exact ⟨⟨hr', hv'⟩, a, ha, positive_stable hβ hν ⟨hτ.1, hτ.2.trans_le hτR⟩
        (hτ.2.trans_le hτη) hap hq hist hr' hv' ha⟩

end WantedExt.Biology.DegradeAndFireSynchronyWanted
