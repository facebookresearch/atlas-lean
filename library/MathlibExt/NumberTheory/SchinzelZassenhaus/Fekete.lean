/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs
public import MathlibExt.NumberTheory.SchinzelZassenhaus.HedgehogEnergy

@[expose] public section

/-! # Pairwise-distance products near a hedgehog (Dubinin's theorem, Fekete form)

Let `K` be a hedgehog with at most `m` directions and spikes of length at most `R`, where
`R ^ m < 4`. We show that configurations of `N` points within a small distance `δ` of `K` have
`∏_{i<j} ‖z i - z j‖ ≤ q ^ (N (N - 1) / 2)` for a fixed `q < 1` and all large `N`.

The proof smears each point `z i` along the ray of a nearby hedgehog point into the uniform
measure on a segment of length `h`, applies Dubinin's energy bound to the sum of these measures,
and compares the pair energies with `-log ‖z i - z j‖`. The comparison is good except for pairs
at distance comparable to `h`; choosing `h` among `T` well-separated scales leaves at most
`N² / T` such pairs.

Reference: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545, Section 3.
-/

/-! ### Logarithmic energy of pairs of ray segments

Upper bounds for the mutual logarithmic energy of the uniform measures on two segments of
length `h` lying on rays through the origin, and the decomposition of the energy of a finite sum
of such measures into pair energies.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus.Fekete
open MeasureTheory Set

/-- `y log y ≥ y log h + y - h` for `y ≥ 0`, `h > 0`. -/
private lemma mul_log_ge {y h : ℝ} (hy : 0 ≤ y) (hh : 0 < h) :
    y * Real.log h + y - h ≤ y * Real.log y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp; linarith
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy hh)
    rw [Real.log_div hy.ne' hh.ne', inv_div] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hy.le
    have h2 : y * (1 - h / y) = y - h := by field_simp
    rw [h2] at h3
    nlinarith

/-- The logarithmic energy of `c` against the uniform measure on `[r, r + h] ∋ c`. -/
private lemma intervalIntegral_neg_log_le {c r h : ℝ} (hh : 0 < h) (hc1 : r ≤ c) (hc2 : c ≤ r + h) :
    ∫ t in r..r + h, -Real.log (c - t) ≤ h * (2 - Real.log h) := by
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun x => Real.log x) c, integral_log]
  have e : c - (r + h) = -(h - (c - r)) := by ring
  rw [e, Real.log_neg_eq_log]
  have h1 := mul_log_ge (y := c - r) (by linarith) hh
  have h2 := mul_log_ge (y := h - (c - r)) (by linarith) hh
  nlinarith

/-- The logarithmic potential of a uniform segment measure of length `h ≤ 1` is at most
`h (2 - log h)` at every point. -/
private lemma setIntegral_neg_log_norm_sub_le (a v : ℂ) (hv : ‖v‖ = 1) (r h : ℝ) (hh : 0 < h)
    (hh1 : h ≤ 1) :
    ∫ t in Icc r (r + h), -Real.log ‖a - (t : ℂ) * v‖ ≤ h * (2 - Real.log h) := by
  have hlog : Real.log h ≤ 0 := Real.log_nonpos hh.le hh1
  by_cases hint : IntegrableOn (fun t : ℝ => -Real.log ‖a - (t : ℂ) * v‖) (Icc r (r + h))
  swap
  · rw [integral_undef hint]; nlinarith
  set c : ℝ := ((starRingEnd ℂ) v * a).re with hc
  set c' : ℝ := max r (min c (r + h)) with hc'
  have hc'1 : r ≤ c' := le_max_left _ _
  have hc'2 : c' ≤ r + h := max_le (by linarith) (min_le_right _ _)
  have hii : IntervalIntegrable (fun t => -Real.log (c' - t)) volume r (r + h) := by
    have := (intervalIntegral.intervalIntegrable_log' (a := c' - r)
      (b := c' - (r + h))).comp_sub_left c'
    simp only [sub_sub_cancel] at this
    exact this.neg
  have hgi : IntegrableOn (fun t => -Real.log (c' - t)) (Icc r (r + h)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hii
  have key : ∀ t ∈ Icc r (r + h), |c' - t| ≤ |c - t| := by
    intro t ⟨ht1, ht2⟩
    rcases le_total c r with h1 | h1
    · have : c' = r := by rw [hc', min_eq_left (by linarith), max_eq_left h1]
      rw [this, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rcases le_total c (r + h) with h2 | h2
    · have : c' = c := by rw [hc', min_eq_left h2, max_eq_right h1]
      rw [this]
    · have : c' = r + h := by rw [hc', min_eq_right h2, max_eq_right (by linarith)]
      rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have proj : ∀ t : ℝ, |c - t| ≤ ‖a - (t : ℂ) * v‖ := by
    intro t
    have hvv : (starRingEnd ℂ) v * v = 1 := by
      rw [Complex.conj_mul', hv]; simp
    have e1 : (starRingEnd ℂ) v * (a - (t : ℂ) * v) = (starRingEnd ℂ) v * a - t := by
      rw [mul_sub, mul_left_comm, hvv, mul_one]
    have e2 : ‖a - (t : ℂ) * v‖ = ‖(starRingEnd ℂ) v * a - t‖ := by
      rw [← e1, norm_mul, Complex.norm_conj, hv, one_mul]
    rw [e2]
    have := Complex.abs_re_le_norm ((starRingEnd ℂ) v * a - t)
    simpa [hc] using this
  have hne : ∀ᵐ t ∂(volume.restrict (Icc r (r + h))), t ≠ c' := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  calc ∫ t in Icc r (r + h), -Real.log ‖a - (t : ℂ) * v‖
      ≤ ∫ t in Icc r (r + h), -Real.log (c' - t) := by
        refine integral_mono_ae hint hgi ?_
        filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with t ht htI
        apply neg_le_neg
        rw [← Real.log_abs (c' - t)]
        exact Real.log_le_log (abs_pos.2 (sub_ne_zero.2 (Ne.symm ht)))
          ((key t htI).trans (proj t))
    _ = ∫ t in r..r + h, -Real.log (c' - t) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    _ ≤ h * (2 - Real.log h) := intervalIntegral_neg_log_le hh hc'1 hc'2

/-- The product of the uniform measures on `[r, r + h]` and `[r', r' + h]`. -/
private noncomputable abbrev boxMeasure (r r' h : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc r (r + h))).prod (volume.restrict (Icc r' (r' + h)))

/-- The mutual energy of two segment measures of length `h ≤ 1` on rays is at most
`h² (2 - log h)`. -/
private lemma integral_neg_log_norm_boxMeasure_le (u v : ℂ) (hv : ‖v‖ = 1) (r r' h : ℝ) (hh : 0 < h)
    (hh1 : h ≤ 1)
    (hI : Integrable (fun st : ℝ × ℝ => -Real.log ‖(st.1 : ℂ) * u - (st.2 : ℂ) * v‖)
      (boxMeasure r r' h)) :
    ∫ st, -Real.log ‖(st.1 : ℂ) * u - (st.2 : ℂ) * v‖ ∂(boxMeasure r r' h) ≤
      h ^ 2 * (2 - Real.log h) := by
  unfold boxMeasure at hI ⊢
  rw [integral_prod _ hI]
  calc ∫ s, ∫ t, -Real.log ‖(s : ℂ) * u - (t : ℂ) * v‖ ∂(volume.restrict (Icc r' (r' + h)))
        ∂(volume.restrict (Icc r (r + h)))
      ≤ ∫ _s, h * (2 - Real.log h) ∂(volume.restrict (Icc r (r + h))) :=
        integral_mono hI.integral_prod_left (integrable_const _)
          (fun s => setIntegral_neg_log_norm_sub_le ((s : ℂ) * u) v hv r' h hh hh1)
    _ = h ^ 2 * (2 - Real.log h) := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Icc_of_le (by linarith)]
        ring

/-- A pointwise bound `C` on the kernel over the box gives the bound `h² C` for the energy. -/
private lemma integral_boxMeasure_le_of_forall_le (u v : ℂ) (r r' h C : ℝ) (hh : 0 ≤ h)
    (hI : Integrable (fun st : ℝ × ℝ => -Real.log ‖(st.1 : ℂ) * u - (st.2 : ℂ) * v‖)
      (boxMeasure r r' h))
    (hC : ∀ s ∈ Icc r (r + h), ∀ t ∈ Icc r' (r' + h),
      -Real.log ‖(s : ℂ) * u - (t : ℂ) * v‖ ≤ C) :
    ∫ st, -Real.log ‖(st.1 : ℂ) * u - (st.2 : ℂ) * v‖ ∂(boxMeasure r r' h) ≤ h ^ 2 * C := by
  unfold boxMeasure at hI ⊢
  have hae : ∀ᵐ st ∂((volume.restrict (Icc r (r + h))).prod
      (volume.restrict (Icc r' (r' + h)))), st ∈ Icc r (r + h) ×ˢ Icc r' (r' + h) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  calc _ ≤ ∫ _ : ℝ × ℝ, C ∂((volume.restrict (Icc r (r + h))).prod
        (volume.restrict (Icc r' (r' + h)))) :=
        integral_mono_ae hI (integrable_const C)
          (hae.mono (fun st hst => hC st.1 hst.1 st.2 hst.2))
    _ = h ^ 2 * C := by
        rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Icc,
          Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        ring

/-- Dubinin's energy bound, applied to `N` segments of length `h` on rays, written as a sum of
pair energies. -/
private lemma energy_pairs {N : ℕ} (u : Fin N → ℂ) (hu : ∀ i, ‖u i‖ = 1) (m : ℕ)
    (hm : (Finset.univ.image u).card ≤ m) (R : ℝ) (r : Fin N → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (hr : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i + h ≤ R) :
    (∀ i j, Integrable (fun st : ℝ × ℝ => -Real.log ‖(st.1 : ℂ) * u i - (st.2 : ℂ) * u j‖)
      (boxMeasure (r i) (r j) h)) ∧
    ((N : ℝ) * h) ^ 2 * (Real.log 4 / m - Real.log R) ≤
      ∑ i, ∑ j, ∫ st, -Real.log ‖(st.1 : ℂ) * u i - (st.2 : ℂ) * u j‖
        ∂(boxMeasure (r i) (r j) h) := by
  obtain ⟨hint, hen⟩ := hedgehog_energy_ge Finset.univ u (fun i _ => hu i) m hm R r
    (fun _ => h) (fun _ => 1) (fun i _ => hr i) (fun _ _ => hh) (fun i _ => hrR i)
    (fun _ _ => zero_le_one)
  rw [raySegmentsMeasure_univ _ _ _ _ _ (fun _ _ => hh) (fun _ _ => zero_le_one)] at hen
  have hmass : (ENNReal.ofReal (∑ i ∈ (Finset.univ : Finset (Fin N)),
      (fun _ => (1 : ℝ)) i * (fun _ => h) i)).toReal = N * h := by
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hmass] at hen
  set A : Fin N → Measure ℂ := fun i =>
    (volume.restrict (Icc (r i) (r i + h))).map (fun t : ℝ => (t : ℂ) * u i) with hA
  have hν : raySegmentsMeasure Finset.univ u r (fun _ => h) (fun _ => 1) = ∑ i, A i := by
    simp [raySegmentsMeasure, A]
  have : ∀ i, IsFiniteMeasure (A i) := fun i => by simp only [A]; infer_instance
  rw [hν, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype,
    Fintype.sum_prod_type] at hint hen
  have hF : Measurable (fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖) :=
    (Real.measurable_log.comp (measurable_norm.comp (measurable_fst.sub measurable_snd))).neg
  have hg : ∀ i, Measurable (fun t : ℝ => (t : ℂ) * u i) := fun i => by fun_prop
  have hmap : ∀ i j, (A i).prod (A j) =
      (boxMeasure (r i) (r j) h).map (Prod.map (fun t : ℝ => (t : ℂ) * u i)
        (fun t : ℝ => (t : ℂ) * u j)) := fun i j =>
    Measure.map_prod_map _ _ (hg i) (hg j)
  have hint' : Integrable (fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖)
      (∑ i, ∑ j, (A i).prod (A j)) := hint.neg
  have hpair : ∀ i j, Integrable (fun p : ℂ × ℂ => -Real.log ‖p.1 - p.2‖) ((A i).prod (A j)) :=
    fun i j => integrable_finsetSum_measure.1
      (integrable_finsetSum_measure.1 hint' i (Finset.mem_univ _)) j (Finset.mem_univ _)
  have hpair' : ∀ i j, Integrable
      (fun st : ℝ × ℝ => -Real.log ‖(st.1 : ℂ) * u i - (st.2 : ℂ) * u j‖)
      (boxMeasure (r i) (r j) h) := by
    intro i j
    have := hpair i j
    rw [hmap, integrable_map_measure hF.aestronglyMeasurable
      ((hg i).prodMap (hg j)).aemeasurable] at this
    exact this
  refine ⟨hpair', ?_⟩
  refine hen.trans (le_of_eq ?_)
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hint')]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum_measure
    (integrable_finsetSum_measure.1 (integrable_finsetSum_measure.1 hint' i (Finset.mem_univ _)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hmap, integral_map ((hg i).prodMap (hg j)).aemeasurable hF.aestronglyMeasurable]
  rfl

end MathlibExt.NumberTheory.SchinzelZassenhaus.Fekete

namespace MathlibExt.NumberTheory.SchinzelZassenhaus

open MeasureTheory Set Fekete

/-- Sum over ordered off-diagonal pairs of `-log ‖z i - z j‖` is `-2 log` of the product over
unordered pairs. -/
private lemma sum_offDiag_eq {N : ℕ} (z : Fin N → ℂ)
    (hd : ∀ i j, i ≠ j → 0 < ‖z i - z j‖) :
    ∑ i, ∑ j, (if i = j then 0 else -Real.log ‖z i - z j‖) =
      -2 * Real.log (vandermondeAbs z) := by
  unfold vandermondeAbs
  rw [Real.log_prod (fun p hp => (hd _ _ (ne_of_lt (Finset.mem_filter.1 hp).2)).ne'),
    Finset.sum_filter, Fintype.sum_prod_type]
  set F : Fin N → Fin N → ℝ := fun i j => if i < j then Real.log ‖z i - z j‖ else 0 with hFdef
  have hterm : ∀ i j, (if i = j then 0 else -Real.log ‖z i - z j‖) = -F i j - F j i := by
    intro i j
    simp only [hFdef]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le, norm_sub_rev]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => F j i)]
  ring

/-- A point within `ε` of the hedgehog is within `ε` of a point `θ ‖b‖ e^{i arg b}`,
`0 ≤ θ ≤ 1`, `b ∈ β`. -/
private lemma exists_polar_near (β : Finset ℂ) (hne : (hedgehog β).Nonempty) (x : ℂ) (ε : ℝ)
    (hx : Metric.infDist x (hedgehog β) < ε) :
    ∃ b ∈ β, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      ‖x - ((θ * ‖b‖ : ℝ) : ℂ) * Complex.exp (Complex.arg b * Complex.I)‖ < ε := by
  obtain ⟨p, hp, hdist⟩ := (Metric.infDist_lt_iff hne).1 hx
  simp only [hedgehog, Set.mem_iUnion] at hp
  obtain ⟨b, hb, hpb⟩ := hp
  rw [segment_eq_image] at hpb
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hpb
  refine ⟨b, hb, θ, hθ0, hθ1, ?_⟩
  have hpol : ((θ * ‖b‖ : ℝ) : ℂ) * Complex.exp (Complex.arg b * Complex.I) =
      (1 - θ) • (0 : ℂ) + θ • b := by
    rw [smul_zero, zero_add, Complex.real_smul]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
    push_cast; ring
  rw [hpol, ← dist_eq_norm]
  exact hdist

/-- Smearing two points by at most `h` along unit directions, after moving each by less than
`η ≤ h`, changes their distance by at most `4 h`. -/
private lemma smear_dist (zi zj ui uj : ℂ) (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) (ri rj h η : ℝ)
    (hzi : ‖zi - (ri : ℂ) * ui‖ < η) (hzj : ‖zj - (rj : ℂ) * uj‖ < η) (hη : η ≤ h)
    (s t : ℝ) (hs : s ∈ Icc ri (ri + h)) (ht : t ∈ Icc rj (rj + h)) :
    ‖zi - zj‖ - 4 * h ≤ ‖(s : ℂ) * ui - (t : ℂ) * uj‖ := by
  have hseg : ∀ (u : ℂ), ‖u‖ = 1 → ∀ r x : ℝ, x ∈ Icc r (r + h) →
      ‖(r : ℂ) * u - (x : ℂ) * u‖ ≤ h := by
    intro u hu r x hx
    have : (r : ℂ) * u - (x : ℂ) * u = ((r - x : ℝ) : ℂ) * u := by push_cast; ring
    rw [this, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have e1 : zi - zj = ((zi - (ri : ℂ) * ui) - (zj - (rj : ℂ) * uj)) +
      (((ri : ℂ) * ui - (s : ℂ) * ui) - ((rj : ℂ) * uj - (t : ℂ) * uj)) +
      ((s : ℂ) * ui - (t : ℂ) * uj) := by ring
  have h1 := norm_add₃_le (a := (zi - (ri : ℂ) * ui) - (zj - (rj : ℂ) * uj))
    (b := ((ri : ℂ) * ui - (s : ℂ) * ui) - ((rj : ℂ) * uj - (t : ℂ) * uj))
    (c := (s : ℂ) * ui - (t : ℂ) * uj)
  rw [← e1] at h1
  have h2 := norm_sub_le (zi - (ri : ℂ) * ui) (zj - (rj : ℂ) * uj)
  have h3 := norm_sub_le ((ri : ℂ) * ui - (s : ℂ) * ui) ((rj : ℂ) * uj - (t : ℂ) * uj)
  have h6 := hseg ui hui ri s hs
  have h7 := hseg uj huj rj t ht
  linarith

/-- Pigeonhole over scales: if each pair lies in the band of at most one scale, some scale
among `T` has at most `N² / T` pairs in its band. -/
private lemma exists_sparse_scale {N : ℕ} (T : ℕ) (hT : 0 < T) (P : ℕ → Fin N → Fin N → Prop)
    [∀ k i j, Decidable (P k i j)] (huniq : ∀ k l i j, P k i j → P l i j → k = l) :
    ∃ k ∈ Finset.range T,
      ∑ i, ∑ j, (if P k i j then (1 : ℝ) else 0) ≤ (N : ℝ) ^ 2 / T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ k ∈ Finset.range T, ∑ i, ∑ j, (if P k i j then (1 : ℝ) else 0) ≤
      (N : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin N, ∑ k ∈ Finset.range T, ∑ j : Fin N, (if P k i j then (1 : ℝ) else 0)
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ Finset.range T, (if P k i j then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
          rw [Finset.sum_boole]
          have : ((Finset.range T).filter (fun k => P k i j)).card ≤ 1 := by
            refine Finset.card_le_one.2 (fun k hk l hl => ?_)
            simp only [Finset.mem_filter] at hk hl
            exact huniq k l i j hk.2 hl.2
          exact_mod_cast this
      _ = (N : ℝ) ^ 2 := by simp [sq]
  refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hT⟩ ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
  exact hsum

/-- A lower bound `N² c` for the off-diagonal energy gives `∏_{i<j} ‖z i - z j‖ ≤
(e^{-c})^{N(N-1)/2}`. -/
private lemma vandermonde_le_of_energy {N : ℕ} (z : Fin N → ℂ)
    (hd : ∀ i j, i ≠ j → 0 < ‖z i - z j‖) (c : ℝ) (hc : 0 < c)
    (hS : (N : ℝ) ^ 2 * c ≤ ∑ i, ∑ j, (if i = j then 0 else -Real.log ‖z i - z j‖)) :
    vandermondeAbs z ≤ Real.exp (-c) ^ (N * (N - 1) / 2) := by
  rw [sum_offDiag_eq z hd] at hS
  have hVpos : 0 < vandermondeAbs z := by
    unfold vandermondeAbs
    exact Finset.prod_pos (fun p hp => hd _ _ (ne_of_lt (Finset.mem_filter.1 hp).2))
  have hn' : N * (N - 1) / 2 * 2 ≤ N ^ 2 := by
    rw [sq]; exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hn : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast hn'
  have hnc := mul_le_mul_of_nonneg_right hn (by positivity : (0 : ℝ) ≤ c / 2)
  calc vandermondeAbs z = Real.exp (Real.log (vandermondeAbs z)) := (Real.exp_log hVpos).symm
    _ ≤ Real.exp (((N * (N - 1) / 2 : ℕ) : ℝ) * (-c)) := by
        apply Real.exp_le_exp.2
        linarith
    _ = Real.exp (-c) ^ (N * (N - 1) / 2) := by rw [Real.exp_nat_mul]

/-- **Dubinin's bound, Fekete form.** Let $\beta$ be a nonempty finite set of nonzero complex
numbers with $\lVert b \rVert \le R$ for all $b \in \beta$, whose arguments take at most $m$
distinct values, and suppose $R^m < 4$. Then there are $\delta > 0$, $0 < q < 1$ and $N_0$ such that
for every $N \ge N_0$, all $z_0, \dots, z_{N-1} \in \mathbb{C}$ lying within distance $\delta$ of
the hedgehog $\bigcup_{b \in \beta} [0, b]$ satisfy
$\prod_{i < j} \lVert z_i - z_j \rVert \le q^{N(N-1)/2}$, where $N(N-1)/2$ is natural-number
division.

Source: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545v1, Section 3, Theorem 3 (Dubinin's bound $(\max_i |a_i|^n/4)^{1/n}$ for the
transfinite diameter of the hedgehog with vertices $a_1, \dots, a_n$); the source does not state
this bound on products of pairwise distances. -/
theorem hedgehog_vandermonde_bound (β : Finset ℂ) (hne : β.Nonempty) (hβ0 : ∀ b ∈ β, b ≠ 0)
    (R : ℝ) (hR : ∀ b ∈ β, ‖b‖ ≤ R) (m : ℕ)
    (hm : (β.image Complex.arg).card ≤ m) (hRm : R ^ m < 4) :
    ∃ δ > 0, ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : Fin N → ℂ,
      (∀ i, Metric.infDist (z i) (hedgehog β) ≤ δ) →
        vandermondeAbs z ≤ q ^ (N * (N - 1) / 2) := by
  classical
  have hm0 : 0 < m := lt_of_lt_of_le (Finset.card_pos.2 (hne.image _)) hm
  obtain ⟨b₀, hb₀⟩ := hne
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.2 (hβ0 b₀ hb₀)) (hR b₀ hb₀)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hlogRm : (m : ℝ) * Real.log R < Real.log 4 := by
    have := Real.log_lt_log (pow_pos hRpos m) hRm
    rwa [Real.log_pow] at this
  -- the energy margin
  set c₀ : ℝ := (Real.log 4 / m - Real.log R) / 2 with hc₀def
  have hc₀ : 0 < c₀ := by
    have : Real.log R < Real.log 4 / m := by rw [lt_div_iff₀ hmR]; linarith
    rw [hc₀def]; linarith
  -- how far the spikes may be lengthened
  set h₀ : ℝ := min 1 (R * (Real.exp c₀ - 1)) with hh₀def
  have hexp1 : 1 < Real.exp c₀ := by have := Real.add_one_lt_exp hc₀.ne'; linarith
  have hh₀pos : 0 < h₀ := lt_min one_pos (mul_pos hRpos (by linarith))
  have hh₀1 : h₀ ≤ 1 := min_le_left _ _
  have hen_const : c₀ ≤ Real.log 4 / m - Real.log (R + h₀) := by
    have h1 : R + h₀ ≤ R * Real.exp c₀ := by
      have := min_le_right 1 (R * (Real.exp c₀ - 1)); linarith
    have h2 : Real.log (R + h₀) ≤ Real.log R + c₀ := by
      calc Real.log (R + h₀) ≤ Real.log (R * Real.exp c₀) := Real.log_le_log (by linarith) h1
        _ = Real.log R + c₀ := by
          rw [Real.log_mul hRpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  -- the far-field ratio `A`
  set e : ℝ := Real.exp (-(c₀ / 4)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := by
    have := Real.exp_lt_exp.2 (show -(c₀ / 4) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1e : 0 < 1 - e := by linarith
  set A : ℝ := 4 / (1 - e) with hA
  have hA4 : 4 < A := by
    rw [hA, lt_div_iff₀ h1e]; linarith
  have hfar : ∀ d h : ℝ, 0 < h → A * h ≤ d →
      -Real.log (d - 4 * h) ≤ -Real.log d + c₀ / 4 := by
    intro d h hh hd
    have hdpos : 0 < d := lt_of_lt_of_le (mul_pos (by linarith) hh) hd
    have hAh : A * h * (1 - e) = 4 * h := by
      rw [hA, mul_right_comm, div_mul_cancel₀ _ h1e.ne']
    have key : 4 * h ≤ d * (1 - e) := by
      rw [← hAh]; exact mul_le_mul_of_nonneg_right hd h1e.le
    have h1 : d * e ≤ d - 4 * h := by linarith
    have h2 : Real.log (d * e) ≤ Real.log (d - 4 * h) :=
      Real.log_le_log (mul_pos hdpos he0) h1
    rw [Real.log_mul hdpos.ne' he0.ne', he, Real.log_exp] at h2
    linarith
  -- the band penalty `M`, the scale ratio `ρ`, the number of scales `T`
  set M : ℝ := 2 + Real.log A with hM
  have hM0 : 0 ≤ M := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ A); linarith
  set ρ : ℝ := A * Real.exp 2 with hρ
  have hexp2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 < ρ := by linarith
  set T : ℕ := ⌈4 * M / c₀⌉₊ + 1 with hT
  have hTpos : (0 : ℝ) < T := by positivity
  have hMT : M / T ≤ c₀ / 4 := by
    rw [div_le_iff₀ hTpos]
    have h1 : 4 * M / c₀ ≤ ⌈4 * M / c₀⌉₊ := Nat.le_ceil _
    have hT' : (T : ℝ) = ⌈4 * M / c₀⌉₊ + 1 := by rw [hT]; push_cast; ring
    rw [div_le_iff₀ hc₀] at h1
    rw [hT']
    linarith
  -- the scales
  set hk : ℕ → ℝ := fun k => h₀ / ρ ^ k with hhk
  set hmin : ℝ := h₀ / ρ ^ T with hhmin
  have hhk_pos : ∀ k, 0 < hk k := fun k => div_pos hh₀pos (pow_pos hρ0 k)
  have hhk_le : ∀ k, hk k ≤ h₀ := fun k => div_le_self hh₀pos.le (one_le_pow₀ hρ1)
  have hmin_pos : 0 < hmin := div_pos hh₀pos (pow_pos hρ0 T)
  have hmin_le : ∀ k ≤ T, hmin ≤ hk k := fun k hk' =>
    div_le_div_of_nonneg_left hh₀pos.le (pow_pos hρ0 k) (pow_le_pow_right₀ hρ1 hk')
  have hmin1 : hmin ≤ 1 := (hmin_le 0 (Nat.zero_le _)).trans ((hhk_le 0).trans hh₀1)
  have hsep : ∀ k l, k < l → A * hk l ≤ hk k * Real.exp (-2) := by
    intro k l hkl
    have h1 : hk l ≤ hk (k + 1) :=
      div_le_div_of_nonneg_left hh₀pos.le (pow_pos hρ0 _) (pow_le_pow_right₀ hρ1 hkl)
    have h2 : A * hk (k + 1) = hk k * Real.exp (-2) := by
      simp only [hhk, pow_succ, hρ, Real.exp_neg]
      field_simp
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ A)
    linarith
  -- the band at scale `k`
  set band : ℕ → ℝ → Prop := fun k d => hk k * Real.exp (-2) < d ∧ d < A * hk k with hband
  have hband_unique : ∀ k l d, band k d → band l d → k = l := by
    intro k l d hk' hl'
    by_contra hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · have := hsep k l h; simp only [hband] at hk' hl'; linarith [hk'.1, hl'.2]
    · have := hsep l k h; simp only [hband] at hk' hl'; linarith [hk'.2, hl'.1]
  set D : ℝ := 2 - Real.log hmin with hD
  have hD0 : 0 < D := by
    have := Real.log_nonpos hmin_pos.le hmin1; linarith
  refine ⟨hmin / 2, by positivity, e, he0, he1, ⌈4 * D / c₀⌉₊, ?_⟩
  intro N hN z hz
  -- a configuration with a repeated point has product zero
  by_cases hdeg : ∃ i j : Fin N, i < j ∧ z i = z j
  · obtain ⟨i, j, hij, hzij⟩ := hdeg
    have : vandermondeAbs z = 0 := by
      unfold vandermondeAbs
      exact Finset.prod_eq_zero (i := (i, j)) (by simp [hij]) (by simp [hzij])
    rw [this]; positivity
  simp only [not_exists, not_and] at hdeg
  have hdpos : ∀ i j : Fin N, i ≠ j → 0 < ‖z i - z j‖ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact norm_pos_iff.2 (sub_ne_zero.2 (hdeg i j h))
    · exact norm_pos_iff.2 (sub_ne_zero.2 (fun h' => hdeg j i h h'.symm))
  -- nearby hedgehog points, written in polar form
  have hKne : (hedgehog β).Nonempty := ⟨0, by
    simp only [hedgehog, Set.mem_iUnion]; exact ⟨b₀, hb₀, left_mem_segment ℝ 0 b₀⟩⟩
  have hnear := fun i => exists_polar_near β hKne (z i) hmin
    (lt_of_le_of_lt (hz i) (by linarith : hmin / 2 < hmin))
  choose b hbβ θ hθ0 hθ1 hzp using hnear
  set u : Fin N → ℂ := fun i => Complex.exp (Complex.arg (b i) * Complex.I) with hu_def
  set r : Fin N → ℝ := fun i => θ i * ‖b i‖ with hr_def
  have hu : ∀ i, ‖u i‖ = 1 := fun i => Complex.norm_exp_ofReal_mul_I _
  have hr0 : ∀ i, 0 ≤ r i := fun i => mul_nonneg (hθ0 i) (norm_nonneg _)
  have hrR : ∀ i, r i ≤ R := fun i =>
    (mul_le_of_le_one_left (norm_nonneg _) (hθ1 i)).trans (hR _ (hbβ i))
  have hmu : (Finset.univ.image u).card ≤ m := by
    calc (Finset.univ.image u).card
        ≤ ((β.image Complex.arg).image
            (fun a : ℝ => Complex.exp (a * Complex.I))).card := by
          refine Finset.card_le_card (fun x hx => ?_)
          simp only [Finset.mem_image] at hx ⊢
          obtain ⟨i, -, rfl⟩ := hx
          exact ⟨Complex.arg (b i), ⟨b i, hbβ i, rfl⟩, rfl⟩
      _ ≤ (β.image Complex.arg).card := Finset.card_image_le
      _ ≤ m := hm
  -- geometry: smeared points stay far apart when the original points are
  have hgeom : ∀ i j h, hmin ≤ h → ∀ s ∈ Icc (r i) (r i + h), ∀ t ∈ Icc (r j) (r j + h),
      ‖z i - z j‖ - 4 * h ≤ ‖(s : ℂ) * u i - (t : ℂ) * u j‖ := fun i j h hh s hs t ht =>
    smear_dist (z i) (z j) (u i) (u j) (hu i) (hu j) (r i) (r j) h hmin (hzp i) (hzp j) hh
      s t hs ht
  -- the energy inequality at scale `k`, divided by `h²`
  set G : ℕ → Fin N → Fin N → ℝ := fun k i j =>
    if i = j then 2 - Real.log (hk k)
    else -Real.log ‖z i - z j‖ + c₀ / 4 +
      M * (if band k ‖z i - z j‖ then 1 else 0) with hG
  have hscale : ∀ k ≤ T, (N : ℝ) ^ 2 * c₀ ≤ ∑ i, ∑ j, G k i j := by
    intro k hkT
    set h := hk k with hh_def
    have hh : 0 < h := hhk_pos k
    have hh1 : h ≤ 1 := (hhk_le k).trans hh₀1
    have hminh : hmin ≤ h := hmin_le k hkT
    obtain ⟨hint, hen⟩ := energy_pairs u hu m hmu (R + h₀) r h hh.le hr0
      (fun i => by linarith [hrR i, hhk_le k])
    have hpair : ∀ i j, ∫ st, -Real.log ‖(st.1 : ℂ) * u i - (st.2 : ℂ) * u j‖
        ∂(boxMeasure (r i) (r j) h) ≤ h ^ 2 * G k i j := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [hG, ↓reduceIte]
        exact integral_neg_log_norm_boxMeasure_le (u i) (u i) (hu i) (r i) (r i) h hh hh1 (hint i i)
      simp only [hG, hij, ↓reduceIte]
      set d := ‖z i - z j‖ with hd
      have hd0 : 0 < d := hdpos i j hij
      have hind : 0 ≤ M * (if band k d then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      by_cases hfar' : A * h ≤ d
      · have hD' : 0 < d - 4 * h := by
          have := mul_lt_mul_of_pos_right hA4 hh; linarith
        have := integral_boxMeasure_le_of_forall_le (u i) (u j) (r i) (r j) h
          (-Real.log (d - 4 * h)) hh.le (hint i j) (fun s hs t ht =>
            neg_le_neg (Real.log_le_log hD' (hgeom i j h hminh s hs t ht)))
        have h2 := hfar d h hh hfar'
        calc _ ≤ h ^ 2 * (-Real.log (d - 4 * h)) := this
          _ ≤ h ^ 2 * (-Real.log d + c₀ / 4 + M * (if band k d then 1 else 0)) := by
            gcongr; linarith
      · have hb := integral_neg_log_norm_boxMeasure_le (u i) (u j) (hu j) (r i) (r j) h hh hh1
          (hint i j)
        refine hb.trans ?_
        gcongr
        by_cases hnear : d ≤ h * Real.exp (-2)
        · have : Real.log d ≤ Real.log h - 2 := by
            have := Real.log_le_log hd0 hnear
            rwa [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
          linarith
        · have hbk : band k d := ⟨lt_of_not_ge hnear, lt_of_not_ge hfar'⟩
          simp only [hbk, ↓reduceIte, mul_one]
          have : Real.log d < Real.log A + Real.log h := by
            rw [← Real.log_mul (by linarith) hh.ne']
            exact Real.log_lt_log hd0 (lt_of_not_ge hfar')
          linarith
    have hsum : ∑ i, ∑ j, ∫ st, -Real.log ‖(st.1 : ℂ) * u i - (st.2 : ℂ) * u j‖
        ∂(boxMeasure (r i) (r j) h) ≤ h ^ 2 * ∑ i, ∑ j, G k i j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => hpair i j))
    have h3 : ((N : ℝ) * h) ^ 2 * c₀ ≤ h ^ 2 * ∑ i, ∑ j, G k i j := by
      refine le_trans ?_ (hen.trans hsum)
      exact mul_le_mul_of_nonneg_left hen_const (sq_nonneg _)
    have h4 : h ^ 2 * ((N : ℝ) ^ 2 * c₀) ≤ h ^ 2 * ∑ i, ∑ j, G k i j := by
      calc h ^ 2 * ((N : ℝ) ^ 2 * c₀) = ((N : ℝ) * h) ^ 2 * c₀ := by ring
        _ ≤ _ := h3
    exact le_of_mul_le_mul_left h4 (by positivity)
  -- split the sum
  set S : ℝ := ∑ i, ∑ j, (if i = j then 0 else -Real.log ‖z i - z j‖) with hS
  set Bc : ℕ → ℝ := fun k => ∑ i : Fin N, ∑ j : Fin N,
    (if i ≠ j ∧ band k ‖z i - z j‖ then (1 : ℝ) else 0) with hBc
  have hsplit : ∀ k ≤ T, ∑ i, ∑ j, G k i j ≤ N * D + S + (N : ℝ) ^ 2 * (c₀ / 4) + M * Bc k := by
    intro k hkT
    have hlogk : Real.log hmin ≤ Real.log (hk k) := Real.log_le_log hmin_pos (hmin_le k hkT)
    have hterm : ∀ i j, G k i j ≤ (if i = j then D else 0) +
        (if i = j then 0 else -Real.log ‖z i - z j‖) + c₀ / 4 +
        M * (if i ≠ j ∧ band k ‖z i - z j‖ then (1 : ℝ) else 0) := by
      intro i j
      by_cases hij : i = j
      · simp only [hG, hij, ↓reduceIte, ne_eq, not_true_eq_false, false_and, mul_zero,
          add_zero]
        linarith
      · simp only [hG, hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        linarith
    calc ∑ i, ∑ j, G k i j
        ≤ ∑ i : Fin N, ∑ j : Fin N, ((if i = j then D else 0) +
          (if i = j then 0 else -Real.log ‖z i - z j‖) + c₀ / 4 +
          M * (if i ≠ j ∧ band k ‖z i - z j‖ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = N * D + S + (N : ℝ) ^ 2 * (c₀ / 4) + M * Bc k := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, hS, hBc, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  -- pigeonhole over the scales
  obtain ⟨k, hkT, hk_small⟩ := exists_sparse_scale T (by omega)
    (fun k i j => i ≠ j ∧ band k ‖z i - z j‖)
    (fun k l i j hk' hl' => hband_unique k l _ hk'.2 hl'.2)
  have hkT' : k ≤ T := (Finset.mem_range.1 hkT).le
  have hMB : M * Bc k ≤ (N : ℝ) ^ 2 * (c₀ / 4) := by
    calc M * Bc k ≤ M * ((N : ℝ) ^ 2 / T) := mul_le_mul_of_nonneg_left hk_small hM0
      _ = (N : ℝ) ^ 2 * (M / T) := by ring
      _ ≤ (N : ℝ) ^ 2 * (c₀ / 4) := mul_le_mul_of_nonneg_left hMT (sq_nonneg _)
  have hmain := (hscale k hkT').trans (hsplit k hkT')
  -- `N` is large
  have hND : (N : ℝ) * D ≤ (N : ℝ) ^ 2 * (c₀ / 4) := by
    have h1 : 4 * D / c₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hc₀] at h1
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)
    linarith
  have hS_lb : (N : ℝ) ^ 2 * (c₀ / 4) ≤ S := by linarith only [hmain, hMB, hND]
  have := vandermonde_le_of_energy z hdpos (c₀ / 4) (by positivity) hS_lb
  rwa [he]

end MathlibExt.NumberTheory.SchinzelZassenhaus
