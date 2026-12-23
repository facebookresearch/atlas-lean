/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoEndemicOfPEqZero
public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂

/-!
# Global convergence to the disease-free periodic solution

`tendsto_diseaseFree_of_p₂_lt` proves Theorem A (3) of Maurício de Carvalho and
Rodrigues (2024), arXiv:2312.02306v2.
-/

@[expose] public section

open Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted

section Helpers

open Set Real

private theorem pulse_lt {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (n : ℝ) * T < ((n : ℝ) + 1) * T :=
  mul_lt_mul_of_pos_right (by linarith) hT

private theorem mem_period {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    t ∈ Ico ((⌊t / T⌋₊ : ℝ) * T) ((⌊t / T⌋₊ + 1) * T) :=
  ⟨(le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht hT.le)),
    (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t / T))⟩

private theorem right_deriv_at_pulse {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf : ContinuousWithinAt f (Ici a) a) (hf' : ContinuousWithinAt f' (Ici a) a) :
    HasDerivWithinAt f (f' a) (Ici a) a := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (hf.mono (fun _ ht => ht.1.le)) (Ioo_mem_nhdsGT hab)
  exact (hf'.mono Ioi_subset_Ici_self).tendsto.congr'
    (eventually_of_mem (Ioo_mem_nhdsGT hab) fun t ht => (hd t ht).deriv.symm)

private theorem solution_right {P : Params} {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt S (S t * (P.A - S t) - P.β₀ * I t * S t) (Ici t) t ∧
    HasDerivWithinAt I (P.β₀ * I t * S t - (P.σ + P.g) * I t) (Ici t) t := by
  let n := ⌊t / T⌋₊
  have hm : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T) := mem_period hT ht
  rcases eq_or_lt_of_le hm.1 with he | hl
  · rw [← he]
    have hS := h.right_S n
    have hI := h.right_I n
    exact ⟨right_deriv_at_pulse (pulse_lt hT n) (h.hasDerivAt_S n) hS
      ((hS.mul (continuousWithinAt_const.sub hS)).sub ((hI.const_mul _).mul hS)),
      right_deriv_at_pulse (pulse_lt hT n) (h.hasDerivAt_I n) hI
        (((hI.const_mul _).mul hS).sub (hI.const_mul _))⟩
  · exact ⟨(h.hasDerivAt_S n t ⟨hl, hm.2⟩).hasDerivWithinAt,
      (h.hasDerivAt_I n t ⟨hl, hm.2⟩).hasDerivWithinAt⟩

private theorem continuousOn_of_right_of_pulses {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hr : ∀ t ≥ 0, ContinuousWithinAt f (Ici t) t)
    (hi : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), ContinuousAt f t)
    (hl : ∀ n : ℕ, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (f ((n + 1) * T)))) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  obtain ⟨n, hm⟩ : ∃ n : ℕ, t ∈ Ico ((n : ℝ) * T) ((n + 1) * T) :=
    ⟨_, mem_period hT ht⟩
  rcases eq_or_lt_of_le hm.1 with he | he
  · cases n with
    | zero =>
      have ht0 : t = 0 := by simpa using he.symm
      rw [ht0]
      exact hr 0 le_rfl
    | succ n =>
      have he' : t = ((n : ℝ) + 1) * T := by simpa using he.symm
      have hleft : ContinuousWithinAt f (Iic t) t := by
        rw [he']
        exact continuousWithinAt_Iio_iff_Iic.1 (hl n)
      apply ContinuousAt.continuousWithinAt
      apply (continuousWithinAt_univ _ _).1
      rw [← Iic_union_Ici (a := t), continuousWithinAt_union]
      exact ⟨hleft, hr t ht⟩
  · exact (hi n t ⟨he, hm.2⟩).continuousWithinAt

private noncomputable def phase (T t : ℝ) : ℝ := t - (⌊t / T⌋ : ℤ) * T

private theorem phase_eq {T t : ℝ} (hT : 0 < T) {n : ℕ}
    (ht : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T)) :
    phase T t = t - n * T := by
  have hf : ⌊t / T⌋ = (n : ℤ) := Int.floor_eq_iff.2 (by
    push_cast
    exact ⟨(le_div_iff₀ hT).2 ht.1, (div_lt_iff₀ hT).2 ht.2⟩)
  simp [phase, hf]

private theorem phase_bounds {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    0 ≤ phase T t ∧ phase T t < T := by
  have hm := mem_period hT ht
  rw [phase_eq hT hm]
  exact ⟨sub_nonneg.2 hm.1, by linarith [hm.2]⟩

private theorem phase_at_pulse {T : ℝ} (hT : 0 < T) (n : ℕ) :
    phase T (n * T) = 0 := by
  rw [phase_eq hT ⟨le_rfl, pulse_lt hT n⟩, sub_self]

private theorem phase_left {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Tendsto (phase T) (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 T) := by
  have hb : ((n : ℝ) + 1) * T - n * T = T := by ring
  have hd := (hasDerivAt_id (((n : ℝ) + 1) * T)).sub_const ((n : ℝ) * T)
  have ht : Tendsto (fun t : ℝ => t - n * T) (𝓝[<] (((n : ℝ) + 1) * T))
      (𝓝 (((n : ℝ) + 1) * T - n * T)) :=
    hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hb] at ht
  exact ht.congr'
    (eventually_of_mem (Ioo_mem_nhdsLT (pulse_lt hT n))
      fun t ht => (phase_eq hT (Ioo_subset_Ico_self ht)).symm)

private theorem phase_deriv {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    HasDerivWithinAt (phase T) 1 (Ici t) t := by
  let n := ⌊t / T⌋₊
  have hm : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T) := mem_period hT ht
  have he : phase T =ᶠ[𝓝[≥] t] (fun u : ℝ => u - n * T) := by
    filter_upwards [Ico_mem_nhdsGE hm.2] with u hu
    exact phase_eq hT ⟨hm.1.trans hu.1, hu.2⟩
  exact ((hasDerivAt_id t).sub_const ((n : ℝ) * T)).hasDerivWithinAt.congr_of_eventuallyEq
    he (phase_eq hT hm)

private theorem phase_deriv_interior {T t : ℝ} (hT : 0 < T) {n : ℕ}
    (ht : t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T)) :
    HasDerivAt (phase T) 1 t := by
  exact ((hasDerivAt_id t).sub_const ((n : ℝ) * T)).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun u hu => phase_eq hT (Ioo_subset_Ico_self hu))

private theorem le_of_right_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hneg : ∀ t ∈ Ico a b, f' t ≤ 0) : f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary hc hd (B := fun _ => f a) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const t _ _) hneg ⟨hab, le_rfl⟩

private theorem eventually_ge_of_right_deriv {f f' : ℝ → ℝ} {a H k : ℝ}
    (ha : 0 ≤ a) (hk : 0 < k) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici t) t)
    (hpos : ∀ t ≥ a, f t ≤ H → 2 * k ≤ f' t) : ∀ᶠ t in atTop, H ≤ f t := by
  filter_upwards [eventually_ge_atTop (max a (a + (H - f a) / k))] with b hb
  have hab := (le_max_left _ _).trans hb
  have hB : -f a ≤ -(H - k * (b - a)) := by
    have hh := (le_max_right _ _).trans hb
    have := (div_le_iff₀ hk).1 (show (H - f a) / k ≤ b - a by linarith)
    linarith
  have hle := image_le_of_deriv_right_lt_deriv_boundary
    (hc.neg.mono (fun _ ht => ha.trans ht.1))
    (fun t ht => (hd t (ha.trans ht.1)).neg)
    (B := fun t => -(H - k * (b - t))) (B' := fun _ => -k) hB
    (fun t => by
      have hh := ((((hasDerivAt_id t).const_sub b).const_mul k).const_sub H).neg
      simpa only [Pi.neg_def, id_eq, mul_one, neg_neg, mul_neg_one] using hh)
    (fun t ht he => by
      have hft : f t ≤ H := by
        change -f t = -(H - k * (b - t)) at he
        linarith [mul_nonneg hk.le (sub_nonneg.2 ht.2.le)]
      linarith [hpos t ht.1 hft])
    (x := b) ⟨hab, le_rfl⟩
  change -f b ≤ -(H - k * (b - b)) at hle
  linarith

private theorem diseaseFree_bounds {P : Params} {T p : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp0 : 0 ≤ p) (hp₁ : p < P.p₁ T) :
    ∃ m > (0 : ℝ), ∀ t ≥ 0, m ≤ P.diseaseFree T p t ∧ P.diseaseFree T p t ≤ P.A := by
  let B := exp (P.A * T) * (1 - p) - 1
  have hB : 0 < B := by
    have hx := (P.fixedPoint_pos_iff hA hT).2 hp₁
    rw [P.fixedPoint_eq hA hT] at hx
    have hd : 0 < exp (P.A * T) - 1 :=
      sub_pos.2 (one_lt_exp_iff.2 (mul_pos hA hT))
    exact (mul_pos_iff_of_pos_left hA).1 ((div_pos_iff_of_pos_right hd).1 hx)
  refine ⟨P.A * B / (B + p * exp (P.A * T)), by positivity, ?_⟩
  intro t ht
  have hd : 0 < B + p * exp (P.A * (T - phase T t)) := by positivity
  change _ ≤ P.A * B / (B + p * exp (P.A * (T - phase T t))) ∧
    P.A * B / (B + p * exp (P.A * (T - phase T t))) ≤ P.A
  constructor
  · apply div_le_div_of_nonneg_left (mul_nonneg hA.le hB.le) hd
    gcongr
    linarith [(phase_bounds hT ht).1]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hA.le (mul_nonneg hp0 (exp_pos (P.A * (T - phase T t))).le)]

/-- The susceptible ratio is continuous through pulses because both levels have the same jump. -/
private theorem susceptible_ratio {P : Params} {T p : ℝ} {S I D : ℝ → ℝ}
    (hT : 0 < T) (hq : 0 < 1 - p) (h : P.IsSolution T p S I) (hD : P.IsSolution T p D 0)
    (hDp : ∀ t ≥ 0, 0 < D t) :
    ContinuousOn (fun t => S t / D t) (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun u => S u / D u)
        ((S t / D t) * (D t * (1 - S t / D t) - P.β₀ * I t)) (Ici t) t := by
  have hderiv t (ht : 0 ≤ t) : HasDerivWithinAt (fun u => S u / D u)
      ((S t / D t) * (D t * (1 - S t / D t) - P.β₀ * I t)) (Ici t) t := by
    have hd := (solution_right hD hT ht).1
    simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero] at hd
    convert ((solution_right h hT ht).1.div hd (hDp t ht).ne') using 1
    field_simp [(hDp t ht).ne']
    ring
  refine ⟨continuousOn_of_right_of_pulses hT
    (fun t ht => (hderiv t ht).continuousWithinAt) ?_ ?_, hderiv⟩
  · intro n t ht
    have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1.le
    exact (h.hasDerivAt_S n t ht).continuousAt.div
      (hD.hasDerivAt_S n t ht).continuousAt (hDp t ht0).ne'
  · intro n
    obtain ⟨Ls, hs, hsp⟩ := h.pulse_S n
    obtain ⟨Ld, hd, hdp⟩ := hD.pulse_S n
    have hb : 0 ≤ ((n : ℝ) + 1) * T := by positivity
    have hLd : 0 < Ld := (mul_pos_iff_of_pos_left hq).1 (hdp ▸ hDp _ hb)
    convert hs.div hd hLd.ne' using 2
    rw [hsp, hdp, mul_div_mul_left _ _ hq.ne']

private theorem ratio_pos {r I D : ℝ → ℝ} {A β : ℝ}
    (hrc : ContinuousOn r (Ici 0)) (hIc : ContinuousOn I (Ici 0))
    (hr : ∀ t ≥ 0, 0 ≤ r t) (hr0 : 0 < r 0) (hD : ∀ t ≥ 0, 0 ≤ D t ∧ D t ≤ A)
    (hd : ∀ t ≥ 0, HasDerivWithinAt r
      (r t * (D t * (1 - r t) - β * I t)) (Ici t) t) :
    ∀ t ≥ 0, 0 < r t := by
  intro b hb
  let g : ℝ → ℝ := fun t => A * r t + β * I t
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 b).Nonempty from ⟨0, le_rfl, hb⟩)
    (((hrc.const_mul A).add (hIc.const_mul β)).mono (fun _ ht => ht.1))
  let K := g u
  have hneg := le_of_right_deriv_nonpos (f := fun t => -(r t * exp (K * t))) hb
    ((hrc.mul (Continuous.continuousOn (by fun_prop))).neg.mono (fun _ ht => ht.1))
    (fun t ht => ((hd t ht.1).mul (((hasDerivAt_id t).const_mul K).exp.hasDerivWithinAt)).neg)
    (fun t ht => by
      have hg : g t ≤ K := hu ⟨ht.1, ht.2.le⟩
      have hcoef : 0 ≤ D t * (1 - r t) - β * I t + K := by
        dsimp [g] at hg
        nlinarith [(hD t ht.1).1, mul_nonneg (sub_nonneg.2 (hD t ht.1).2) (hr t ht.1)]
      simpa only [id_eq, mul_one, neg_nonpos] using
        (show 0 ≤ r t * (D t * (1 - r t) - β * I t) * exp (K * t) +
          r t * (exp (K * t) * K) by
          calc
            _ = (r t * (D t * (1 - r t) - β * I t + K)) * exp (K * t) := by ring
            _ ≥ 0 := mul_nonneg (mul_nonneg (hr t ht.1) hcoef) (exp_pos _).le))
  simp only [mul_zero, exp_zero, mul_one, neg_le_neg_iff] at hneg
  exact (mul_pos_iff_of_pos_right (exp_pos _)).1 (hr0.trans_le hneg)

private theorem ratio_eventually_le {r I D : ℝ → ℝ} {β m ε : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hε : 0 < ε) (hrc : ContinuousOn r (Ici 0))
    (hI : ∀ t ≥ 0, 0 ≤ I t) (hD : ∀ t ≥ 0, m ≤ D t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt r
      (r t * (D t * (1 - r t) - β * I t)) (Ici t) t) :
    ∀ᶠ t in atTop, r t ≤ 1 + ε := by
  have h := eventually_ge_of_right_deriv (H := -(1 + ε)) (a := 0) (k := m * ε / 2)
    le_rfl (by positivity) hrc.neg (fun t ht => (hd t ht).neg) (fun t ht ht' => by
      change -r t ≤ -(1 + ε) at ht'
      have hr : 1 + ε ≤ r t := by linarith
      have hload : m * ε ≤ D t * (r t - 1) :=
        mul_le_mul (hD t ht) (by linarith) hε.le (hm.le.trans (hD t ht))
      have hcoef : m * ε ≤ -(D t * (1 - r t) - β * I t) := by
        linarith [mul_nonneg hβ.le (hI t ht)]
      have hproduct := mul_le_mul (show 1 ≤ r t by linarith)
        hcoef (mul_nonneg hm.le hε.le) (by linarith : 0 ≤ r t)
      linarith)
  simpa only [Pi.neg_apply, neg_le_neg_iff] using h

private theorem ratio_tendsto_one {r I D : ℝ → ℝ} {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hrc : ContinuousOn r (Ici 0))
    (hr : ∀ t ≥ 0, 0 < r t) (hI : ∀ t ≥ 0, 0 ≤ I t) (hD : ∀ t ≥ 0, m ≤ D t)
    (hIt : Tendsto I atTop (𝓝 0))
    (hd : ∀ t ≥ 0, HasDerivWithinAt r
      (r t * (D t * (1 - r t) - β * I t)) (Ici t) t) :
    Tendsto r atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let L := (max l 0 + 1) / 2
    have hl' : l < L := by dsimp [L]; linarith [le_max_left l 0, max_lt hl zero_lt_one]
    have hL0 : 0 < L := by dsimp [L]; linarith [le_max_right l 0]
    have hL1 : L < 1 := by dsimp [L]; linarith [max_lt hl zero_lt_one]
    let k := m * (1 - L) / 4
    have hk : 0 < k := by dsimp [k]; positivity
    have he := (hIt.const_mul β).eventually (gt_mem_nhds (show β * 0 < 2 * k by linarith))
    obtain ⟨a, ha⟩ := eventually_atTop.1 he
    have hdlog t (ht : 0 ≤ t) :
        HasDerivWithinAt (fun t => log (r t)) (D t * (1 - r t) - β * I t) (Ici t) t := by
      simpa only [mul_div_cancel_left₀ _ (hr t ht).ne'] using (hd t ht).log (hr t ht).ne'
    have he' := eventually_ge_of_right_deriv (H := log L) (le_max_right a 0) hk
      (hrc.log (fun t ht => (hr t ht).ne')) hdlog (fun t ht hlog => by
        have ht0 := (le_max_right a 0).trans ht
        have hrt : r t ≤ L := (log_le_log_iff (hr t ht0) hL0).1 hlog
        have hprod := mul_le_mul (hD t ht0) (show 1 - L ≤ 1 - r t by linarith)
          (sub_nonneg.2 hL1.le) (hm.le.trans (hD t ht0))
        have hsmall := ha t ((le_max_left a 0).trans ht)
        change β * I t < 2 * k at hsmall
        dsimp [k] at *
        linarith)
    filter_upwards [he', eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact hl'.trans_le ((log_le_log_iff hL0 (hr t ht0)).1 ht)
  · intro u hu
    filter_upwards [ratio_eventually_le hβ hm (ε := (u - 1) / 2)
      (by linarith) hrc hI hD hd] with t ht
    linarith

/-- The phase term cancels the jump of the logarithm of the periodic profile. -/
private theorem log_profile_drift {P : Params} {T p : ℝ} {D : ℝ → ℝ}
    (hT : 0 < T) (hq : 0 < 1 - p) (hD : P.IsSolution T p D 0) (hDp : ∀ t ≥ 0, 0 < D t) :
    let k := log (1 - p) / T
    let F := fun t => log (D t) + k * phase T t
    ContinuousOn F (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt F (P.A - D t + k) (Ici t) t := by
  dsimp only
  let k := log (1 - p) / T
  let F := fun t => log (D t) + k * phase T t
  have hd t (ht : 0 ≤ t) : HasDerivWithinAt F (P.A - D t + k) (Ici t) t := by
    have hh := (solution_right hD hT ht).1
    simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero] at hh
    simpa only [F, Pi.add_def, mul_div_cancel_left₀ _ (hDp t ht).ne', mul_one] using
      (hh.log (hDp t ht).ne').add ((phase_deriv hT ht).const_mul k)
  refine ⟨continuousOn_of_right_of_pulses hT
    (fun t ht => (hd t ht).continuousWithinAt) ?_ ?_, hd⟩
  · intro n t ht
    have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1.le
    exact ((hD.hasDerivAt_S n t ht).continuousAt.log (hDp t ht0).ne').add
      ((phase_deriv_interior hT ht).continuousAt.const_mul k)
  · intro n
    obtain ⟨L, hL, hJ⟩ := hD.pulse_S n
    have hb : 0 ≤ ((n : ℝ) + 1) * T := by positivity
    have hLp : 0 < L := (mul_pos_iff_of_pos_left hq).1 (hJ ▸ hDp _ hb)
    have ht := (hL.log hLp.ne').add ((phase_left hT n).const_mul k)
    have hphase : phase T (((n : ℝ) + 1) * T) = 0 := by
      simpa only [Nat.cast_succ] using phase_at_pulse hT (n + 1)
    have hkT : k * T = log (1 - p) := div_mul_cancel₀ _ hT.ne'
    change Tendsto F _ (𝓝 (F _))
    convert ht using 2
    simp only [F, hphase, mul_zero, add_zero, hJ, log_mul hq.ne' hLp.ne', hkT]
    exact add_comm _ _

private theorem infected_tendsto_zero {P : Params} {T p m : ℝ} {S I D : ℝ → ℝ}
    (hT : 0 < T) (hp0 : 0 ≤ p) (hq : 0 < 1 - p) (hβ : 0 < P.β₀) (hm : 0 < m)
    (hgap : 0 < P.σ + P.g - P.β₀ * (P.A + log (1 - p) / T))
    (h : P.IsSolution T p S I) (hD : P.IsSolution T p D 0)
    (hDlow : ∀ t ≥ 0, m ≤ D t) (hI : ∀ t ≥ 0, 0 ≤ I t)
    (hIc : ContinuousOn I (Ici 0)) (hUpper : ∀ ε > 0, ∀ᶠ t in atTop, S t - D t ≤ ε) :
    Tendsto I atTop (𝓝 0) := by
  let k := log (1 - p) / T
  let c := P.σ + P.g - P.β₀ * (P.A + k)
  let γ := c / 2
  have hγ : 0 < γ := half_pos hgap
  let F := fun t => log (D t) + k * phase T t
  have ⟨hFc, hFd⟩ := log_profile_drift hT hq hD (fun t ht => hm.trans_le (hDlow t ht))
  let W := fun t => I t * exp (P.β₀ * F t + γ * t)
  have hWc : ContinuousOn W (Ici 0) :=
    hIc.mul (((hFc.const_mul _).add (continuousOn_id.const_mul γ)).rexp)
  have hWd t (ht : 0 ≤ t) : HasDerivWithinAt W
      (W t * (P.β₀ * (S t - D t) - c + γ)) (Ici t) t := by
    have hd := (solution_right h hT ht).2.mul
      (((hFd t ht).const_mul P.β₀).add (((hasDerivAt_id t).const_mul γ).hasDerivWithinAt)).exp
    have he :
        (P.β₀ * I t * S t - (P.σ + P.g) * I t) * exp (P.β₀ * F t + γ * t) +
          I t * (exp (P.β₀ * F t + γ * t) * (P.β₀ * (P.A - D t + k) + γ * 1)) =
        W t * (P.β₀ * (S t - D t) - c + γ) := by
      dsimp only [W, c]
      ring
    have hd' : HasDerivWithinAt W
        ((P.β₀ * I t * S t - (P.σ + P.g) * I t) * exp (P.β₀ * F t + γ * t) +
          I t * (exp (P.β₀ * F t + γ * t) * (P.β₀ * (P.A - D t + k) + γ * 1))) (Ici t) t := by
      simpa only [W, F, k, Pi.mul_def, Pi.add_def, id_eq] using hd
    exact hd'.congr_deriv he
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hUpper (γ / P.β₀) (div_pos hγ hβ))
  let b := max a 0
  have hb : 0 ≤ b := le_max_right _ _
  have hWle t (ht : b ≤ t) : W t ≤ W b := by
    apply le_of_right_deriv_nonpos ht (hWc.mono (fun _ hu => hb.trans hu.1))
      (fun u hu => hWd u (hb.trans hu.1))
    intro u hu
    have hu0 := hb.trans hu.1
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hI u hu0) (exp_pos _).le)
    have hh := (le_div_iff₀ hβ).1 (ha u ((le_max_left _ _).trans hu.1))
    dsimp [γ] at *
    linarith
  have hk : k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (log_nonpos hq.le (by linarith)) hT.le
  let C := log m + k * T
  have hFle t (ht : 0 ≤ t) : C ≤ F t :=
    add_le_add (log_le_log hm (hDlow t ht))
      (mul_le_mul_of_nonpos_left (phase_bounds hT ht).2.le hk)
  have hbound : ∀ᶠ t in atTop, I t ≤ (W b * exp (-(P.β₀ * C))) * exp (-(γ * t)) := by
    filter_upwards [eventually_ge_atTop b] with t ht
    have hmul : I t * exp (P.β₀ * C + γ * t) ≤ W b :=
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left (hFle t (hb.trans ht)) hβ.le]))
        (hI t (hb.trans ht))).trans (hWle t ht)
    have hh := (le_div_iff₀ (exp_pos (P.β₀ * C + γ * t))).2 hmul
    rw [div_eq_mul_inv, ← exp_neg, neg_add, exp_add, ← mul_assoc] at hh
    exact hh
  have hlim : Tendsto (fun t : ℝ => (W b * exp (-(P.β₀ * C))) * exp (-(γ * t)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)).const_mul
        (W b * exp (-(P.β₀ * C)))
  exact squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono hI) hbound hlim

end Helpers

/-- **Theorem A (3): global convergence to the disease-free periodic solution.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p₂(T) < p < p₁(T)`, every solution `(S, I)` that is
nonnegative on `[0, ∞)` and has `S(0) > 0` satisfies `S(t) - 𝒮(t) → 0` and `I(t) → 0` as `t → ∞`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (3), and
Section 9. -/
public theorem tendsto_diseaseFree_of_p₂_lt (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto (fun t => S t - P.diseaseFree T p t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0)
    := by
  let D := P.diseaseFree T p
  have hp0 : 0 ≤ p := ((P.p₂_pos hT hc).trans hp₂).le
  have hp1 : p < 1 := hp₁.trans P.p₁_lt_one
  have hq : 0 < 1 - p := sub_pos.2 hp1
  have hD := P.isSolution_diseaseFree hA hT hp0 hp1
  obtain ⟨m, hm, hDb⟩ := diseaseFree_bounds hA hT hp0 hp₁
  have hDp t (ht : 0 ≤ t) : 0 < D t := hm.trans_le (hDb t ht).1
  let r := fun t => S t / D t
  obtain ⟨hrc, hrd⟩ := susceptible_ratio hT hq h hD hDp
  have hIc := continuousOn_of_right_of_pulses hT
    (fun t ht => (solution_right h hT ht).2.continuousWithinAt)
    (fun n t ht => (h.hasDerivAt_I n t ht).continuousAt) h.pulse_I
  have hDlow t (ht : 0 ≤ t) : m ≤ D t := (hDb t ht).1
  have hr0 : 0 < r 0 := div_pos hS0 (hDp 0 le_rfl)
  have hr t (ht : 0 ≤ t) : 0 ≤ r t := div_nonneg (hS t ht) (hDp t ht).le
  have hrp := ratio_pos hrc hIc hr hr0
    (fun t ht => ⟨(hDp t ht).le, (hDb t ht).2⟩) hrd
  have hdiff t (ht : 0 ≤ t) : S t - D t = (r t - 1) * D t := by
    dsimp [r]
    rw [sub_mul, div_mul_cancel₀ _ (hDp t ht).ne', one_mul]
  have hUpper ε (hε : 0 < ε) : ∀ᶠ t in atTop, S t - D t ≤ ε := by
    filter_upwards [ratio_eventually_le hβ hm (div_pos hε hA) hrc hI hDlow hrd,
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [hdiff t ht0]
    calc
      _ ≤ (ε / P.A) * P.A :=
        mul_le_mul (by linarith) (hDb t ht0).2 (hDp t ht0).le (div_pos hε hA).le
      _ = ε := div_mul_cancel₀ _ hA.ne'
  have hgap : 0 < P.σ + P.g - P.β₀ * (P.A + Real.log (1 - p) / T) := by
    have hmult := (P.floquet_diseaseFree_lt_one_iff hA hβ hσg hT hp0 hp1).2 ⟨hp₂, hp₁⟩
    have hi := hmult.2
    rw [P.floquetInfected_diseaseFree hA hT hp0 hp1, Real.exp_lt_one_iff] at hi
    have hmean : (P.A + Real.log (1 - p) / T) * T = P.A * T + Real.log (1 - p) := by
      rw [add_mul, div_mul_cancel₀ _ hT.ne']
    apply (mul_pos_iff_of_pos_right hT).1
    rw [sub_mul, mul_assoc, hmean]
    linarith
  have hIt := infected_tendsto_zero hT hp0 hq hβ hm hgap h hD hDlow hI hIc hUpper
  refine ⟨?_, hIt⟩
  have hrt := ratio_tendsto_one hβ hm hrc hrp hI hDlow hIt hrd
  have hlim : Tendsto (fun t => |r t - 1| * P.A) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using ((hrt.sub_const 1).abs.mul_const P.A)
  have hnorm : Tendsto (fun t => |S t - D t|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) _ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hdiff t ht, abs_mul, abs_of_nonneg (hDp t ht).le]
    exact mul_le_mul_of_nonneg_left (hDb t ht).2 (abs_nonneg _)
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hnorm

end WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted
