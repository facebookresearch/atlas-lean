/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.LinearDifferenceStability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler-forward stability of the adaptive leaky integrate-and-fire neuron

The spike-free, undriven update has a bounded interval of stable couplings. The supremum
of the stable oscillation angles tends to zero as both time constants tend to infinity.
-/

public section

open Filter Topology Real Set
open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Analysis.ODE.LinearDifferenceStability
open scoped ComplexConjugate

namespace Domains.Biology.Neuroscience.EulerForwardAdLIF

private theorem real_roots_stable {t d : ℝ} (ht : 0 < t) (ht' : t < 2) (hd : 4 * d ≤ t ^ 2) :
    (∀ z, IsCharRoot t d z → ‖z‖ < 1) ↔ t - 1 < d := by
  constructor
  · intro h
    obtain ⟨z, hz, hre, -⟩ := exists_isCharRoot t d
    have hlt := (le_abs_self _).trans_lt ((Complex.abs_re_le_norm z).trans_lt (h z hz))
    have he := hz.re_im.1
    rw [hz.im_eq_zero hd] at he
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + z.re - t by linarith)]
  · intro h z hz
    have him := hz.im_eq_zero hd
    have he := hz.re_im.1
    rw [him] at he
    rw [← Complex.abs_re_eq_norm.mpr him, abs_lt]
    constructor
    · by_contra! hle
      nlinarith [mul_nonneg (show 0 ≤ -1 - z.re by linarith)
        (show 0 ≤ 1 + t - z.re by linarith)]
    · by_contra! hle
      nlinarith [mul_nonneg (show 0 ≤ z.re - 1 by linarith)
        (show 0 ≤ z.re + 1 - t by linarith)]

private theorem complex_roots {t d y : ℝ} (hy : 0 < y) (hy' : y ^ 2 = d - (t / 2) ^ 2) :
    let w : ℂ := ⟨t / 2, y⟩
    {z | IsCharRoot t d z} = {w, conj w} ∧ ‖w‖ = √d := by
  intro w
  constructor
  · ext z
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      have hn := h.im_ne_zero (by nlinarith [sq_pos_of_pos hy])
      have hr : z.re = t / 2 := by linarith [(mul_eq_zero.mp h.re_im.2).resolve_left hn]
      have he := h.re_im.1
      rw [hr] at he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z.im ^ 2 = y ^ 2 by linarith) with hi | hi
      · exact Or.inl (Complex.ext hr hi)
      · exact Or.inr (Complex.ext hr hi)
    · rintro (rfl | rfl) <;> unfold IsCharRoot <;> apply Complex.ext <;>
        simp [w, pow_two] <;> nlinarith
  · rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    change t / 2 * (t / 2) + y * y = d
    linarith

private theorem angle_lt {z w : ℂ} (hre : z.re = w.re) (hp : 0 < w.re)
    (hz : ‖z‖ < 1) (hw : ‖w‖ = 1) : |z.arg| < |w.arg| := by
  have hne : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact hp.ne hre
  apply (strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩).mp
  have he := Complex.norm_mul_cos_arg w
  rw [hw, one_mul] at he
  rw [cos_abs, cos_abs, he, Complex.cos_arg hne, hre]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hne)).mpr (by nlinarith)

private theorem slow_limit (δ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => arcsin (√(4 - (exp (-δ / p.1) + exp (-δ / p.2)) ^ 2) / 2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp (-δ / x)) atTop (𝓝 1) :=
    tendsto_exp_nhds_zero_nhds_one.comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hs := (h.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℝ)))).add
    (h.comp tendsto_snd)
  have hφ := continuous_arcsin.continuousAt.tendsto.comp
    ((continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (4 : ℝ))).sub (hs.pow 2))).div_const 2)
  norm_num [Function.comp_def] at hφ
  exact hφ

/-- **Stability and frequency ceiling of the Euler-forward adaptive LIF update.** For a
positive step `δ` and positive time constants `τu, τw`, take the input and spikes to be zero.
The two coordinates are voltage and adaptation, in that order. Every real trajectory tends
to zero exactly when every eigenvalue is inside the open unit disk. Oscillation means a
non-real eigenvalue pair, not sign changes from a negative real eigenvalue. The stable
interval is `(-1, aMax)`; its real-eigenvalue regime ends at `a₀`. Above `a₀` the
conjugate pair has strictly increasing common modulus, the spectral radius, reaching one at `aMax`.
For either eigenvalue the frequency is the absolute principal argument divided by `2πδ`;
in the stable oscillatory regime it is below half the Nyquist frequency. The angle ceiling
`φ` is a strict supremum, not a maximum. It tends to zero as both time constants diverge
independently at fixed step.

Source: ATLAS, *Euler-forward discretization of the adaptive LIF neuron: shrinking stable
frequency band*, items 1–4, citing [M. Baronig, R. Ferrand, S. Sabathiel and R. Legenstein,
*Advancing spatio-temporal processing through adaptation in spiking neural networks*
(Lemmas 1.3, 1.4, 1.7, 1.8 and Corollary 1.4.1)][baronig2025adaptation] (not read; unverified). -/
theorem stability_and_frequency_ceiling (δ τu τw : ℝ) (hδ : 0 < δ) (hu : 0 < τu) (hw : 0 < τw) :
    let α := exp (-δ / τu)
    let β := exp (-δ / τw)
    let c := (1 - α) * (1 - β)
    let a₀ := (α - β) ^ 2 / (4 * c)
    let aMax := (1 - α * β) / c
    let M := fun a : ℝ => !![α, -(1 - α); a * (1 - β), β]
    let A := fun a => (M a).map (algebraMap ℝ ℂ)
    let w := fun a : ℝ => (⟨(α + β) / 2, √(4 * a * c - (α - β) ^ 2) / 2⟩ : ℂ)
    let r := fun a : ℝ => √(α * β + a * c)
    let φ := arcsin (√(4 - (α + β) ^ 2) / 2)
    a₀ < aMax ∧
    (∀ a, (∀ z ∈ spectrum ℂ (A a), ‖z‖ < 1) ↔ a ∈ Ioo (-1) aMax) ∧
    (∀ a ∈ Ioc (-1) a₀, ∀ z ∈ spectrum ℂ (A a), z.im = 0) ∧
    (∀ a > a₀, 0 < (w a).im ∧ spectrum ℂ (A a) = {w a, conj (w a)} ∧
      ‖w a‖ = r a ∧ (spectralRadius ℂ (A a)).toReal = r a) ∧
    (∀ a, (∀ s : ℕ → Fin 2 → ℝ, (∀ k, s (k + 1) = (M a).mulVec (s k)) →
      Tendsto s atTop (𝓝 0)) ↔ a ∈ Ioo (-1) aMax) ∧
    StrictMonoOn r (Ioi a₀) ∧ r aMax = 1 ∧
    (∀ a ∈ Ioo a₀ aMax, ∀ z ∈ spectrum ℂ (A a), 0 < z.re ∧ |z.arg| < φ ∧
      |z.arg| / (2 * π * δ) < (1 / (2 * δ)) / 2) ∧
    IsLUB {θ | ∃ a ∈ Ioo a₀ aMax, ∃ z ∈ spectrum ℂ (A a), |z.arg| = θ} φ ∧
    Tendsto (fun p : ℝ × ℝ => arcsin (√(4 - (exp (-δ / p.1) + exp (-δ / p.2)) ^ 2) / 2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  intro α β c a₀ aMax M A w r φ
  have hα : α < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) hu)
  have hβ : β < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) hw)
  have hc : 0 < c := mul_pos (sub_pos.mpr hα) (sub_pos.mpr hβ)
  let t := α + β
  let d := fun a : ℝ => α * β + a * c
  have ht : 0 < t := add_pos (exp_pos _) (exp_pos _)
  have ht' : t < 2 := by unfold t; linarith
  have h₀ : 0 ≤ a₀ := div_nonneg (sq_nonneg _) (by positivity)
  have hmax : d aMax = 1 := by simp [d, aMax, div_mul_cancel₀ _ hc.ne']
  have hdisc (a : ℝ) : t ^ 2 < 4 * d a ↔ a₀ < a := by
    unfold a₀
    rw [div_lt_iff₀ (by positivity : 0 < 4 * c)]
    unfold t d
    constructor <;> intro h <;> linarith
  have hband : a₀ < aMax := (hdisc _).mp (by rw [hmax]; nlinarith)
  have hdmono : StrictMono d := fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right h hc) _
  have hroot (a : ℝ) (z : ℂ) : z ∈ spectrum ℂ (A a) ↔ IsCharRoot t (d a) z := by
    unfold A
    rw [mem_spectrum_iff_isCharRoot]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, M, t, d, c]
    ring_nf
  have hpair (a : ℝ) (ha : a₀ < a) : 0 < (w a).im ∧ spectrum ℂ (A a) = {w a, conj (w a)} ∧
      ‖w a‖ = r a := by
    have hrad : 0 < 4 * a * c - (α - β) ^ 2 := by
      have h := (hdisc a).mpr ha
      unfold t d at h
      linarith
    have hy : 0 < (w a).im := half_pos (sqrt_pos.mpr hrad)
    have he : (w a).im ^ 2 = d a - (t / 2) ^ 2 := by
      simp only [w, d, t, div_pow, sq_sqrt hrad.le]
      ring
    have hs : spectrum ℂ (A a) = {z | IsCharRoot t (d a) z} := Set.ext (hroot a)
    rw [hs]
    exact ⟨hy, complex_roots hy he⟩
  have hrmax : r aMax = 1 := by change √(d aMax) = 1; rw [hmax, sqrt_one]
  have hstable (a : ℝ) : (∀ z ∈ spectrum ℂ (A a), ‖z‖ < 1) ↔ a ∈ Ioo (-1) aMax := by
    rcases lt_or_ge a₀ a with ha | ha
    · obtain ⟨-, hs, hn⟩ := hpair a ha
      simp only [hs, forall_mem_insert, forall_mem_singleton, Complex.norm_conj, and_self, hn,
        mem_Ioo, show -1 < a by linarith, true_and]
      change √(d a) < 1 ↔ _
      rw [Real.sqrt_lt' one_pos, one_pow, ← hmax, hdmono.lt_iff_lt]
    · simp only [hroot, real_roots_stable ht ht' (le_of_not_gt (mt (hdisc a).mp ha.not_gt)),
        mem_Ioo, ha.trans_lt hband, and_true]
      have he : d a - (t - 1) = (a + 1) * c := by unfold d t c; ring
      rw [← sub_pos, he, mul_pos_iff_of_pos_right hc]
      constructor <;> intro h <;> linarith
  have hwmax := (hpair aMax hband).2.2.trans hrmax
  have hre : 0 < (w aMax).re := half_pos ht
  have hφ : |(w aMax).arg| = φ := by
    rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr (hpair aMax hband).1.le),
      Complex.arg_of_re_nonneg hre.le, hwmax, div_one]
    have he : 4 * aMax * c - (α - β) ^ 2 = 4 - (α + β) ^ 2 := by
      unfold d at hmax
      linarith
    simp only [φ, w, he]
  have hangle (a : ℝ) (ha : a ∈ Ioo a₀ aMax) (z : ℂ) (hz : z ∈ spectrum ℂ (A a)) :
      0 < z.re ∧ |z.arg| < φ ∧ |z.arg| / (2 * π * δ) < (1 / (2 * δ)) / 2 := by
    have hzre : z.re = (w aMax).re := by
      rw [(hpair a ha.1).2.1, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> rfl
    have hp := hre.trans_eq hzre.symm
    have hn := (hstable a).mpr ⟨by linarith [ha.1], ha.2⟩ z hz
    refine ⟨hp, (angle_lt hzre hre hn hwmax).trans_eq hφ, ?_⟩
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)
    field_simp
    linarith
  refine ⟨hband, hstable, ?_, ?_, ?_, ?_, hrmax, hangle, ⟨?_, ?_⟩, slow_limit δ⟩
  · intro a ha z hz
    exact ((hroot a z).mp hz).im_eq_zero (le_of_not_gt (mt (hdisc a).mp ha.2.not_gt))
  · intro a ha
    obtain ⟨hy, hs, hn⟩ := hpair a ha
    refine ⟨hy, hs, hn, ?_⟩
    rw [spectralRadius_eq_of_unital, hs, iSup_insert, iSup_singleton]
    simp [hn]
  · intro a
    rw [← hasGeometricPowerBound_iff_all_trajectories_tendsto,
      ← real_roots_iff_hasGeometricPowerBound]
    simpa only [Matrix.mem_spectrum_iff_isRoot_charpoly, A, Complex.coe_algebraMap] using hstable a
  · intro a ha b _ hab
    exact sqrt_lt_sqrt (by have := (hdisc a).mpr ha; nlinarith [sq_nonneg t] : 0 ≤ d a)
      (hdmono hab)
  · rintro θ ⟨a, ha, z, hz, rfl⟩
    exact (hangle a ha z hz).2.1.le
  · intro b hb
    -- Approach the unit circle from within the open oscillatory interval.
    have hcont : ContinuousAt (fun a => arcsin ((w a).im / r a)) aMax := by
      apply continuous_arcsin.continuousAt.comp
      exact (show ContinuousAt (fun a => (w a).im) aMax by simp only [w]; fun_prop).div
        (by unfold r; fun_prop) (by rw [hrmax]; exact one_ne_zero)
    have hlim := hcont.continuousWithinAt (s := Iio aMax) |>.tendsto
    have he : arcsin ((w aMax).im / r aMax) = φ := by
      rw [← hφ, abs_of_nonneg (Complex.arg_nonneg_iff.mpr (hpair aMax hband).1.le),
        Complex.arg_of_re_nonneg hre.le, hwmax, hrmax]
    rw [← he]
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hband] with a ha
    obtain ⟨hy, hs, hn⟩ := hpair a ha.1
    exact hb ⟨a, ha, w a, by rw [hs]; exact mem_insert _ _, by
      rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr hy.le),
        Complex.arg_of_re_nonneg (show 0 ≤ (w a).re from hre.le), hn]⟩

end Domains.Biology.Neuroscience.EulerForwardAdLIF
