/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
public import MathlibExt.Probability.Martingale.BurkholderConformalFourier
public import MathlibExt.Probability.Martingale.BurkholderConformalNearFar
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The Bañuelos–Janakiraman bound `‖B‖_p ≤ √(2p(p-1))` for `p ≥ 2`

This file assembles the conformal-martingale route to the Bañuelos–Janakiraman bound for the
Beurling–Ahlfors transform `B` on `ℂ`:

* the discrete conformal walk (`beurScheme`) pairs `f` against `g` with an error bounded by the
  sharp conformal Burkholder constant (`beurScheme_integral_pairing_le`, near/far split);
* on the Fourier side the same pairing converges to `Re((κ/2) ∫ (conj ξ/ξ) 𝓕f conj 𝓕g)`
  (`integral_pathAvg_pair_beurScheme_close`);
* `∫ (conj ξ/ξ) 𝓕f conj 𝓕g = ∫ Bf · conj g` (`integral_beurlingTransform_mul_conj`).

With `|κ|² = 2(p-1)/p` (the sharp conformal range) and the phase of `κ` chosen to align the
pairing, this gives `|∫ Bf · conj g| ≤ √(2p(p-1)) ‖f‖_p ‖g‖_q` for `f, g ∈ C_c^∞`; duality
(`eLpNorm_le_of_forall_norm_integral_mul_conj_le`, complex-valued, no constant lost) and the
density transfer `isBound_of_smooth_bound` give the admissible bound.

## Main results

* `re_kappa_half_pairing_le`: `Re((κ/2) ∫ (conj ξ/ξ) 𝓕f conj 𝓕g) ≤ (p-1) ‖f‖_p ‖g‖_q`.
* `norm_integral_beurlingTransform_mul_conj_le`: `|∫ Bf · conj g| ≤ √(2p(p-1)) ‖f‖_p ‖g‖_q`.
* `eLpNorm_le_of_forall_norm_integral_mul_conj_le`: complex `L^p`–`L^q` duality against `C_c^∞`.
* `isBound_sqrt_two_mul_mul_sub_one`: `IsBound p √(2p(p-1))` for every `p ≥ 2`.
* `beurlingNorm_le_sqrt_two_mul_mul_sub_one`: `‖B‖_p ≤ √(2p(p-1))` for every `p ≥ 2`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BeurlingAhlforsConformalBound

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Probability.Martingale.BurkholderConformal

/-! ### Regularity of `C_c^∞` functions -/

lemma integrable_fourier_of_smooth {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) : Integrable (𝓕 f) := by
  let hf_sch : SchwartzMap ℂ ℂ := hf_supp.toSchwartzMap hf_smooth
  let s : SchwartzMap ℂ ℂ := 𝓕 hf_sch
  have h := s.integrable (μ := volume)
  have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
  rwa [heq] at h

lemma integrable_norm_rpow_of_smooth {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cont : Continuous f) {r : ℝ} (hr : 0 < r) : Integrable (fun w => ‖f w‖ ^ r) :=
  (hf_cont.norm.rpow_const fun _ => Or.inr hr.le).integrable_of_hasCompactSupport
    (hf_supp.comp_left (g := fun x : ℂ => ‖x‖ ^ r) (by simp [Real.zero_rpow hr.ne']))

lemma integrable_norm_sq_of_smooth {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cont : Continuous f) : Integrable (fun w => ‖f w‖ ^ 2) := by
  have hs : HasCompactSupport ((fun x : ℂ => ‖x‖ ^ 2) ∘ f) := hf_supp.comp_left (by simp)
  exact (hf_cont.norm.pow 2).integrable_of_hasCompactSupport hs

lemma exists_radius_of_hasCompactSupport {g : ℂ → ℂ} (hg : HasCompactSupport g) :
    ∃ S : ℝ, ∀ w, S < ‖w‖ → g w = 0 := by
  obtain ⟨S, hS⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨S, fun w hw => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have := hS hmem
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-! ### The real-part pairing bound -/

/- **The conformal pairing bound on the Fourier side.** For `p ≥ 2`, `q` its conjugate, a
transform constant `κ` in the sharp conformal range `p |κ|² ≤ 2(p-1)` and `f, g ∈ C_c^∞`,
`Re((κ/2) ∫ (conj ξ/ξ) 𝓕f conj 𝓕g) ≤ (p-1) ‖f‖_p ‖g‖_q`. -/
theorem re_kappa_half_pairing_le {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q) {κ : ℂ}
    (hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1)) {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    (κ / 2 * ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re ≤
      (p - 1) * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hfc : Continuous f := hf_smooth.continuous
  have hgc : Continuous g := hg_smooth.continuous
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hf_supp
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hg_supp
  have hff : Integrable (𝓕 f) := integrable_fourier_of_smooth hf_supp hf_smooth
  have hfg : Integrable (𝓕 g) := integrable_fourier_of_smooth hg_supp hg_smooth
  obtain ⟨M₀, hM₀⟩ := hfc.norm.bddAbove_range_of_hasCompactSupport hf_supp.norm
  obtain ⟨K₀, hK₀⟩ := hgc.norm.bddAbove_range_of_hasCompactSupport hg_supp.norm
  set M := max M₀ 0
  set K := max K₀ 0
  have hfM : ∀ w, ‖f w‖ ≤ M := fun w => (hM₀ ⟨w, rfl⟩).trans (le_max_left _ _)
  have hgK : ∀ w, ‖g w‖ ≤ K := fun w => (hK₀ ⟨w, rfl⟩).trans (le_max_left _ _)
  obtain ⟨L, hLip⟩ := hf_smooth.lipschitzWith_of_hasCompactSupport hf_supp (by simp)
  have hfL : ∀ w w', ‖f w - f w'‖ ≤ (L : ℝ) * ‖w - w'‖ := fun w w' => by
    simpa [dist_eq_norm] using hLip.dist_le_mul w w'
  obtain ⟨S, hgS⟩ := exists_radius_of_hasCompactSupport hg_supp
  have hfp : Integrable (fun w => ‖f w‖ ^ p) := integrable_norm_rpow_of_smooth hf_supp hfc hp0
  have hf2 : Integrable (fun w => ‖f w‖ ^ 2) := integrable_norm_sq_of_smooth hf_supp hfc
  set F₂ := ∫ w, ‖f w‖ ^ 2
  have hF₂ : 0 ≤ F₂ := integral_nonneg fun _ => by positivity
  set X := (κ / 2 * ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re
  set a := ∫ w, ‖f w‖ ^ p
  set b := (∫ w, ‖g w‖ ^ q) ^ (1 / q)
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ b := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hc : 0 ≤ (p - 1) ^ p := Real.rpow_nonneg (by linarith) _
  -- for every `η > 0`, `X ≤ ((p-1)^p a + η)^{1/p} b + 2η`
  have key : ∀ η : ℝ, 0 < η → X ≤ ((p - 1) ^ p * a + η) ^ (1 / p) * b + 2 * η := by
    intro η hη
    obtain ⟨T₀, hT₀, δ₁, hδ₁, H1⟩ :=
      integral_pathAvg_pair_beurScheme_close hfc hfi hff hgc hgi hfg hgK κ hη
    set T := T₀ + 1
    have hT : 0 < T := by positivity
    obtain ⟨δ₂, hδ₂, H2⟩ := beurScheme_integral_pairing_le hp hpq (L := L) (M := M) (K := K)
      (S := S) (T := T) (F₂ := F₂) L.2 (le_max_right _ _) (le_max_right _ _) hT.le hF₂ hκ hη
    set m := min δ₁ δ₂
    have hm : 0 < m := lt_min hδ₁ hδ₂
    set N : ℕ := ⌈T / m ^ 2⌉₊ + 1
    have hN : (0 : ℝ) < N := by positivity
    have hNge : T / m ^ 2 ≤ N := by
      have := Nat.le_ceil (T / m ^ 2)
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    set h := Real.sqrt (T / N)
    have hh0 : 0 < h := Real.sqrt_pos.mpr (div_pos hT hN)
    have hh2 : h ^ 2 = T / N := Real.sq_sqrt (div_pos hT hN).le
    have hNh : (N : ℝ) * h ^ 2 = T := by rw [hh2]; field_simp
    have hhm : h ≤ m := by
      have h1 : T / N ≤ m ^ 2 := by
        rw [div_le_iff₀ hN]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < m ^ 2)).mp hNge
        linarith
      calc h ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt h1
        _ = m := Real.sqrt_sq hm.le
    have habs : |h| = h := abs_of_pos hh0
    have h1 := H1 h hh0.ne' (by rw [habs]; exact hhm.trans (min_le_left _ _)) N
      (by rw [hNh]; linarith)
    have h2 := H2 f g hfM hfL hfp hf2 le_rfl hgc hgK hgS h hh0.ne'
      (by rw [habs]; exact hhm.trans (min_le_right _ _)) N hNh
    have e1 := (abs_sub_comm _ _).trans_le h1
    have e2 := abs_le.mp e1
    have e3 := abs_le.mp h2
    change X ≤ _
    linarith [e2.2, e3.2]
  -- let `η → 0`
  have hlim : Tendsto (fun η : ℝ => ((p - 1) ^ p * a + η) ^ (1 / p) * b + 2 * η)
      (𝓝[>] 0) (𝓝 (((p - 1) ^ p * a + 0) ^ (1 / p) * b + 2 * 0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr ?_).mul
      continuous_const |>.add (continuous_const.mul continuous_id)).tendsto 0
    positivity
  have hX := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη => key η hη)
  have hroot : ((p - 1) ^ p) ^ (1 / p) = p - 1 := by
    rw [one_div, Real.rpow_rpow_inv (by linarith) hp0.ne']
  calc X ≤ ((p - 1) ^ p * a + 0) ^ (1 / p) * b + 2 * 0 := hX
    _ = (p - 1) * a ^ (1 / p) * b := by
      rw [add_zero, mul_zero, add_zero, Real.mul_rpow hc ha, hroot]

/-! ### The modulus bound, by choosing the phase of `κ` -/

lemma sqrt_mul_sqrt_eq {p : ℝ} (hp : 2 ≤ p) :
    Real.sqrt (2 * (p - 1) / p) * Real.sqrt (2 * p * (p - 1)) = 2 * (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  have : 2 * (p - 1) / p * (2 * p * (p - 1)) = (2 * (p - 1)) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by linarith)]

/- **The Fourier-side pairing is bounded by `√(2p(p-1)) ‖f‖_p ‖g‖_q`** for `p ≥ 2`. -/
theorem norm_integral_conj_div_pairing_le {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)‖ ≤
      Real.sqrt (2 * p * (p - 1)) * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  set I := ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)
  set a := (∫ w, ‖f w‖ ^ p) ^ (1 / p)
  set b := (∫ w, ‖g w‖ ^ q) ^ (1 / q)
  have ha : 0 ≤ a := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hb : 0 ≤ b := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  by_cases hI : I = 0
  · rw [hI, norm_zero]; positivity
  have hIn : 0 < ‖I‖ := norm_pos_iff.mpr hI
  set c := Real.sqrt (2 * (p - 1) / p)
  have hp1 : 0 < p - 1 := by linarith
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set κ : ℂ := (c : ℂ) * conj I / (‖I‖ : ℂ)
  have hκn : ‖κ‖ = c := by
    simp only [κ, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Complex.norm_conj, abs_of_pos hIn]
    field_simp
  have hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1) := by
    rw [hκn, Real.sq_sqrt (by positivity)]
    field_simp; rfl
  have H := re_kappa_half_pairing_le hp hpq hκ hf_supp hf_smooth hg_supp hg_smooth
  have hre : (κ / 2 * I).re = c * ‖I‖ / 2 := by
    have hIc : (‖I‖ : ℂ) ≠ 0 := by exact_mod_cast hIn.ne'
    have hcI : conj I * I = ((‖I‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' I
    have : κ / 2 * I = ((c * ‖I‖ / 2 : ℝ) : ℂ) := by
      calc κ / 2 * I = (c : ℂ) * (conj I * I) / ((‖I‖ : ℂ) * 2) := by simp only [κ]; ring
        _ = ((c * ‖I‖ / 2 : ℝ) : ℂ) := by rw [hcI]; push_cast; field_simp
    rw [this, Complex.ofReal_re]
  rw [hre] at H
  have hs := sqrt_mul_sqrt_eq hp
  have : c * ‖I‖ ≤ c * (Real.sqrt (2 * p * (p - 1)) * a * b) := by
    calc c * ‖I‖ ≤ 2 * ((p - 1) * a * b) := by linarith
      _ = c * (Real.sqrt (2 * p * (p - 1)) * a * b) := by
        rw [show c * (Real.sqrt (2 * p * (p - 1)) * a * b) =
          (c * Real.sqrt (2 * p * (p - 1))) * a * b by ring, hs]; ring
  exact le_of_mul_le_mul_left this hc

/- **The Bañuelos–Janakiraman pairing bound.** For `p ≥ 2`, `q` its conjugate and
`f, g ∈ C_c^∞(ℂ, ℂ)`, `|∫ Bf · conj g| ≤ √(2p(p-1)) ‖f‖_p ‖g‖_q`. -/
theorem norm_integral_beurlingTransform_mul_conj_le {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p.HolderConjugate q) {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ z, beurlingTransform f z * conj (g z)‖ ≤
      Real.sqrt (2 * p * (p - 1)) * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  rw [integral_beurlingTransform_mul_conj hf_smooth.continuous
    (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp)
    (integrable_fourier_of_smooth hf_supp hf_smooth)
    (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp)]
  exact norm_integral_conj_div_pairing_le hp hpq hf_supp hf_smooth hg_supp hg_smooth

/-! ### Complex `L^p`–`L^q` duality against `C_c^∞` -/

/- The duality test function `ψ(w) = |w|^{p-2} w` (continuous for `p > 1`). -/
def dualPow (p : ℝ) (w : ℂ) : ℂ := ((‖w‖ ^ (p - 2) : ℝ) : ℂ) * w

lemma rpow_mul_rpow_eq_rpow_add {x a b : ℝ} (hx : 0 ≤ x) (hab : a + b ≠ 0) (hb : 0 < b) :
    x ^ a * x ^ b = x ^ (a + b) := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow hb.ne', mul_zero, Real.zero_rpow hab]
  · rw [Real.rpow_add hpos]

lemma mul_conj_dualPow {p : ℝ} (hp : 1 < p) (w : ℂ) :
    w * conj (dualPow p w) = ((‖w‖ ^ p : ℝ) : ℂ) := by
  unfold dualPow
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : ‖w‖ ^ (p - 2) * ‖w‖ ^ (2 : ℝ) = ‖w‖ ^ p := by
    rw [rpow_mul_rpow_eq_rpow_add (norm_nonneg _) (by linarith) (by norm_num)]; ring_nf
  rw [← this, Real.rpow_two]; push_cast; ring

lemma norm_dualPow {p : ℝ} (hp : 1 < p) (w : ℂ) : ‖dualPow p w‖ = ‖w‖ ^ (p - 1) := by
  unfold dualPow
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have := rpow_mul_rpow_eq_rpow_add (x := ‖w‖) (a := p - 2) (b := 1) (norm_nonneg _)
    (by linarith) one_pos
  rw [Real.rpow_one] at this
  rw [this]; ring_nf

lemma continuous_dualPow {p : ℝ} (hp : 1 < p) : Continuous (dualPow p) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : dualPow p 0 = 0 := by simp [dualPow]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_dualPow hp]
    have hc : Continuous fun z : ℂ => ‖z‖ ^ (p - 1) :=
      continuous_norm.rpow_const fun _ => Or.inr (by linarith)
    have := hc.tendsto 0
    rwa [norm_zero, Real.zero_rpow (by linarith)] at this
  · unfold dualPow
    exact ((Complex.continuous_ofReal.continuousAt).comp
      ((continuous_norm.continuousAt).rpow_const (Or.inl (norm_ne_zero_iff.mpr hw)))).mul
      continuousAt_id

/- **Complex duality against `C_c^∞`, no constant lost.** Let `p > 1`, `q` its conjugate,
`A ≥ 0` and `h : ℂ → ℂ` continuous. If `‖∫ h · conj g‖ ≤ A ‖g‖_q` for every `g ∈ C_c^∞(ℂ, ℂ)`,
then `‖h‖_p ≤ A`. -/
theorem eLpNorm_le_of_forall_norm_integral_mul_conj_le {p q A : ℝ} (hp : 1 < p)
    (hpq : p.HolderConjugate q) (hA : 0 ≤ A) {h : ℂ → ℂ} (hh_cont : Continuous h)
    (hdual : ∀ g : ℂ → ℂ, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
      ‖∫ z : ℂ, h z * conj (g z)‖ ≤ A * (∫ z : ℂ, ‖g z‖ ^ q) ^ (1 / q)) :
    eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal A := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hpq_mul : (p - 1) * q = p := hpq.sub_one_mul_conj
  -- Step 1: `∫_{closedBall 0 R} ‖h‖^p ≤ A^p` for every `R > 0`.
  have hball_bound : ∀ R : ℝ, 0 < R →
      (∫ z in Metric.closedBall (0 : ℂ) R, ‖h z‖ ^ p) ≤ A ^ p := by
    intro R hR
    let χ : ℂ → ℝ := fun z => max 0 (min 1 (R + 1 - ‖z‖))
    have hχ_cont : Continuous χ := by unfold χ; fun_prop
    have hχ_nn : ∀ z, 0 ≤ χ z := fun z => le_max_left _ _
    have hχ_le1 : ∀ z, χ z ≤ 1 := fun z => max_le (by norm_num) (min_le_left _ _)
    have hχ_one : ∀ z ∈ Metric.closedBall (0 : ℂ) R, χ z = 1 := by
      intro z hz
      have hn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 : 1 ≤ R + 1 - ‖z‖ := by linarith
      simp [χ, min_eq_left h1]
    have hχ_zero : ∀ z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → χ z = 0 := by
      intro z hz
      have hn : R + 1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have h1 : min 1 (R + 1 - ‖z‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
      simp [χ, max_eq_left h1]
    have hχ_supp : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1))
        fun z hz => by_contra fun hnot => hz (hχ_zero z hnot)
    let g0 : ℂ → ℂ := fun z => (χ z : ℂ) * dualPow p (h z)
    have hg0_cont : Continuous g0 :=
      (Complex.continuous_ofReal.comp hχ_cont).mul ((continuous_dualPow hp).comp hh_cont)
    have hg0_zero : ∀ z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → g0 z = 0 := by
      intro z hz
      simp [g0, hχ_zero z hz]
    have hg0_supp : HasCompactSupport g0 :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1))
        fun z hz => by_contra fun hnot => hz (hg0_zero z hnot)
    have hg0_tsupp : tsupport g0 ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      by_contra hnot
      exact hz (hg0_zero z hnot)
    have happrox : ∀ n : ℕ, ∃ gn : ℂ → ℂ,
        HasCompactSupport gn ∧ ContDiff ℝ (⊤ : ℕ∞) gn ∧
        (∀ z, ‖gn z - g0 z‖ < 1 / ((n : ℝ) + 1)) ∧
        tsupport gn ⊆ Metric.closedBall (0 : ℂ) (R + 1) := by
      intro n
      obtain ⟨gn, hgn1, hgn2, hgn3⟩ :=
        hg0_cont.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => 1 / ((n : ℝ) + 1))
          continuous_const (fun _ => by positivity)
      refine ⟨gn, hg0_supp.mono hgn3, hgn1, fun z => ?_,
        closure_minimal (hgn3.trans ((subset_tsupport g0).trans hg0_tsupp))
          Metric.isClosed_closedBall⟩
      simpa [dist_eq_norm] using hgn2 z
    choose gn hgn_supp hgn_smooth hgn_dist hgn_tsupp using happrox
    have hK_meas : MeasurableSet (Metric.closedBall (0 : ℂ) (R + 1)) :=
      Metric.isClosed_closedBall.measurableSet
    have hK_vol : volume (Metric.closedBall (0 : ℂ) (R + 1)) < ∞ :=
      measure_closedBall_lt_top
    obtain ⟨Bh, hBh⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      hh_cont.continuousOn
    obtain ⟨Bg0, hBg0⟩ := (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn
      hg0_cont.continuousOn
    have hBh0 : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), ‖h z‖ ≤ max Bh 0 := fun z hz =>
      (hBh z hz).trans (le_max_left _ _)
    have hBg00 : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), ‖g0 z‖ ≤ max Bg0 0 := fun z hz =>
      (hBg0 z hz).trans (le_max_left _ _)
    have hgn_zero : ∀ n z, z ∉ Metric.closedBall (0 : ℂ) (R + 1) → gn n z = 0 := by
      intro n z hz
      by_contra hne
      exact hz (hgn_tsupp n (subset_tsupport (gn n) hne))
    have hgn_bd : ∀ n, ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 1), ‖gn n z‖ ≤ max Bg0 0 + 1 := by
      intro n z hz
      have hd : ‖gn n z - g0 z‖ < 1 / ((n : ℝ) + 1) := hgn_dist n z
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have htri := norm_sub_norm_le (gn n z) (g0 z)
      linarith [hBg00 z hz]
    have hgn_lim : ∀ z, Tendsto (fun n => gn n z) atTop (𝓝 (g0 z)) := by
      intro z
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hgn_dist n z).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_pair : Tendsto (fun n => ∫ z : ℂ, h z * conj (gn n z)) atTop
        (𝓝 (∫ z : ℂ, h z * conj (g0 z))) := by
      let dom : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) (R + 1))
        (fun _ => max Bh 0 * (max Bg0 0 + 1))
      have hdom_int : Integrable dom :=
        (integrableOn_const (by exact hK_vol.ne)).integrable_indicator hK_meas
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact (hh_cont.mul (Complex.continuous_conj.comp (hgn_smooth n).continuous))
          |>.aestronglyMeasurable
      · intro n
        filter_upwards with z
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (R + 1)
        · simp only [dom, Set.indicator_of_mem hz, norm_mul, Complex.norm_conj]
          exact mul_le_mul (hBh0 z hz) (hgn_bd n z hz) (norm_nonneg _) (le_max_right _ _)
        · simp only [dom, Set.indicator_of_notMem hz, hgn_zero n z hz, map_zero, mul_zero,
            norm_zero, le_refl]
      · filter_upwards with z
        exact ((Complex.continuous_conj.tendsto _).comp (hgn_lim z)).const_mul (h z)
    have hlim_q : Tendsto (fun n => ∫ z : ℂ, ‖gn n z‖ ^ q) atTop
        (𝓝 (∫ z : ℂ, ‖g0 z‖ ^ q)) := by
      let dom : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) (R + 1))
        (fun _ => (max Bg0 0 + 1) ^ q)
      have hdom_int : Integrable dom :=
        (integrableOn_const (by exact hK_vol.ne)).integrable_indicator hK_meas
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact ((hgn_smooth n).continuous.norm.rpow_const
          fun _ => Or.inr hq0.le).aestronglyMeasurable
      · intro n
        filter_upwards with z
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (R + 1)
        · simp only [dom, Set.indicator_of_mem hz, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hgn_bd n z hz) hq0.le
        · simp only [dom, Set.indicator_of_notMem hz, hgn_zero n z hz, norm_zero,
            Real.zero_rpow hq0.ne', le_refl]
      · filter_upwards with z
        exact ((continuous_norm.tendsto _).comp (hgn_lim z)).rpow_const (Or.inr hq0.le)
    have hdual_lim : ‖∫ z : ℂ, h z * conj (g0 z)‖ ≤ A * (∫ z : ℂ, ‖g0 z‖ ^ q) ^ (1 / q) := by
      have hrhs : Tendsto (fun n => A * (∫ z : ℂ, ‖gn n z‖ ^ q) ^ (1 / q)) atTop
          (𝓝 (A * (∫ z : ℂ, ‖g0 z‖ ^ q) ^ (1 / q))) :=
        (hlim_q.rpow_const (Or.inr (by positivity))).const_mul A
      exact le_of_tendsto_of_tendsto hlim_pair.norm hrhs
        (Filter.Eventually.of_forall fun n => hdual (gn n) (hgn_supp n) (hgn_smooth n))
    -- Evaluate `∫ h · conj g0 = I` and compare with `∫ ‖g0‖^q`
    let I : ℝ := ∫ z : ℂ, χ z * ‖h z‖ ^ p
    have hI_eq : (∫ z : ℂ, h z * conj (g0 z)) = (I : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext z
      simp only [g0, map_mul, Complex.conj_ofReal]
      rw [mul_left_comm, mul_conj_dualPow hp]; push_cast; ring
    have hI_nn : 0 ≤ I :=
      integral_nonneg fun z => mul_nonneg (hχ_nn z) (Real.rpow_nonneg (norm_nonneg _) _)
    have hI_int : Integrable (fun z : ℂ => χ z * ‖h z‖ ^ p) := by
      have hcont : Continuous (fun z : ℂ => χ z * ‖h z‖ ^ p) :=
        hχ_cont.mul (hh_cont.norm.rpow_const fun _ => Or.inr hp0.le)
      exact hcont.integrable_of_hasCompactSupport hχ_supp.mul_right
    have hg0q_int : Integrable (fun z : ℂ => ‖g0 z‖ ^ q) :=
      integrable_norm_rpow_of_smooth hg0_supp hg0_cont hq0
    have hg0q_le_I : (∫ z : ℂ, ‖g0 z‖ ^ q) ≤ I := by
      refine integral_mono hg0q_int hI_int fun z => ?_
      have habs : ‖g0 z‖ = χ z * ‖h z‖ ^ (p - 1) := by
        simp only [g0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_nn z),
          norm_dualPow hp]
      rw [habs, Real.mul_rpow (hχ_nn z) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), hpq_mul]
      have hχq : (χ z) ^ q ≤ χ z :=
        Real.rpow_le_self_of_le_one (hχ_nn z) (hχ_le1 z) hq1.le
      exact mul_le_mul_of_nonneg_right hχq (Real.rpow_nonneg (norm_nonneg _) _)
    have hI_le_Ap : I ≤ A ^ p := by
      rw [hI_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nn] at hdual_lim
      have hI_le : I ≤ A * I ^ (1 / q) :=
        hdual_lim.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            hg0q_le_I (by positivity)) hA)
      rcases hI_nn.eq_or_lt with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg hA p
      · have hIq_pos : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos hpos _
        have hdecomp : I = I ^ (1 / p) * I ^ (1 / q) := by
          rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
        have hIp_le_A : I ^ (1 / p) ≤ A := by
          have h1 : I ^ (1 / p) * I ^ (1 / q) ≤ A * I ^ (1 / q) := hdecomp ▸ hI_le
          exact le_of_mul_le_mul_right h1 hIq_pos
        calc
          I = (I ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ ≤ A ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hIp_le_A hp0.le
    have hball_le_I : (∫ z in Metric.closedBall (0 : ℂ) R, ‖h z‖ ^ p) ≤ I := by
      have hmeasR : MeasurableSet (Metric.closedBall (0 : ℂ) R) :=
        Metric.isClosed_closedBall.measurableSet
      rw [← integral_indicator hmeasR]
      refine integral_mono ?_ hI_int fun z => ?_
      · have hcont : Continuous (fun z : ℂ => ‖h z‖ ^ p) :=
          hh_cont.norm.rpow_const fun _ => Or.inr hp0.le
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : ℂ) R)).integrable_indicator hmeasR
      · by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
        · simp [Set.indicator_of_mem hz, hχ_one z hz]
        · simp only [Set.indicator_of_notMem hz]
          exact mul_nonneg (hχ_nn z) (Real.rpow_nonneg (norm_nonneg _) _)
    exact hball_le_I.trans hI_le_Ap
  -- Step 2: exhaust `ℂ` by closed balls of radius `n + 1` (monotone convergence).
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hh_cont.aestronglyMeasurable, eLpNorm', htoReal]
  have hlint_le : (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) ≤ ENNReal.ofReal (A ^ p) := by
    let F : ℕ → ℂ → ℝ≥0∞ := fun n =>
      Set.indicator (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) (fun z => ‖h z‖ₑ ^ p)
    have hF_meas : ∀ n, Measurable (F n) := fun n =>
      ((hh_cont.measurable.eNorm).pow_const p).indicator Metric.isClosed_closedBall.measurableSet
    have hF_mono : Monotone F := by
      intro m n hmn z
      by_cases hm : z ∈ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1)
      · have hn : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) := by
          refine Metric.closedBall_subset_closedBall ?_ hm
          have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          linarith
        simp [F, Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · simp [F, Set.indicator_of_notMem hm]
    have hF_sup : ∀ z : ℂ, ‖h z‖ₑ ^ p = ⨆ n : ℕ, F n z := by
      intro z
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ z)
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      refine le_iSup_of_le n ?_
      have hmem : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simp [F, Set.indicator_of_mem hmem]
    calc
      (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) = ∫⁻ z : ℂ, ⨆ n : ℕ, F n z := by
            congr 1; funext z; exact hF_sup z
      _ = ⨆ n : ℕ, ∫⁻ z : ℂ, F n z := lintegral_iSup hF_meas hF_mono
      _ ≤ ENNReal.ofReal (A ^ p) := by
            refine iSup_le fun n => ?_
            rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
            have hcont : Continuous (fun z : ℂ => ‖h z‖ ^ p) :=
              hh_cont.norm.rpow_const fun _ => Or.inr hp0.le
            have hint : IntegrableOn (fun z : ℂ => ‖h z‖ ^ p)
                (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) :=
              hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
            have heq : (∫⁻ z in Metric.closedBall (0 : ℂ) ((n : ℝ) + 1), ‖h z‖ₑ ^ p) =
                ENNReal.ofReal (∫ z in Metric.closedBall (0 : ℂ) ((n : ℝ) + 1), ‖h z‖ ^ p) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint
                (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
              congr 1; funext z
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            rw [heq]
            exact ENNReal.ofReal_le_ofReal (hball_bound ((n : ℝ) + 1) (by positivity))
  calc
    (∫⁻ z : ℂ, ‖h z‖ₑ ^ p) ^ (1 / p)
        ≤ (ENNReal.ofReal (A ^ p)) ^ (1 / p) := ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal ((A ^ p) ^ (1 / p)) :=
          (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hA p) (by positivity))
    _ = ENNReal.ofReal A := by
          rw [← Real.rpow_mul hA, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-! ### The Bañuelos–Janakiraman bound -/

lemma eLpNorm_eq_ofReal_integral {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cont : Continuous f) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ w, ‖f w‖ ^ p) ^ (1 / p)) := by
  have hmem : MemLp f (ENNReal.ofReal p) volume :=
    hf_cont.memLp_of_hasCompactSupport hf_supp
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]

/- **The Bañuelos–Janakiraman bound on `C_c^∞`.** For `p ≥ 2` and `f ∈ C_c^∞(ℂ, ℂ)`,
`‖Bf‖_p ≤ √(2p(p-1)) ‖f‖_p`. -/
theorem eLpNorm_beurlingTransform_le_sqrt_of_smooth {p : ℝ} (hp : 2 ≤ p) {f : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    eLpNorm (beurlingTransform f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (Real.sqrt (2 * p * (p - 1))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : 1 < p := by linarith
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hA : 0 ≤ Real.sqrt (2 * p * (p - 1)) * (∫ w, ‖f w‖ ^ p) ^ (1 / p) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  have H := eLpNorm_le_of_forall_norm_integral_mul_conj_le hp1 hpq hA
    (continuous_beurlingTransform_of_smooth hf_supp hf_smooth)
    (fun g hg_supp hg_smooth => norm_integral_beurlingTransform_mul_conj_le hp hpq hf_supp
      hf_smooth hg_supp hg_smooth)
  rw [eLpNorm_eq_ofReal_integral (by linarith) hf_supp hf_smooth.continuous,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact H

/-- **Bañuelos–Janakiraman conformal-martingale bound for $p \ge 2$.** For every real
$p \ge 2$, let $B$ be the Beurling–Ahlfors principal-value transform on $\mathbb{C}$. Then
$\sqrt{2p(p - 1)}$ is an admissible $L^p$ bound constant for $B$:
$\|Bf\|_{L^p} \le \sqrt{2p(p - 1)}\,\|f\|_{L^p}$ in $[0, \infty]$ for every almost
everywhere strongly measurable $f : \mathbb{C} \to \mathbb{C}$.

Source: [Bañuelos and Janakiraman (2008), Theorem 1.1, p. 3604][banuelos2008beurling]. -/
theorem isBound_sqrt_two_mul_mul_sub_one {p : ℝ} (hp : 2 ≤ p) :
    IsBound p (Real.sqrt (2 * p * (p - 1))) :=
  isBound_of_smooth_bound (by linarith)
    (Real.sqrt_pos.mpr (by nlinarith))
    fun _ hf_supp hf_smooth => eLpNorm_beurlingTransform_le_sqrt_of_smooth hp hf_supp hf_smooth

/- **Bañuelos–Janakiraman (2008).** For every `p ≥ 2`, `‖B‖_p ≤ √(2p(p-1))`. -/
theorem beurlingNorm_le_sqrt_two_mul_mul_sub_one {p : ℝ} (hp : 2 ≤ p) :
    beurlingNorm p ≤ Real.sqrt (2 * p * (p - 1)) :=
  beurlingNorm_le_of_isBound (Real.sqrt_nonneg _) (isBound_sqrt_two_mul_mul_sub_one hp)

end MathlibExt.Analysis.BeurlingAhlforsConformalBound
