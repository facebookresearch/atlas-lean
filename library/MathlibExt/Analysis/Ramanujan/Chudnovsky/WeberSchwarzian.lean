/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Transport

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Schwarzian equation of `𝔣²` and its uniqueness

From Weber's identity `j = R(𝔣²)`, `R(w) = (w¹² - 16)³/w¹²`, the Schwarzian equation of `j`
(`schwarzian_kleinJ`) and the chain rule, `w = 𝔣(z)²` satisfies `{w, z} = -It(w) w'²`
(`schwarzian_weberF_sq`).

Conversely (`eqOn_weberF_sq_forty_one`), a holomorphic solution `W` of the same equation on a
convex open set reaching the cusp, with the cusp behaviour of `𝔣(41 z)²`, is `𝔣(41 z)²`. Near
the cusp, the product formula for `𝔣²` and a local inverse of the cusp coordinate write
`W = 𝔣(41 φ(z))²` with `φ(z) - z → 0`. The chain rule for the Schwarzian shows `{φ, z} = 0`, so
`φ` is a Möbius map, which the cusp behaviour forces to be the identity. The identity theorem
extends `W = 𝔣(41 ·)²` to the whole set.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology

noncomputable section

/-- Weber's rational map $R(w) = (w^{12} - 16)^3/w^{12}$, so that $j = R(\mathfrak f^2)$. -/
def weberR (w : ℂ) : ℂ := (w ^ 12 - 16) ^ 3 / w ^ 12

/-- **Weber's identity in the coordinate $\mathfrak f^2$.** For $z$ in the upper half-plane,
$j(z) = R(\mathfrak f(z)^2)$ with $R(w) = (w^{12} - 16)^3/w^{12}$. -/
theorem kleinJ_eq_weberR {z : ℂ} (hz : 0 < z.im) : kleinJ z = weberR (weberF z ^ 2) := by
  have h0 : weberF z ^ 24 ≠ 0 := pow_ne_zero _ (weberF_ne_zero hz)
  rw [weberR, ← pow_mul, show 2 * 12 = 24 by norm_num, eq_div_iff h0, ← weber_identity hz]

/-! ### The Schwarzian of `𝔣²` -/

-- The first three derivatives of `weberR` away from `0`, as Laurent polynomials.
private def R1 (w : ℂ) : ℂ := 24 * w ^ 23 - 576 * w ^ 11 + 49152 * (w ^ 13)⁻¹
private def R2 (w : ℂ) : ℂ := 552 * w ^ 22 - 6336 * w ^ 10 - 638976 * (w ^ 14)⁻¹
private def R3 (w : ℂ) : ℂ := 12144 * w ^ 21 - 63360 * w ^ 9 + 8945664 * (w ^ 15)⁻¹

private lemma hasDerivAt_weberR {w : ℂ} (hw : w ≠ 0) : HasDerivAt weberR (R1 w) w := by
  have h := ((((hasDerivAt_pow 12 w).sub_const 16).fun_pow 3).fun_div (hasDerivAt_pow 12 w)
    (pow_ne_zero 12 hw))
  refine h.congr_deriv ?_
  simp only [R1]
  field_simp
  ring

private lemma hasDerivAt_inv_pow (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun w : ℂ => (w ^ (n + 1))⁻¹) (-((n : ℂ) + 1) * (w ^ (n + 2))⁻¹) w := by
  have h := (hasDerivAt_pow (n + 1) w).inv (pow_ne_zero _ hw)
  convert h using 1
  field_simp
  push_cast
  ring

private lemma hasDerivAt_R1 {w : ℂ} (hw : w ≠ 0) : HasDerivAt R1 (R2 w) w := by
  have h := (((hasDerivAt_pow 23 w).const_mul 24).sub ((hasDerivAt_pow 11 w).const_mul 576)).add
    ((hasDerivAt_inv_pow 12 hw).const_mul 49152)
  refine h.congr_deriv ?_
  simp only [R2]
  push_cast
  field_simp
  ring

private lemma hasDerivAt_R2 {w : ℂ} (hw : w ≠ 0) : HasDerivAt R2 (R3 w) w := by
  have h := (((hasDerivAt_pow 22 w).const_mul 552).sub ((hasDerivAt_pow 10 w).const_mul 6336)).sub
    ((hasDerivAt_inv_pow 13 hw).const_mul 638976)
  refine h.congr_deriv ?_
  simp only [R3]
  push_cast
  field_simp
  ring

private lemma schwarzian_weberR {w : ℂ} (hw : w ≠ 0) :
    schwarzian weberR w = R3 w / R1 w - 3 / 2 * (R2 w / R1 w) ^ 2 := by
  have hn : ∀ᶠ v in 𝓝 w, v ≠ 0 := isOpen_ne.mem_nhds hw
  have e1 : deriv weberR =ᶠ[𝓝 w] R1 := hn.mono fun v hv => (hasDerivAt_weberR hv).deriv
  have e2 : deriv (deriv weberR) =ᶠ[𝓝 w] R2 := e1.deriv.trans
    (hn.mono fun v hv => (hasDerivAt_R1 hv).deriv)
  have e3 : deriv (deriv (deriv weberR)) w = R3 w := e2.deriv_eq.trans (hasDerivAt_R2 hw).deriv
  simp only [schwarzian, e3, e2.eq_of_nhds, e1.eq_of_nhds]

-- `It = Q_J(R) R'² + {R, w}`, with Klein's `Q_J(j) = (j² - 1968 j + 2654208)/(2j²(j - 1728)²)`.
private lemma invariantIt_eq {w : ℂ} (hw : w ≠ 0) (h0 : weberR w ≠ 0) (h1728 : weberR w ≠ 1728)
    (h1 : R1 w ≠ 0) :
    invariantIt w = (weberR w ^ 2 - 1968 * weberR w + 2654208) /
        (2 * weberR w ^ 2 * (weberR w - 1728) ^ 2) * R1 w ^ 2 +
      (R3 w / R1 w - 3 / 2 * (R2 w / R1 w) ^ 2) := by
  have h16 : w ^ 12 - 16 ≠ 0 := by
    rintro h; apply h0; simp [weberR, h]
  have h8 : w ^ 12 + 8 ≠ 0 := by
    rintro h; apply h1; simp only [R1]; field_simp
    linear_combination 24 * (w ^ 24 - 32 * w ^ 12 + 256) * h
  have h64 : w ^ 12 - 64 ≠ 0 := by
    rintro h; apply h1728; simp only [weberR]; field_simp
    linear_combination (w ^ 24 + 16 * w ^ 12 + 64) * h
  have hR : weberR w = (w ^ 12 - 16) ^ 3 / w ^ 12 := rfl
  have hR1 : R1 w = 24 * (w ^ 12 - 16) ^ 2 * (w ^ 12 + 8) / w ^ 13 := by
    simp only [R1]; field_simp; ring
  have hR2 : R2 w = 552 * w ^ 22 - 6336 * w ^ 10 - 638976 / w ^ 14 := by
    simp only [R2]; ring
  have hR3 : R3 w = 12144 * w ^ 21 - 63360 * w ^ 9 + 8945664 / w ^ 15 := by
    simp only [R3]; ring
  have hj : weberR w - 1728 = (w ^ 12 - 64) * (w ^ 12 + 8) ^ 2 / w ^ 12 := by
    rw [hR]; field_simp; ring
  rw [hj, hR1, hR2, hR3, hR]
  simp only [invariantIt]
  field_simp
  ring

-- The Schwarzian only depends on the germ of the function.
private lemma schwarzian_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    schwarzian f z = schwarzian g z := by
  have h1 := h.deriv
  have h2 := h1.deriv
  simp only [schwarzian, h.deriv_eq, h1.deriv_eq, h2.deriv_eq]

private lemma isOpen_upperSet : IsOpen upperSet := isOpen_lt continuous_const continuous_im

private lemma analyticAt_weberR {w : ℂ} (hw : w ≠ 0) : AnalyticAt ℂ weberR w := by
  have hd : DifferentiableOn ℂ weberR {v | v ≠ 0} := fun v hv =>
    (hasDerivAt_weberR hv).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_ne.mem_nhds hw)

private lemma analyticAt_weberF_sq {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => weberF w ^ 2) z :=
  (differentiableOn_weberF.pow 2).analyticAt (isOpen_upperSet.mem_nhds hz)

/-- **The Schwarzian equation of $\mathfrak f^2$.** On the upper half-plane, away from the
zeros of $E_4 E_6$, $\{\mathfrak f^2, z\} + \mathrm{It}(\mathfrak f^2)\,(\mathfrak f^2)'^2 = 0$. -/
theorem schwarzian_weberF_sq {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) (h6 : E6c z ≠ 0) :
    invariantIt (weberF z ^ 2) * deriv (fun w => weberF w ^ 2) z ^ 2 +
      schwarzian (fun w => weberF w ^ 2) z = 0 := by
  set H : ℂ → ℂ := fun w => weberF w ^ 2 with hHdef
  have hHa : AnalyticAt ℂ H z := analyticAt_weberF_sq hz
  have hw0 : H z ≠ 0 := pow_ne_zero 2 (weberF_ne_zero hz)
  have heq : kleinJ =ᶠ[𝓝 z] weberR ∘ H :=
    Filter.eventually_of_mem (isOpen_upperSet.mem_nhds hz) fun v hv => kleinJ_eq_weberR hv
  have hRd : deriv weberR (H z) = R1 (H z) := (hasDerivAt_weberR hw0).deriv
  have hd : deriv kleinJ z = R1 (H z) * deriv H z := by
    rw [heq.deriv_eq, ((hasDerivAt_weberR hw0).comp z hHa.differentiableAt.hasDerivAt).deriv]
  have hΔ := Deltac_ne_zero hz
  have hj0 : kleinJ z ≠ 0 := div_ne_zero (pow_ne_zero 3 h4) hΔ
  have hj1728 : kleinJ z ≠ 1728 := by
    intro h
    have : E6c z ^ 2 = 0 := by
      rw [E6c_sq hz]
      have h' : E4c z ^ 3 / Deltac z = 1728 := h
      rw [div_eq_iff hΔ] at h'
      rw [h']; ring
    exact h6 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hjd : deriv kleinJ z ≠ 0 := by
    rw [(hasDerivAt_kleinJ hz h4).deriv]
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by simp [this, I_ne_zero]) hj0) h6) h4
  rw [hd] at hjd
  have hR1 : R1 (H z) ≠ 0 := left_ne_zero_of_mul hjd
  have hH' : deriv H z ≠ 0 := right_ne_zero_of_mul hjd
  have hjR : kleinJ z = weberR (H z) := kleinJ_eq_weberR hz
  have e1 := invariantIt_eq hw0 (hjR ▸ hj0) (hjR ▸ hj1728) hR1
  have e2 : schwarzian kleinJ z =
      (R3 (H z) / R1 (H z) - 3 / 2 * (R2 (H z) / R1 (H z)) ^ 2) * deriv H z ^ 2 +
        schwarzian H z := by
    rw [schwarzian_congr heq, schwarzian_comp hHa (analyticAt_weberR hw0) hH' (hRd ▸ hR1),
      schwarzian_weberR hw0]
  have e3 := schwarzian_kleinJ hz h4 h6
  rw [hd, hjR] at e3
  linear_combination deriv H z ^ 2 * e1 - e2 + e3

/-! ### Uniqueness of solutions with the cusp behaviour of `𝔣(41 z)²`

With `T = e^{2πi·41z/24}`, the product formula gives `𝔣(41z)² = T⁻¹ P(T)` with `P` holomorphic
near `0` and `P(0) = 1`. Inverting `s ↦ s/P(s)` near `0` writes a solution `W` with
`W T → 1` as `W = 𝔣(41 φ(z))²` for a holomorphic `φ` with `φ(z) - z → 0`. The Schwarzian chain
rule gives `{φ, z} = 0`, so `φ` is a Möbius map, and the cusp behaviour forces `φ = id`. -/

-- The product `∏ (1 + q^(2n+1))` converges locally uniformly on the unit disc.
private lemma multipliableLocallyUniformlyOn_one_add_odd_pow :
    MultipliableLocallyUniformlyOn (fun n q ↦ 1 + q ^ (2 * n + 1)) (Metric.ball (0 : ℂ) 1) := by
  use fun q ↦ ∏' n, (1 + q ^ (2 * n + 1))
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with hN | hN
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
  · obtain ⟨q₀, hq₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
    have h1 : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK hq₀
    refine (summable_geometric_of_lt_one (norm_nonneg _) h1).hasProdUniformlyOn_nat_one_add
      hcK (.of_forall fun n x hx ↦ ?_) (fun _ ↦ by fun_prop)
    rw [norm_pow]
    calc ‖x‖ ^ (2 * n + 1) ≤ ‖q₀‖ ^ (2 * n + 1) := pow_le_pow_left₀ (norm_nonneg _) (HB x hx) _
      _ ≤ ‖q₀‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) h1.le (by omega)

private lemma differentiableOn_tprod_one_add_odd_pow :
    DifferentiableOn ℂ (fun q ↦ ∏' n, (1 + q ^ (2 * n + 1))) (Metric.ball (0 : ℂ) 1) :=
  multipliableLocallyUniformlyOn_one_add_odd_pow.hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop)) Metric.isOpen_ball

private lemma multipliable_one_add_odd_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) := by
  apply multipliable_one_add_of_summable
  refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)

-- `P(s) = ∏ (1 + s^(12(2n+1)))²`, so that `𝔣(41z)² = T⁻¹ P(T)`.
private def wP (s : ℂ) : ℂ := ∏' n : ℕ, (1 + (s ^ 12) ^ (2 * n + 1)) ^ 2

private lemma differentiableOn_wP : DifferentiableOn ℂ wP (Metric.ball (0 : ℂ) 1) := by
  have hmaps : Set.MapsTo (fun s : ℂ ↦ s ^ 12) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro s hs
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hs ⊢
    exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)
  refine ((differentiableOn_tprod_one_add_odd_pow.comp (by fun_prop) hmaps).pow 2).congr ?_
  intro s hs
  have : ‖s ^ 12‖ < 1 := by simpa using hmaps hs
  simp only [wP]
  exact (multipliable_one_add_odd_pow this).tprod_pow 2

private lemma wP_zero : wP 0 = 1 := by simp [wP]

-- The cusp parameter `T(p) = e^{2πi·41p/24}`.
private def cuspT (p : ℂ) : ℂ := cexp (2 * π * I * (41 * p) / 24)

private lemma norm_cuspT (p : ℂ) : ‖cuspT p‖ = Real.exp (-(2 * π * 41 * p.im / 24)) := by
  rw [cuspT, norm_exp]
  congr 1
  simp [mul_re, mul_im]
  ring

private lemma weberF_sq_forty_one {p : ℂ} (hp : 0 < p.im) :
    weberF (41 * p) ^ 2 = (cuspT p)⁻¹ * wP (cuspT p) := by
  have h41 : 0 < (41 * p).im := by simp; linarith
  have h12 : cexp (π * I * (41 * p)) = cuspT p ^ 12 := by
    rw [cuspT, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [weberF_sq_eq_tprod h41, h12, Complex.exp_neg, wP, cuspT]

-- A holomorphic local inverse `ψ` of `s ↦ s/P(s)` at `0`, tangent to the identity.
private lemma exists_inverse_cusp :
    ∃ ψ : ℂ → ℂ, ψ 0 = 0 ∧ HasDerivAt ψ 1 0 ∧
      ∀ᶠ s in 𝓝 0, AnalyticAt ℂ ψ s ∧ ψ s / wP (ψ s) = s := by
  set k : ℂ → ℂ := fun s => s / wP s with hk
  have hwa : AnalyticAt ℂ wP 0 :=
    differentiableOn_wP.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hka : AnalyticAt ℂ k 0 := analyticAt_id.div hwa (by rw [wP_zero]; exact one_ne_zero)
  have hkd : deriv k 0 = 1 := by
    have h := (hasDerivAt_id' (0 : ℂ)).fun_div hwa.differentiableAt.hasDerivAt
      (by rw [wP_zero]; exact one_ne_zero)
    rw [hk, h.deriv]
    simp [wP_zero]
  have hne : deriv k 0 ≠ 0 := by rw [hkd]; exact one_ne_zero
  have hk0 : k 0 = 0 := by simp [hk]
  refine ⟨hka.hasStrictDerivAt.localInverse k (deriv k 0) 0 hne, ?_, ?_, ?_⟩
  · have := HasStrictFDerivAt.localInverse_apply_image
      (hka.hasStrictDerivAt.hasStrictFDerivAt_equiv hne)
    rw [hk0] at this
    exact this
  · have h := (hka.hasStrictDerivAt.to_localInverse hne).hasDerivAt
    rw [hk0] at h
    convert h using 1
    rw [hkd, inv_one]
  · have h1 := (hka.analyticAt_localInverse hne).eventually_analyticAt
    have h2 := hka.hasStrictDerivAt.eventually_right_inverse hne
    rw [hk0] at h1 h2
    exact h1.and h2

-- `𝔣(41 ·)²` satisfies the same Schwarzian equation.
private lemma schwarzian_weberF_sq_forty_one {p : ℂ} (hp : 0 < p.im) (h4 : E4c (41 * p) ≠ 0)
    (h6 : E6c (41 * p) ≠ 0) :
    invariantIt (weberF (41 * p) ^ 2) * deriv (fun w => weberF (41 * w) ^ 2) p ^ 2 +
      schwarzian (fun w => weberF (41 * w) ^ 2) p = 0 := by
  have h41 : 0 < (41 * p).im := by simp; linarith
  have hS := schwarzian_comp_const_mul (f := fun w => weberF w ^ 2) 41 p
    (analyticAt_weberF_sq h41)
  have hD := deriv_comp_mul_left 41 (fun w => weberF w ^ 2) p
  simp only [smul_eq_mul] at hD
  rw [hS, hD]
  linear_combination (41 : ℂ) ^ 2 * schwarzian_weberF_sq h41 h4 h6

private lemma analyticAt_weberF_sq_forty_one {p : ℂ} (hp : 0 < p.im) :
    AnalyticAt ℂ (fun w => weberF (41 * w) ^ 2) p := by
  have h41 : 0 < (41 * p).im := by simp; linarith
  exact (analyticAt_weberF_sq h41).comp (f := fun w : ℂ => 41 * w) (by fun_prop)

/-- **Identification of a solution with $\mathfrak f(41z)^2$.** Let $W$ be holomorphic on a
convex open set $U$ of the upper half-plane containing points of arbitrarily large imaginary
part, with $W' \ne 0$ on $U$, satisfy the Schwarzian equation
$\mathrm{It}(W) W'^2 + \{W, z\} = 0$ there, and have the cusp behaviour
$W(z)\,e^{2\pi i \cdot 41 z/24} \to 1$. Then $W(z) = \mathfrak f(41 z)^2$ on $U$. -/
theorem eqOn_weberF_sq_forty_one {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hUH : U ⊆ upperSet) (hunb : ∀ y : ℝ, ∃ z ∈ U, y < z.im) {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W U) (hW' : ∀ z ∈ U, deriv W z ≠ 0)
    (hS : ∀ z ∈ U, invariantIt (W z) * deriv W z ^ 2 + schwarzian W z = 0)
    (hcusp : Tendsto (fun z => W z * cexp (2 * π * I * (41 * z) / 24))
      (comap Complex.im atTop ⊓ 𝓟 U) (𝓝 1)) :
    ∀ z ∈ U, W z = weberF (41 * z) ^ 2 := by
  set F := comap Complex.im atTop ⊓ 𝓟 U with hFdef
  set G : ℂ → ℂ := fun w => weberF (41 * w) ^ 2 with hGdef
  -- the filter is nontrivial and `im → ∞`, `‖z‖ → ∞` along it
  have hF : F.NeBot := by
    rw [hFdef, Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
    obtain ⟨Y, hY⟩ := Filter.mem_atTop_sets.mp ht
    obtain ⟨z, hzU, hz⟩ := hunb Y
    exact ⟨z, hts (hY _ hz.le), hzU⟩
  have him : Tendsto Complex.im F atTop := tendsto_comap.mono_left inf_le_left
  have hinv : Tendsto (fun z : ℂ => z⁻¹) F (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ?_)
    exact tendsto_atTop_mono (fun z => (le_abs_self _).trans (abs_im_le_norm z)) him
  -- the cusp parameter and the inverse of the cusp coordinate
  obtain ⟨ψ, hψ0, hψd, hψev⟩ := exists_inverse_cusp
  have hT0 : ∀ z, cuspT z ≠ 0 := fun z => exp_ne_zero _
  have hTlim : Tendsto cuspT F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cuspT]
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun z : ℂ => 2 * π * 41 / 24 * z.im) F atTop :=
      him.const_mul_atTop (by positivity)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun z => ?_
    simp only [Function.comp]
    ring
  have hWT : Tendsto (fun z => W z * cuspT z) F (𝓝 1) := hcusp
  have hWne : ∀ᶠ z in F, W z ≠ 0 :=
    (hWT.eventually_ne one_ne_zero).mono fun z hz h => hz (by simp [h])
  have hWinv : Tendsto (fun z => (W z)⁻¹) F (𝓝 0) := by
    have h := hTlim.mul (hWT.inv₀ one_ne_zero)
    rw [zero_mul] at h
    refine h.congr fun z => ?_
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (hT0 z), mul_one]
  have hWinv' : Tendsto (fun z => (W z)⁻¹) F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hWinv, hWne.mono fun z h => inv_ne_zero h⟩
  set S : ℂ → ℂ := fun z => ψ (W z)⁻¹ with hSdef
  have hSlim : Tendsto (fun z => S z / cuspT z) F (𝓝 1) := by
    have hslope : Tendsto (fun s => s⁻¹ * ψ s) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hψd
      refine h.congr fun s => ?_
      simp [slope_def_field, hψ0, div_eq_inv_mul]
    have h := (hslope.comp hWinv').mul (hWT.inv₀ one_ne_zero)
    rw [one_mul, inv_one] at h
    refine h.congr' (hWne.mono fun z hz => ?_)
    simp only [Function.comp, hSdef, inv_inv]
    field_simp
  set φ : ℂ → ℂ := fun z => z + 24 / (2 * π * I * 41) * log (S z / cuspT z) with hφdef
  have hφlim : Tendsto (fun z => φ z - z) F (𝓝 0) := by
    have h := ((continuousAt_clog one_mem_slitPlane).tendsto.comp hSlim).const_mul
      (24 / (2 * π * I * 41))
    rw [log_one, mul_zero] at h
    refine h.congr fun z => ?_
    simp [hφdef]
  have hφim : Tendsto (fun z => (41 * φ z).im) F atTop := by
    have h1 : Tendsto (fun z => (φ z - z).im) F (𝓝 0) := by
      have := (continuous_im.tendsto (0 : ℂ)).comp hφlim
      rwa [zero_im] at this
    have h2 := (him.atTop_add h1).const_mul_atTop (show (0 : ℝ) < 41 by norm_num)
    refine h2.congr fun z => ?_
    simp
  have h41F : Tendsto (fun z => 41 * φ z) F (comap Complex.im atTop) :=
    tendsto_comap_iff.mpr hφim
  have hall : ∀ᶠ z in F, W z ≠ 0 ∧ E4c (41 * φ z) ≠ 0 ∧ E6c (41 * φ z) ≠ 0 ∧
      0 < (41 * φ z).im ∧ (AnalyticAt ℂ ψ (W z)⁻¹ ∧ ψ (W z)⁻¹ / wP (ψ (W z)⁻¹) = (W z)⁻¹) ∧
      S z / cuspT z ∈ slitPlane :=
    hWne.and (((tendsto_E4c.comp h41F).eventually_ne one_ne_zero).and
      (((tendsto_E6c.comp h41F).eventually_ne one_ne_zero).and
      ((hφim.eventually_gt_atTop 0).and ((hWinv.eventually hψev).and
      (hSlim.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ z ∈ U, Y < z.im → W z ≠ 0 ∧ E4c (41 * φ z) ≠ 0 ∧
      E6c (41 * φ z) ≠ 0 ∧ 0 < (41 * φ z).im ∧
      (AnalyticAt ℂ ψ (W z)⁻¹ ∧ ψ (W z)⁻¹ / wP (ψ (W z)⁻¹) = (W z)⁻¹) ∧
      S z / cuspT z ∈ slitPlane := by
    have h := Filter.eventually_inf_principal.mp hall
    obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp h)
    exact ⟨Y, fun z hzU hz => hY z.im hz.le z rfl hzU⟩
  -- the half-plane piece `V` of `U`
  set V := U ∩ {z : ℂ | Y < z.im} with hVdef
  have hVo : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_im)
  have hVc : Convex ℝ V := hc.inter (convex_halfSpace_im_gt Y)
  have hVU : V ⊆ U := Set.inter_subset_left
  have hVne : V.Nonempty := by
    obtain ⟨z, hzU, hz⟩ := hunb Y
    exact ⟨z, hzU, hz⟩
  have hVF : V ∈ F := by
    refine Filter.mem_of_superset (Filter.inter_mem_inf (Filter.preimage_mem_comap
      (Filter.Ioi_mem_atTop Y)) (Filter.mem_principal_self U)) ?_
    rintro z ⟨hz, hzU⟩
    exact ⟨hzU, hz⟩
  have hφpos : ∀ z ∈ V, 0 < (φ z).im := fun z hz => by
    have := (hY z hz.1 hz.2).2.2.2.1
    simp at this
    linarith
  have hφd : DifferentiableOn ℂ φ V := by
    intro z hz
    obtain ⟨hW0, -, -, -, ⟨hψa, -⟩, hsl⟩ := hY z hz.1 hz.2
    have hWd : DifferentiableAt ℂ W z := hW.differentiableAt (hU.mem_nhds hz.1)
    have hSd : DifferentiableAt ℂ S z := hψa.differentiableAt.comp z (hWd.inv hW0)
    have hTd : DifferentiableAt ℂ cuspT z := by unfold cuspT; fun_prop
    exact (differentiableAt_id.add (((hSd.div hTd (hT0 z)).clog hsl).const_mul _))
      |>.differentiableWithinAt
  have hTφ : ∀ z ∈ V, cuspT (φ z) = S z := by
    intro z hz
    have hsl := (hY z hz.1 hz.2).2.2.2.2.2
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have harg : 2 * π * I * (41 * φ z) / 24 =
        2 * π * I * (41 * z) / 24 + log (S z / cuspT z) := by
      simp only [hφdef]
      field_simp
    rw [cuspT, harg, exp_add, exp_log (slitPlane_ne_zero hsl), ← cuspT,
      mul_div_cancel₀ _ (hT0 z)]
  have hWG : ∀ z ∈ V, W z = G (φ z) := by
    intro z hz
    obtain ⟨hW0, -, -, -, ⟨-, hk⟩, -⟩ := hY z hz.1 hz.2
    simp only [hGdef]
    rw [weberF_sq_forty_one (hφpos z hz), hTφ z hz, ← div_eq_inv_mul, ← inv_div]
    simp only [hSdef]
    rw [hk, inv_inv]
  -- the comparison map `φ` has vanishing Schwarzian on `V`
  have hφS : ∀ z ∈ V, schwarzian φ z = 0 ∧ deriv φ z ≠ 0 := by
    intro z hz
    obtain ⟨-, h4, h6, -, -, -⟩ := hY z hz.1 hz.2
    have hloc : W =ᶠ[𝓝 z] G ∘ φ := Filter.eventually_of_mem (hVo.mem_nhds hz) hWG
    have hφa : AnalyticAt ℂ φ z := hφd.analyticAt (hVo.mem_nhds hz)
    have hGa : AnalyticAt ℂ G (φ z) := analyticAt_weberF_sq_forty_one (hφpos z hz)
    have hd : deriv W z = deriv G (φ z) * deriv φ z := by
      rw [hloc.deriv_eq]
      exact deriv_comp z hGa.differentiableAt hφa.differentiableAt
    have hW'z := hW' z hz.1
    rw [hd] at hW'z
    have hG' : deriv G (φ z) ≠ 0 := left_ne_zero_of_mul hW'z
    have hφ' : deriv φ z ≠ 0 := right_ne_zero_of_mul hW'z
    refine ⟨?_, hφ'⟩
    have hsc : schwarzian W z = schwarzian G (φ z) * deriv φ z ^ 2 + schwarzian φ z := by
      rw [schwarzian_congr hloc, schwarzian_comp hφa hGa hφ' hG']
    have hGeq := schwarzian_weberF_sq_forty_one (hφpos z hz) h4 h6
    have hSz := hS z hz.1
    rw [hsc, hd, hWG z hz] at hSz
    linear_combination hSz - deriv φ z ^ 2 * hGeq
  obtain ⟨a, b, c, d, had, hm⟩ := exists_moebius_of_schwarzian_eq_zero hVo hVc hVne hφd
    (fun z hz => (hφS z hz).2) (fun z hz => (hφS z hz).1)
  -- the cusp behaviour forces `φ = id`
  have hz0 : ∀ z ∈ V, z ≠ 0 := fun z hz h => by
    have := hUH hz.1
    simp [upperSet, h] at this
  have hrel : ∀ z ∈ V, φ z * (c * z + d) = a * z + b := fun z hz => by
    rw [(hm z hz).2, div_mul_cancel₀ _ (hm z hz).1]
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun z : ℂ => c + (d - a) * z⁻¹ - b * z⁻¹ ^ 2) F
        (𝓝 (c + (d - a) * 0 - b * 0 ^ 2)) :=
      ((tendsto_const_nhds.add (hinv.const_mul _)).sub ((hinv.pow 2).const_mul _))
    have h2 : Tendsto (fun z : ℂ => -(φ z - z) * (c + d * z⁻¹) * z⁻¹) F
        (𝓝 (-0 * (c + d * 0) * 0)) :=
      ((hφlim.neg).mul (tendsto_const_nhds.add (hinv.const_mul _))).mul hinv
    have h3 : Tendsto (fun z : ℂ => -(φ z - z) * (c + d * z⁻¹) * z⁻¹) F
        (𝓝 (c + (d - a) * 0 - b * 0 ^ 2)) := h1.congr' (Filter.eventually_of_mem hVF fun z hz => by
      have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ (hz0 z hz)
      have hr := hrel z hz
      linear_combination z⁻¹ ^ 2 * hr - (c + d * z⁻¹ - a * z⁻¹ + φ z * c * z⁻¹) * hw)
    simpa using tendsto_nhds_unique h3 h2
  have hda : d = a := by
    have h1 : Tendsto (fun z : ℂ => (d - a) - b * z⁻¹) F (𝓝 ((d - a) - b * 0)) :=
      tendsto_const_nhds.sub (hinv.const_mul _)
    have h2 : Tendsto (fun z : ℂ => -(φ z - z) * d * z⁻¹) F (𝓝 (-0 * d * 0)) :=
      ((hφlim.neg).mul tendsto_const_nhds).mul hinv
    have h3 : Tendsto (fun z : ℂ => -(φ z - z) * d * z⁻¹) F (𝓝 ((d - a) - b * 0)) :=
      h1.congr' (Filter.eventually_of_mem hVF fun z hz => by
      have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ (hz0 z hz)
      have hr := hrel z hz
      rw [hc0] at hr
      linear_combination z⁻¹ * hr - (d - a) * hw)
    have := tendsto_nhds_unique h3 h2
    simp at this
    linear_combination this
  have hb0 : b = 0 := by
    have h2 : Tendsto (fun z : ℂ => (φ z - z) * d) F (𝓝 (0 * d)) :=
      hφlim.mul tendsto_const_nhds
    have h3 : Tendsto (fun z : ℂ => (φ z - z) * d) F (𝓝 b) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem hVF fun z hz => by
      have hr := hrel z hz
      rw [hc0, hda] at hr
      rw [hda]
      linear_combination -hr)
    simpa using tendsto_nhds_unique h3 h2
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, hc0] at had
    simp at had
  have hφid : ∀ z ∈ V, φ z = z := fun z hz => by
    rw [(hm z hz).2, hc0, hb0, hda]
    field_simp [hda ▸ hd0]
    ring
  -- identity theorem on `U`
  have hWGV : ∀ z ∈ V, W z = G z := fun z hz => by rw [hWG z hz, hφid z hz]
  obtain ⟨z₀, hz₀⟩ := hVne
  have hGU : AnalyticOnNhd ℂ G U := fun z hz => analyticAt_weberF_sq_forty_one (hUH hz)
  exact (hW.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq hGU hc.isPreconnected
    (hVU hz₀) (Filter.eventually_of_mem (hVo.mem_nhds hz₀) hWGV)

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
