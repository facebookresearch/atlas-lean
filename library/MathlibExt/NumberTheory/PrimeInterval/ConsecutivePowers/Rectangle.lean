/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ExplicitFormula
public import MathlibExt.Analysis.Complex.RectilinearCycle
import Mathlib.Tactic.Linarith

/-!
# The residue identity on a rectangle for the smoothed explicit formula

On the rectangle `[-3/2, 2] × [-T, T]` with `T ≥ 2` and no zero of `ζ` on its horizontal sides,
the boundary integral of `-ζ'/ζ (s) Φ(s)`, with `Φ = smoothKernel x δ k`, divided by `2πi`,
equals `Φ(1)` minus the sum of `m(ρ) Φ(ρ)` over the zeros `ρ` of `ζ` with positive real part and
`|im ρ| < T`, counted with their orders `m(ρ)` (`rectangle_identity`).
-/

namespace MetaMathlibExt

/-- The boundary of the rectangle `[-3/2, 2] × [-T, T]`, as a set of complex numbers. -/
private def rectBoundary (T : ℝ) : Set ℂ :=
  {s | (s.re = -3 / 2 ∨ s.re = 2) ∧ |s.im| ≤ T} ∪
    {s | (s.im = -T ∨ s.im = T) ∧ -3 / 2 ≤ s.re ∧ s.re ≤ 2}

/-- The combination of side integrals in the residue identity is the boundary integral over the
rectangle `[-3/2, 2] × [-T, T]` divided by `2πi`. -/
private theorem rectangle_sides_eq (f : ℂ → ℂ) (T : ℝ) :
    (1 / (2 * Real.pi : ℂ)) * ((∫ t in (-T)..T, f (2 + t * Complex.I)) -
        ∫ t in (-T)..T, f (-3 / 2 + t * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) * ((∫ σ in (-3 / 2 : ℝ)..2, f (σ - T * Complex.I)) -
        ∫ σ in (-3 / 2 : ℝ)..2, f (σ + T * Complex.I)) =
      (1 / (2 * Real.pi * Complex.I)) *
        (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral f := by
  have hI : (1 / (2 * Real.pi * Complex.I)) * Complex.I = 1 / (2 * Real.pi : ℂ) := by
    rw [← div_div, div_mul_cancel₀ _ Complex.I_ne_zero]
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_second_im, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, neg_mul, sub_eq_add_neg, smul_eq_mul]
  rw [← hI]
  ring

private lemma rectBoundary_horizontal {T y : ℝ} (hy : y = -T ∨ y = T) :
    Set.MapsTo (fun x : ℝ => (x : ℂ) + y * Complex.I) (Set.uIcc (-3 / 2 : ℝ) 2)
      (rectBoundary T) := by
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 2)] at hx
  exact Or.inr (by simpa using (show (y = -T ∨ y = T) ∧ -3 / 2 ≤ x ∧ x ≤ 2 from ⟨hy, hx⟩))

private lemma rectBoundary_vertical {T x : ℝ} (hT : 2 ≤ T) (hx : x = -3 / 2 ∨ x = 2) :
    Set.MapsTo (fun y : ℝ => (x : ℂ) + y * Complex.I) (Set.uIcc (-T) T) (rectBoundary T) := by
  intro y hy
  rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy
  exact Or.inl (by simpa using (show (x = -3 / 2 ∨ x = 2) ∧ |y| ≤ T from ⟨hx, abs_le.mpr hy⟩))

private lemma rectBoundary_integral_sub_sum {T a b : ℝ} {f : ℂ → ℂ} {g : ℂ → ℂ → ℂ}
    {Z : Finset ℂ} (hf : ContinuousOn f (rectBoundary T))
    (hg : ∀ z ∈ Z, ContinuousOn (g z) (rectBoundary T))
    {γ : ℝ → ℂ} (hc : Continuous γ) (hγ : Set.MapsTo γ (Set.uIcc a b) (rectBoundary T)) :
    (∫ t in a..b, f (γ t) - ∑ z ∈ Z, g z (γ t)) =
      (∫ t in a..b, f (γ t)) - ∑ z ∈ Z, ∫ t in a..b, g z (γ t) := by
  have hi (z : ℂ) (hz : z ∈ Z) : ContinuousOn (fun t => g z (γ t)) (Set.uIcc a b) :=
    (hg z hz).comp hc.continuousOn hγ
  have hsum : ContinuousOn (fun t => ∑ z ∈ Z, g z (γ t)) (Set.uIcc a b) :=
    continuousOn_finsetSum Z hi
  have hi' : ContinuousOn (fun t => f (γ t)) (Set.uIcc a b) := hf.comp hc.continuousOn hγ
  rw [intervalIntegral.integral_sub hi'.intervalIntegrable hsum.intervalIntegrable,
    intervalIntegral.integral_finsetSum (f := fun z t => g z (γ t))
    (fun z hz => (hi z hz).intervalIntegrable)]

private lemma boundaryIntegral_rect_sub_sum {T : ℝ} (hT : 2 ≤ T) {f : ℂ → ℂ}
    {g : ℂ → ℂ → ℂ} {Z : Finset ℂ} (hf : ContinuousOn f (rectBoundary T))
    (hg : ∀ z ∈ Z, ContinuousOn (g z) (rectBoundary T)) :
    (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral
      (fun s => f s - ∑ z ∈ Z, g z s) =
        (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral f -
        ∑ z ∈ Z, (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral (g z) := by
  have hh (y : ℝ) (hy : y = -T ∨ y = T) :=
    rectBoundary_integral_sub_sum hf hg (by fun_prop) (rectBoundary_horizontal hy)
  have hv (x : ℝ) (hx : x = -3 / 2 ∨ x = 2) :=
    rectBoundary_integral_sub_sum hf hg (by fun_prop) (rectBoundary_vertical hT hx)
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_second_im, smul_eq_mul]
  rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma continuousOn_rectBoundary_pole {T : ℝ} {w : ℂ} (hl : -3 / 2 < w.re)
    (hr : w.re < 2) (hi : |w.im| < T) (c : ℂ) :
    ContinuousOn (fun s : ℂ => c * (s - w)⁻¹) (rectBoundary T) := by
  refine continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_)
  intro s hs
  refine sub_ne_zero.mpr ?_
  change s ≠ w
  rintro rfl
  rcases hs with ⟨h | h, _⟩ | ⟨h | h, _⟩ <;> linarith [(abs_lt.mp hi).1, (abs_lt.mp hi).2]

private lemma boundaryIntegral_rect_pole {T : ℝ} {w : ℂ} (hl : -3 / 2 < w.re)
    (hr : w.re < 2) (hi : |w.im| < T) (c : ℂ) :
    (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral
      (fun s : ℂ => c * (s - w)⁻¹) = (2 * Real.pi : ℂ) * Complex.I * c := by
  have h := RectilinearRectangle.boundaryIntegral_ofBounds_inv_sub_eq_two_pi_mul_I
    hl hr (abs_lt.mp hi).1 (abs_lt.mp hi).2
  rw [← h]
  simp only [RectilinearRectangle.boundaryIntegral, intervalIntegral.integral_const_mul,
    smul_eq_mul]
  ring

/-- For `T ≥ 2`, functions agreeing on all four sides of `[-3/2, 2] × [-T, T]` have equal
boundary integrals. -/
private theorem boundaryIntegral_congr_rectBoundary {T : ℝ} {f g : ℂ → ℂ} (hT : 2 ≤ T)
    (hfg : ∀ s ∈ rectBoundary T, f s = g s) :
    (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral f =
      (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral g := by
  have hh (y : ℝ) (hy : y = -T ∨ y = T) :
      (∫ x in (-3 / 2 : ℝ)..2, f (x + y * Complex.I)) =
      ∫ x in (-3 / 2 : ℝ)..2, g (x + y * Complex.I) :=
    intervalIntegral.integral_congr fun _ hx => hfg _ (rectBoundary_horizontal hy hx)
  have hv (x : ℝ) (hx : x = -3 / 2 ∨ x = 2) :
      (∫ y in (-T)..T, f (x + y * Complex.I)) = ∫ y in (-T)..T, g (x + y * Complex.I) :=
    intervalIntegral.integral_congr fun _ hy => hfg _ (rectBoundary_vertical hT hx hy)
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_second_im]
  rw [hh _ (Or.inl rfl), hh _ (Or.inr rfl), hv _ (Or.inr rfl), hv _ (Or.inl rfl)]

/-- Membership in the closed rectangle `[-3/2, 2] × [-T, T]`. -/
private lemma mem_rect_carrier {T : ℝ} (hT : 0 ≤ T) {p : ℂ} :
    p ∈ (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier ↔
      (-3 / 2 ≤ p.re ∧ p.re ≤ 2) ∧ (-T ≤ p.im ∧ p.im ≤ T) := by
  simp only [RectilinearRectangle.carrier, Complex.Rectangle, Complex.mem_reProdIm,
    RectilinearRectangle.ofBounds_first_re, RectilinearRectangle.ofBounds_second_re,
    RectilinearRectangle.ofBounds_first_im, RectilinearRectangle.ofBounds_second_im,
    Set.uIcc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 2), Set.uIcc_of_le (by linarith : -T ≤ T),
    Set.mem_Icc]

/-- The boundary of the rectangle lies in the closed rectangle. -/
private lemma rectBoundary_subset_carrier {T : ℝ} (hT : 0 ≤ T) :
    rectBoundary T ⊆ (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier := by
  intro s hs
  rw [mem_rect_carrier hT]
  rcases hs with ⟨hre, him⟩ | ⟨him, hre1, hre2⟩
  · refine ⟨?_, abs_le.mp him⟩
    rcases hre with h | h <;> constructor <;> linarith
  · refine ⟨⟨hre1, hre2⟩, ?_⟩
    rcases him with h | h <;> constructor <;> linarith

/-- In the closed rectangle, `ζ` vanishes only at points of `Z`. -/
private lemma riemannZeta_ne_zero_of_mem_rect {T : ℝ} (hT : 2 ≤ T)
    (hzero : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      riemannZeta (σ + T * Complex.I) ≠ 0 ∧ riemannZeta (σ - T * Complex.I) ≠ 0)
    {Z : Finset ℂ} (hZ : ∀ z, z ∈ Z ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im| < T))
    {p : ℂ} (hp : p ∈ (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier)
    (hpZ : p ∉ Z) : riemannZeta p ≠ 0 := by
  rw [mem_rect_carrier (by linarith)] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  intro hz
  rcases le_or_gt p.re 0 with h0 | h0
  · obtain ⟨n, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h0).mp hz
    norm_num at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases lt_or_ge p.re 1 with hl | hl
  · rcases lt_or_eq_of_le h4 with h4' | h4'
    · rcases lt_or_eq_of_le h3 with h3' | h3'
      · exact hpZ ((hZ p).mpr ⟨hz, h0, abs_lt.mpr ⟨h3', h4'⟩⟩)
      · have hp' : p = (p.re : ℂ) - T * Complex.I := by
          apply Complex.ext <;> simp [← h3']
        rw [hp'] at hz
        exact (hzero p.re ⟨h1, h2⟩).2 hz
    · have hp' : p = (p.re : ℂ) + T * Complex.I := by
        apply Complex.ext <;> simp [h4']
      rw [hp'] at hz
      exact (hzero p.re ⟨h1, h2⟩).1 hz
  · exact riemannZeta_ne_zero_of_one_le_re hl hz

/-- The kernel `Φ = smoothKernel x δ k` is entire for `x > 0`. -/
private lemma differentiable_smoothKernel {x δ : ℝ} (hx : 0 < x) (k : ℕ) :
    Differentiable ℂ (smoothKernel x δ k) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => ((δ : ℂ) * PerronKernel.E1 (s * δ)) ^ (k + 1)) s :=
    ((differentiableAt_const _).mul ((PerronKernel.E1_differentiable _).comp s
      (differentiableAt_id.mul_const _))).pow _
  exact h1.mul h2

/-- The slope function of an entire function at any base point is differentiable everywhere. -/
private lemma differentiableAt_dslope_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c w : ℂ) : DifferentiableAt ℂ (dslope f c) w :=
  ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
    hf.differentiableOn).differentiableAt Filter.univ_mem

/-- Away from `1` and from the zeros of `ζ`, the integrand is complex differentiable. -/
private lemma smoothIntegrand_differentiableAt {x δ : ℝ} (hx : 1 < x) (k : ℕ) {p : ℂ}
    (hp : riemannZeta p ≠ 0) (hp1 : p ≠ 1) : DifferentiableAt ℂ (smoothIntegrand x δ k) p := by
  have hz : DifferentiableAt ℂ riemannZeta p := differentiableAt_riemannZeta hp1
  have hd : DifferentiableAt ℂ (deriv riemannZeta) p :=
    ((analyticOn_riemannZeta p hp1).deriv).differentiableAt
  exact ((hd.div hz hp).neg).mul (differentiable_smoothKernel (by linarith) k p)

/-- At a zero `p ≠ 1` of `ζ`, the integrand plus `m(p) Φ(p) / (s - p)` agrees near `p`, away
from `p`, with a function differentiable at `p`. -/
private lemma smoothIntegrand_local_zero {x δ : ℝ} (hx : 1 < x) (k : ℕ) {p : ℂ}
    (hp : riemannZeta p = 0) (hp1 : p ≠ 1) :
    ∃ A : ℂ → ℂ, DifferentiableAt ℂ A p ∧ ∀ᶠ s in nhdsWithin p {p}ᶜ,
      smoothIntegrand x δ k s +
        (analyticOrderNatAt riemannZeta p : ℂ) * smoothKernel x δ k p * (s - p)⁻¹ = A s := by
  have hΦ := differentiable_smoothKernel (x := x) (δ := δ) (by linarith) k
  have han : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp1
  have hfin : analyticOrderAt riemannZeta p ≠ ⊤ := by
    have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
    have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
      rw [(analyticOn_riemannZeta 2 (by norm_num)).analyticOrderAt_eq_zero.mpr
        (riemannZeta_ne_zero_of_one_le_re (by norm_num))]
      exact ENat.zero_ne_top
    exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected hU
      (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hp1 h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = analyticOrderNatAt riemannZeta p := ⟨_, rfl⟩
  have hord : analyticOrderAt riemannZeta p = n := by
    rw [hn]; exact (ENat.natCast_toNat hfin).symm
  obtain ⟨h, hha, hh0, hfac⟩ := han.analyticOrderAt_eq_natCast.mp hord
  rw [← hn]
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfac.self_of_nhds
    rw [pow_zero, one_smul, hp] at this
    exact hh0 this.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun s => -((m + 1 : ℕ) : ℂ) * dslope (smoothKernel x δ k) p s -
    deriv h s / h s * smoothKernel x δ k s, ?_, ?_⟩
  · exact ((differentiableAt_const _).mul (differentiableAt_dslope_of_differentiable hΦ p p)).sub
      (((hha.deriv.differentiableAt).div hha.differentiableAt hh0).mul (hΦ p))
  · have hev2 : ∀ᶠ s in nhds p, h s ≠ 0 := hha.continuousAt.eventually_ne hh0
    have hev3 : ∀ᶠ s in nhds p, AnalyticAt ℂ h s := hha.eventually_analyticAt
    have hfac' : ∀ᶠ s in nhds p, ∀ᶠ w in nhds s,
        riemannZeta w = (w - p) ^ (m + 1) * h w := by
      filter_upwards [hfac.eventually_nhds] with s hs
      filter_upwards [hs] with w hw
      rw [hw, smul_eq_mul]
    filter_upwards [nhdsWithin_le_nhds ((hev2.and hev3).and hfac'), self_mem_nhdsWithin]
      with s hs hsp
    obtain ⟨⟨hs0, hsa⟩, hsf⟩ := hs
    have hsp' : s ≠ p := hsp
    have hsub : s - p ≠ 0 := sub_ne_zero.mpr hsp'
    have hd := (((hasDerivAt_id' s).sub_const p).pow (m + 1)).mul hsa.differentiableAt.hasDerivAt
    have hdz : deriv riemannZeta s = ((m + 1 : ℕ) : ℂ) * (s - p) ^ (m + 1 - 1) * 1 * h s +
        (s - p) ^ (m + 1) * deriv h s := (hd.congr_of_eventuallyEq hsf).deriv
    have hz : riemannZeta s = (s - p) ^ (m + 1) * h s := hsf.self_of_nhds
    simp only [smoothIntegrand]
    rw [hdz, hz, dslope_of_ne _ hsp', slope_def_field, Nat.add_sub_cancel]
    field_simp
    ring

/-- Near `1`, away from `1`, the integrand minus `Φ(1) / (s - 1)` agrees with a function
differentiable at `1`. -/
private lemma smoothIntegrand_local_one {x δ : ℝ} (hx : 1 < x) (k : ℕ) :
    ∃ A : ℂ → ℂ, DifferentiableAt ℂ A 1 ∧ ∀ᶠ s in nhdsWithin 1 {1}ᶜ,
      smoothIntegrand x δ k s - smoothKernel x δ k 1 * (s - 1)⁻¹ = A s := by
  have hΦ := differentiable_smoothKernel (x := x) (δ := δ) (by linarith) k
  have h1 : riemannZeta₁ 1 ≠ 0 := by rw [riemannZeta₁_one]; exact one_ne_zero
  refine ⟨fun s => dslope (smoothKernel x δ k) 1 s -
    deriv riemannZeta₁ s / riemannZeta₁ s * smoothKernel x δ k s, ?_, ?_⟩
  · exact (differentiableAt_dslope_of_differentiable hΦ 1 1).sub
      ((((differentiable_riemannZeta₁.analyticAt 1).deriv.differentiableAt).div
        (differentiable_riemannZeta₁ 1) h1).mul (hΦ 1))
  · have hcont : ∀ᶠ s in nhds (1 : ℂ), riemannZeta₁ s ≠ 0 :=
      differentiable_riemannZeta₁.continuous.continuousAt.eventually_ne h1
    filter_upwards [nhdsWithin_le_nhds hcont, self_mem_nhdsWithin] with s hs hs1
    have hs1' : s ≠ 1 := hs1
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
    have hev : riemannZeta =ᶠ[nhds s] fun w => (w - 1)⁻¹ * riemannZeta₁ w := by
      filter_upwards [isOpen_ne.mem_nhds hs1'] with w hw
      exact riemannZeta_eq_inv_sub_mul hw
    have hdz : deriv riemannZeta s =
        -1 / (s - 1) ^ 2 * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s := by
      have h := (((hasDerivAt_id' s).sub_const (1 : ℂ)).inv hsub).mul
        (differentiable_riemannZeta₁ s).hasDerivAt
      exact (h.congr_of_eventuallyEq hev).deriv
    have hz : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s := riemannZeta_eq_inv_sub_mul hs1'
    simp only [smoothIntegrand]
    rw [hdz, hz, dslope_of_ne _ hs1', slope_def_field]
    field_simp
    ring

/-- The integrand minus its principal parts at `1` and at the zeros in `Z` agrees, away from
those points, with a function holomorphic on the closed rectangle. -/
private lemma exists_regular_part {x δ : ℝ} (hx : 1 < x) (_hδ : 0 < δ) {k : ℕ}
    (_hk : 1 ≤ k) {T : ℝ} (hT : 2 ≤ T)
    (hzero : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      riemannZeta (σ + T * Complex.I) ≠ 0 ∧ riemannZeta (σ - T * Complex.I) ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im| < T)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier ∧
      ∀ s ∈ (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier, s ≠ 1 → s ∉ Z →
        smoothIntegrand x δ k s = smoothKernel x δ k 1 * (s - 1)⁻¹ -
          ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹ +
            G s := by
  classical
  have hZ1 : ∀ z ∈ Z, z ≠ 1 := fun z hz h => by
    rw [h] at hz
    exact riemannZeta_one_ne_zero ((hZ 1).mp hz).1
  let P : ℂ → ℂ := fun s => smoothKernel x δ k 1 * (s - 1)⁻¹ -
    ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹
  let F : ℂ → ℂ := fun s => smoothIntegrand x δ k s - P s
  have hloc : ∀ p ∈ insert (1 : ℂ) Z, ∃ B : ℂ → ℂ, DifferentiableAt ℂ B p ∧
      ∀ᶠ s in nhdsWithin p {p}ᶜ, F s = B s := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨A, hA, hAeq⟩ := smoothIntegrand_local_one hx (δ := δ) k
      refine ⟨fun s => A s + ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) *
        smoothKernel x δ k z * (s - z)⁻¹, ?_, ?_⟩
      · refine hA.add (DifferentiableAt.fun_sum fun z hz => ?_)
        exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const z).inv
          (sub_ne_zero.mpr (fun h => hZ1 z hz h.symm)))
      · filter_upwards [hAeq] with s hs
        simp only [F, P]
        rw [← hs]
        ring
    · have hp1 : p ≠ 1 := hZ1 p hpZ
      obtain ⟨A, hA, hAeq⟩ := smoothIntegrand_local_zero hx (δ := δ) k ((hZ p).mp hpZ).1 hp1
      refine ⟨fun s => A s - smoothKernel x δ k 1 * (s - 1)⁻¹ +
        ∑ z ∈ Z.erase p, (analyticOrderNatAt riemannZeta z : ℂ) *
          smoothKernel x δ k z * (s - z)⁻¹, ?_, ?_⟩
      · refine (hA.sub ((differentiableAt_const _).mul ((differentiableAt_id.sub_const (1 : ℂ)).inv
          (sub_ne_zero.mpr hp1)))).add (DifferentiableAt.fun_sum fun z hz => ?_)
        exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const z).inv
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm))
      · filter_upwards [hAeq] with s hs
        simp only [F, P]
        rw [← Finset.add_sum_erase Z _ hpZ, ← hs]
        ring
  choose! B hB hBeq using hloc
  let G : ℂ → ℂ := fun s => if s ∈ insert (1 : ℂ) Z then B s s else F s
  refine ⟨G, ?_, ?_⟩
  · intro p hp
    apply DifferentiableAt.differentiableWithinAt
    by_cases hpS : p ∈ insert (1 : ℂ) Z
    · have hfar : ∀ᶠ s in nhds p, s ∉ (((insert (1 : ℂ) Z).erase p : Finset ℂ) : Set ℂ) :=
        ((insert (1 : ℂ) Z).erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hBe : ∀ᶠ s in nhds p, s ∈ ({p}ᶜ : Set ℂ) → F s = B p s :=
        eventually_nhdsWithin_iff.mp (hBeq p hpS)
      have hev : G =ᶠ[nhds p] B p := by
        filter_upwards [hfar, hBe] with s hs1 hs2
        by_cases hsp : s = p
        · rw [hsp]
          simp only [G, hpS, ↓reduceIte]
        · have hsS : s ∉ insert (1 : ℂ) Z := by
            intro h
            apply hs1
            simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
            exact ⟨h, hsp⟩
          simp only [G, hsS, ↓reduceIte]
          exact hs2 hsp
      exact (hB p hpS).congr_of_eventuallyEq hev
    · have hpZ : p ∉ Z := fun h => hpS (Finset.mem_insert_of_mem h)
      have hp1 : p ≠ 1 := fun h => hpS (by rw [h]; exact Finset.mem_insert_self 1 Z)
      have hζ := riemannZeta_ne_zero_of_mem_rect hT hzero hZ hp hpZ
      have hFd : DifferentiableAt ℂ F p := by
        have h1 := smoothIntegrand_differentiableAt hx (δ := δ) k hζ hp1
        have h2 : DifferentiableAt ℂ P p := by
          refine ((differentiableAt_const _).mul ((differentiableAt_id.sub_const (1 : ℂ)).inv
            (sub_ne_zero.mpr hp1))).sub (DifferentiableAt.fun_sum fun z hz => ?_)
          exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const z).inv
            (sub_ne_zero.mpr (fun h => hpZ (by rw [show p = z from h]; exact hz))))
        exact h1.sub h2
      have hfar : ∀ᶠ s in nhds p, s ∉ ((insert (1 : ℂ) Z : Finset ℂ) : Set ℂ) :=
        (insert (1 : ℂ) Z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hpS)
      have hev : G =ᶠ[nhds p] F := by
        filter_upwards [hfar] with s hs
        have hs' : s ∉ insert (1 : ℂ) Z := by simpa using hs
        simp only [G, hs', ↓reduceIte]
      exact hFd.congr_of_eventuallyEq hev
  · intro s _ hs1 hsZ
    have hsS : s ∉ insert (1 : ℂ) Z := by simp [Finset.mem_insert, hs1, hsZ]
    simp only [G, hsS, ↓reduceIte, F, P]
    ring

/-- On the boundary of the rectangle, the integrand is its principal parts at `1` and at the
zeros in `Z` plus a function holomorphic on the closed rectangle. -/
private theorem smoothIntegrand_principal_parts {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ}
    (hk : 1 ≤ k) {T : ℝ} (hT : 2 ≤ T)
    (hzero : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      riemannZeta (σ + T * Complex.I) ≠ 0 ∧ riemannZeta (σ - T * Complex.I) ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im| < T)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).carrier ∧
      ∀ s ∈ rectBoundary T, smoothIntegrand x δ k s =
        smoothKernel x δ k 1 * (s - 1)⁻¹ -
          ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹ +
            G s := by
  obtain ⟨G, hG, hfac⟩ := exists_regular_part hx hδ hk hT hzero Z hZ
  refine ⟨G, hG, fun s hs => hfac s (rectBoundary_subset_carrier (by linarith) hs) ?_ ?_⟩
  · rintro rfl
    rcases hs with ⟨hre, _⟩ | ⟨him, _, _⟩
    · rcases hre with h | h <;> norm_num at h
    · rcases him with h | h <;> simp at h <;> linarith
  · intro hsZ
    obtain ⟨hz0, hre0, him⟩ := (hZ s).mp hsZ
    have hre1 : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz0
    rcases hs with ⟨hre, _⟩ | ⟨him', _, _⟩
    · rcases hre with h | h <;> linarith
    · have hT0 : (0 : ℝ) ≤ T := by linarith
      rcases him' with h | h
      · rw [h, abs_neg, abs_of_nonneg hT0] at him; linarith
      · rw [h, abs_of_nonneg hT0] at him; linarith

/-- The boundary integral of the principal parts: `2πi` times `Φ(1) - ∑ m(ρ) Φ(ρ)`. -/
private theorem boundaryIntegral_principal_parts {x δ : ℝ} {k : ℕ} {T : ℝ} (hT : 2 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| < T) :
    (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral (fun s =>
        smoothKernel x δ k 1 * (s - 1)⁻¹ -
          ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I *
        (smoothKernel x δ k 1 -
          ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z) := by
  let c (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z
  let g (z s : ℂ) := c z * (s - z)⁻¹
  have hg (z : ℂ) (hz : z ∈ Z) : ContinuousOn (g z) (rectBoundary T) := by
    obtain ⟨hl, hr, hi⟩ := hZ z hz
    exact continuousOn_rectBoundary_pole (by linarith) (by linarith) hi (c z)
  have h1 : |(1 : ℂ).im| < T := by norm_num; linarith
  have hf := continuousOn_rectBoundary_pole (by norm_num : -3 / 2 < (1 : ℂ).re)
    (by norm_num) h1 (smoothKernel x δ k 1)
  rw [boundaryIntegral_rect_sub_sum hT hf hg,
    boundaryIntegral_rect_pole (by norm_num) (by norm_num) h1, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hl, hr, hi⟩ := hZ z hz
  exact boundaryIntegral_rect_pole (by linarith) (by linarith) hi (c z)

/-- The boundary integral over `[-3/2, 2] × [-T, T]` is additive for functions continuous on
the boundary. -/
private lemma boundaryIntegral_add_of_continuousOn {T : ℝ} (hT : 0 ≤ T) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (rectBoundary T)) (hg : ContinuousOn g (rectBoundary T)) :
    (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral (fun s => f s + g s) =
      (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral f +
        (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral g := by
  have hmemH : ∀ y : ℝ, (y = -T ∨ y = T) → ∀ x ∈ Set.uIcc (-3 / 2 : ℝ) 2,
      ((x : ℂ) + (y : ℂ) * Complex.I) ∈ rectBoundary T := by
    intro y hy x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    right
    refine ⟨?_, ?_, ?_⟩
    · simpa using hy
    · simpa using hx.1
    · simpa using hx.2
  have hmemV : ∀ c : ℝ, (c = -3 / 2 ∨ c = 2) → ∀ y ∈ Set.uIcc (-T) T,
      ((c : ℂ) + (y : ℂ) * Complex.I) ∈ rectBoundary T := by
    intro c hc y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    left
    refine ⟨?_, ?_⟩
    · simpa using hc
    · simpa [abs_le] using hy
  have hiH : ∀ h : ℂ → ℂ, ContinuousOn h (rectBoundary T) → ∀ y : ℝ, (y = -T ∨ y = T) →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * Complex.I))
        MeasureTheory.volume (-3 / 2) 2 :=
    fun h hh y hy => (hh.comp (by fun_prop : Continuous fun x : ℝ =>
      (x : ℂ) + (y : ℂ) * Complex.I).continuousOn (hmemH y hy)).intervalIntegrable
  have hiV : ∀ h : ℂ → ℂ, ContinuousOn h (rectBoundary T) → ∀ c : ℝ, (c = -3 / 2 ∨ c = 2) →
      IntervalIntegrable (fun y : ℝ => h ((c : ℂ) + (y : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T :=
    fun h hh c hc => (hh.comp (by fun_prop : Continuous fun y : ℝ =>
      (c : ℂ) + (y : ℂ) * Complex.I).continuousOn (hmemV c hc)).intervalIntegrable
  simp only [RectilinearRectangle.boundaryIntegral, RectilinearRectangle.ofBounds_first_re,
    RectilinearRectangle.ofBounds_second_re, RectilinearRectangle.ofBounds_first_im,
    RectilinearRectangle.ofBounds_second_im]
  rw [intervalIntegral.integral_add (hiH f hf (-T) (Or.inl rfl)) (hiH g hg (-T) (Or.inl rfl)),
    intervalIntegral.integral_add (hiH f hf T (Or.inr rfl)) (hiH g hg T (Or.inr rfl)),
    intervalIntegral.integral_add (hiV f hf 2 (Or.inr rfl)) (hiV g hg 2 (Or.inr rfl)),
    intervalIntegral.integral_add (hiV f hf (-3 / 2) (Or.inl rfl))
      (hiV g hg (-3 / 2) (Or.inl rfl))]
  simp only [smul_add]
  abel

/-- The principal parts are continuous on the boundary of the rectangle. -/
private lemma continuousOn_principal_parts {x δ : ℝ} {k : ℕ} {T : ℝ} (hT : 2 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| < T) :
    ContinuousOn (fun s => smoothKernel x δ k 1 * (s - 1)⁻¹ -
      ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹)
      (rectBoundary T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : ∀ s ∈ rectBoundary T, s - 1 ≠ 0 := by
    rintro s hs h
    rw [sub_eq_zero] at h
    subst h
    rcases hs with ⟨hre, _⟩ | ⟨him, _, _⟩
    · rcases hre with h | h <;> norm_num at h
    · rcases him with h | h <;> simp at h <;> linarith
  have h2 : ∀ z ∈ Z, ∀ s ∈ rectBoundary T, s - z ≠ 0 := by
    rintro z hz s hs h
    rw [sub_eq_zero] at h
    subst h
    obtain ⟨hre0, hre1, him⟩ := hZ s hz
    rcases hs with ⟨hre, _⟩ | ⟨him', _, _⟩
    · rcases hre with h | h <;> linarith
    · rcases him' with h | h
      · rw [h, abs_neg, abs_of_pos hT0] at him; linarith
      · rw [h, abs_of_pos hT0] at him; linarith
  refine ContinuousOn.sub ?_ ?_
  · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ h1)
  · refine continuousOn_finsetSum _ fun z hz => ?_
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ (h2 z hz))

/-- **Residue identity on a rectangle.** For `x > 1`, `δ > 0`, `k ≥ 1` and `T ≥ 2` such that
`ζ` has no zeros on the horizontal sides of `[-3/2, 2] × [-T, T]`, the side integrals of
`-ζ'/ζ · Φ`, with `Φ = smoothKernel x δ k`, combine to `Φ(1) - ∑ m(ρ) Φ(ρ)`, the sum running
over the zeros `ρ` with positive real part and `|im ρ| < T`, each with its order `m(ρ)`. -/
public theorem rectangle_identity {x δ : ℝ} (hx : 1 < x) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {T : ℝ} (hT : 2 ≤ T)
    (hzero : ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) 2,
      riemannZeta (σ + T * Complex.I) ≠ 0 ∧ riemannZeta (σ - T * Complex.I) ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ (riemannZeta z = 0 ∧ 0 < z.re ∧ |z.im| < T)) :
    (1 / (2 * Real.pi : ℂ)) * ((∫ t in (-T)..T, smoothIntegrand x δ k (2 + t * Complex.I)) -
        ∫ t in (-T)..T, smoothIntegrand x δ k (-3 / 2 + t * Complex.I)) +
      (1 / (2 * Real.pi * Complex.I)) *
        ((∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ - T * Complex.I)) -
          ∫ σ in (-3 / 2 : ℝ)..2, smoothIntegrand x δ k (σ + T * Complex.I)) =
      smoothKernel x δ k 1 -
        ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  obtain ⟨G, hG, hfac⟩ := smoothIntegrand_principal_parts hx hδ hk hT hzero Z hZ
  have hZ' : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ |z.im| < T := by
    intro z hz
    obtain ⟨hz0, hre, him⟩ := (hZ z).mp hz
    exact ⟨hre, lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz0, him⟩
  have hcongr : (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral
      (smoothIntegrand x δ k) =
      (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral
        (fun s => (smoothKernel x δ k 1 * (s - 1)⁻¹ -
          ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℂ) * smoothKernel x δ k z * (s - z)⁻¹) +
            G s) := by
    exact boundaryIntegral_congr_rectBoundary hT hfac
  have hadd := boundaryIntegral_add_of_continuousOn hT0
    (continuousOn_principal_parts (x := x) (δ := δ) (k := k) hT Z hZ')
    (hG.continuousOn.mono (rectBoundary_subset_carrier hT0))
  have hG0 := (RectilinearRectangle.ofBounds (-3 / 2) 2 (-T) T).boundaryIntegral_eq_zero hG
  rw [rectangle_sides_eq, hcongr, hadd, hG0, add_zero, boundaryIntegral_principal_parts hT Z hZ']
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

end MetaMathlibExt
