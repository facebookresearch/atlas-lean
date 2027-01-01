/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SphericalCap
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Spherical cap discrepancy tends to infinity (Erdős Problem 988)

The spherical cap discrepancy `D(P)` of a finite set `P` of points of the unit sphere `S²` is the
supremum of `| |C ∩ P| - α_C |P| |` over the spherical caps `C`, where `α_C` is the proportion of
the sphere's area lying in `C`. Erdős Problem 988 asks whether the infimum of `D(P)` over the sets
`P` of `n` points tends to infinity with `n`. This file states that it does
(`capDiscrepancyTendsToInfinity`) and proves it (`capDiscrepancyTendsToInfinity_holds`).

Source: T. F. Bloom, Erdős Problems, Problem #988, https://www.erdosproblems.com/988 (status
SOLVED). UnsolvedMath record UM-30007111 (`EP-988`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`S²` is the unit sphere of `EuclideanSpace ℝ (Fin 3)`. A spherical cap is a set `{x : ⟪x, v⟫ ≥ t}`
with pole `v ∈ S²` and `t ∈ ℝ` (closed caps; `t` outside `[-1, 1]` gives the empty set or the
sphere, of discrepancy `0`). `α_C` is the measure of `C` under Mathlib's `volume.toSphere` divided
by its total mass, the normalized surface measure. `min_{|P| = n} D(P) → ∞` is stated as: for every
`M` and all large `n`, every `n`-point `P` has a cap with discrepancy greater than `M`.
formal-conjectures has no statement of this problem.
-/

@[expose] public section

namespace MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

open MeasureTheory

/-- Erdős Problem 988: `min_{|P| = n} D(P) → ∞`, where `D(P)` is the largest value of
`| |C ∩ P| - α_C |P| |` over spherical caps `C` (`α_C` the normalized area of `C`): for every
`M` and all large `n`, every `n`-point set `P ⊆ S²` has a cap `C` with `| |C ∩ P| - α_C n | > M`. -/
def capDiscrepancyTendsToInfinity : Prop :=
  ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset UnitSphere, P.card = n →
    ∃ v t, M < |(((P : Set UnitSphere) ∩ sphericalCap v t).ncard : ℝ) -
      normalizedArea (sphericalCap v t) * n|

open Set Filter Complex
open scoped ComplexConjugate RealInnerProductSpace ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "σ" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 3)))

private lemma measurableSet_sphericalCap (v : UnitSphere) (t : ℝ) :
    MeasurableSet (sphericalCap v t) :=
  measurableSet_le (by fun_prop) (by fun_prop)

private lemma norm_exp_neg_sq_div_le_one (x : ℝ) {c : ℝ} (hc : 0 < c) :
    ‖Real.exp (-x ^ 2 / (4 * c))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_div, neg_nonpos]
  positivity

/-- Integration in polar coordinates on `ℝ³`, with `σ` the surface measure of the unit sphere. -/
private lemma lintegral_polar {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w = ∫⁻ v, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • (v : E))) ∂σ := by
  let e := homeomorphUnitSphereProd E
  let G (z : UnitSphere × Ioi (0 : ℝ)) := f (e.symm z)
  have hG : Measurable G := hf.comp (measurable_subtype_coe.comp e.symm.measurable)
  have H := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hG
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, G, e, Homeomorph.symm_apply_apply] at H
  conv_lhs =>
    rw [← restrict_compl_singleton (μ := volume) (0 : E),
      ← lintegral_subtype_comap (measurableSet_singleton _).compl, H,
      lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun v ↦ ?_
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (g := fun r ↦ G (v, r))
    (by fun_prop) (hG.comp measurable_prodMk_left)]
  exact lintegral_subtype_comap measurableSet_Ioi fun r ↦ ENNReal.ofReal (r ^ 2) * f (r • (v : E))

/-- Let `F` and `G` be the Fourier transforms of the measures `f ρ` and `g τ`, carried to an inner
product space `V` by `φ` and `ψ`. The integral of `re (F · conj G)` against `exp (-b ‖w‖ ^ 2)` is a
double integral, against these two measures, of a Gaussian in `φ x - ψ y`. -/
private lemma gaussian_pairing {V X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X]
    [MeasurableSpace Y] {ρ : Measure X} {τ : Measure Y} [SFinite ρ] [SFinite τ] {b : ℝ}
    (hb : 0 < b) {φ : X → V} {ψ : Y → V} (hφ : Measurable φ) (hψ : Measurable ψ) {f : X → ℝ}
    {g : Y → ℝ} (hf : Integrable f ρ) (hg : Integrable g τ) :
    let F := fun w ↦ Real.exp (-b * ‖w‖ ^ 2) * ((∫ x, f x * cexp (⟪φ x, w⟫ * I) ∂ρ) *
      conj (∫ y, g y * cexp (⟪ψ y, w⟫ * I) ∂τ)).re
    Integrable F ∧ ∫ w, F w = (Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) *
      ∫ p : X × Y, f p.1 * g p.2 * Real.exp (-‖φ p.1 - ψ p.2‖ ^ 2 / (4 * b)) ∂(ρ.prod τ) := by
  intro F
  have hb' : 0 < (b : ℂ).re := by simpa
  have hfg : Integrable (fun p : X × Y ↦ (f p.1 * g p.2 : ℂ)) (ρ.prod τ) :=
    hf.ofReal.mul_prod hg.ofReal
  let G (q : V × (X × Y)) : ℂ := cexp (-b * ‖q.1‖ ^ 2) * (f q.2.1 * g q.2.2) *
    cexp (⟪φ q.2.1 - ψ q.2.2, q.1⟫ * I)
  have hG : Integrable G (volume.prod (ρ.prod τ)) := by
    have h : Integrable (fun w : V ↦ cexp (-b * ‖w‖ ^ 2)) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb' 0 (0 : V)
    exact (h.mul_prod hfg).mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun q ↦ (norm_exp_ofReal_mul_I _).le)
  have h1 (w : V) : F w = (∫ p, G (w, p) ∂(ρ.prod τ)).re := by
    have h : ∫ p, G (w, p) ∂(ρ.prod τ) = cexp (-b * ‖w‖ ^ 2) *
        ((∫ x, f x * cexp (⟪φ x, w⟫ * I) ∂ρ) * conj (∫ y, g y * cexp (⟪ψ y, w⟫ * I) ∂τ)) := by
      rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul]
      congr with p
      simp only [G, map_mul, ← Complex.exp_conj, conj_I, conj_ofReal, inner_sub_left, ofReal_sub,
        sub_mul, Complex.exp_sub, mul_neg, Complex.exp_neg]
      ring
    rw [h, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, re_ofReal_mul]
  have h2 (p : X × Y) : ∫ w, G (w, p) = ((Real.pi / b) ^ (Module.finrank ℝ V / 2 : ℝ) *
      (f p.1 * g p.2 * Real.exp (-‖φ p.1 - ψ p.2‖ ^ 2 / (4 * b))) : ℝ) := by
    have h (w : V) : G (w, p) = f p.1 * g p.2 *
        cexp (-b * ‖w‖ ^ 2 + I * ⟪φ p.1 - ψ p.2, w⟫) := by
      simp only [G, Complex.exp_add]
      ring_nf
    simp_rw [h, integral_const_mul,
      GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb' I (φ p.1 - ψ p.2), I_sq]
    push_cast [ofReal_cpow (div_pos Real.pi_pos hb).le]
    ring_nf
  rw [show F = fun w ↦ (∫ p, G (w, p) ∂(ρ.prod τ)).re from funext h1]
  refine ⟨hG.integral_prod_left.re, ?_⟩
  change ∫ w, reCLM _ = _
  rw [reCLM.integral_comp_comm hG.integral_prod_left, integral_integral_swap hG]
  simp_rw [h2]
  rw [integral_complex_ofReal, reCLM_apply, ofReal_re, integral_const_mul]

/-- If `|D| ≤ M`, then for every `c > 0` the integral, against `exp (-c r ^ 2)`, of the squared
modulus of the Fourier transform of `D` on `(-1, 1]` is at most `4 π M ^ 2`. -/
private lemma integral_gaussian_norm_sq_le {D : ℝ → ℝ} (hD : Measurable D) {M : ℝ}
    (hM : ∀ t, |D t| ≤ M) {c : ℝ} (hc : 0 < c) :
    let F := fun r : ℝ ↦
      Real.exp (-c * r ^ 2) * ‖∫ t in Ioc (-1 : ℝ) 1, D t * cexp (t * r * I)‖ ^ 2
    Integrable F ∧ ∫ r, F r ≤ 4 * Real.pi * M ^ 2 := by
  intro F
  have hi : Integrable D (volume.restrict (Ioc (-1) 1)) := .of_bound (by fun_prop) M (.of_forall hM)
  have hF (r : ℝ) : F r = Real.exp (-c * ‖r‖ ^ 2) *
      ((∫ t in Ioc (-1 : ℝ) 1, D t * cexp (⟪t, r⟫ * I)) *
        conj (∫ t in Ioc (-1 : ℝ) 1, D t * cexp (⟪t, r⟫ * I))).re := by
    simp only [F, mul_conj, ofReal_re, normSq_eq_norm_sq, Real.norm_eq_abs, sq_abs,
      RCLike.inner_apply, conj_trivial, ofReal_mul, mul_comm (r : ℂ)]
  obtain ⟨h1, h2⟩ := gaussian_pairing hc measurable_id measurable_id hi hi
  simp only [id_eq, Module.finrank_self, Nat.cast_one, ← hF] at h1 h2
  refine ⟨h1, h2.trans_le ?_⟩
  have h3 (t : ℝ) : ∫ s : ℝ, Real.exp (-‖t - s‖ ^ 2 / (4 * c)) = √(4 * Real.pi * c) := by
    rw [integral_sub_left_eq_self (fun s : ℝ ↦ Real.exp (-‖s‖ ^ 2 / (4 * c))),
      show 4 * Real.pi * c = Real.pi / (1 / (4 * c)) by field_simp, ← integral_gaussian]
    congr with s
    rw [Real.norm_eq_abs, sq_abs]
    ring_nf
  have h4 : Integrable (fun p : ℝ × ℝ ↦ M ^ 2 * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * c)))
      ((volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc (-1) 1))) :=
    (Integrable.of_bound (by fun_prop) 1
      (.of_forall fun p ↦ norm_exp_neg_sq_div_le_one _ hc)).const_mul (M ^ 2)
  have h5 : ∫ p : ℝ × ℝ, D p.1 * D p.2 * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * c))
      ∂((volume.restrict (Ioc (-1) 1)).prod (volume.restrict (Ioc (-1) 1))) ≤
      2 * (M ^ 2 * √(4 * Real.pi * c)) := by
    calc
      _ ≤ _ := (Real.le_norm_self _).trans (norm_integral_le_of_norm_le h4 (.of_forall fun p ↦ ?_))
      _ = ∫ t in Ioc (-1 : ℝ) 1, ∫ s in Ioc (-1 : ℝ) 1,
          M ^ 2 * Real.exp (-‖t - s‖ ^ 2 / (4 * c)) := integral_prod _ h4
      _ ≤ ∫ t in Ioc (-1 : ℝ) 1, M ^ 2 * √(4 * Real.pi * c) := by
        refine integral_mono h4.integral_prod_left (integrable_const _) fun t ↦ ?_
        rw [integral_const_mul, ← h3 t]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
          (.of_integral_ne_zero (by rw [h3]; positivity))
          (.of_forall fun s ↦ (Real.exp_pos _).le)) (sq_nonneg M)
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
        norm_num
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, sq M]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hM _) (hM _) (norm_nonneg _)
      ((abs_nonneg _).trans (hM 0))) (Real.exp_pos _).le
  calc
    _ ≤ (Real.pi / c) ^ (1 / 2 : ℝ) * (2 * (M ^ 2 * √(4 * Real.pi * c))) := by gcongr
    _ = _ := by
      rw [← Real.sqrt_eq_rpow, mul_left_comm, mul_left_comm (√_), ← Real.sqrt_mul (by positivity),
        show Real.pi / c * (4 * Real.pi * c) = (2 * Real.pi) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
      ring

/-- The Fourier transform, on `ℝ³`, of a measure on the unit sphere. -/
private noncomputable def sphereFourier (ρ : Measure UnitSphere) (w : E) : ℂ :=
  ∫ x, cexp (⟪(x : E), w⟫ * I) ∂ρ

/-- On the line spanned by `v`, the Fourier transform of a finite measure on the sphere is given by
the masses of the caps with pole `v`. -/
private lemma sphereFourier_smul_sub (ρ : Measure UnitSphere) [IsFiniteMeasure ρ] (v : UnitSphere)
    (r : ℝ) : sphereFourier ρ (r • (v : E)) - ρ.real univ * cexp (-r * I) =
      r * I * ∫ t in Ioc (-1 : ℝ) 1, (ρ.real (sphericalCap v t) : ℂ) * cexp (t * r * I) := by
  have h1 (x : UnitSphere) : cexp (⟪(x : E), r • (v : E)⟫ * I) - cexp (-r * I) =
      ∫ t in Ioc (-1 : ℝ) 1, (sphericalCap v t).indicator (fun _ ↦ r * I * cexp (t * r * I)) x := by
    have hx : |⟪(x : E), (v : E)⟫| ≤ 1 := by simpa using abs_real_inner_le_norm (x : E) v
    rw [abs_le] at hx
    calc
      _ = ∫ t in (-1)..⟪(x : E), (v : E)⟫, r * I * cexp (t * r * I) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ cexp (t * r * I))
          (fun t _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
        · rw [inner_smul_right]
          push_cast
          ring_nf
        · have := (((hasDerivAt_id (t : ℂ)).mul_const (r * I : ℂ)).cexp).comp_ofReal
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
      _ = ∫ t in Ioc (-1 : ℝ) 1 ∩ Iic ⟪(x : E), (v : E)⟫, r * I * cexp (t * r * I) := by
        rw [intervalIntegral.integral_of_le hx.1, Ioc_inter_Iic, inf_eq_right.mpr hx.2]
      _ = _ := (setIntegral_indicator measurableSet_Iic).symm
  have h2 : Integrable (fun p : UnitSphere × ℝ ↦ (sphericalCap v p.2).indicator
      (fun _ ↦ r * I * cexp (p.2 * r * I)) p.1) (ρ.prod (volume.restrict (Ioc (-1) 1))) := by
    have h : MeasurableSet {p : UnitSphere × ℝ | p.2 ≤ ⟪(p.1 : E), (v : E)⟫} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    refine .of_bound (Measurable.aestronglyMeasurable
      ((show Measurable fun p : UnitSphere × ℝ ↦ r * I * cexp (p.2 * r * I) by
        fun_prop).indicator h)) |r|
      (.of_forall fun p ↦ (norm_indicator_le_norm_self _ _).trans_eq ?_)
    rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I]
    simp
  calc
    _ = ∫ x, (cexp (⟪(x : E), r • (v : E)⟫ * I) - cexp (-r * I)) ∂ρ := by
      rw [integral_sub (.of_bound (by fun_prop) 1 (.of_forall fun x ↦ (norm_exp_ofReal_mul_I _).le))
        (integrable_const _), integral_const, real_smul, sphereFourier]
    _ = ∫ t in Ioc (-1 : ℝ) 1, ∫ x, (sphericalCap v t).indicator
        (fun _ ↦ r * I * cexp (t * r * I)) x ∂ρ := by
      simp_rw [h1]
      exact integral_integral_swap h2
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      rw [integral_indicator_const _ (measurableSet_sphericalCap v t), real_smul]
      ring

/-- If two finite measures on the sphere have equal mass and differ by at most `M` on every cap,
then the integral, against `exp (-b ‖w‖ ^ 2)`, of the squared distance between their Fourier
transforms is at most `32 π M ^ 2 / b ^ 2` times the area of the sphere. -/
private lemma integral_gaussian_sphereFourier_sub_le {ρ₁ ρ₂ : Measure UnitSphere}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {M : ℝ} (h : ρ₁.real univ = ρ₂.real univ)
    (hM : ∀ v t, |ρ₁.real (sphericalCap v t) - ρ₂.real (sphericalCap v t)| ≤ M) {b : ℝ}
    (hb : 0 < b) :
    ∫ w, Real.exp (-b * ‖w‖ ^ 2) * ‖sphereFourier ρ₁ w - sphereFourier ρ₂ w‖ ^ 2 ≤
      32 * Real.pi * M ^ 2 / b ^ 2 * (σ).real univ := by
  have hmeas (ρ : Measure UnitSphere) [IsFiniteMeasure ρ] : Measurable (sphereFourier ρ) :=
    (Measurable.stronglyMeasurable (by fun_prop)).integral_prod_left.measurable
  have hcap (ρ : Measure UnitSphere) [IsFiniteMeasure ρ] (v : UnitSphere) :
      Measurable fun t ↦ ρ.real (sphericalCap v t) :=
    Antitone.measurable fun s t hst ↦ measureReal_mono fun x hx ↦ hst.trans hx
  have h1 (v : UnitSphere) (r : ℝ) :
      sphereFourier ρ₁ (r • (v : E)) - sphereFourier ρ₂ (r • (v : E)) =
        r * I * ∫ t in Ioc (-1 : ℝ) 1,
          ((ρ₁.real (sphericalCap v t) - ρ₂.real (sphericalCap v t) : ℝ) : ℂ) *
            cexp (t * r * I) := by
    have hint (ρ : Measure UnitSphere) [IsFiniteMeasure ρ] : IntegrableOn
        (fun t : ℝ ↦ (ρ.real (sphericalCap v t) : ℂ) * cexp (t * r * I)) (Ioc (-1) 1) := by
      have := hcap ρ v
      refine Integrable.of_bound (by fun_prop) (ρ.real univ) (.of_forall fun t ↦ ?_)
      rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    simp_rw [ofReal_sub, sub_mul]
    rw [integral_sub (hint ρ₁) (hint ρ₂), mul_sub, ← sphereFourier_smul_sub,
      ← sphereFourier_smul_sub, h]
    ring
  have h2 (v : UnitSphere) : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal
      (Real.exp (-b * ‖r • (v : E)‖ ^ 2) *
        ‖sphereFourier ρ₁ (r • (v : E)) - sphereFourier ρ₂ (r • (v : E))‖ ^ 2) ≤
      ENNReal.ofReal (32 * Real.pi * M ^ 2 / b ^ 2) := by
    let F : ℝ → ℝ := fun r ↦ Real.exp (-(b / 2) * r ^ 2) *
      ‖∫ t in Ioc (-1 : ℝ) 1, ((ρ₁.real (sphericalCap v t) - ρ₂.real (sphericalCap v t) : ℝ) : ℂ) *
        cexp (t * r * I)‖ ^ 2
    obtain ⟨h3, h4⟩ : Integrable F ∧ ∫ r, F r ≤ 4 * Real.pi * M ^ 2 :=
      integral_gaussian_norm_sq_le ((hcap ρ₁ v).sub (hcap ρ₂ v)) (hM v) (half_pos hb)
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal (8 / b ^ 2 * F r) := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun r ↦ ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg r)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : r ^ 4 * Real.exp (-(b / 2) * r ^ 2) ≤ 8 / b ^ 2 := by
          have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ b / 2 * r ^ 2 by positivity)
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          nlinarith [show 0 ≤ b / 2 * r ^ 2 by positivity]
        calc
          _ = r ^ 4 * Real.exp (-(b / 2) * r ^ 2) * F r := by
            simp only [F]
            rw [h1, norm_mul, norm_mul, norm_I, mul_one, norm_real, mul_pow, norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere,
              show -b * (r ^ 2 * 1 ^ 2) = -(b / 2) * r ^ 2 + -(b / 2) * r ^ 2 by ring, Real.exp_add]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = ENNReal.ofReal (8 / b ^ 2 * ∫ r, F r) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (h3.const_mul _)]
        exact .of_forall fun r ↦ by positivity
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_)
        ring
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w ↦ by positivity) (by fun_prop)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lintegral_polar (by fun_prop)]
  refine (lintegral_mono h2).trans_eq ?_
  rw [lintegral_const, ENNReal.ofReal_mul (by positivity), ofReal_measureReal]

/-- `gaussian_pairing` for the Fourier transforms of two finite measures on the sphere. -/
private lemma gaussian_pairing_sphereFourier (ρ τ : Measure UnitSphere) [IsFiniteMeasure ρ]
    [IsFiniteMeasure τ] {b : ℝ} (hb : 0 < b) :
    Integrable (fun w ↦ Real.exp (-b * ‖w‖ ^ 2) *
        (sphereFourier ρ w * conj (sphereFourier τ w)).re) ∧
      ∫ w, Real.exp (-b * ‖w‖ ^ 2) * (sphereFourier ρ w * conj (sphereFourier τ w)).re =
        (Real.pi / b) ^ (3 / 2 : ℝ) *
          ∫ x, ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂τ ∂ρ := by
  have h := gaussian_pairing hb (φ := ((↑) : UnitSphere → E)) (ψ := ((↑) : UnitSphere → E))
    (by fun_prop) (by fun_prop) (integrable_const (μ := ρ) (1 : ℝ)) (integrable_const (μ := τ) 1)
  simp only [ofReal_one, one_mul, finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
  rwa [integral_prod] at h
  exact .of_bound (by fun_prop) 1 (.of_forall fun p ↦ norm_exp_neg_sq_div_le_one _ hb)

/-- A lower bound for the integral, against `exp (-b ‖w‖ ^ 2)`, of the squared distance between the
Fourier transforms of the counting measure of `P` and of `a` times the surface measure `σ`. -/
private lemma le_integral_gaussian_sphereFourier_sub {b B : ℝ} (hb : 0 < b)
    (hB : ∀ x : UnitSphere, ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂σ ≤ B)
    (P : Finset UnitSphere) {a : ℝ} (ha : 0 ≤ a) :
    (Real.pi / b) ^ (3 / 2 : ℝ) * (P.card - 2 * (P.card * (a * B))) ≤
      ∫ w, Real.exp (-b * ‖w‖ ^ 2) *
        ‖sphereFourier (Measure.count.restrict (P : Set UnitSphere)) w -
          sphereFourier (ENNReal.ofReal a • σ) w‖ ^ 2 := by
  have : IsFiniteMeasure (Measure.count.restrict (P : Set UnitSphere)) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal a • σ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  set ρ := Measure.count.restrict (P : Set UnitSphere)
  set τ := ENNReal.ofReal a • σ
  have h1 (w : E) : Real.exp (-b * ‖w‖ ^ 2) * ‖sphereFourier ρ w - sphereFourier τ w‖ ^ 2 =
      Real.exp (-b * ‖w‖ ^ 2) * (sphereFourier ρ w * conj (sphereFourier ρ w)).re +
        Real.exp (-b * ‖w‖ ^ 2) * (sphereFourier τ w * conj (sphereFourier τ w)).re -
        2 * (Real.exp (-b * ‖w‖ ^ 2) * (sphereFourier ρ w * conj (sphereFourier τ w)).re) := by
    rw [← normSq_eq_norm_sq, normSq_sub, mul_conj, mul_conj, ofReal_re, ofReal_re]
    ring
  obtain ⟨hρ, hρ'⟩ := gaussian_pairing_sphereFourier ρ ρ hb
  obtain ⟨hτ, hτ'⟩ := gaussian_pairing_sphereFourier τ τ hb
  obtain ⟨hρτ, hρτ'⟩ := gaussian_pairing_sphereFourier ρ τ hb
  simp_rw [h1]
  rw [integral_sub ?_ (hρτ.const_mul 2), integral_add hρ hτ, integral_const_mul, hρ', hτ',
    hρτ', mul_left_comm 2 (_ ^ _), ← mul_add, ← mul_sub]
  rotate_left
  · exact hρ.add hτ
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum (f : UnitSphere → ℝ) : ∫ x, f x ∂ρ = ∑ x ∈ P, f x := by
    rw [setIntegral_finset _ ?_]
    · simp
    · rw [← (P : Set UnitSphere).biUnion_of_singleton]
      exact integrableOn_finset_iUnion.mpr fun x _ ↦ integrableOn_singleton
        (hx := by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
  have h2 : (P.card : ℝ) ≤ ∫ x, ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂ρ ∂ρ := by
    simp_rw [hsum]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum (fun y _ ↦ (Real.exp_pos _).le) hx)
    simp
  have h3 : ∫ x, ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂τ ∂ρ ≤ P.card * (a * B) := by
    simp_rw [hsum]
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB x) ha
  have h4 : 0 ≤ ∫ x, ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂τ ∂τ := by positivity
  linarith

/-- There is a constant `C` such that, for `0 < b ≤ 1` and every point `x` of the sphere, the
integral of `exp (-‖x - y‖ ^ 2 / (4 b))` over the points `y` of the sphere is at most `C b`. -/
private lemma exists_integral_gaussian_sphere_le : ∃ C > 0, ∀ b, 0 < b → b ≤ 1 → ∀ x : UnitSphere,
    ∫ y, Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b)) ∂σ ≤ C * b := by
  refine ⟨Real.exp (1 / 8) * (8 * Real.pi) ^ (3 / 2 : ℝ), by positivity, fun b hb hb1 x ↦ ?_⟩
  have h1 : ∫⁻ z : E, ENNReal.ofReal (Real.exp (-‖(x : E) - z‖ ^ 2 / (8 * b))) =
      ENNReal.ofReal ((8 * Real.pi * b) ^ (3 / 2 : ℝ)) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / (8 * b))
      (by positivity)
    have hi : Integrable fun z : E ↦ Real.exp (-(1 / (8 * b)) * ‖z‖ ^ 2) :=
      .of_integral_ne_zero (by rw [h]; positivity)
    rw [lintegral_sub_left_eq_self (fun z : E ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / (8 * b)))),
      show 8 * Real.pi * b = Real.pi / (1 / (8 * b)) by field_simp]
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
    rw [← h, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr with z
    ring_nf
  have h2 (y : UnitSphere) : ENNReal.ofReal (√b * Real.exp (-1 / 8)) *
      ENNReal.ofReal (Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b))) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        ENNReal.ofReal (Real.exp (-‖(x : E) - r • (y : E)‖ ^ 2 / (8 * b))) := by
    calc
      _ = ∫⁻ r in Ioc 1 (1 + √b), ENNReal.ofReal
          (Real.exp (-1 / 8) * Real.exp (-‖(x : E) - y‖ ^ 2 / (4 * b))) := by
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      _ ≤ ∫⁻ r in Ioc 1 (1 + √b), ENNReal.ofReal (r ^ 2) *
          ENNReal.ofReal (Real.exp (-‖(x : E) - r • (y : E)‖ ^ 2 / (8 * b))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx : ‖(x : E)‖ = 1 := by simp
        have hy : ‖(y : E)‖ = 1 := by simp
        have h3 := norm_sub_sq_real (x : E) (y : E)
        have h4 := norm_sub_sq_real (x : E) (r • (y : E))
        rw [hx, hy] at h3
        rw [hx, norm_smul, hy, inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs] at h4
        have h5 : √b ≤ 1 := Real.sqrt_le_one.mpr hb1
        have h6 : (r - 1) ^ 2 ≤ b := by
          have := Real.sq_sqrt hb.le
          nlinarith [hr.1, hr.2, Real.sqrt_nonneg b]
        have h7 : ‖(x : E) - r • (y : E)‖ ^ 2 ≤ b + 2 * ‖(x : E) - y‖ ^ 2 := by
          nlinarith [sq_nonneg ‖(x : E) - y‖, hr.1, hr.2]
        calc
          _ ≤ Real.exp (-‖(x : E) - r • (y : E)‖ ^ 2 / (8 * b)) := by
            rw [Real.exp_le_exp, neg_div, neg_div, neg_div, ← neg_add, neg_le_neg_iff,
              div_le_iff₀ (by positivity)]
            calc
              _ ≤ _ := h7
              _ = _ := by field_simp; ring
          _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith [hr.1])
      _ ≤ _ := lintegral_mono_set fun r hr ↦ zero_lt_one.trans hr.1
  have h3 := lintegral_mono (μ := σ) h2
  rw [← lintegral_polar (f := fun z ↦ ENNReal.ofReal (Real.exp (-‖(x : E) - z‖ ^ 2 / (8 * b))))
    (by fun_prop), h1, lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  · have h4 : (8 * Real.pi * b) ^ (3 / 2 : ℝ) = (8 * Real.pi) ^ (3 / 2 : ℝ) * (b * √b) := by
      rw [Real.mul_rpow (by positivity) hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
    have h5 : Real.exp (1 / 8) * Real.exp (-1 / 8) = 1 := by
      rw [← Real.exp_add]
      norm_num
    refine le_of_mul_le_mul_left ?_ (show 0 < √b * Real.exp (-1 / 8) by positivity)
    rw [h4] at h3
    linear_combination h3 - (8 * Real.pi) ^ (3 / 2 : ℝ) * b * √b * h5
  · exact Integrable.of_bound (by fun_prop) 1 (.of_forall fun y ↦ norm_exp_neg_sq_div_le_one _ hb)
  · exact .of_forall fun _ ↦ (Real.exp_pos _).le

/-- There is a constant `c > 0` such that `c √n ≤ M ^ 2` whenever every cap has discrepancy at most
`M` for some `n`-point set `P`. -/
private lemma exists_mul_sqrt_card_le : ∃ c > 0, ∀ (P : Finset UnitSphere) (M : ℝ),
    (∀ v t, |(((P : Set UnitSphere) ∩ sphericalCap v t).ncard : ℝ) -
      normalizedArea (sphericalCap v t) * P.card| ≤ M) → c * √(P.card : ℝ) ≤ M ^ 2 := by
  obtain ⟨C, hC, hCb⟩ := exists_integral_gaussian_sphere_le
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  have hω : 0 < (σ).real univ := measureReal_univ_pos
  set ω := (σ).real univ with hω'
  let A := 2 * C / ω + 1
  have hA : 1 ≤ A := by simp only [A, le_add_iff_nonneg_left]; positivity
  refine ⟨√(2 * Real.pi * A) / (128 * A * ω), by positivity, fun P M hM ↦ ?_⟩
  obtain hP | hP := P.card.eq_zero_or_pos
  · simp [hP, sq_nonneg]
  have hn : (1 : ℝ) ≤ P.card := Nat.one_le_cast.mpr hP
  set n : ℝ := ↑P.card with hn'
  let b := 1 / (2 * A * n)
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h1 : IsFiniteMeasure (Measure.count.restrict (P : Set UnitSphere)) := ⟨by simp⟩
  have h2 : IsFiniteMeasure (ENNReal.ofReal (n / ω) • σ) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h3 := (le_integral_gaussian_sphereFourier_sub hb (hCb b hb hb1) P (a := n / ω)
    (by positivity)).trans (integral_gaussian_sphereFourier_sub_le ?_ (fun v t ↦ ?_) hb (M := M))
  · rw [← hω', ← hn'] at h3
    have h4 : (Real.pi / b) ^ (3 / 2 : ℝ) = Real.pi / b * (√(2 * Real.pi * A) * √n) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
      congr 2
      simp only [b]
      field_simp
    have h5 : n / 2 ≤ n - 2 * (n * (n / ω * (C * b))) := by
      have h : 2 * (n * (n / ω * (C * b))) = n / 2 * ((2 * C / ω) / A) := by
        simp only [b]
        field_simp
      have h' : 2 * C / ω / A ≤ 1 := by
        rw [div_le_one (by positivity)]
        simp [A]
      rw [h]
      nlinarith
    rw [h4] at h3
    have h6 := (mul_le_mul_of_nonneg_left h5 (by positivity)).trans h3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      √(2 * Real.pi * A) * √n =
          4 * A * b ^ 2 / Real.pi * (Real.pi / b * (√(2 * Real.pi * A) * √n) * (n / 2)) := by
        simp only [b]
        field_simp
        ring
      _ ≤ 4 * A * b ^ 2 / Real.pi * (32 * Real.pi * M ^ 2 / b ^ 2 * ω) := by gcongr
      _ = _ := by
        field_simp
        ring
  · rw [measureReal_restrict_apply_univ, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity), ← hω', div_mul_cancel₀ _ hω.ne', hn']
    simp [Measure.real]
  · rw [measureReal_restrict_apply (measurableSet_sphericalCap v t),
      measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
    convert hM v t using 3
    · rw [Measure.real, Measure.count_apply
        ((measurableSet_sphericalCap v t).inter P.measurableSet), inter_comm,
        ← (P.finite_toSet.inter_of_left _).cast_ncard_eq, ENat.toENNReal_coe,
        ENNReal.toReal_natCast]
    · rw [normalizedArea, ENNReal.toReal_div]
      change _ = (σ).real _ / ω * n
      ring

/--
**Erdős problem 988: cap discrepancy tends to infinity.** For every real $M$ there is $N$ such that
for every $n \ge N$ and every set $P$ of $n$ points on the unit sphere $S^2 \subseteq \mathbb{R}^3$
there is a closed spherical cap $C = \{x \in S^2 : \langle x, v \rangle \ge t\}$, with $v \in S^2$
and $t \in \mathbb{R}$, such that

$$\bigl\lvert\, |P \cap C| - \alpha(C)\, n \,\bigr\rvert > M,$$

where $\alpha$ is the surface measure on $S^2$ normalized so that $\alpha(S^2) = 1$. That is, the
minimal spherical cap discrepancy of $n$-point sets tends to infinity.

Source claims: Schmidt proved that the spherical cap discrepancy of $n$ points on the sphere tends
to infinity with $n$, in every dimension; erdosproblems.com/988 lists the problem as solved in the
affirmative (Roth had the analogue for the square).

Sources:
- T. F. Bloom, Erdős Problems, Problem #988, https://www.erdosproblems.com/988
- W. M. Schmidt, "Irregularities of distribution. IV", Invent. Math. (1969), 55-82
-/
public theorem capDiscrepancyTendsToInfinity_holds : capDiscrepancyTendsToInfinity := by
  intro M
  obtain ⟨c, hc, h⟩ := exists_mul_sqrt_card_le
  filter_upwards [eventually_gt_atTop ⌈(M ^ 2 / c) ^ 2⌉₊] with n hn P hP
  by_contra! H
  subst hP
  have h1 := h P M H
  have h2 : M ^ 2 / c < √(P.card : ℝ) := Real.lt_sqrt_of_sq_lt (Nat.lt_of_ceil_lt hn)
  rw [div_lt_iff₀ hc] at h2
  linarith

end MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted
