/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.SelbergSpectralGap
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import MathlibExt.NumberTheory.Kloosterman.CompleteEstimate

/-!
# Selberg's bound on the spectral-gap constant

This file proves `MathlibExt.NumberTheory.SelbergSpectralGap.selbergUpperBound_wanted`: Selberg's
congruence spectral-gap constant `MathlibExt.NumberTheory.SelbergSpectralGap.selbergConstant` is at
most `1/4`. Equivalently, in the smooth `L²` eigenfunction model of
`MathlibExt.NumberTheory.SelbergSpectralGap.IsEigenvalue`, no congruence subgroup of `SL(2, ℤ)` has
an eigenvalue `λ` with `0 < λ < 3/16`.

## Main results

* `MathlibExt.NumberTheory.SelbergSpectralGap.selbergUpperBound_wanted`: `selbergConstant ≤ 1/4`.

## Proof

Let `Γ` contain the principal congruence subgroup `Γ(N)` with `N ≥ 3`, and let `f` be an
eigenfunction with eigenvalue `λ = s (1 - s)`, where `3/4 < s < 1`.

1. Some Fourier coefficient `a_m(y)`, `m ≠ 0`, of `f` at the cusp `∞` is not identically zero:
   otherwise `f` depends only on `Im z`, and invariance under `!![1, 0; N, 1]` makes `f` constant.
   It solves `a_m'' = ((2πm/N)² - λ/y²) a_m`, and `∫_1^∞ |a_m(y)|² y⁻² dy < ∞`.
2. For a real component `u` of `a_m`, the function `W = u u' - (1 - s) u²/y` is nondecreasing.
   Square integrability forces `W ≤ 0`, and then `|u(y)| ≥ v y^(1-s)` for small `y`.
3. Let `u_Y = 1[0 ≤ x < N] 1[1/Y ≤ y ≤ 2/Y] e(mx/N)`. A partition of unity on `Γ(N) \ ℍ` built
   from translates of the standard fundamental domain unfolds the Poincaré series of `u_Y`. The
   Cauchy–Schwarz inequality then bounds `|∫ u_Y f̄|²` by a constant times the self-pairing
   `∑_{γ ∈ Γ(N)} ∫ ū_Y (u_Y ∘ γ)`.
4. Over the double cosets of `Γ(N)`, the self-pairing is `NY/2` plus Kloosterman sums times
   explicit integrals of size `O(Y/|c|)`. Weil's bound for Kloosterman sums
   (`MetaMathlibExt.Kloosterman.norm_complete`) and a divisor sum estimate bound it by
   `O(Y + Y^(3/2) (1 + log Y)²)`.
5. By step 2, `|∫ u_Y f̄| ≫ Y^s`. Since `2s > 3/2`, this contradicts step 4 for large `Y`.

## References

* Atle Selberg, *On the estimation of Fourier coefficients of modular forms*, Proceedings of
  Symposia in Pure Mathematics 8 (1965), 1–15.
-/

open MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ENNReal Topology ComplexConjugate Real

namespace MathlibExt.NumberTheory.SelbergSpectralGap

open CongruenceSubgroup (Gamma)

noncomputable section

/-- The point `x + y i` of the upper half plane (junk value `I` when `y ≤ 0`). -/
private def pt (x y : ℝ) : ℍ :=
  if h : 0 < y then ⟨(x : ℂ) + y * Complex.I, by simpa using h⟩ else UpperHalfPlane.I

/-- The additive character `e(t) = exp(2πit)`. -/
private def ee (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

/-- The translate `a • 𝒟` of the standard fundamental domain (repo version). -/
private def fdTr (a : SL(2, ℤ)) : Set ℍ := (fun z => a • z) '' fundamentalDomain

/-- The `m`-th Fourier coefficient at height `y` of an `N`-periodic function. -/
private def coeff (F : ℂ → ℂ) (N : ℕ) (m : ℤ) (y : ℝ) : ℂ :=
  (1 / (N : ℂ)) * ∫ x in (0 : ℝ)..N, F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N))

/-- The test function `1[0 ≤ x < N] 1[1/Y ≤ y ≤ 2/Y] e(m x / N)`. -/
private def testFn (N : ℕ) (m : ℤ) (Y : ℝ) (z : ℍ) : ℂ :=
  if 0 ≤ z.re ∧ z.re < N ∧ 1 / Y ≤ z.im ∧ z.im ≤ 2 / Y then ee (m * z.re / N) else 0


/-- The residues `d₀` of the double cosets of `Γ(N)` with lower-left entry `c`. -/
private def dcSet (N : ℕ) (c : ℤ) : Finset ℤ :=
  (Finset.Ico 0 ((N : ℤ) * |c|)).filter (fun d => d ≡ 1 [ZMOD N] ∧ Int.gcd c d = 1)

/-- Index set of the double cosets `Γ∞ \ Γ(N) / Γ∞` with `c ≠ 0`. -/
private def DCidx (N : ℕ) := {p : ℤ × ℤ // p.1 ≠ 0 ∧ (N : ℤ) ∣ p.1 ∧ p.2 ∈ dcSet N p.1}

open scoped Classical in
/-- A chosen element of `Γ(N)` with bottom row `(c, d)` (junk `1` if none exists). -/
private def gamDC (N : ℕ) (c d : ℤ) : SL(2, ℤ) :=
  if h : ∃ g : SL(2, ℤ), g ∈ Gamma N ∧ g 1 0 = c ∧ g 1 1 = d then Classical.choose h else 1

/-- Parametrization of `Γ(N)` (for `N ≥ 3`) by double cosets. -/
private def dcMap (N : ℕ) : ℤ ⊕ (DCidx N × ℤ × ℤ) → SL(2, ℤ)
  | .inl k => T ^ ((N : ℤ) * k)
  | .inr (p, k, l) => T ^ ((N : ℤ) * k) * gamDC N p.1.1 p.1.2 * T ^ ((N : ℤ) * l)

/-- The integral `J(c)` attached to the double cosets with lower-left entry `c`. -/
private def Jc (N : ℕ) (m : ℤ) (Y c : ℝ) : ℂ :=
  ∫ w : ℍ, (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ)) w.im *
    (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ))
      (w.im / (c ^ 2 * Complex.normSq (w : ℂ))) *
    ee (-(m * (w.re + w.re / (c ^ 2 * Complex.normSq (w : ℂ))) / N))

section

/-- The `SL(2, ℤ)` action on `ℍ` preserves the hyperbolic measure. -/
private theorem smul_mp (g : SL(2, ℤ)) : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul ((g : GL (Fin 2) ℝ)) volume

private lemma b0_vadd_eq (t : ℝ) (z : ℍ) :
    t +ᵥ z = Matrix.GeneralLinearGroup.upperRightHom t • z := by
  ext
  simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]

/-- Real translations preserve the hyperbolic measure. -/
private theorem vadd_mp (t : ℝ) : MeasurePreserving (fun z : ℍ => t +ᵥ z) volume volume := by
  have h : (fun z : ℍ => t +ᵥ z) = fun z => Matrix.GeneralLinearGroup.upperRightHom t • z :=
    funext (b0_vadd_eq t)
  rw [h]
  exact measurePreserving_smul _ volume

private theorem pt_coe {x y : ℝ} (hy : 0 < y) : ((pt x y : ℍ) : ℂ) = (x : ℂ) + y * Complex.I := by
  simp only [pt, hy, ↓reduceDIte]

private theorem pt_re {x y : ℝ} (hy : 0 < y) : (pt x y).re = x := by
  rw [← coe_re, pt_coe hy]
  simp

private theorem pt_im {x y : ℝ} (hy : 0 < y) : (pt x y).im = y := by
  rw [← coe_im, pt_coe hy]
  simp

private theorem pt_of (z : ℍ) : pt z.re z.im = z := by
  apply UpperHalfPlane.ext
  rw [pt_coe z.im_pos]
  exact re_add_im z

private lemma b0_coe_pt (p : ℝ × ℝ) : ((pt p.1 p.2 : ℍ) : ℂ) =
    if 0 < p.2 then (p.1 : ℂ) + p.2 * Complex.I else Complex.I := by
  split_ifs with h
  · exact pt_coe h
  · simp only [pt, h, ↓reduceDIte, coe_I]

private theorem measurable_pt : Measurable (fun p : ℝ × ℝ => pt p.1 p.2) := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have : (UpperHalfPlane.coe ∘ fun p : ℝ × ℝ => pt p.1 p.2) =
      fun p => if 0 < p.2 then (p.1 : ℂ) + p.2 * Complex.I else Complex.I :=
    funext b0_coe_pt
  rw [this]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

private lemma b0_preimage (s : Set ℍ) :
    (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) ⁻¹' (UpperHalfPlane.coe '' s) =
      (fun p : ℝ × ℝ => pt p.1 p.2) ⁻¹' s ∩ Set.univ ×ˢ Set.Ioi 0 := by
  ext p
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
    Set.mem_Ioi, true_and, Complex.measurableEquivRealProd_symm_apply]
  constructor
  · rintro ⟨z, hz, hzp⟩
    have h2 : 0 < p.2 := by
      have := z.im_pos
      rw [← coe_im, hzp] at this
      exact this
    refine ⟨?_, h2⟩
    have : pt p.1 p.2 = z := by
      apply UpperHalfPlane.ext
      rw [pt_coe h2, hzp]
      apply Complex.ext <;> simp
    rw [this]
    exact hz
  · rintro ⟨hs, h2⟩
    refine ⟨pt p.1 p.2, hs, ?_⟩
    rw [pt_coe h2]
    apply Complex.ext <;> simp

private lemma b0_dens (p : ℝ × ℝ) :
    (((1 / ‖(Complex.measurableEquivRealProd.symm p).im‖₊) ^ 2 : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal (1 / p.2 ^ 2) := by
  rw [Complex.measurableEquivRealProd_symm_apply, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
    div_pow, one_pow, sq_abs]

/-- The hyperbolic measure in coordinates. -/
private theorem pt_mp : MeasurePreserving (fun p : ℝ × ℝ => pt p.1 p.2)
    ((volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))).withDensity
      (fun p => ENNReal.ofReal (1 / p.2 ^ 2))) volume := by
  refine ⟨measurable_pt, ?_⟩
  ext s hs
  have key := (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod)
    |>.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ℝ≥0∞)) (UpperHalfPlane.coe '' s)
  rw [Measure.map_apply measurable_pt hs, withDensity_apply _ (measurable_pt hs),
    Measure.restrict_restrict (measurable_pt hs), volume_eq_lintegral, ← key, b0_preimage]
  simp only [b0_dens]

private lemma b0_measurable_dens :
    Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2)) := by
  fun_prop

private lemma b0_restrict_eq :
    (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
      (volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem lintegral_coord (g : ℍ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z = ∫⁻ x : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ), g (pt x y) * ENNReal.ofReal (1 / y ^ 2) := by
  have hG : Measurable (fun p : ℝ × ℝ => g (pt p.1 p.2) * ENNReal.ofReal (1 / p.2 ^ 2)) :=
    (hg.comp measurable_pt).mul b0_measurable_dens
  have h1 : ∫⁻ p, g (pt p.1 p.2) ∂((volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))).withDensity
      (fun p => ENNReal.ofReal (1 / p.2 ^ 2))) =
      ∫⁻ p, ENNReal.ofReal (1 / p.2 ^ 2) * g (pt p.1 p.2)
        ∂(volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    lintegral_withDensity_eq_lintegral_mul _ b0_measurable_dens (hg.comp measurable_pt)
  have h2 : ∫⁻ p, ENNReal.ofReal (1 / p.2 ^ 2) * g (pt p.1 p.2)
        ∂(volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) =
      ∫⁻ p, g (pt p.1 p.2) * ENNReal.ofReal (1 / p.2 ^ 2)
        ∂(volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    congr 1
    funext p
    exact mul_comm _ _
  rw [← pt_mp.lintegral_comp hg, h1, h2, b0_restrict_eq, lintegral_prod _ hG.aemeasurable]

private theorem integral_coord (g : ℍ → ℂ) (hg : Integrable g) :
    ∫ z, g z = ∫ x : ℝ, ∫ y in Set.Ioi (0 : ℝ), ((1 / y ^ 2 : ℝ) : ℂ) * g (pt x y) := by
  set μ := (volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))).withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2)) with hμ
  have hlt : ∀ᵐ p ∂(volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (1 / (p : ℝ × ℝ).2 ^ 2) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have h1 : ∫ p, g (pt p.1 p.2) ∂μ = ∫ z, g z := by
    have hm : Measure.map (fun p : ℝ × ℝ => pt p.1 p.2) μ = volume := pt_mp.map_eq
    have := integral_map (μ := μ) measurable_pt.aemeasurable (f := g)
      (by rw [hm]; exact hg.aestronglyMeasurable)
    rw [hm] at this
    exact this.symm
  have hF : (fun p : ℝ × ℝ => (ENNReal.ofReal (1 / p.2 ^ 2)).toReal • g (pt p.1 p.2)) =
      fun p => ((1 / p.2 ^ 2 : ℝ) : ℂ) * g (pt p.1 p.2) := by
    funext p
    rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have hint : Integrable (fun p : ℝ × ℝ => ((1 / p.2 ^ 2 : ℝ) : ℂ) * g (pt p.1 p.2))
      (volume.restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) := by
    rw [← hF]
    exact (integrable_withDensity_iff_integrable_smul' b0_measurable_dens hlt).mp
      ((pt_mp.integrable_comp hg.aestronglyMeasurable).mpr hg)
  rw [b0_restrict_eq] at hint
  rw [← h1, hμ, integral_withDensity_eq_integral_toReal_smul b0_measurable_dens hlt, hF,
    b0_restrict_eq, integral_prod _ hint]

end

section

/-- The action of `g` on `ℍ` as a measurable equivalence. -/
private def p1_equiv (g : SL(2, ℤ)) : ℍ ≃ᵐ ℍ where
  toEquiv := MulAction.toPerm g
  measurable_toFun := (smul_mp g).measurable
  measurable_invFun := (smul_mp g⁻¹).measurable

private lemma p1_emb (g : SL(2, ℤ)) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  (p1_equiv g).measurableEmbedding

private lemma p1_fdTr_mul (γ b : SL(2, ℤ)) :
    fdTr (γ * b) = (fun z => γ • z) '' fdTr b := by
  unfold fdTr
  rw [Set.image_image]
  simp only [mul_smul]

private theorem l2_translate {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ} (_hf : Continuous f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Γ → ∀ z, f (γ • z) = f z)
    (hL2 : IsL2Quotient Γ f) (a : SL(2, ℤ)) :
    ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞ := by
  obtain ⟨s, hcov, hfin⟩ := hL2
  obtain ⟨b, hb, γ, hγ, rfl⟩ := hcov a
  refine lt_of_le_of_lt ?_ hfin
  rw [p1_fdTr_mul, ← (smul_mp γ).setLIntegral_comp_emb (p1_emb γ)]
  simp only [hinv γ hγ]
  exact lintegral_mono_set (Set.subset_biUnion_of_mem (u := fun a => (fun z => a • z) ''
    fundamentalDomain) (Finset.mem_coe.2 hb))

end

section

private lemma p2_norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have : (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma p2_continuous_ee : Continuous ee := by
  unfold ee; fun_prop

private lemma p2_conj_ee (t : ℝ) : conj (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- A compact set containing the support of the test function. -/
private def p2_K (N : ℕ) (Y : ℝ) : Set ℍ :=
  (fun p : ℝ × ℝ => pt p.1 p.2) '' (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y))

private lemma p2_continuousOn_pt :
    ContinuousOn (fun p : ℝ × ℝ => pt p.1 p.2) {p | 0 < p.2} := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuousOn_iff]
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I)
    (by fun_prop) ?_
  intro p hp
  simp only [Function.comp_apply]
  exact pt_coe hp

private lemma p2_isCompact_K (N : ℕ) {Y : ℝ} (hY : 0 < Y) : IsCompact (p2_K N Y) := by
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  apply p2_continuousOn_pt.mono
  rintro p ⟨_, hp, _⟩
  exact lt_of_lt_of_le (by positivity) hp

private lemma p2_testFn_eq_zero (N : ℕ) (m : ℤ) (Y : ℝ) (z : ℍ) (hz : z ∉ p2_K N Y) :
    testFn N m Y z = 0 := by
  simp only [testFn, ite_eq_right_iff]
  rintro ⟨h1, h2, h3, h4⟩
  exact absurd ⟨(z.re, z.im), ⟨⟨h1, h2.le⟩, ⟨h3, h4⟩⟩, pt_of z⟩ hz

private lemma p2_measurable_testFn (N : ℕ) (m : ℤ) (Y : ℝ) : Measurable (testFn N m Y) := by
  unfold testFn
  have hre : Measurable (fun z : ℍ => z.re) := UpperHalfPlane.continuous_re.measurable
  have him : Measurable (fun z : ℍ => z.im) := UpperHalfPlane.continuous_im.measurable
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const hre).inter
      ((measurableSet_lt hre measurable_const).inter
        ((measurableSet_le measurable_const him).inter (measurableSet_le him measurable_const)))
  · exact (p2_continuous_ee.comp
      (by fun_prop : Continuous fun z : ℍ => (m : ℝ) * z.re / N)).measurable

private lemma p2_norm_testFn (N : ℕ) (m : ℤ) (Y : ℝ) (z : ℍ) : ‖testFn N m Y z‖ ≤ 1 := by
  unfold testFn
  split_ifs
  · rw [p2_norm_ee]
  · simp

private theorem testFn_props {N : ℕ} (_hN : 0 < N) (m : ℤ) {Y : ℝ} (hY : 0 < Y) :
    Measurable (testFn N m Y) ∧ (∀ z, ‖testFn N m Y z‖ ≤ 1) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∀ z ∉ K, testFn N m Y z = 0 :=
  ⟨p2_measurable_testFn N m Y, p2_norm_testFn N m Y,
    ⟨p2_K N Y, p2_isCompact_K N hY, p2_testFn_eq_zero N m Y⟩⟩

private lemma p2_continuous_f {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) : Continuous f := by
  have : f = F ∘ UpperHalfPlane.coe := funext hfF
  rw [this]
  exact hF.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)

private lemma p2_integrable {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) (N : ℕ) (m : ℤ) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun z => testFn N m Y z * conj (f z)) := by
  set K := p2_K N Y
  have hK : IsCompact K := p2_isCompact_K N hY
  have hfc := p2_continuous_f hF hfF
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  have hmeas : AEStronglyMeasurable (fun z => testFn N m Y z * conj (f z)) volume :=
    ((p2_measurable_testFn N m Y).mul
      (Complex.continuous_conj.comp hfc).measurable).aestronglyMeasurable
  have heq : (fun z => testFn N m Y z * conj (f z)) =
      K.indicator (fun z => testFn N m Y z * conj (f z)) := by
    funext z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, p2_testFn_eq_zero N m Y z hz, zero_mul]
  rw [heq, integrable_indicator_iff hK.measurableSet]
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine Integrable.of_bound hmeas.restrict C ?_
  rw [ae_restrict_iff' hK.measurableSet]
  refine Filter.Eventually.of_forall (fun z hz => ?_)
  calc ‖testFn N m Y z * conj (f z)‖ = ‖testFn N m Y z‖ * ‖f z‖ := by
        rw [norm_mul, Complex.norm_conj]
    _ ≤ 1 * C := mul_le_mul (p2_norm_testFn N m Y z) (hC z hz) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- The integrand in coordinates. -/
private def p2_h (F : ℂ → ℂ) (N : ℕ) (m : ℤ) (x y : ℝ) : ℂ :=
  ((1 / y ^ 2 : ℝ) : ℂ) * (ee (m * x / N) * conj (F ((x : ℂ) + y * Complex.I)))

private lemma p2_inner {f : ℍ → ℂ} {F : ℂ → ℂ} (hfF : ∀ z : ℍ, f z = F z) (N : ℕ) (m : ℤ)
    {Y : ℝ} (hY : 0 < Y) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), ((1 / y ^ 2 : ℝ) : ℂ) * (testFn N m Y (pt x y) * conj (f (pt x y))) =
      (Set.Ico 0 (N : ℝ)).indicator
        (fun x => ∫ y in Set.Ioc (1 / Y) (2 / Y), p2_h F N m x y) x := by
  have hpt : ∀ y, 0 < y →
      ((1 / y ^ 2 : ℝ) : ℂ) * (testFn N m Y (pt x y) * conj (f (pt x y))) =
        if (0 ≤ x ∧ x < N) ∧ (1 / Y ≤ y ∧ y ≤ 2 / Y) then p2_h F N m x y else 0 := by
    intro y hy
    rw [hfF, pt_coe hy]
    simp only [testFn, pt_re hy, pt_im hy]
    by_cases hc : (0 ≤ x ∧ x < N) ∧ (1 / Y ≤ y ∧ y ≤ 2 / Y)
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩]
      rfl
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨⟨h.1, h.2.1⟩, h.2.2⟩), zero_mul, mul_zero]
  by_cases hx : x ∈ Set.Ico 0 (N : ℝ)
  · rw [Set.indicator_of_mem hx]
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := (Set.Icc (1 / Y) (2 / Y)).indicator (p2_h F N m x)) (fun y hy => ?_)]
    · rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr ?_,
        integral_Icc_eq_integral_Ioc]
      intro y hy
      exact lt_of_lt_of_le (by positivity) hy.1
    · rw [hpt y hy]
      by_cases hy' : 1 / Y ≤ y ∧ y ≤ 2 / Y
      · rw [ite_eq_left ⟨hx, hy'⟩, Set.indicator_of_mem hy']
      · rw [ite_eq_right (fun h => hy' h.2), Set.indicator_of_notMem hy']
  · rw [Set.indicator_of_notMem hx]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ)) (fun y hy => ?_)]
    · simp
    · rw [hpt y hy, ite_eq_right (fun h => hx h.1)]

private lemma p2_swap {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im}) (N : ℕ) (m : ℤ)
    {Y : ℝ} (hY : 0 < Y) :
    ∫ x in Set.Ioc 0 (N : ℝ), ∫ y in Set.Ioc (1 / Y) (2 / Y), p2_h F N m x y =
      ∫ y in Set.Ioc (1 / Y) (2 / Y), ∫ x in Set.Ioc 0 (N : ℝ), p2_h F N m x y := by
  have hpos : ∀ p ∈ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y), 0 < p.2 :=
    fun p hp => lt_of_lt_of_le (by positivity) hp.2.1
  have hS : ContinuousOn (Function.uncurry (p2_h F N m))
      (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ((1 / p.2 ^ 2 : ℝ) : ℂ))
        (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y)) := by
      have h1' : ContinuousOn (fun p : ℝ × ℝ => (1 / p.2 ^ 2 : ℝ))
          (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y)) :=
        ContinuousOn.div (f := fun _ => (1 : ℝ)) (g := fun p : ℝ × ℝ => p.2 ^ 2)
          continuousOn_const (continuous_snd.pow 2).continuousOn
          (fun p hp => (pow_pos (hpos p hp) 2).ne')
      exact Complex.continuous_ofReal.comp_continuousOn h1'
    have h2 : Continuous (fun p : ℝ × ℝ => ee (m * p.1 / N)) :=
      p2_continuous_ee.comp (by fun_prop)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => conj (F ((p.1 : ℂ) + p.2 * Complex.I)))
        (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc (1 / Y) (2 / Y)) := by
      refine Complex.continuous_conj.comp_continuousOn (hF.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I).continuousOn ?_)
      intro p hp
      change 0 < ((p.1 : ℂ) + p.2 * Complex.I).im
      simpa using hpos p hp
    exact h1.mul (h2.continuousOn.mul h3)
  have hint : Integrable (Function.uncurry (p2_h F N m))
      ((volume.restrict (Set.Ioc 0 (N : ℝ))).prod (volume.restrict (Set.Ioc (1 / Y) (2 / Y)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hS.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact integral_integral_swap hint

private lemma p2_xint (F : ℂ → ℂ) {N : ℕ} (hN : 0 < N) (m : ℤ) (y : ℝ) :
    ∫ x in Set.Ioc 0 (N : ℝ), p2_h F N m x y =
      ((1 / y ^ 2 : ℝ) : ℂ) * ((N : ℂ) * conj (coeff F N m y)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [← intervalIntegral.integral_of_le h0]
  unfold p2_h
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have : ∀ x : ℝ, ee (m * x / N) * conj (F ((x : ℂ) + y * Complex.I)) =
      conj (F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N))) := by
    intro x
    rw [map_mul, p2_conj_ee, neg_neg, mul_comm]
  simp_rw [this]
  rw [intervalIntegral.integral_of_le h0, integral_conj, ← intervalIntegral.integral_of_le h0]
  unfold coeff
  rw [map_mul, map_div₀, map_one, Complex.conj_natCast, ← mul_assoc, mul_one_div_cancel hN',
    one_mul]

private theorem pairing_eq {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) {N : ℕ} (hN : 0 < N) (m : ℤ) {Y : ℝ} (hY : 0 < Y) :
    ∫ z, testFn N m Y z * conj (f z) =
      (N : ℂ) * ∫ y in (1 / Y)..(2 / Y), ((1 / y ^ 2 : ℝ) : ℂ) * conj (coeff F N m y) := by
  rw [integral_coord _ (p2_integrable hF hfF N m hY)]
  simp_rw [p2_inner hfF N m hY]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, p2_swap hF N m hY]
  have hYle : 1 / Y ≤ 2 / Y := by gcongr; norm_num
  rw [intervalIntegral.integral_of_le hYle, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
  rw [p2_xint F hN m y]
  ring

end

section

private lemma p3_isOpen : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma p3_mem (x y : ℝ) (hy : 0 < y) :
    (x : ℂ) + y * Complex.I ∈ {z : ℂ | 0 < z.im} := by
  simpa using hy

private lemma p3_ext_eventuallyEq {f : ℍ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℍ, f z = F z) (z : ℍ) :
    MathlibExt.NumberTheory.SelbergSpectralGap.ext f =ᶠ[𝓝 (z : ℂ)] F := by
  filter_upwards [p3_isOpen.mem_nhds z.im_pos] with w hw
  rw [MathlibExt.NumberTheory.SelbergSpectralGap.ext, dite_eq_left (show 0 < w.im from hw)]
  exact hF ⟨w, hw⟩

private lemma p3_partialRe_eq {f : ℍ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℍ, f z = F z) (z : ℍ) : partialRe f z = fderiv ℝ F z (1 : ℂ) := by
  rw [partialRe, (p3_ext_eventuallyEq hF z).fderiv_eq]

private lemma p3_partialIm_eq {f : ℍ → ℂ} {F : ℂ → ℂ}
    (hF : ∀ z : ℍ, f z = F z) (z : ℍ) : partialIm f z = fderiv ℝ F z Complex.I := by
  rw [partialIm, (p3_ext_eventuallyEq hF z).fderiv_eq]

private lemma p3_lap {f : ℍ → ℂ} {F : ℂ → ℂ} (hfF : ∀ z : ℍ, f z = F z) {lam : ℝ}
    (heig : ∀ z, hyperbolicLaplacian f z = lam * f z) {w : ℂ} (hw : 0 < w.im) :
    -((w.im : ℂ) ^ 2) * (fderiv ℝ (fun v => fderiv ℝ F v 1) w 1 +
      fderiv ℝ (fun v => fderiv ℝ F v Complex.I) w Complex.I) = lam * F w := by
  have h := heig ⟨w, hw⟩
  rw [hyperbolicLaplacian,
    p3_partialRe_eq (F := fun v => fderiv ℝ F v 1) (fun v => p3_partialRe_eq hfF v),
    p3_partialIm_eq (F := fun v => fderiv ℝ F v Complex.I) (fun v => p3_partialIm_eq hfF v),
    hfF] at h
  exact h

private lemma p3_per {f : ℍ → ℂ} {F : ℂ → ℂ} (hfF : ∀ z : ℍ, f z = F z) {N : ℕ}
    (hper : ∀ z : ℍ, f ((T ^ (N : ℤ)) • z) = f z) {w : ℂ} (hw : 0 < w.im) :
    F (w + N) = F w := by
  have h := hper ⟨w, hw⟩
  rw [hfF, hfF, ModularGroup.coe_T_zpow_smul_eq] at h
  simpa using h

private lemma p3_per_fderiv {F : ℂ → ℂ} {c : ℂ}
    (hper : ∀ w : ℂ, 0 < w.im → F (w + c) = F w) {w : ℂ} (hw : 0 < w.im) :
    fderiv ℝ F (w + c) = fderiv ℝ F w := by
  rw [← fderiv_comp_add_right]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [p3_isOpen.mem_nhds hw] with v hv
  exact hper v hv

private lemma p3_hasDerivAt_hor {K : ℂ → ℂ} {x y : ℝ}
    (hK : DifferentiableAt ℝ K ((x : ℂ) + y * Complex.I)) :
    HasDerivAt (fun t : ℝ => K ((t : ℂ) + y * Complex.I))
      (fderiv ℝ K ((x : ℂ) + y * Complex.I) 1) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + y * Complex.I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  exact hK.hasFDerivAt.comp_hasDerivAt x h1

private lemma p3_hasDerivAt_ver {K : ℂ → ℂ} {x y : ℝ}
    (hK : DifferentiableAt ℝ K ((x : ℂ) + y * Complex.I)) :
    HasDerivAt (fun t : ℝ => K ((x : ℂ) + t * Complex.I))
      (fderiv ℝ K ((x : ℂ) + y * Complex.I) Complex.I) y := by
  have h1 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
  exact hK.hasFDerivAt.comp_hasDerivAt y h1

private lemma p3_hasDerivAt_int {K : ℂ → ℂ} (hK : ContDiffOn ℝ 1 K {z : ℂ | 0 < z.im})
    {e : ℝ → ℂ} (he : Continuous e) (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => ∫ x in a..b, K ((x : ℂ) + y * Complex.I) * e x)
      (∫ x in a..b, fderiv ℝ K ((x : ℂ) + y * Complex.I) Complex.I * e x) y := by
  have hdiff : DifferentiableOn ℝ K {z : ℂ | 0 < z.im} := hK.differentiableOn one_ne_zero
  have hcont : ContinuousOn (fun w => fderiv ℝ K w Complex.I) {z : ℂ | 0 < z.im} :=
    (hK.continuousOn_fderiv_of_isOpen p3_isOpen le_rfl).clm_apply continuousOn_const
  have hline : ∀ y' : ℝ, Continuous (fun x : ℝ => (x : ℂ) + y' * Complex.I) := fun y' => by
    fun_prop
  set S : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ''
    (Set.uIcc a b ×ˢ Set.Icc (y / 2) (3 * y / 2)) with hSdef
  have hS : IsCompact S := (isCompact_uIcc.prod isCompact_Icc).image (by fun_prop)
  have hSU : S ⊆ {z : ℂ | 0 < z.im} := by
    rintro _ ⟨p, hp, rfl⟩
    exact p3_mem _ _ (by linarith [hp.2.1])
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hcont.mono hSU)
  have hball : ∀ y' ∈ Metric.ball y (y / 2), y / 2 ≤ y' ∧ y' ≤ 3 * y / 2 := by
    intro y' hy'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy'
    constructor <;> linarith [hy'.1, hy'.2]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (F := fun (y : ℝ) (x : ℝ) => K ((x : ℂ) + y * Complex.I) * e x)
    (F' := fun (y : ℝ) (x : ℝ) => fderiv ℝ K ((x : ℂ) + y * Complex.I) Complex.I * e x) (x₀ := y)
    (μ := volume) (a := a) (b := b)
    (bound := fun x => C * ‖e x‖) (Metric.ball_mem_nhds y (half_pos hy)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds hy] with y' hy'
    exact ((hdiff.continuousOn.comp_continuous (hline y') (fun x => p3_mem x y' hy')).mul
      he).aestronglyMeasurable
  · exact ((hdiff.continuousOn.comp_continuous (hline y) (fun x => p3_mem x y hy)).mul
      he).intervalIntegrable _ _
  · exact ((hcont.comp_continuous (hline y) (fun x => p3_mem x y hy)).mul
      he).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x hx y' hy' => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hC _ ⟨(x, y'), ⟨Set.uIoc_subset_uIcc hx, hball y' hy'⟩, rfl⟩) (norm_nonneg _)
  · exact (continuous_const.mul he.norm).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall (fun x _ y' hy' => ?_)
    have hy'0 : 0 < y' := by linarith [(hball y' hy').1]
    exact (p3_hasDerivAt_ver (hdiff.differentiableAt
      (p3_isOpen.mem_nhds (p3_mem x y' hy'0)))).mul_const (e x)

private lemma p3_ibp {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F {z : ℂ | 0 < z.im}) {N : ℕ}
    (hN : (N : ℝ) ≠ 0) (hperF : ∀ w : ℂ, 0 < w.im → F (w + N) = F w) (m : ℤ) {y : ℝ}
    (hy : 0 < y) :
    ∫ x in (0 : ℝ)..N, (fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1 *
        ee (-(m * x / N)) +
      (((2 * π * m / N) ^ 2 : ℝ) : ℂ) * (F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N)))) =
      0 := by
  set e : ℝ → ℂ := fun x => ee (-(m * x / N)) with he_def
  set b : ℂ := 2 * π * Complex.I * ((-(m / N) : ℝ) : ℂ) with hb_def
  have hder_e : ∀ x : ℝ, HasDerivAt e (e x * b) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -((m : ℝ) * x / N)) (-(m / N)) x := by
      have := (((hasDerivAt_id x).const_mul (m : ℝ)).div_const (N : ℝ)).fun_neg
      simpa using this
    exact (h1.ofReal_comp.const_mul (2 * π * Complex.I)).cexp
  have hb2 : b ^ 2 = -(((2 * π * m / N) ^ 2 : ℝ) : ℂ) := by
    rw [hb_def]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcont_e : Continuous e :=
    continuous_iff_continuousAt.2 fun x => (hder_e x).continuousAt
  have hF1 : ContDiffOn ℝ 1 F {z : ℂ | 0 < z.im} := hF.of_le (by norm_num)
  have hdF : ContDiffOn ℝ 1 (fderiv ℝ F) {z : ℂ | 0 < z.im} :=
    hF.fderiv_of_isOpen p3_isOpen (by norm_num)
  have hG1 : ContDiffOn ℝ 1 (fun w => fderiv ℝ F w 1) {z : ℂ | 0 < z.im} :=
    hdF.clm_apply contDiffOn_const
  have hFd : ∀ x : ℝ, DifferentiableAt ℝ F ((x : ℂ) + y * Complex.I) := fun x =>
    (hF1.differentiableOn one_ne_zero).differentiableAt (p3_isOpen.mem_nhds (p3_mem x y hy))
  have hG1d : ∀ x : ℝ, DifferentiableAt ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) :=
    fun x => (hG1.differentiableOn one_ne_zero).differentiableAt
      (p3_isOpen.mem_nhds (p3_mem x y hy))
  have hline : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I) := by fun_prop
  have hFc : Continuous (fun x : ℝ => F ((x : ℂ) + y * Complex.I)) :=
    hF1.continuousOn.comp_continuous hline (fun x => p3_mem x y hy)
  have hG1c : Continuous
      (fun x : ℝ => fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1) :=
    ((hG1.continuousOn_fderiv_of_isOpen p3_isOpen le_rfl).clm_apply
      continuousOn_const).comp_continuous hline (fun x => p3_mem x y hy)
  have hH : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => fderiv ℝ F ((x : ℂ) + y * Complex.I) 1 * e x -
        b * (F ((x : ℂ) + y * Complex.I) * e x))
      (fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1 * e x +
        (((2 * π * m / N) ^ 2 : ℝ) : ℂ) * (F ((x : ℂ) + y * Complex.I) * e x)) x := by
    intro x
    have h1 := p3_hasDerivAt_hor (hG1d x)
    have h2 := p3_hasDerivAt_hor (hFd x)
    have h3 := (h1.mul (hder_e x)).sub ((h2.mul (hder_e x)).const_mul b)
    convert h3 using 1
    linear_combination (F ((x : ℂ) + y * Complex.I) * e x) * hb2
  have hint : IntervalIntegrable
      (fun x : ℝ => fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1 * e x +
        (((2 * π * m / N) ^ 2 : ℝ) : ℂ) * (F ((x : ℂ) + y * Complex.I) * e x)) volume 0 N :=
    ((hG1c.mul hcont_e).add (continuous_const.mul (hFc.mul hcont_e))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH x) hint]
  have hpt : ((N : ℝ) : ℂ) + y * Complex.I = (((0 : ℝ) : ℂ) + y * Complex.I) + (N : ℂ) := by
    push_cast; ring
  have hy0 : 0 < (((0 : ℝ) : ℂ) + y * Complex.I).im := p3_mem 0 y hy
  have heN : e N = 1 := by
    simp only [he_def, ee]
    rw [mul_div_cancel_right₀ _ hN]
    have : (2 * π * Complex.I * ((-(m : ℝ) : ℝ) : ℂ)) = ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have he0 : e 0 = 1 := by simp [he_def, ee]
  rw [hpt, hperF _ hy0, p3_per_fderiv hperF hy0, heN, he0, sub_self]

private lemma p3_key {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) {N : ℕ} (hN : (N : ℝ) ≠ 0)
    (hperF : ∀ w : ℂ, 0 < w.im → F (w + N) = F w) {lam : ℝ}
    (heig : ∀ z, hyperbolicLaplacian f z = lam * f z) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..N, fderiv ℝ (fun w => fderiv ℝ F w Complex.I) ((x : ℂ) + y * Complex.I)
        Complex.I * ee (-(m * x / N)) =
      (((2 * π * m / N) ^ 2 - lam / y ^ 2 : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..N, F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N)) := by
  have hF1 : ContDiffOn ℝ 1 F {z : ℂ | 0 < z.im} := hF.of_le (by norm_num)
  have hdF : ContDiffOn ℝ 1 (fderiv ℝ F) {z : ℂ | 0 < z.im} :=
    hF.fderiv_of_isOpen p3_isOpen (by norm_num)
  have hG1 : ContDiffOn ℝ 1 (fun w => fderiv ℝ F w 1) {z : ℂ | 0 < z.im} :=
    hdF.clm_apply contDiffOn_const
  have hline : Continuous (fun x : ℝ => (x : ℂ) + y * Complex.I) := by fun_prop
  have he : Continuous (fun x : ℝ => ee (-(m * x / N))) := by
    unfold ee; fun_prop
  have hFc : Continuous (fun x : ℝ => F ((x : ℂ) + y * Complex.I)) :=
    hF1.continuousOn.comp_continuous hline (fun x => p3_mem x y hy)
  have hG1c : Continuous
      (fun x : ℝ => fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1) :=
    ((hG1.continuousOn_fderiv_of_isOpen p3_isOpen le_rfl).clm_apply
      continuousOn_const).comp_continuous hline (fun x => p3_mem x y hy)
  have hpt : ∀ x : ℝ, fderiv ℝ (fun w => fderiv ℝ F w Complex.I) ((x : ℂ) + y * Complex.I)
      Complex.I * ee (-(m * x / N)) =
      (((2 * π * m / N) ^ 2 - lam / y ^ 2 : ℝ) : ℂ) *
        (F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N))) -
      (fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1 * ee (-(m * x / N)) +
        (((2 * π * m / N) ^ 2 : ℝ) : ℂ) *
          (F ((x : ℂ) + y * Complex.I) * ee (-(m * x / N)))) := by
    intro x
    have hl := p3_lap hfF heig (w := (x : ℂ) + y * Complex.I) (p3_mem x y hy)
    have him : ((x : ℂ) + y * Complex.I).im = y := by simp
    rw [him] at hl
    have hy2 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hB : fderiv ℝ (fun w => fderiv ℝ F w Complex.I) ((x : ℂ) + y * Complex.I) Complex.I =
        -(lam / y ^ 2) * F ((x : ℂ) + y * Complex.I) -
          fderiv ℝ (fun w => fderiv ℝ F w 1) ((x : ℂ) + y * Complex.I) 1 := by
      field_simp
      linear_combination -hl
    rw [hB]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    p3_ibp hF hN hperF m hy, sub_zero]
  · exact (continuous_const.mul (hFc.mul he)).intervalIntegrable _ _
  · exact ((hG1c.mul he).add (continuous_const.mul (hFc.mul he))).intervalIntegrable _ _

private theorem coeff_ode {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) {N : ℕ} (hN : 0 < N)
    (hper : ∀ z : ℍ, f ((T ^ (N : ℤ)) • z) = f z) {lam : ℝ}
    (heig : ∀ z, hyperbolicLaplacian f z = lam * f z) (m : ℤ) :
    ∃ c1 : ℝ → ℂ, ∀ y : ℝ, 0 < y → HasDerivAt (coeff F N m) (c1 y) y ∧
      HasDerivAt c1 ((((2 * π * m / N) ^ 2 - lam / y ^ 2 : ℝ) : ℂ) * coeff F N m y) y := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hF1 : ContDiffOn ℝ 1 F {z : ℂ | 0 < z.im} := hF.of_le (by norm_num)
  have hdF : ContDiffOn ℝ 1 (fderiv ℝ F) {z : ℂ | 0 < z.im} :=
    hF.fderiv_of_isOpen p3_isOpen (by norm_num)
  have hGI : ContDiffOn ℝ 1 (fun w => fderiv ℝ F w Complex.I) {z : ℂ | 0 < z.im} :=
    hdF.clm_apply contDiffOn_const
  have he : Continuous (fun x : ℝ => ee (-(m * x / N))) := by
    unfold ee; fun_prop
  refine ⟨fun y => (1 / (N : ℂ)) * ∫ x in (0 : ℝ)..N,
    fderiv ℝ F ((x : ℂ) + y * Complex.I) Complex.I * ee (-(m * x / N)), fun y hy => ⟨?_, ?_⟩⟩
  · exact (p3_hasDerivAt_int hF1 he 0 N hy).const_mul (1 / (N : ℂ))
  · have h := (p3_hasDerivAt_int hGI he 0 N hy).const_mul (1 / (N : ℂ))
    convert h using 1
    rw [p3_key hF hfF hNr (fun w hw => p3_per hfF hper hw) heig m hy]
    simp only [coeff]
    ring

end

section

private lemma p4_coe_pt {x y : ℝ} (hy : 0 < y) : ((pt x y : ℍ) : ℂ) = x + y * Complex.I := by
  simp [pt, hy]

private lemma p4_cont {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im}) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => F (x + y * Complex.I)) :=
  hF.comp_continuous (by fun_prop) (fun x => by simp [hy])

private lemma p4_periodic {f : ℍ → ℂ} {F : ℂ → ℂ} (hfF : ∀ z : ℍ, f z = F z) {N : ℕ}
    (hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => F (x + y * Complex.I)) N := by
  intro x
  have hT : T ^ (N : ℤ) ∈ Gamma N := by
    have := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
    simpa using this
  have h1 := hinv _ hT (pt x y)
  rw [hfF, hfF, coe_T_zpow_smul_eq, p4_coe_pt hy] at h1
  simp only
  convert h1 using 2
  push_cast; ring

private lemma p4_fourier_const {φ : ℝ → ℂ} {N : ℕ} (hN : 0 < N) (hc : Continuous φ)
    (hp : Function.Periodic φ N)
    (h0 : ∀ m : ℤ, m ≠ 0 → ∫ x in (0 : ℝ)..N, φ x * ee (-(m * x / N)) = 0) (x : ℝ) :
    φ x = (1 / (N : ℂ)) * ∫ x in (0 : ℝ)..N, φ x * ee (-(((0 : ℤ) : ℝ) * x / N)) := by
  have : Fact (0 < (N : ℝ)) := ⟨by exact_mod_cast hN⟩
  let G : C(AddCircle (N : ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have hG : ∀ x : ℝ, G x = φ x := fun x => hp.lift_coe x
  have hcoef : ∀ n : ℤ, fourierCoeff G n =
      (1 / (N : ℂ)) * ∫ x in (0 : ℝ)..N, φ x * ee (-(n * x / N)) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral _ n 0, zero_add, Complex.real_smul]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [smul_eq_mul, fourier_coe_apply, hG, ee]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hsum := hasSum_fourier_series_L2 (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G)
  simp only [fourierCoeff_toLp] at hsum
  have hsingle : HasSum (fun i => fourierCoeff G i • fourierLp 2 i)
      (fourierCoeff G 0 • (fourierLp 2 0 : Lp ℂ 2 (@AddCircle.haarAddCircle (N : ℝ) _))) :=
    hasSum_single 0 (fun i hi => by rw [hcoef i, h0 i hi, mul_zero, zero_smul])
  have heq := hsum.unique hsingle
  rw [fourierLp, ← map_smul] at heq
  have hG' := ContinuousMap.toLp_injective AddCircle.haarAddCircle heq
  have hx := congrArg (fun g : C(AddCircle (N : ℝ), ℂ) => g (x : AddCircle (N : ℝ))) hG'
  simp only [ContinuousMap.smul_apply, fourier_zero, smul_eq_mul, mul_one, hG] at hx
  rw [hx, hcoef 0]

private lemma p4_key {f : ℍ → ℂ} {N : ℕ} (hN : 0 < N)
    (hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z) {g : ℝ → ℂ} (hfg : ∀ z : ℍ, f z = g z.im)
    {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hyt : t * ((N : ℝ) ^ 2 * y) ≤ 1) : g t = g y := by
  let γ : SL(2, ℤ) := ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hγ : γ ∈ Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [γ]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set s : ℝ := Real.sqrt (y / t - (N : ℝ) ^ 2 * y ^ 2) with hs
  have hrad : 0 ≤ y / t - (N : ℝ) ^ 2 * y ^ 2 := by
    rw [sub_nonneg, le_div_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right hyt hy.le]
  have hs2 : s ^ 2 = y / t - (N : ℝ) ^ 2 * y ^ 2 := Real.sq_sqrt hrad
  set x : ℝ := (s - 1) / N with hx
  have hNx : (N : ℝ) * x + 1 = s := by rw [hx]; field_simp; ring
  have hpt : (pt x y).im = y := by
    rw [← UpperHalfPlane.coe_im, p4_coe_pt hy]; simp
  have him : (γ • pt x y).im = t := by
    rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hpt, p4_coe_pt hy]
    have hden : Complex.normSq (((γ 1 0 : ℤ) : ℂ) * ((x : ℂ) + y * Complex.I) +
        ((γ 1 1 : ℤ) : ℂ)) = y / t := by
      have e : Complex.normSq (((γ 1 0 : ℤ) : ℂ) * ((x : ℂ) + y * Complex.I) +
          ((γ 1 1 : ℤ) : ℂ)) =
          ((N : ℝ) * x + 1) * ((N : ℝ) * x + 1) + (N : ℝ) * y * ((N : ℝ) * y) := by
        simp [γ, Complex.normSq_apply]
      rw [e, hNx, ← sq, hs2]
      ring
    rw [hden]; field_simp
  calc g t = g (γ • pt x y).im := by rw [him]
    _ = f (γ • pt x y) := (hfg _).symm
    _ = f (pt x y) := hinv γ hγ _
    _ = g (pt x y).im := hfg _
    _ = g y := by rw [hpt]

private theorem exists_nonzero_mode {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) {N : ℕ} (hN : 0 < N)
    (hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z) {lam : ℝ} (hlam : lam ≠ 0)
    (heig : ∀ z, hyperbolicLaplacian f z = lam * f z) (hf0 : f ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ y : ℝ, 0 < y ∧ coeff F N m y ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℂ := fun y => coeff F N 0 y with hg
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfg : ∀ z : ℍ, f z = g z.im := by
    intro z
    have hy := z.im_pos
    have h0 : ∀ m : ℤ, m ≠ 0 →
        ∫ x in (0 : ℝ)..N, F (x + z.im * Complex.I) * ee (-(m * x / N)) = 0 := by
      intro m hm
      have h := hcon m hm z.im hy
      unfold coeff at h
      rcases mul_eq_zero.mp h with h | h
      · simp [hNC] at h
      · exact h
    have := p4_fourier_const hN (p4_cont hF hy) (p4_periodic hfF hinv hy) h0 z.re
    rw [hfF z]
    conv_lhs => rw [← Complex.re_add_im (z : ℂ)]
    exact this
  have hconst : ∀ z : ℍ, f z = g 1 := by
    intro z
    have hpos : (0 : ℝ) < (N : ℝ) ^ 2 * max z.im 1 := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    set y₀ : ℝ := 1 / ((N : ℝ) ^ 2 * max z.im 1) with hy₀
    have hy₀pos : 0 < y₀ := by positivity
    have hNy : (N : ℝ) ^ 2 * y₀ = 1 / max z.im 1 := by
      rw [hy₀]; field_simp
    have hm : 0 < max z.im 1 := lt_max_of_lt_right one_pos
    have h1 : g z.im = g y₀ := p4_key hN hinv hfg hy₀pos z.im_pos (by
      rw [hNy, mul_one_div, div_le_one hm]; exact le_max_left _ _)
    have h2 : g 1 = g y₀ := p4_key hN hinv hfg hy₀pos one_pos (by
      rw [hNy, one_mul, div_le_one hm]; exact le_max_right _ _)
    rw [hfg, h1, h2]
  have hf_eq : f = fun _ => g 1 := funext hconst
  have h := heig UpperHalfPlane.I
  rw [hf_eq, hyperbolicLaplacian_const] at h
  have hc : g 1 = 0 := by
    rcases mul_eq_zero.mp h.symm with h | h
    · exact absurd (by exact_mod_cast h) hlam
    · exact h
  exact hf0 (by rw [hf_eq, hc]; rfl)

end

section

private lemma p5_cont {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) : Continuous f := by
  have : f = F ∘ ((↑) : ℍ → ℂ) := funext hfF
  rw [this]
  exact hF.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

private lemma p5_norm_ee (t : ℝ) : ‖ee t‖ₑ = 1 := by
  have : ee t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
    unfold ee; push_cast; ring_nf
  rw [this, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]

/-- The region `0 < x ≤ N`, `y > 1`. -/
private def p5_R (N : ℕ) : Set ℍ := {z | 0 < z.re ∧ z.re ≤ N ∧ 1 < z.im}

private lemma p5_measurableSet_R (N : ℕ) : MeasurableSet (p5_R N) := by
  have hre : Measurable (fun z : ℍ => z.re) :=
    (Complex.continuous_re.comp UpperHalfPlane.continuous_coe).measurable
  have him : Measurable (fun z : ℍ => z.im) :=
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
  change MeasurableSet ({z : ℍ | 0 < z.re} ∩ ({z : ℍ | z.re ≤ N} ∩ {z : ℍ | 1 < z.im}))
  exact (measurableSet_lt measurable_const hre).inter
    ((measurableSet_le hre measurable_const).inter (measurableSet_lt measurable_const him))

private lemma p5_cover (N : ℕ) : p5_R N ⊆ ⋃ k : Fin (N + 1), fdTr (T ^ ((k : ℕ) : ℤ)) := by
  intro z hz
  obtain ⟨h0, hN, h1⟩ := hz
  set k : ℤ := round z.re with hk
  have hab := abs_le.1 (abs_sub_round z.re)
  rw [← hk] at hab
  have hk0 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by linarith [hab.2]
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have hkN : k < N + 1 := by
    have : (k : ℝ) < N + 1 := by linarith [hab.1]
    exact_mod_cast this
  have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
  refine Set.mem_iUnion.2 ⟨⟨k.toNat, by omega⟩, ?_⟩
  refine ⟨T ^ (-k) • z, ⟨?_, ?_⟩, ?_⟩
  · rw [re_T_zpow_smul, abs_le]
    push_cast
    constructor <;> linarith [hab.1, hab.2]
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : ((T ^ (-k) • z : ℍ) : ℂ).im = (T ^ (-k) • z).im := rfl
    rw [this, im_T_zpow_smul, abs_of_pos (lt_trans one_pos h1)]
    exact h1.le
  · simp only [hkn]
    rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma p5_region_fin {f : ℍ → ℂ} (N : ℕ)
    (hL2 : ∀ a : SL(2, ℤ), ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞) :
    ∫⁻ z, (p5_R N).indicator (fun z => ‖f z‖ₑ ^ 2) z < ∞ := by
  rw [lintegral_indicator (p5_measurableSet_R N)]
  calc ∫⁻ z in p5_R N, ‖f z‖ₑ ^ 2
      ≤ ∫⁻ z in ⋃ k : Fin (N + 1), fdTr (T ^ ((k : ℕ) : ℤ)), ‖f z‖ₑ ^ 2 :=
        lintegral_mono_set (p5_cover N)
    _ ≤ ∑' k : Fin (N + 1), ∫⁻ z in fdTr (T ^ ((k : ℕ) : ℤ)), ‖f z‖ₑ ^ 2 :=
        lintegral_iUnion_le _ _
    _ = ∑ k : Fin (N + 1), ∫⁻ z in fdTr (T ^ ((k : ℕ) : ℤ)), ‖f z‖ₑ ^ 2 := tsum_fintype _
    _ < ∞ := ENNReal.sum_lt_top.2 fun k _ => hL2 _

private lemma p5_meas_H {f : ℍ → ℂ} (hfc : Continuous f) :
    Measurable (fun p : ℝ × ℝ => ‖f (pt p.1 p.2)‖ₑ ^ 2 * ENNReal.ofReal (1 / p.2 ^ 2)) := by
  have h1 : Measurable (fun p : ℝ × ℝ => f (pt p.1 p.2)) := hfc.measurable.comp measurable_pt
  exact (h1.eNorm.pow_const 2).mul ((measurable_snd.pow_const 2).const_div 1).ennreal_ofReal

private lemma p5_coord {f : ℍ → ℂ} (hfc : Continuous f) (N : ℕ) :
    ∫⁻ z, (p5_R N).indicator (fun z => ‖f z‖ₑ ^ 2) z =
      ∫⁻ x in Set.Ioc (0 : ℝ) N, ∫⁻ y in Set.Ioi (1 : ℝ),
        ‖f (pt x y)‖ₑ ^ 2 * ENNReal.ofReal (1 / y ^ 2) := by
  rw [lintegral_coord _ ((hfc.measurable.eNorm.pow_const 2).indicator (p5_measurableSet_R N)),
    ← lintegral_indicator measurableSet_Ioc]
  congr 1
  ext x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) N
  · rw [Set.indicator_of_mem hx]
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Ioi (1 : ℝ)).indicator
        (fun y => ‖f (pt x y)‖ₑ ^ 2 * ENNReal.ofReal (1 / y ^ 2))) ?_]
    · rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.2 (Set.Ioi_subset_Ioi zero_le_one)]
    · intro y hy
      have hy : (0 : ℝ) < y := hy
      dsimp only
      by_cases hy1 : 1 < y
      · rw [Set.indicator_of_mem (show y ∈ Set.Ioi (1 : ℝ) from hy1), Set.indicator_of_mem]
        exact ⟨by rw [pt_re hy]; exact hx.1, by rw [pt_re hy]; exact hx.2,
          by rw [pt_im hy]; exact hy1⟩
      · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi (1 : ℝ) from hy1),
          Set.indicator_of_notMem, zero_mul]
        rintro ⟨-, -, h⟩
        rw [pt_im hy] at h
        exact hy1 h
  · rw [Set.indicator_of_notMem hx]
    refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) ?_).trans lintegral_zero
    intro y hy
    have hy : (0 : ℝ) < y := hy
    dsimp only
    rw [Set.indicator_of_notMem, zero_mul]
    rintro ⟨h1, h2, -⟩
    rw [pt_re hy] at h1 h2
    exact hx ⟨h1, h2⟩

private lemma p5_sq_lintegral_le {s : Set ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x in s, φ x) ^ 2 ≤ volume s * ∫⁻ x in s, φ x ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := φ) aemeasurable_const hφ.aemeasurable
  simp only [Pi.mul_apply, one_mul, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.rpow_two, one_pow] at h
  calc (∫⁻ x in s, φ x) ^ 2
      ≤ (volume s ^ (1 / 2 : ℝ) * (∫⁻ x in s, φ x ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = volume s * ∫⁻ x in s, φ x ^ 2 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num

private lemma p5_cont_ee (N : ℕ) (m : ℤ) : Continuous (fun x : ℝ => ee (-(m * x / N))) := by
  unfold ee
  fun_prop

private lemma p5_coeff_eq {f : ℍ → ℂ} {F : ℂ → ℂ} (hfF : ∀ z : ℍ, f z = F z) (N : ℕ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) : coeff F N m y =
      (1 / (N : ℂ)) * ∫ x in Set.Ioc (0 : ℝ) N, f (pt x y) * ee (-(m * x / N)) := by
  unfold coeff
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  simp_rw [hfF, pt_coe hy]

private lemma p5_pointwise {f : ℍ → ℂ} {F : ℂ → ℂ} (hfc : Continuous f)
    (hfF : ∀ z : ℍ, f z = F z) (N : ℕ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖coeff F N m y‖ₑ ^ 2 ≤ (‖(1 / (N : ℂ))‖ₑ ^ 2 * volume (Set.Ioc (0 : ℝ) N)) *
      ∫⁻ x in Set.Ioc (0 : ℝ) N, ‖f (pt x y)‖ₑ ^ 2 := by
  have h1 : ‖coeff F N m y‖ₑ ≤ ‖(1 / (N : ℂ))‖ₑ * ∫⁻ x in Set.Ioc (0 : ℝ) N, ‖f (pt x y)‖ₑ := by
    rw [p5_coeff_eq hfF N m hy, eNorm_mul]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1
    ext x
    rw [eNorm_mul, p5_norm_ee, mul_one]
  have hφ : Measurable (fun x : ℝ => ‖f (pt x y)‖ₑ) :=
    (hfc.measurable.comp (measurable_pt.comp (measurable_id.prodMk measurable_const))).eNorm
  calc ‖coeff F N m y‖ₑ ^ 2
      ≤ (‖(1 / (N : ℂ))‖ₑ * ∫⁻ x in Set.Ioc (0 : ℝ) N, ‖f (pt x y)‖ₑ) ^ 2 := by gcongr
    _ = ‖(1 / (N : ℂ))‖ₑ ^ 2 * (∫⁻ x in Set.Ioc (0 : ℝ) N, ‖f (pt x y)‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ ‖(1 / (N : ℂ))‖ₑ ^ 2 *
          (volume (Set.Ioc (0 : ℝ) N) * ∫⁻ x in Set.Ioc (0 : ℝ) N, ‖f (pt x y)‖ₑ ^ 2) := by
        gcongr
        exact p5_sq_lintegral_le hφ
    _ = _ := (mul_assoc _ _ _).symm

private lemma p5_meas {f : ℍ → ℂ} {F : ℂ → ℂ} (hfc : Continuous f)
    (hfF : ∀ z : ℍ, f z = F z) (N : ℕ) (m : ℤ) :
    AEStronglyMeasurable (fun y : ℝ => ‖coeff F N m y‖ ^ 2 / y ^ 2)
      (volume.restrict (Set.Ioi 1)) := by
  set G : ℝ → ℝ → ℂ := fun y x => f (pt x y) * ee (-(m * x / N)) with hG
  have hGm : StronglyMeasurable (Function.uncurry G) := by
    apply Measurable.stronglyMeasurable
    exact (hfc.measurable.comp (measurable_pt.comp (measurable_snd.prodMk measurable_fst))).mul
      ((p5_cont_ee N m).measurable.comp measurable_snd)
  have hcm : StronglyMeasurable (fun y => ∫ x in Set.Ioc (0 : ℝ) N, G y x) :=
    hGm.integral_prod_right
  have hmeas : StronglyMeasurable
      (fun y : ℝ => ‖(1 / (N : ℂ)) * ∫ x in Set.Ioc (0 : ℝ) N, G y x‖ ^ 2 / y ^ 2) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_const.mul hcm.measurable).norm.pow_const 2).div
      (measurable_id.pow_const 2)
  refine hmeas.aestronglyMeasurable.congr ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
  have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
  simp only [hG, p5_coeff_eq hfF N m hy0]

private theorem coeff_L2 {f : ℍ → ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 < z.im})
    (hfF : ∀ z : ℍ, f z = F z) {N : ℕ} (hN : 0 < N)
    (hL2 : ∀ a : SL(2, ℤ), ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞) (m : ℤ) :
    IntegrableOn (fun y : ℝ => ‖coeff F N m y‖ ^ 2 / y ^ 2) (Set.Ioi 1) := by
  have _hN := hN
  have hfc := p5_cont hF hfF
  refine ⟨p5_meas hfc hfF N m, ?_⟩
  set C : ℝ≥0∞ := ‖(1 / (N : ℂ))‖ₑ ^ 2 * volume (Set.Ioc (0 : ℝ) N) with hC
  have hCfin : C ≠ ∞ := by
    rw [hC, Real.volume_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) ENNReal.ofReal_ne_top
  have hfin := p5_region_fin N hL2
  rw [p5_coord hfc N,
    lintegral_lintegral_swap (p5_meas_H hfc).aemeasurable] at hfin
  change ∫⁻ y in Set.Ioi 1, ‖‖coeff F N m y‖ ^ 2 / y ^ 2‖ₑ < ∞
  calc ∫⁻ y in Set.Ioi 1, ‖‖coeff F N m y‖ ^ 2 / y ^ 2‖ₑ
      ≤ ∫⁻ y in Set.Ioi 1, C * ∫⁻ x in Set.Ioc (0 : ℝ) N,
          ‖f (pt x y)‖ₑ ^ 2 * ENNReal.ofReal (1 / y ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
        have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          Real.eNorm_eq_ofReal (by positivity), div_eq_mul_one_div,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
        exact mul_le_mul_left (p5_pointwise hfc hfF N m hy0) _
    _ = C * ∫⁻ y in Set.Ioi 1, ∫⁻ x in Set.Ioc (0 : ℝ) N,
          ‖f (pt x y)‖ₑ ^ 2 * ENNReal.ofReal (1 / y ^ 2) := lintegral_const_mul' _ _ hCfin
    _ < ∞ := ENNReal.mul_lt_top hCfin.lt_top hfin

end

section

private lemma p6_mono {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) h0

private lemma p6_smono {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) h0

/-- The derivative of the Wronskian-type quantity `W = u u' - (1 - s) u² / y`. -/
private lemma p6_hasDerivAt_W {u u' : ℝ → ℝ} {a s : ℝ}
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => u y * u' y - (1 - s) * u y ^ 2 / y)
      ((u' y - (1 - s) * u y / y) ^ 2 + a ^ 2 * u y ^ 2) y := by
  have h1 := (hu y hy).mul (hu' y hy)
  have h2 := (((hu y hy).pow 2).const_mul (1 - s)).div (hasDerivAt_id y) hy.ne'
  convert h1.sub h2 using 1
  · funext z
    simp [Pi.mul_apply, Pi.pow_apply]
  · simp only [id, Pi.pow_apply]
    norm_num
    field_simp
    ring

private lemma p6_W_mono {u u' : ℝ → ℝ} {a s : ℝ}
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y) :
    MonotoneOn (fun y => u y * u' y - (1 - s) * u y ^ 2 / y) (Set.Ioi 0) :=
  p6_mono (convex_Ioi 0) (fun y hy => p6_hasDerivAt_W hu hu' hy) (fun _ _ => by positivity)

private lemma p6_W_nonpos {u u' : ℝ → ℝ} {a s : ℝ} (hs : s < 1)
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y)
    (hL2 : IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi 1))
    {y₁ : ℝ} (hy₁ : 0 < y₁) :
    u y₁ * u' y₁ - (1 - s) * u y₁ ^ 2 / y₁ ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set c := u y₁ * u' y₁ - (1 - s) * u y₁ ^ 2 / y₁ with hc
  have hmono := p6_W_mono hu hu'
  set Y := max y₁ 1 with hY
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hYy : y₁ ≤ Y := le_max_left _ _
  have huu : ∀ y, Y ≤ y → c ≤ u y * u' y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hW := hmono (Set.mem_Ioi.2 hy₁) (Set.mem_Ioi.2 hy0) (hYy.trans hy)
    have : 0 ≤ (1 - s) * u y ^ 2 / y :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hy0.le
    simp only at hW
    linarith
  have hh : MonotoneOn (fun y => u y ^ 2 - 2 * c * y) (Set.Ici Y) := by
    apply p6_mono (f' := fun y => 2 * (u y * u' y) - 2 * c) (convex_Ici Y)
    · intro y hy
      have hy0 : 0 < y := by linarith [Set.mem_Ici.1 hy]
      have := ((hu y hy0).pow 2).sub ((hasDerivAt_id y).const_mul (2 * c))
      convert this using 1
      · funext z; simp
      · norm_num
        ring
    · intro y hy
      rw [interior_Ici] at hy
      have := huu y (le_of_lt hy)
      linarith
  have hlow : ∀ y, 2 * Y ≤ y → c / y ≤ u y ^ 2 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have h1 := hh (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith)) (by linarith : Y ≤ y)
    simp only at h1
    have h2 : c * y ≤ u y ^ 2 := by
      nlinarith [sq_nonneg (u Y), mul_nonneg hpos.le (sub_nonneg.2 hy)]
    rw [div_le_div_iff₀ hy0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hy0.le]
  have hint : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioi (2 * Y)) := by
    have hL2' : IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi (2 * Y)) :=
      hL2.mono_set (Set.Ioi_subset_Ioi (by linarith))
    refine Integrable.mono (hL2'.const_mul c⁻¹) ?_ ?_
    · exact (measurable_id.pow_const _).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
      intro y hy
      have hy' : 2 * Y < y := hy
      have hy0 : 0 < y := by linarith
      rw [Real.rpow_neg_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy0),
        abs_of_nonneg (by positivity)]
      calc y⁻¹ = c⁻¹ * (c / y) := by field_simp
        _ ≤ c⁻¹ * (u y ^ 2 / y ^ 2) :=
          mul_le_mul_of_nonneg_left (hlow y hy'.le) (inv_nonneg.2 hpos.le)
  have := (integrableOn_Ioi_rpow_iff (by linarith : (0 : ℝ) < 2 * Y)).1 hint
  linarith

private lemma p6_W_neg {u u' : ℝ → ℝ} {a s : ℝ} (ha : a ≠ 0) (hs : s < 1)
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y)
    (hL2 : IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi 1))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hne : u y₀ ≠ 0) :
    u y₀ * u' y₀ - (1 - s) * u y₀ ^ 2 / y₀ < 0 := by
  have hcont : ContinuousAt u y₀ := (hu y₀ hy₀).continuousAt
  obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hne)
  have hsm : StrictMonoOn (fun y => u y * u' y - (1 - s) * u y ^ 2 / y)
      (Set.Icc y₀ (y₀ + δ / 2)) := by
    apply p6_smono (convex_Icc _ _)
    · intro y hy
      exact p6_hasDerivAt_W hu hu' (by linarith [hy.1])
    · intro y hy
      rw [interior_Icc] at hy
      have hy' : u y ≠ 0 := hδu (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
      have : 0 < a ^ 2 * u y ^ 2 := by positivity
      have := sq_nonneg (u' y - (1 - s) * u y / y)
      linarith
  have h1 := hsm (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    (by linarith)
  have h2 := p6_W_nonpos hs hu hu' hL2 (y₁ := y₀ + δ / 2) (by linarith)
  simp only at h1
  linarith

private lemma p6_pos {u u' : ℝ → ℝ} {a s : ℝ} (ha : a ≠ 0) (hs : s < 1)
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y)
    (hL2 : IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi 1))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hpos : 0 < u y₀) :
    ∃ v : ℝ, 0 < v ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ → v * y ^ (1 - s) ≤ u y := by
  have hmono := p6_W_mono hu hu'
  have hW0 := p6_W_neg ha hs hu hu' hL2 hy₀ hpos.ne'
  have hWneg : ∀ y, 0 < y → y ≤ y₀ → u y * u' y - (1 - s) * u y ^ 2 / y < 0 :=
    fun y hy hyy => lt_of_le_of_lt (hmono (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hy₀) hyy) hW0
  have hupos : ∀ y, 0 < y → y ≤ y₀ → 0 < u y := by
    intro y hy hyy
    by_contra hneg
    rw [not_lt] at hneg
    have hcont : ContinuousOn u (Set.Icc y y₀) := fun z hz =>
      (hu z (by linarith [hz.1])).continuousAt.continuousWithinAt
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hyy hcont ⟨hneg, hpos.le⟩
    have := hWneg z (by linarith [hz.1]) hz.2
    rw [hz0] at this
    simp at this
  have hg : AntitoneOn (fun y => u y * y ^ (s - 1)) (Set.Ioc 0 y₀) := by
    have : MonotoneOn (fun y => -(u y * y ^ (s - 1))) (Set.Ioc 0 y₀) := by
      apply p6_mono (f' := fun y => -(y ^ (s - 1) * (u' y - (1 - s) * u y / y)))
        (convex_Ioc 0 y₀)
      · intro y hy
        have h1 := (hu y hy.1).mul (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hy.1.ne'))
        convert h1.neg using 1
        rw [Real.rpow_sub_one hy.1.ne' (s - 1)]
        ring
      · intro y hy
        rw [interior_Ioc] at hy
        have hW := hWneg y hy.1 hy.2.le
        have hu0 := hupos y hy.1 hy.2.le
        have hX : u' y - (1 - s) * u y / y < 0 := by
          have e : u y * (u' y - (1 - s) * u y / y) = u y * u' y - (1 - s) * u y ^ 2 / y := by
            ring
          by_contra hX
          rw [not_lt] at hX
          have := mul_nonneg hu0.le hX
          linarith
        have := Real.rpow_pos_of_pos hy.1 (s - 1)
        have := mul_neg_of_pos_of_neg this hX
        linarith
    exact fun x hx y hy hxy => neg_le_neg_iff.1 (this hx hy hxy)
  refine ⟨u y₀ * y₀ ^ (s - 1), mul_pos hpos (Real.rpow_pos_of_pos hy₀ _), ?_⟩
  intro y hy hyy
  have h1 : u y₀ * y₀ ^ (s - 1) ≤ u y * y ^ (s - 1) := hg ⟨hy, hyy⟩ ⟨hy₀, le_rfl⟩ hyy
  have h2 : u y = u y * y ^ (s - 1) * y ^ (1 - s) := by
    rw [mul_assoc, ← Real.rpow_add hy]
    simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)

private theorem ode_lower {u u' : ℝ → ℝ} {a s : ℝ} (ha : a ≠ 0) (hs : s < 1)
    (hu : ∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y)
    (hu' : ∀ y : ℝ, 0 < y → HasDerivAt u' ((a ^ 2 - s * (1 - s) / y ^ 2) * u y) y)
    (hL2 : IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi 1))
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hne : u y₀ ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ v : ℝ, 0 < v ∧
      ∀ y : ℝ, 0 < y → y ≤ y₀ → v * y ^ (1 - s) ≤ ε * u y := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨v, hv, hb⟩ := p6_pos (u := fun y => -u y) (u' := fun y => -u' y) ha hs
      (fun y hy => (hu y hy).neg)
      (fun y hy => by convert (hu' y hy).neg using 1; ring)
      (by simpa only [neg_sq] using hL2) hy₀ (by simpa using hneg)
    exact ⟨-1, Or.inr rfl, v, hv, fun y hy hyy => by simpa using hb y hy hyy⟩
  · obtain ⟨v, hv, hb⟩ := p6_pos ha hs hu hu' hL2 hy₀ hpos
    exact ⟨1, Or.inl rfl, v, hv, fun y hy hyy => by simpa using hb y hy hyy⟩

end

section

/-! ### Basic facts on the action -/

private instance p7_countable : Countable SL(2, ℤ) :=
  Function.Injective.countable (f := fun g : SL(2, ℤ) => (fun i j => g i j : Fin 2 → Fin 2 → ℤ))
    (fun _ _ h => Subtype.ext (funext fun i => funext fun j => congrFun (congrFun h i) j))

private def p7_me (g : SL(2, ℤ)) : ℍ ≃ᵐ ℍ where
  toEquiv := MulAction.toPerm g
  measurable_toFun := (smul_mp g).measurable
  measurable_invFun := (smul_mp g⁻¹).measurable

private lemma p7_emb (g : SL(2, ℤ)) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  (p7_me g).measurableEmbedding

private lemma p7_meas (g : SL(2, ℤ)) : Measurable (fun z : ℍ => g • z) :=
  (smul_mp g).measurable

private lemma p7_mem_fd {z : ℍ} : z ∈ fundamentalDomain ↔ z ∈ ModularGroup.fd := by
  simp only [fundamentalDomain, ModularGroup.fd, Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq]
  rw [one_le_sq_iff₀ (norm_nonneg _)]
  exact and_comm

private lemma p7_fdTr_eq (a : SL(2, ℤ)) :
    fdTr a = (fun z : ℍ => a⁻¹ • z) ⁻¹' fundamentalDomain := by
  ext z
  simp only [fdTr, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨a⁻¹ • z, hz, by simp⟩

private lemma p7_measurableSet_fdTr (a : SL(2, ℤ)) : MeasurableSet (fdTr a) := by
  rw [p7_fdTr_eq]
  refine (smul_mp a⁻¹).measurable ?_
  have h1 : IsClosed fundamentalDomain := by
    have : fundamentalDomain = {z : ℍ | |z.re| ≤ 1 / 2} ∩ {z : ℍ | 1 ≤ ‖(z : ℂ)‖} := rfl
    rw [this]
    exact (isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const).inter
      (isClosed_le continuous_const (continuous_norm.comp UpperHalfPlane.continuous_coe))
  exact h1.measurableSet

/-! ### Finiteness -/

private lemma p7_pd {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : SL(2, ℤ) | ∃ z ∈ K, g • z ∈ L}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  let φ : SL(2, ℤ) → 𝒮ℒ := fun g =>
    ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, MonoidHom.mem_range.mpr ⟨g, rfl⟩⟩
  have hφ : Function.Injective φ := fun g g' h =>
    Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val h)
  refine (h.preimage hφ.injOn).subset ?_
  rintro g ⟨z, hz, hgz⟩
  exact ⟨g • z, ⟨z, hz, rfl⟩, hgz⟩

private lemma p7_im_le (g : SL(2, ℤ)) (z : ℍ) : (g • z).im ≤ max z.im (1 / z.im) := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  have hy := z.im_pos
  have hns : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ) * z.re + g 1 1) ^ 2 + ((g 1 0 : ℝ) * z.im) ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    ring
  by_cases hc : g 1 0 = 0
  · have hdet := g.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd : g 1 1 = 1 ∨ g 1 1 = -1 := (Int.eq_one_or_neg_one_of_mul_eq_one' hdet).elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    have : Complex.normSq (denom g z) = 1 := by
      rw [hns, hc]
      rcases hd with hd | hd <;> simp [hd]
    rw [this, div_one]
    exact le_max_left _ _
  · have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ g 1 0 ^ 2 := by
        have := sq_pos_of_ne_zero hc
        omega
      exact_mod_cast this
    have h2 : z.im ^ 2 ≤ Complex.normSq (denom g z) := by
      rw [hns]
      nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + g 1 1), sq_nonneg z.im]
    calc z.im / Complex.normSq (denom g z) ≤ z.im / z.im ^ 2 :=
          div_le_div_of_nonneg_left hy.le (by positivity) h2
      _ = 1 / z.im := by field_simp
      _ ≤ max z.im (1 / z.im) := le_max_right _ _

private lemma p7_fd_fin {K : Set ℍ} (hK : IsCompact K) :
    {g : SL(2, ℤ) | ∃ z ∈ K, g • z ∈ fundamentalDomain}.Finite := by
  have hc : Continuous fun z : ℍ => max z.im (1 / z.im) :=
    UpperHalfPlane.continuous_im.max
      (continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero)
  obtain ⟨H, hH⟩ := hK.bddAbove_image hc.continuousOn
  refine (p7_pd hK (isCompact_truncatedFundamentalDomain H)).subset ?_
  rintro g ⟨z, hz, hgz⟩
  exact ⟨z, hz, p7_mem_fd.1 hgz, (p7_im_le g z).trans (hH ⟨z, hz, rfl⟩)⟩

private lemma p7_cosets {N : ℕ} (hN : 0 < N) :
    ∃ R : Set SL(2, ℤ), R.Finite ∧ ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨Set.range (fun q : SL(2, ℤ) ⧸ Gamma N => (Quotient.out q)⁻¹), Set.finite_range _, ?_⟩
  intro g
  set q : SL(2, ℤ) ⧸ Gamma N := ((g⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma N) with hq
  have h1 : ((Quotient.out q : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma N) = (g⁻¹ : SL(2, ℤ)) :=
    QuotientGroup.out_eq' q
  have h2 : (Quotient.out q)⁻¹ * g⁻¹ ∈ Gamma N := QuotientGroup.eq.mp h1
  have h3 : g * Quotient.out q ∈ Gamma N := by
    have := (Gamma N).inv_mem h2
    simpa [mul_inv_rev] using this
  exact ⟨g * Quotient.out q, h3, (Quotient.out q)⁻¹, ⟨q, rfl⟩, by group⟩

/-! ### The domain `D`, the multiplicity and the weight `χ` -/

private lemma p7_ind_le_one (s : Set ℍ) (x : ℍ) : s.indicator (1 : ℍ → ℝ≥0∞) x ≤ 1 := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

private def p7_D (R : Set SL(2, ℤ)) : Set ℍ := ⋃ a ∈ R, fdTr a

private def p7_mult (N : ℕ) (R : Set SL(2, ℤ)) (z : ℍ) : ℝ≥0∞ :=
  ∑' γ : Gamma N, (p7_D R).indicator 1 ((γ : SL(2, ℤ)) • z)

private def p7_chi (N : ℕ) (R : Set SL(2, ℤ)) (z : ℍ) : ℝ≥0∞ :=
  (p7_D R).indicator 1 z * (p7_mult N R z)⁻¹

private lemma p7_measurableSet_D {R : Set SL(2, ℤ)} (hR : R.Finite) : MeasurableSet (p7_D R) :=
  MeasurableSet.biUnion hR.countable fun a _ => p7_measurableSet_fdTr a

private lemma p7_fin_KK (N : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {γ : Gamma N | ∃ z ∈ K, (γ : SL(2, ℤ)) • z ∈ K}.Finite := by
  exact (p7_pd hK hK).preimage Subtype.val_injective.injOn

private lemma p7_fin_KD (N : ℕ) {R : Set SL(2, ℤ)} (hR : R.Finite) {K : Set ℍ} (hK : IsCompact K) :
    {γ : Gamma N | ∃ z ∈ K, (γ : SL(2, ℤ)) • z ∈ p7_D R}.Finite := by
  have hfin : (⋃ a ∈ R, (fun e => a * e) ''
      {g : SL(2, ℤ) | ∃ z ∈ K, g • z ∈ fundamentalDomain}).Finite :=
    hR.biUnion fun a _ => (p7_fd_fin hK).image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨z, hz, hγz⟩
  simp only [p7_D, Set.mem_iUnion] at hγz
  obtain ⟨a, ha, hmem⟩ := hγz
  rw [p7_fdTr_eq, Set.mem_preimage, smul_smul] at hmem
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
  exact ⟨a, ha, a⁻¹ * γ, ⟨z, hz, hmem⟩, by group⟩

private lemma p7_fin_DK (N : ℕ) {R : Set SL(2, ℤ)} (hR : R.Finite) {K : Set ℍ} (hK : IsCompact K) :
    {γ : Gamma N | ∃ z ∈ p7_D R, (γ : SL(2, ℤ)) • z ∈ K}.Finite := by
  have hfin : (⋃ a ∈ R, (fun e => e⁻¹ * a⁻¹) ''
      {g : SL(2, ℤ) | ∃ z ∈ K, g • z ∈ fundamentalDomain}).Finite :=
    hR.biUnion fun a _ => (p7_fd_fin hK).image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨z, hz, hγz⟩
  simp only [p7_D, Set.mem_iUnion, fdTr, Set.mem_image] at hz
  obtain ⟨a, ha, z0, hz0, rfl⟩ := hz
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
  refine ⟨a, ha, ((γ : SL(2, ℤ)) * a)⁻¹, ⟨(γ : SL(2, ℤ)) • a • z0, hγz, ?_⟩, by group⟩
  rwa [mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_smul]

private lemma p7_mult_ne_top (N : ℕ) {R : Set SL(2, ℤ)} (hR : R.Finite) (z : ℍ) :
    p7_mult N R z ≠ ∞ := by
  have hfin := p7_fin_KD N hR (isCompact_singleton (x := z))
  rw [p7_mult, tsum_eq_sum (s := hfin.toFinset)]
  · exact ENNReal.sum_ne_top.2 fun γ _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (p7_ind_le_one _ _)
  · intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ
    exact Set.indicator_of_notMem (fun h => hγ ⟨z, rfl, h⟩) _

private lemma p7_mult_ne_zero {N : ℕ} {R : Set SL(2, ℤ)}
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a) (z : ℍ) :
    p7_mult N R z ≠ 0 := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨γ, hγ, a, ha, hga⟩ := hcov g⁻¹
  have hmem : ((⟨γ, hγ⟩⁻¹ : Gamma N) : SL(2, ℤ)) • z ∈ p7_D R := by
    simp only [p7_D, Set.mem_iUnion]
    refine ⟨a, ha, g • z, p7_mem_fd.2 hg, ?_⟩
    have : a = γ⁻¹ * g⁻¹ := by rw [hga]; group
    simp [this, mul_smul]
  have h1 : (1 : ℝ≥0∞) ≤ p7_mult N R z := by
    calc (1 : ℝ≥0∞) = (p7_D R).indicator 1 (((⟨γ, hγ⟩⁻¹ : Gamma N) : SL(2, ℤ)) • z) := by
          rw [Set.indicator_of_mem hmem]; rfl
      _ ≤ p7_mult N R z :=
        le_tsum (fun γ : Gamma N => (p7_D R).indicator (1 : ℍ → ℝ≥0∞) ((γ : SL(2, ℤ)) • z)) _
  exact (lt_of_lt_of_le zero_lt_one h1).ne'

private lemma p7_mult_smul (N : ℕ) (R : Set SL(2, ℤ)) (γ : Gamma N) (z : ℍ) :
    p7_mult N R ((γ : SL(2, ℤ)) • z) = p7_mult N R z := by
  have := (Equiv.mulRight γ).tsum_eq
    (fun δ : Gamma N => (p7_D R).indicator (1 : ℍ → ℝ≥0∞) ((δ : SL(2, ℤ)) • z))
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul] at this
  exact this

private lemma p7_measurable_mult (N : ℕ) {R : Set SL(2, ℤ)} (hR : R.Finite) :
    Measurable (p7_mult N R) :=
  Measurable.tsum fun _ =>
    ((measurable_const : Measurable (1 : ℍ → ℝ≥0∞)).indicator (p7_measurableSet_D hR)).comp
      (p7_meas _)

private lemma p7_measurable_chi (N : ℕ) {R : Set SL(2, ℤ)} (hR : R.Finite) :
    Measurable (p7_chi N R) := by
  exact ((measurable_const : Measurable (1 : ℍ → ℝ≥0∞)).indicator (p7_measurableSet_D hR)).mul
    (p7_measurable_mult N hR).inv

private lemma p7_chi_le (N : ℕ) (R : Set SL(2, ℤ)) (z : ℍ) :
    p7_chi N R z ≤ (p7_D R).indicator 1 z := by
  by_cases hz : z ∈ p7_D R
  · have h1 : (1 : ℝ≥0∞) ≤ p7_mult N R z := by
      calc (1 : ℝ≥0∞) = (p7_D R).indicator 1 (((1 : Gamma N) : SL(2, ℤ)) • z) := by
            simp [Set.indicator_of_mem hz]
        _ ≤ p7_mult N R z :=
          le_tsum (fun γ : Gamma N => (p7_D R).indicator (1 : ℍ → ℝ≥0∞) ((γ : SL(2, ℤ)) • z)) _
    simp only [p7_chi, Set.indicator_of_mem hz, Pi.one_apply, one_mul]
    exact ENNReal.inv_le_one.2 h1
  · simp [p7_chi, Set.indicator_of_notMem hz]

private lemma p7_chi_ne_top (N : ℕ) (R : Set SL(2, ℤ)) (z : ℍ) : p7_chi N R z ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((p7_chi_le N R z).trans ?_)
  by_cases hz : z ∈ p7_D R <;> simp [hz]

private lemma p7_chi_eq_zero {N : ℕ} {R : Set SL(2, ℤ)} {z : ℍ} (hz : z ∉ p7_D R) :
    p7_chi N R z = 0 := by
  simp [p7_chi, Set.indicator_of_notMem hz]

private lemma p7_sum_chi {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite)
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a) (z : ℍ) :
    ∑' γ : Gamma N, p7_chi N R ((γ : SL(2, ℤ)) • z) = 1 := by
  simp only [p7_chi, p7_mult_smul]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (p7_mult_ne_zero hcov z) (p7_mult_ne_top N hR z)

private lemma p7_sum_chi_inv {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite)
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a) (z : ℍ) :
    ∑' γ : Gamma N, p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) = 1 := by
  rw [← p7_sum_chi hR hcov z]
  exact (Equiv.inv (Gamma N)).tsum_eq (fun γ : Gamma N => p7_chi N R ((γ : SL(2, ℤ)) • z))

private lemma p7_enorm_toReal {x : ℝ≥0∞} (hx : x ≠ ∞) : ‖((x.toReal : ℝ) : ℂ)‖ₑ = x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx]

/-! ### Unfolding -/

private lemma p7_unfold_lint {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite)
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a)
    {w : ℍ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z, p7_chi N R z * ∑' γ : Gamma N, w ((γ : SL(2, ℤ)) • z) = ∫⁻ z, w z := by
  have hχ := p7_measurable_chi N hR
  have hterm : ∀ γ : Gamma N, Measurable fun z => p7_chi N R z * w ((γ : SL(2, ℤ)) • z) :=
    fun γ => hχ.mul (hw.comp (p7_meas _))
  have hterm' : ∀ γ : Gamma N, Measurable fun z => p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * w z :=
    fun γ => (hχ.comp (p7_meas _)).mul hw
  have h2 : ∀ γ : Gamma N, ∫⁻ z, p7_chi N R z * w ((γ : SL(2, ℤ)) • z) =
      ∫⁻ z, p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * w z := by
    intro γ
    have := (smul_mp (γ : SL(2, ℤ))).lintegral_comp_emb (p7_emb _)
      (fun z => p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * w z)
    simpa only [inv_smul_smul] using this
  calc ∫⁻ z, p7_chi N R z * ∑' γ : Gamma N, w ((γ : SL(2, ℤ)) • z)
      = ∫⁻ z, ∑' γ : Gamma N, p7_chi N R z * w ((γ : SL(2, ℤ)) • z) := by
        congr 1; ext z; exact ENNReal.tsum_mul_left.symm
    _ = ∑' γ : Gamma N, ∫⁻ z, p7_chi N R z * w ((γ : SL(2, ℤ)) • z) :=
        lintegral_tsum fun γ => (hterm γ).aemeasurable
    _ = ∑' γ : Gamma N, ∫⁻ z, p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * w z := by
        congr 1; ext γ; exact h2 γ
    _ = ∫⁻ z, ∑' γ : Gamma N, p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * w z :=
        (lintegral_tsum fun γ => (hterm' γ).aemeasurable).symm
    _ = ∫⁻ z, w z := by
        congr 1; ext z; rw [ENNReal.tsum_mul_right, p7_sum_chi_inv hR hcov z, one_mul]

private lemma p7_unfold_int {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite)
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a)
    {w : ℍ → ℂ} (hw : Measurable w) (hwi : Integrable w) :
    ∫ z, ((p7_chi N R z).toReal : ℂ) * ∑' γ : Gamma N, w ((γ : SL(2, ℤ)) • z) = ∫ z, w z := by
  have hχ := p7_measurable_chi N hR
  have hχr : Measurable fun z => ((p7_chi N R z).toReal : ℂ) :=
    Complex.measurable_ofReal.comp hχ.ennreal_toReal
  set E : Gamma N → ℍ → ℂ :=
    fun γ z => ((p7_chi N R z).toReal : ℂ) * w ((γ : SL(2, ℤ)) • z) with hE
  set F : Gamma N → ℍ → ℂ :=
    fun γ z => ((p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z)).toReal : ℂ) * w z with hF
  have hEF : ∀ γ z, E γ z = F γ ((γ : SL(2, ℤ)) • z) := by
    intro γ z; simp only [hE, hF, inv_smul_smul]
  have hmE : ∀ γ, Measurable (E γ) := fun γ => hχr.mul (hw.comp (p7_meas _))
  have hmF : ∀ γ, Measurable (F γ) := fun γ => (hχr.comp (p7_meas _)).mul hw
  have hintE : ∀ γ, ∫ z, E γ z = ∫ z, F γ z := by
    intro γ
    simp_rw [hEF γ]
    exact (smul_mp (γ : SL(2, ℤ))).integral_comp (p7_emb _) (F γ)
  have hlintE : ∀ γ, ∫⁻ z, ‖E γ z‖ₑ = ∫⁻ z, ‖F γ z‖ₑ := by
    intro γ
    simp_rw [hEF γ]
    exact (smul_mp (γ : SL(2, ℤ))).lintegral_comp_emb (p7_emb _) (fun z => ‖F γ z‖ₑ)
  have hnF : ∀ γ z, ‖F γ z‖ₑ = p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * ‖w z‖ₑ := by
    intro γ z; simp only [hF, eNorm_mul, p7_enorm_toReal (p7_chi_ne_top N R _)]
  have hsumF : ∑' γ, ∫⁻ z, ‖F γ z‖ₑ = ∫⁻ z, ‖w z‖ₑ := by
    simp_rw [hnF]
    rw [← lintegral_tsum (f := fun (γ : Gamma N) z => p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z) * ‖w z‖ₑ)
      fun γ => ((hχ.comp (p7_meas _)).mul hw.eNorm).aemeasurable]
    congr 1; ext z
    rw [ENNReal.tsum_mul_right, p7_sum_chi_inv hR hcov z, one_mul]
  have hfin : ∫⁻ z, ‖w z‖ₑ ≠ ∞ := hwi.2.ne
  calc ∫ z, ((p7_chi N R z).toReal : ℂ) * ∑' γ : Gamma N, w ((γ : SL(2, ℤ)) • z)
      = ∫ z, ∑' γ, E γ z := by congr 1; ext z; exact tsum_mul_left.symm
    _ = ∑' γ, ∫ z, E γ z := integral_tsum (fun γ => (hmE γ).aestronglyMeasurable)
          (by simp_rw [hlintE]; rw [hsumF]; exact hfin)
    _ = ∑' γ, ∫ z, F γ z := by congr 1; ext γ; exact hintE γ
    _ = ∫ z, ∑' γ, F γ z := (integral_tsum (fun γ => (hmF γ).aestronglyMeasurable)
          (by rw [hsumF]; exact hfin)).symm
    _ = ∫ z, w z := by
        congr 1; ext z
        simp only [hF]
        rw [tsum_mul_right,
          ← Complex.ofReal_tsum (fun γ : Gamma N => (p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z)).toReal),
          ← ENNReal.tsum_toReal_eq (f := fun γ : Gamma N => p7_chi N R ((γ : SL(2, ℤ))⁻¹ • z))
            (fun _ => p7_chi_ne_top N R _),
          p7_sum_chi_inv hR hcov z, ENNReal.toReal_one, Complex.ofReal_one, one_mul]

/-! ### Analytic helpers -/

private lemma p7_integrable_cpt {g : ℍ → ℂ} (hg : Measurable g) {K : Set ℍ} (hK : IsCompact K)
    {C : ℝ} (hC : ∀ z ∈ K, ‖g z‖ ≤ C) (h0 : ∀ z ∉ K, g z = 0) : Integrable g := by
  have hsupp : Function.support g ⊆ K := fun z hz => by
    by_contra h; exact hz (h0 z h)
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem hK.measurableSet hC)

private lemma p7_cs {χ : ℍ → ℝ≥0∞} (hχ : Measurable χ) {a b : ℍ → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    (∫⁻ z, χ z * (a z * b z)) ^ 2 ≤ (∫⁻ z, χ z * a z ^ 2) * (∫⁻ z, χ z * b z ^ 2) := by
  set ν : Measure ℍ := volume.withDensity χ
  have e1 : ∫⁻ z, χ z * (a z * b z) = ∫⁻ z, a z * b z ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul volume hχ (ha.mul hb)).symm
  have e2 : ∫⁻ z, χ z * a z ^ 2 = ∫⁻ z, a z ^ 2 ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul volume hχ (ha.pow_const 2)).symm
  have e3 : ∫⁻ z, χ z * b z ^ 2 = ∫⁻ z, b z ^ 2 ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul volume hχ (hb.pow_const 2)).symm
  rw [e1, e2, e3]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    ha.aemeasurable hb.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ z, a z * b z ∂ν) ^ 2
      ≤ ((∫⁻ z, a z ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ z, b z ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ z, a z ^ 2 ∂ν) * (∫⁻ z, b z ^ 2 ∂ν) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∫⁻ z, b z ^ 2 ∂ν) ^ _),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

private lemma p7_Mfin {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite) {f : ℍ → ℂ}
    (hL2 : ∀ a : SL(2, ℤ), ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞) :
    ∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2 ≠ ∞ := by
  have hD := p7_measurableSet_D hR
  have h1 : ∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2 ≤ ∫⁻ z in p7_D R, ‖f z‖ₑ ^ 2 := by
    rw [← lintegral_indicator hD]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ p7_D R
    · rw [Set.indicator_of_mem hz]
      calc p7_chi N R z * ‖f z‖ₑ ^ 2 ≤ 1 * ‖f z‖ₑ ^ 2 := by
            gcongr; exact (p7_chi_le N R z).trans (p7_ind_le_one _ _)
        _ = ‖f z‖ₑ ^ 2 := one_mul _
    · rw [Set.indicator_of_notMem hz, p7_chi_eq_zero hz, zero_mul]
  have h2 : ∫⁻ z in p7_D R, ‖f z‖ₑ ^ 2 ≤ ∑' a : R, ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 := by
    have : p7_D R = ⋃ a : R, fdTr a := Set.biUnion_eq_iUnion _ _
    rw [this]
    have : Countable R := hR.countable.to_subtype
    exact lintegral_iUnion_le _ _
  have h3 : ∑' a : R, ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞ := by
    have : Fintype R := hR.fintype
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun a _ => hL2 a
  exact ((h1.trans h2).trans_lt h3).ne

/-! ### The main estimate for a fixed test function -/

private def p7_Q {N : ℕ} (u : ℍ → ℂ) (S : Finset (Gamma N)) (z : ℍ) : ℂ :=
  ∑ γ ∈ S, u ((γ : SL(2, ℤ)) • z)

private lemma p7_main {N : ℕ} {R : Set SL(2, ℤ)} (hR : R.Finite)
    (hcov : ∀ g : SL(2, ℤ), ∃ γ ∈ Gamma N, ∃ a ∈ R, g = γ * a)
    {f : ℍ → ℂ} (hf : Continuous f) (hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z)
    (hMf : ∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2 ≠ ∞)
    {u : ℍ → ℂ} (hu : Measurable u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) {K : Set ℍ}
    (hK : IsCompact K) (hK0 : ∀ z ∉ K, u z = 0) :
    Summable (fun γ : Gamma N => ∫ z, conj (u z) * u ((γ : SL(2, ℤ)) • z)) ∧
      ‖∫ z, u z * conj (f z)‖ ^ 2 ≤
        (∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2).toReal *
          (∑' γ : Gamma N, ∫ z, conj (u z) * u ((γ : SL(2, ℤ)) • z)).re := by
  have hD := p7_measurableSet_D hR
  have hχ := p7_measurable_chi N hR
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB UpperHalfPlane.I)
  have hfm : Measurable f := hf.measurable
  have hconj : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  -- the finite set `S`
  have hfinS : {γ : Gamma N | ∃ z ∈ K ∪ p7_D R, (γ : SL(2, ℤ)) • z ∈ K}.Finite := by
    refine ((p7_fin_KK N hK).union (p7_fin_DK N hR hK)).subset ?_
    rintro γ ⟨z, hz | hz, hγz⟩
    · exact Or.inl ⟨z, hz, hγz⟩
    · exact Or.inr ⟨z, hz, hγz⟩
  set S := hfinS.toFinset with hSdef
  have hS : ∀ γ : Gamma N, ∀ z ∈ K ∪ p7_D R, (γ : SL(2, ℤ)) • z ∈ K → γ ∈ S :=
    fun γ z hz h => hfinS.mem_toFinset.2 ⟨z, hz, h⟩
  have hu0 : ∀ z, u z ≠ 0 → z ∈ K := fun z h => by
    by_contra h'; exact h (hK0 z h')
  set Q := p7_Q u S with hQ
  have hPQ : ∀ z ∈ K ∪ p7_D R, ∑' γ : Gamma N, u ((γ : SL(2, ℤ)) • z) = Q z := by
    intro z hz
    rw [tsum_eq_sum (s := S)]
    · rfl
    · intro γ hγ
      by_contra h
      exact hγ (hS γ z hz (hu0 _ h))
  have hPinv : ∀ (γ : Gamma N) (z : ℍ), ∑' δ : Gamma N, u ((δ : SL(2, ℤ)) • (γ : SL(2, ℤ)) • z) =
      ∑' δ : Gamma N, u ((δ : SL(2, ℤ)) • z) := by
    intro γ z
    have := (Equiv.mulRight γ).tsum_eq (fun δ : Gamma N => u ((δ : SL(2, ℤ)) • z))
    simpa only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul] using this
  have hQinv : ∀ z ∈ K ∪ p7_D R, ∀ γ : Gamma N, u ((γ : SL(2, ℤ)) • z) ≠ 0 →
      Q ((γ : SL(2, ℤ)) • z) = Q z := by
    intro z hz γ h
    rw [← hPQ _ (Or.inl (hu0 _ h)), hPinv, hPQ z hz]
  have hmQ : Measurable Q := Finset.measurable_sum S fun γ _ => hu.comp (p7_meas _)
  have hQb : ∀ z, ‖Q z‖ ≤ S.card * B := by
    intro z
    calc ‖Q z‖ ≤ ∑ γ ∈ S, ‖u ((γ : SL(2, ℤ)) • z)‖ := norm_sum_le _ _
      _ ≤ ∑ _γ ∈ S, B := Finset.sum_le_sum fun γ _ => hB _
      _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hχ0 : ∀ z, z ∉ p7_D R → ((p7_chi N R z).toReal : ℂ) = 0 := fun z hz => by
    rw [p7_chi_eq_zero hz, ENNReal.toReal_zero, Complex.ofReal_zero]
  -- summability
  set T : Gamma N → ℂ := fun γ => ∫ z, conj (u z) * u ((γ : SL(2, ℤ)) • z) with hT
  have hT0 : ∀ γ : Gamma N, γ ∉ S → T γ = 0 := by
    intro γ hγ
    have : (fun z => conj (u z) * u ((γ : SL(2, ℤ)) • z)) = fun _ => 0 := by
      ext z
      by_cases h1 : u z = 0
      · rw [h1, map_zero, zero_mul]
      by_cases h2 : u ((γ : SL(2, ℤ)) • z) = 0
      · rw [h2, mul_zero]
      exact absurd (hS γ z (Or.inl (hu0 z h1)) (hu0 _ h2)) hγ
    simp only [hT, this, integral_zero]
  refine ⟨summable_of_ne_finset_zero hT0, ?_⟩
  -- the sum as an integral of `conj Q * u`
  have hTinv : ∀ γ : Gamma N, T γ⁻¹ = ∫ z, conj (u ((γ : SL(2, ℤ)) • z)) * u z := by
    intro γ
    have := (smul_mp (γ : SL(2, ℤ))).integral_comp (p7_emb _)
      (fun z => conj (u z) * u ((γ : SL(2, ℤ))⁻¹ • z))
    simp only [inv_smul_smul] at this
    rw [this]
    rfl
  have hint1 : ∀ γ : Gamma N, Integrable fun z => conj (u ((γ : SL(2, ℤ)) • z)) * u z := by
    intro γ
    refine p7_integrable_cpt ((hconj.comp (hu.comp (p7_meas _))).mul hu) hK (C := B * B)
      (fun z _ => ?_) (fun z hz => by simp [hK0 z hz])
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hB _) (hB _) (norm_nonneg _) hB0
  have hsumT : ∑' γ, T γ = ∫ z, conj (Q z) * u z := by
    calc ∑' γ, T γ = ∑' γ, T γ⁻¹ := ((Equiv.inv (Gamma N)).tsum_eq T).symm
      _ = ∑ γ ∈ S, T γ⁻¹ := by
          refine tsum_eq_sum fun γ hγ => ?_
          rw [hTinv]
          have : (fun z => conj (u ((γ : SL(2, ℤ)) • z)) * u z) = fun _ => 0 := by
            ext z
            by_cases h1 : u z = 0
            · rw [h1, mul_zero]
            by_cases h2 : u ((γ : SL(2, ℤ)) • z) = 0
            · rw [h2, map_zero, zero_mul]
            exact absurd (hS γ z (Or.inl (hu0 z h1)) (hu0 _ h2)) hγ
          rw [this, integral_zero]
      _ = ∑ γ ∈ S, ∫ z, conj (u ((γ : SL(2, ℤ)) • z)) * u z := by
          refine Finset.sum_congr rfl fun γ _ => hTinv γ
      _ = ∫ z, ∑ γ ∈ S, conj (u ((γ : SL(2, ℤ)) • z)) * u z :=
          (integral_finsetSum S fun γ _ => hint1 γ).symm
      _ = ∫ z, conj (Q z) * u z := by
          congr 1; ext z
          rw [← Finset.sum_mul, ← map_sum]
          rfl
  -- unfolding `conj Q * u`
  have hmw : Measurable fun z => conj (Q z) * u z := (hconj.comp hmQ).mul hu
  have hiw : Integrable fun z => conj (Q z) * u z := by
    refine p7_integrable_cpt hmw hK (C := S.card * B * B) (fun z _ => ?_)
      (fun z hz => by simp [hK0 z hz])
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hQb z) (hB z) (norm_nonneg _) (by positivity)
  have hU : ∫ z, conj (Q z) * u z =
      ∫ z, (((p7_chi N R z).toReal * ‖Q z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← p7_unfold_int hR hcov hmw hiw]
    congr 1; ext z
    by_cases hz : z ∈ p7_D R
    · have h1 : ∑' γ : Gamma N, conj (Q ((γ : SL(2, ℤ)) • z)) * u ((γ : SL(2, ℤ)) • z) =
          ∑' γ : Gamma N, conj (Q z) * u ((γ : SL(2, ℤ)) • z) := by
        refine tsum_congr fun γ => ?_
        by_cases h : u ((γ : SL(2, ℤ)) • z) = 0
        · rw [h, mul_zero, mul_zero]
        · rw [hQinv z (Or.inr hz) γ h]
      rw [h1, tsum_mul_left, hPQ z (Or.inr hz), Complex.conj_mul']
      push_cast
      ring
    · rw [hχ0 z hz]
      simp [p7_chi_eq_zero hz]
  have hre : (∑' γ, T γ).re = ∫ z, (p7_chi N R z).toReal * ‖Q z‖ ^ 2 := by
    rw [hsumT, hU, integral_complex_ofReal, Complex.ofReal_re]
  -- finiteness of `∫⁻ χ ‖Q‖²`
  have hA : ∫⁻ z, p7_chi N R z * ‖Q z‖ₑ ^ 2 ≠ ∞ := by
    have hmw' : Measurable fun z => ‖Q z‖ₑ * ‖u z‖ₑ := hmQ.eNorm.mul hu.eNorm
    have hQu : Integrable fun z => Q z * u z := by
      refine p7_integrable_cpt (hmQ.mul hu) hK (C := S.card * B * B) (fun z _ => ?_)
        (fun z hz => by simp [hK0 z hz])
      rw [norm_mul]
      exact mul_le_mul (hQb z) (hB z) (norm_nonneg _) (by positivity)
    have h1 : ∫⁻ z, p7_chi N R z * ‖Q z‖ₑ ^ 2 ≤
        ∫⁻ z, p7_chi N R z * ∑' γ : Gamma N,
          ‖Q ((γ : SL(2, ℤ)) • z)‖ₑ * ‖u ((γ : SL(2, ℤ)) • z)‖ₑ := by
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ p7_D R
      · gcongr
        calc ‖Q z‖ₑ ^ 2 = ‖Q z‖ₑ * ‖Q z‖ₑ := sq _
          _ ≤ ‖Q z‖ₑ * ∑ γ ∈ S, ‖u ((γ : SL(2, ℤ)) • z)‖ₑ := by
              gcongr; exact eNorm_sum_le _ _
          _ = ∑ γ ∈ S, ‖Q z‖ₑ * ‖u ((γ : SL(2, ℤ)) • z)‖ₑ := Finset.mul_sum _ _ _
          _ = ∑ γ ∈ S, ‖Q ((γ : SL(2, ℤ)) • z)‖ₑ * ‖u ((γ : SL(2, ℤ)) • z)‖ₑ := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              by_cases h : u ((γ : SL(2, ℤ)) • z) = 0
              · rw [h, eNorm_zero, mul_zero, mul_zero]
              · rw [hQinv z (Or.inr hz) γ h]
          _ ≤ _ := sum_le_tsum S
      · simp [p7_chi_eq_zero hz]
    rw [p7_unfold_lint hR hcov hmw'] at h1
    refine ne_top_of_le_ne_top ?_ h1
    have : ∫⁻ z, ‖Q z * u z‖ₑ < ∞ := hQu.2
    simp only [eNorm_mul] at this
    exact this.ne
  have hgi : Integrable fun z => (p7_chi N R z).toReal * ‖Q z‖ ^ 2 := by
    refine ⟨(hχ.ennreal_toReal.mul (hmQ.norm.pow_const 2)).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖(p7_chi N R z).toReal * ‖Q z‖ ^ 2‖ₑ < ∞
    have : ∀ z, ‖(p7_chi N R z).toReal * ‖Q z‖ ^ 2‖ₑ = p7_chi N R z * ‖Q z‖ₑ ^ 2 := by
      intro z
      rw [eNorm_mul, eNorm_pow, eNorm_norm, ← ofReal_norm,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p7_chi_ne_top N R z)]
    simp_rw [this]
    exact hA.lt_top
  have hAeq : (∫⁻ z, p7_chi N R z * ‖Q z‖ₑ ^ 2).toReal = (∑' γ, T γ).re := by
    rw [hre, ← ENNReal.toReal_ofReal (integral_nonneg fun z => by positivity),
      ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun z => by positivity)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p7_chi_ne_top N R z),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- the inner product
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hmw2 : Measurable fun z => u z * conj (f z) := hu.mul (hconj.comp hfm)
  have hiw2 : Integrable fun z => u z * conj (f z) := by
    refine p7_integrable_cpt hmw2 hK (C := B * C) (fun z hz => ?_)
      (fun z hz => by simp [hK0 z hz])
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hB z) (hC z hz) (norm_nonneg _) hB0
  have hI : ∫ z, u z * conj (f z) =
      ∫ z, ((p7_chi N R z).toReal : ℂ) * (Q z * conj (f z)) := by
    rw [← p7_unfold_int hR hcov hmw2 hiw2]
    congr 1; ext z
    by_cases hz : z ∈ p7_D R
    · have h1 : ∑' γ : Gamma N, u ((γ : SL(2, ℤ)) • z) * conj (f ((γ : SL(2, ℤ)) • z)) =
          ∑' γ : Gamma N, u ((γ : SL(2, ℤ)) • z) * conj (f z) := by
        refine tsum_congr fun γ => ?_
        rw [hinv _ γ.2 z]
      rw [h1, tsum_mul_right, hPQ z (Or.inr hz)]
    · rw [hχ0 z hz, zero_mul, zero_mul]
  -- Cauchy–Schwarz
  have hX : ‖∫ z, u z * conj (f z)‖ₑ ≤ ∫⁻ z, p7_chi N R z * (‖Q z‖ₑ * ‖f z‖ₑ) := by
    rw [hI]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun z => ?_
    rw [eNorm_mul, eNorm_mul, p7_enorm_toReal (p7_chi_ne_top N R z), RCLike.eNorm_conj]
  have hCS := p7_cs hχ hmQ.eNorm hfm.eNorm
  have hX2 : ‖∫ z, u z * conj (f z)‖ₑ ^ 2 ≤
      (∫⁻ z, p7_chi N R z * ‖Q z‖ₑ ^ 2) * (∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2) :=
    (pow_le_pow_left₀ zero_le hX 2).trans hCS
  have hfinal := ENNReal.toReal_mono (ENNReal.mul_ne_top hA hMf) hX2
  rw [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul, hAeq] at hfinal
  linarith [hfinal, mul_comm (∑' γ, T γ).re (∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2).toReal]

private theorem unfold_cs {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} (hf : Continuous f)
    (hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z)
    (hL2 : ∀ a : SL(2, ℤ), ∫⁻ z in fdTr a, ‖f z‖ₑ ^ 2 < ∞) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℍ → ℂ, Measurable u → (∃ B : ℝ, ∀ z, ‖u z‖ ≤ B) →
      (∃ K : Set ℍ, IsCompact K ∧ ∀ z ∉ K, u z = 0) →
      Summable (fun γ : Gamma N => ∫ z, conj (u z) * u ((γ : SL(2, ℤ)) • z)) ∧
      ‖∫ z, u z * conj (f z)‖ ^ 2 ≤
        M * (∑' γ : Gamma N, ∫ z, conj (u z) * u ((γ : SL(2, ℤ)) • z)).re := by
  obtain ⟨R, hR, hcov⟩ := p7_cosets hN
  refine ⟨(∫⁻ z, p7_chi N R z * ‖f z‖ₑ ^ 2).toReal, ENNReal.toReal_nonneg, ?_⟩
  rintro u hu ⟨B, hB⟩ ⟨K, hK, hK0⟩
  exact p7_main hR hcov hf hinv (p7_Mfin hR hL2) hu hB hK hK0

end

section

private lemma p8a_mem_iff {N : ℕ} (g : SL(2, ℤ)) :
    g ∈ Gamma N ↔ g 0 0 ≡ 1 [ZMOD N] ∧ (N : ℤ) ∣ g 0 1 ∧ (N : ℤ) ∣ g 1 0 ∧
      g 1 1 ≡ 1 [ZMOD N] := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_one]

private lemma p8a_det (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

private lemma p8a_T_apply (n : ℤ) :
    (T ^ n) 0 0 = 1 ∧ (T ^ n) 0 1 = n ∧ (T ^ n) 1 0 = 0 ∧ (T ^ n) 1 1 = 1 := by
  simp [ModularGroup.coe_T_zpow]

private lemma p8a_Tmul_apply (m : ℤ) (g : SL(2, ℤ)) :
    (T ^ m * g) 0 0 = g 0 0 + m * g 1 0 ∧ (T ^ m * g) 0 1 = g 0 1 + m * g 1 1 ∧
      (T ^ m * g) 1 0 = g 1 0 ∧ (T ^ m * g) 1 1 = g 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two]

private lemma p8a_mulT_apply (n : ℤ) (g : SL(2, ℤ)) :
    (g * T ^ n) 0 0 = g 0 0 ∧ (g * T ^ n) 0 1 = g 0 0 * n + g 0 1 ∧
      (g * T ^ n) 1 0 = g 1 0 ∧ (g * T ^ n) 1 1 = g 1 0 * n + g 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two]

private lemma p8a_T_mem {N : ℕ} {n : ℤ} (h : (N : ℤ) ∣ n) : T ^ n ∈ Gamma N := by
  have := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) n h
  simpa using this

private lemma p8a_ext {g h : SL(2, ℤ)} (h00 : g 0 0 = h 0 0) (h01 : g 0 1 = h 0 1)
    (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Two elements with the same bottom row differ by a left translation. -/
private lemma p8a_same_bottom (g G : SL(2, ℤ)) (h10 : g 1 0 = G 1 0) (h11 : g 1 1 = G 1 1) :
    g = T ^ (g 0 1 * G 0 0 - g 0 0 * G 0 1) * G := by
  have hg := p8a_det g
  have hG := p8a_det G
  rw [h10, h11] at hg
  obtain ⟨a0, a1, a2, a3⟩ := p8a_Tmul_apply (g 0 1 * G 0 0 - g 0 0 * G 0 1) G
  refine p8a_ext ?_ ?_ ?_ ?_
  · rw [a0]; linear_combination (G 0 0) * hg - (g 0 0) * hG
  · rw [a1]; linear_combination (G 0 1) * hg - (g 0 1) * hG
  · rw [a2, h10]
  · rw [a3, h11]

private lemma p8a_T_inj {N : ℕ} (hN : 0 < N) {k k' : ℤ}
    (h : (T ^ ((N : ℤ) * k) : SL(2, ℤ)) = T ^ ((N : ℤ) * k')) : k = k' := by
  have h1 := congrArg (fun g : SL(2, ℤ) => g 0 1) h
  simp only [(p8a_T_apply _).2.1] at h1
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  exact mul_left_cancel₀ hN' h1

private lemma p8a_exists {N : ℕ} {c d : ℤ} (hNc : (N : ℤ) ∣ c) (hd : d ∈ dcSet N c) :
    ∃ g : SL(2, ℤ), g ∈ Gamma N ∧ g 1 0 = c ∧ g 1 1 = d := by
  simp only [dcSet, Finset.mem_filter, Finset.mem_Ico] at hd
  obtain ⟨-, hd1, hgcd⟩ := hd
  have hcop1 : IsCoprime d c := (Int.isCoprime_iff_gcd_eq_one.2 hgcd).symm
  obtain ⟨t, ht⟩ : (N : ℤ) ∣ d - 1 := hd1.symm.dvd
  have hcop2 : IsCoprime d (N : ℤ) := ⟨1, -t, by linear_combination ht⟩
  obtain ⟨u, v, huv⟩ := hcop2.mul_right hcop1
  let g : SL(2, ℤ) := ⟨!![u, -(v * N); c, d], by
    rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  have e00 : g 0 0 = u := rfl
  have e01 : g 0 1 = -(v * N) := rfl
  have e10 : g 1 0 = c := rfl
  have e11 : g 1 1 = d := rfl
  refine ⟨g, (p8a_mem_iff g).2 ⟨?_, ?_, ?_, ?_⟩, e10, e11⟩
  · rw [e00, Int.modEq_iff_dvd]
    exact ⟨u * t + v * c, by linear_combination u * ht - huv⟩
  · rw [e01]; exact ⟨-v, by ring⟩
  · rw [e10]; exact hNc
  · rw [e11]; exact hd1

private theorem gamDC_spec {N : ℕ} (_hN : 0 < N) {c d : ℤ} (_hc : c ≠ 0) (hNc : (N : ℤ) ∣ c)
    (hd : d ∈ dcSet N c) :
    gamDC N c d ∈ Gamma N ∧ gamDC N c d 1 0 = c ∧ gamDC N c d 1 1 = d ∧
      gamDC N c d 0 0 * d ≡ 1 [ZMOD (N : ℤ) * |c|] := by
  have hex := p8a_exists hNc hd
  have hspec : gamDC N c d ∈ Gamma N ∧ gamDC N c d 1 0 = c ∧ gamDC N c d 1 1 = d := by
    unfold gamDC
    split
    · exact Classical.choose_spec ‹_›
    · contradiction
  obtain ⟨hmem, h10, h11⟩ := hspec
  refine ⟨hmem, h10, h11, ?_⟩
  have hdet := p8a_det (gamDC N c d)
  have h01 := ((p8a_mem_iff _).1 hmem).2.1
  rw [h10, h11] at hdet
  rw [Int.modEq_iff_dvd]
  have : 1 - gamDC N c d 0 0 * d = -(gamDC N c d 0 1 * c) := by linarith
  rw [this]
  exact (mul_dvd_mul h01 (abs_dvd_self c)).neg_right

private theorem dcMap_mem {N : ℕ} (hN : 0 < N) (x : ℤ ⊕ (DCidx N × ℤ × ℤ)) :
    dcMap N x ∈ Gamma N := by
  rcases x with k | ⟨p, k, l⟩
  · exact p8a_T_mem (dvd_mul_right _ _)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (p8a_T_mem (dvd_mul_right _ _))
      (gamDC_spec hN p.2.1 p.2.2.1 p.2.2.2).1) (p8a_T_mem (dvd_mul_right _ _))

private lemma p8a_bottom (a b : ℤ) (G : SL(2, ℤ)) :
    (T ^ a * G * T ^ b) 1 0 = G 1 0 ∧ (T ^ a * G * T ^ b) 1 1 = G 1 0 * b + G 1 1 := by
  rw [(p8a_mulT_apply b _).2.2.1, (p8a_mulT_apply b _).2.2.2, (p8a_Tmul_apply a G).2.2.1,
    (p8a_Tmul_apply a G).2.2.2]
  exact ⟨rfl, rfl⟩

private lemma p8a_dc_eq {N : ℕ} {c d : ℤ} {d' : ℤ} (hd : d ∈ dcSet N c)
    (hd' : d' ∈ dcSet N c) (h : (N : ℤ) * |c| ∣ d - d') : d = d' := by
  simp only [dcSet, Finset.mem_filter, Finset.mem_Ico] at hd hd'
  have e1 : d % ((N : ℤ) * |c|) = d := Int.emod_eq_of_lt hd.1.1 hd.1.2
  have e2 : d' % ((N : ℤ) * |c|) = d' := Int.emod_eq_of_lt hd'.1.1 hd'.1.2
  have h' : d' ≡ d [ZMOD (N : ℤ) * |c|] := Int.modEq_iff_dvd.2 h
  unfold Int.ModEq at h'
  rw [e1, e2] at h'
  exact h'.symm

private lemma p8a_inj {N : ℕ} (hN : 0 < N) {x y : ℤ ⊕ (DCidx N × ℤ × ℤ)}
    (h : dcMap N x = dcMap N y) : x = y := by
  rcases x with k | ⟨⟨⟨c, d⟩, hc, hNc, hd⟩, k, l⟩ <;>
    rcases y with k' | ⟨⟨⟨c', d'⟩, hc', hNc', hd'⟩, k', l'⟩
  · exact congrArg Sum.inl (p8a_T_inj hN h)
  · exfalso
    have h1 := congrArg (fun g : SL(2, ℤ) => g 1 0) h
    simp only [dcMap] at h1
    rw [(p8a_T_apply _).2.2.1, (p8a_bottom _ _ _).1, (gamDC_spec hN hc' hNc' hd').2.1] at h1
    exact hc' h1.symm
  · exfalso
    have h1 := congrArg (fun g : SL(2, ℤ) => g 1 0) h
    simp only [dcMap] at h1
    rw [(p8a_T_apply _).2.2.1, (p8a_bottom _ _ _).1, (gamDC_spec hN hc hNc hd).2.1] at h1
    exact hc h1
  · have h1 := congrArg (fun g : SL(2, ℤ) => g 1 0) h
    have h2 := congrArg (fun g : SL(2, ℤ) => g 1 1) h
    simp only [dcMap] at h1 h2
    obtain ⟨-, a10, a11, -⟩ := gamDC_spec hN hc hNc hd
    obtain ⟨-, b10, b11, -⟩ := gamDC_spec hN hc' hNc' hd'
    rw [(p8a_bottom _ _ _).1, (p8a_bottom _ _ _).1, a10, b10] at h1
    rw [(p8a_bottom _ _ _).2, (p8a_bottom _ _ _).2, a10, b10, a11, b11] at h2
    subst h1
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have hdd : d = d' := by
      refine p8a_dc_eq hd hd' ⟨c / |c| * (l' - l), ?_⟩
      have hcc : c = |c| * (c / |c|) := (Int.mul_ediv_cancel' (abs_dvd_self c)).symm
      have : d - d' = (N : ℤ) * c * (l' - l) := by linear_combination h2
      rw [this]
      conv_lhs => rw [hcc]
      ring
    subst hdd
    have hll : l = l' := by
      have : c * ((N : ℤ) * l) = c * ((N : ℤ) * l') := by linarith
      exact mul_left_cancel₀ hN' (mul_left_cancel₀ hc this)
    subst hll
    have hk := mul_right_cancel (mul_right_cancel h)
    rw [p8a_T_inj hN hk]

private lemma p8a_surj {N : ℕ} (hN : 3 ≤ N) (g : SL(2, ℤ)) (hg : g ∈ Gamma N) :
    ∃ x, dcMap N x = g := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  obtain ⟨-, g01, g10, g11⟩ := (p8a_mem_iff g).1 hg
  have hdet := p8a_det g
  by_cases hc : g 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨-, hd⟩
    · obtain ⟨k, hk⟩ := g01
      refine ⟨Sum.inl k, ?_⟩
      change T ^ ((N : ℤ) * k) = g
      obtain ⟨t0, t1, t2, t3⟩ := p8a_T_apply ((N : ℤ) * k)
      exact p8a_ext (by rw [t0, ha]) (by rw [t1, hk]) (by rw [t2, hc]) (by rw [t3, hd])
    · exfalso
      rw [hd] at g11
      have h2 : (N : ℤ) ∣ 2 := by simpa using g11.symm.dvd
      have := Int.le_of_dvd (by norm_num) h2
      omega
  · have hM : (N : ℤ) * g 1 0 ≠ 0 := mul_ne_zero hN' hc
    have hdl : g 1 1 % ((N : ℤ) * g 1 0) + (N : ℤ) * g 1 0 * (g 1 1 / ((N : ℤ) * g 1 0)) =
        g 1 1 := Int.emod_add_mul_ediv _ _
    have h0 : 0 ≤ g 1 1 % ((N : ℤ) * g 1 0) := Int.emod_nonneg _ hM
    have hlt : g 1 1 % ((N : ℤ) * g 1 0) < (N : ℤ) * |g 1 0| := by
      have := Int.emod_lt (g 1 1) hM
      rw [Int.natCast_natAbs, abs_mul] at this
      simpa using this
    generalize g 1 1 % ((N : ℤ) * g 1 0) = d₀ at hdl h0 hlt
    generalize g 1 1 / ((N : ℤ) * g 1 0) = l at hdl
    have hd₀ : d₀ ∈ dcSet N (g 1 0) := by
      simp only [dcSet, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨h0, hlt⟩, ?_, ?_⟩
      · exact (Int.modEq_iff_dvd.2 ⟨g 1 0 * l, by linear_combination (-1 : ℤ) * hdl⟩ :
          d₀ ≡ g 1 1 [ZMOD N]).trans g11
      · have hcop : IsCoprime (g 1 0) (g 1 1) := ⟨-(g 0 1), g 0 0, by linear_combination hdet⟩
        have : d₀ = g 1 1 + g 1 0 * (-((N : ℤ) * l)) := by linear_combination hdl
        rw [this]
        exact Int.isCoprime_iff_gcd_eq_one.1 (hcop.add_mul_left_right _)
    obtain ⟨hG, hG10, hG11, -⟩ := gamDC_spec (by omega) hc g10 hd₀
    have hg' : g * T ^ (-((N : ℤ) * l)) ∈ Gamma N :=
      Subgroup.mul_mem _ hg (p8a_T_mem (dvd_mul_right _ _).neg_right)
    obtain ⟨-, -, m2, m3⟩ := p8a_mulT_apply (-((N : ℤ) * l)) g
    have e := p8a_same_bottom (g * T ^ (-((N : ℤ) * l))) (gamDC N (g 1 0) d₀)
      (by rw [m2, hG10]) (by rw [m3, hG11]; linear_combination (-1 : ℤ) * hdl)
    obtain ⟨-, h'01, -, -⟩ := (p8a_mem_iff _).1 hg'
    obtain ⟨-, hG01, -, -⟩ := (p8a_mem_iff _).1 hG
    obtain ⟨k, hk⟩ : (N : ℤ) ∣ (g * T ^ (-((N : ℤ) * l))) 0 1 * gamDC N (g 1 0) d₀ 0 0 -
        (g * T ^ (-((N : ℤ) * l))) 0 0 * gamDC N (g 1 0) d₀ 0 1 :=
      dvd_sub (dvd_mul_of_dvd_left h'01 _) (dvd_mul_of_dvd_right hG01 _)
    refine ⟨Sum.inr (⟨(g 1 0, d₀), hc, g10, hd₀⟩, k, l), ?_⟩
    change T ^ ((N : ℤ) * k) * gamDC N (g 1 0) d₀ * T ^ ((N : ℤ) * l) = g
    rw [← hk, ← e, zpow_neg, inv_mul_cancel_right]

private theorem dc_bij {N : ℕ} (hN : 3 ≤ N) :
    Function.Bijective (fun x : ℤ ⊕ (DCidx N × ℤ × ℤ) =>
      (⟨dcMap N x, dcMap_mem (by omega) x⟩ : Gamma N)) := by
  refine ⟨fun x y h => p8a_inj (by omega) (congrArg Subtype.val h), ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := p8a_surj hN g hg
  exact ⟨x, Subtype.ext hx⟩

end

section

private lemma p8j_normSq_pt {x y : ℝ} (hy : 0 < y) :
    Complex.normSq ((pt x y : ℍ) : ℂ) = x ^ 2 + y ^ 2 := by
  rw [pt_coe hy, Complex.normSq_apply]
  simp; ring

private lemma p8j_x_bound {Y c x y : ℝ} (hY : 1 ≤ Y) (hc : c ≠ 0) (hy : 0 < y)
    (h1 : y ≤ 2 / Y) (h2 : 1 / Y ≤ y / (c ^ 2 * (x ^ 2 + y ^ 2))) :
    x ∈ Set.Icc (-(Real.sqrt 2 / |c|)) (Real.sqrt 2 / |c|) := by
  have hYp : 0 < Y := by linarith
  have hc2 : 0 < c ^ 2 := by positivity
  have hD : 0 < c ^ 2 * (x ^ 2 + y ^ 2) := by positivity
  rw [div_le_div_iff₀ hYp hD] at h2
  have h1' : y * Y ≤ 2 := (le_div_iff₀ hYp).mp h1
  have hsq : (x * c) ^ 2 ≤ 2 := by nlinarith [sq_nonneg y, sq_nonneg x]
  have habs : |x * c| ≤ Real.sqrt 2 := Real.abs_le_sqrt hsq
  rw [abs_mul] at habs
  have hx : |x| ≤ Real.sqrt 2 / |c| := (le_div_iff₀ (abs_pos.mpr hc)).mpr habs
  exact abs_le.mp hx

private lemma p8j_int_inv_sq {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ y in Set.Ioi (0 : ℝ), (Set.Icc (1 / Y) (2 / Y)).indicator
      (fun y => ENNReal.ofReal (1 / y ^ 2)) y ≤ ENNReal.ofReal (Y / 2) := by
  have hYp : 0 < Y := by linarith
  have ha : 0 < 1 / Y := by positivity
  have hab : 1 / Y ≤ 2 / Y := by gcongr; norm_num
  have hcont : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Set.Icc (1 / Y) (2 / Y)) := by
    refine continuousOn_const.div (continuousOn_pow 2) (fun y hy => ?_)
    have : 0 < y := lt_of_lt_of_le ha hy.1
    exact pow_ne_zero 2 this.ne'
  have hint : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Set.Icc (1 / Y) (2 / Y)) :=
    hcont.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (1 / Y) (2 / Y))] fun y : ℝ => 1 / y ^ 2 :=
    Filter.Eventually.of_forall (fun y => by simp only [Pi.zero_apply]; positivity)
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 / Y) (2 / Y) := by
    rw [Set.uIcc_of_le hab]
    exact fun h => absurd h.1 (not_le.mpr ha)
  have hfun : (fun y : ℝ => 1 / y ^ 2) = fun y => y ^ (-2 : ℤ) := by
    funext y; rw [zpow_neg, one_div]; norm_cast
  calc ∫⁻ y in Set.Ioi (0 : ℝ), (Set.Icc (1 / Y) (2 / Y)).indicator
        (fun y => ENNReal.ofReal (1 / y ^ 2)) y
      ≤ ∫⁻ y, (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in Set.Icc (1 / Y) (2 / Y), ENNReal.ofReal (1 / y ^ 2) :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ y in Set.Icc (1 / Y) (2 / Y), 1 / y ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (Y / 2) := by
        congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hfun,
          integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
        norm_num
        field_simp
        ring

private lemma p8j_meas {Y c : ℝ} : Measurable (fun w : ℍ =>
    (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im *
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞))
        (w.im / (c ^ 2 * Complex.normSq (w : ℂ)))) := by
  have him : Measurable (fun w : ℍ => w.im) := UpperHalfPlane.continuous_im.measurable
  have hns : Measurable (fun w : ℍ => Complex.normSq (w : ℂ)) :=
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe).measurable
  exact ((measurable_const.indicator measurableSet_Icc).comp him).mul
    ((measurable_const.indicator measurableSet_Icc).comp (him.div (measurable_const.mul hns)))

private theorem Ic_bound {Y c : ℝ} (hY : 1 ≤ Y) (hc : c ≠ 0) :
    ∫⁻ w : ℍ, (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im *
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞))
        (w.im / (c ^ 2 * Complex.normSq (w : ℂ))) ≤ ENNReal.ofReal (Real.sqrt 2 * Y / |c|) := by
  have hYp : 0 < Y := by linarith
  have hcp : 0 < |c| := abs_pos.mpr hc
  set r : ℝ := Real.sqrt 2 / |c| with hr
  have hr0 : 0 ≤ r := by positivity
  rw [lintegral_coord _ p8j_meas]
  have hpt : ∀ x : ℝ, ∀ y ∈ Set.Ioi (0 : ℝ),
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) (pt x y).im *
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞))
          ((pt x y).im / (c ^ 2 * Complex.normSq ((pt x y : ℍ) : ℂ))) *
        ENNReal.ofReal (1 / y ^ 2) ≤
      (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞)) x *
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y := by
    intro x y hy
    have hy' : 0 < y := hy
    rw [pt_im hy', p8j_normSq_pt hy']
    by_cases h1 : y ∈ Set.Icc (1 / Y) (2 / Y)
    · by_cases h2 : y / (c ^ 2 * (x ^ 2 + y ^ 2)) ∈ Set.Icc (1 / Y) (2 / Y)
      · have hx : x ∈ Set.Icc (-r) r := p8j_x_bound hY hc hy' h1.2 h2.1
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hx,
          Set.indicator_of_mem h1]
        simp
      · rw [Set.indicator_of_notMem h2]; simp
    · rw [Set.indicator_of_notMem h1]; simp
  have hA : Measurable ((Set.Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Icc
  calc ∫⁻ x : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ),
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) (pt x y).im *
          (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞))
            ((pt x y).im / (c ^ 2 * Complex.normSq ((pt x y : ℍ) : ℂ))) *
          ENNReal.ofReal (1 / y ^ 2)
      ≤ ∫⁻ x : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ), (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y :=
        lintegral_mono (fun x => setLIntegral_mono' measurableSet_Ioi (hpt x))
    _ = ∫⁻ x : ℝ, (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞)) x *
          ∫⁻ y in Set.Ioi (0 : ℝ),
            (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y := by
        refine lintegral_congr (fun x => ?_)
        exact lintegral_const_mul _
          ((Measurable.ennreal_ofReal (measurable_const.div (measurable_id.pow_const 2))).indicator
            measurableSet_Icc)
    _ = (∫⁻ x : ℝ, (Set.Icc (-r) r).indicator (fun _ => (1 : ℝ≥0∞)) x) *
          ∫⁻ y in Set.Ioi (0 : ℝ),
            (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y :=
        lintegral_mul_const _ hA
    _ ≤ ENNReal.ofReal (2 * r) * ENNReal.ofReal (Y / 2) := by
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, one_mul,
          show r - -r = 2 * r by ring]
        gcongr; exact p8j_int_inv_sq hY
    _ = ENNReal.ofReal (Real.sqrt 2 * Y / |c|) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hr]
        field_simp

private theorem Ic_zero {Y c : ℝ} (hY : 1 ≤ Y) (hc : Y < |c|) (w : ℍ)
    (hw : w.im ∈ Set.Icc (1 / Y) (2 / Y)) :
    w.im / (c ^ 2 * Complex.normSq (w : ℂ)) ∉ Set.Icc (1 / Y) (2 / Y) := by
  intro h
  have hYp : 0 < Y := by linarith
  have him : 0 < w.im := w.im_pos
  have hcY : Y ^ 2 < c ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hYp]; exact hc
  have hc2 : 0 < c ^ 2 := by nlinarith
  have hN : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hN] at h
  have hD : 0 < c ^ 2 * (w.re ^ 2 + w.im ^ 2) := by positivity
  have h1 := h.1
  rw [div_le_div_iff₀ hYp hD] at h1
  have hw1 : 1 ≤ w.im * Y := by
    have := hw.1
    rw [div_le_iff₀ hYp] at this
    linarith
  -- c² im² ≤ c² (re² + im²) ≤ im Y, so c² im ≤ Y, so c² ≤ c² im Y ≤ Y²
  have h3 : c ^ 2 * w.im ^ 2 ≤ w.im * Y := by nlinarith [sq_nonneg w.re]
  have h4 : c ^ 2 * w.im ≤ Y := by
    by_contra hh
    have hh' : Y < c ^ 2 * w.im := lt_of_not_ge hh
    nlinarith
  nlinarith

private lemma p8j_norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * t = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma p8j_pointwise_norm {N : ℕ} {m : ℤ} {Y c : ℝ} (w : ℍ) :
    ENNReal.ofReal ‖(Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ)) w.im *
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ))
        (w.im / (c ^ 2 * Complex.normSq (w : ℂ))) *
      ee (-(m * (w.re + w.re / (c ^ 2 * Complex.normSq (w : ℂ))) / N))‖ ≤
    (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im *
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞))
        (w.im / (c ^ 2 * Complex.normSq (w : ℂ))) := by
  by_cases h1 : w.im ∈ Set.Icc (1 / Y) (2 / Y)
  · by_cases h2 : w.im / (c ^ 2 * Complex.normSq (w : ℂ)) ∈ Set.Icc (1 / Y) (2 / Y)
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h1,
        Set.indicator_of_mem h2, norm_mul, p8j_norm_ee]
      simp
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]; simp
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]; simp

private theorem Jc_bound (N : ℕ) (m : ℤ) {Y c : ℝ} (hY : 1 ≤ Y) (hc : c ≠ 0) :
    ‖Jc N m Y c‖ ≤ Real.sqrt 2 * Y / |c| ∧ (Y < |c| → Jc N m Y c = 0) := by
  constructor
  · unfold Jc
    refine (norm_integral_le_lintegral_norm _).trans ?_
    have key := (lintegral_mono (fun w : ℍ => p8j_pointwise_norm (N := N) (m := m) (Y := Y)
      (c := c) w)).trans (Ic_bound hY hc)
    calc _ ≤ (ENNReal.ofReal (Real.sqrt 2 * Y / |c|)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top key
      _ = _ := ENNReal.toReal_ofReal (by positivity)
  · intro hcY
    unfold Jc
    have hz : (fun w : ℍ => (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ)) w.im *
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ))
          (w.im / (c ^ 2 * Complex.normSq (w : ℂ))) *
        ee (-(m * (w.re + w.re / (c ^ 2 * Complex.normSq (w : ℂ))) / N))) = fun _ => 0 := by
      funext w
      by_cases h1 : w.im ∈ Set.Icc (1 / Y) (2 / Y)
      · rw [Set.indicator_of_notMem (Ic_zero hY hcY w h1)]; simp
      · rw [Set.indicator_of_notMem h1]; simp
    rw [hz, integral_zero]

end

section

/-! ### Basic facts about `ee` -/

private theorem p8b_ee_add (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem p8b_ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  have := Complex.exp_int_mul_two_pi_mul_I n
  rw [← this]; congr 1; push_cast; ring

private theorem p8b_ee_zero : ee 0 = 1 := by simp [ee]

private theorem p8b_conj_ee (t : ℝ) : conj (ee t) = ee (-t) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

private theorem p8b_conj_ee_mul (t : ℝ) : conj (ee t) * ee t = 1 := by
  rw [p8b_conj_ee, ← p8b_ee_add, neg_add_cancel, p8b_ee_zero]

private theorem p8b_norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have : (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private theorem p8b_eNorm_ee (t : ℝ) : ‖ee t‖ₑ = 1 := by
  rw [← ofReal_norm, p8b_norm_ee, ENNReal.ofReal_one]

private theorem p8b_continuous_ee : Continuous ee := by
  unfold ee; fun_prop

/-! ### Strips -/

private def p8b_P (N : ℕ) (j : ℤ) (x : ℝ) : Prop := 0 ≤ x + N * j ∧ x + N * j < N

private theorem p8b_P_unique {N : ℕ} (hN : 0 < N) {x : ℝ} {a b : ℤ} (ha : p8b_P N a x)
    (hb : p8b_P N b x) : a = b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ((a - b : ℤ) : ℝ) < 1 := by
    by_contra hcon; have hcon := not_lt.mp hcon; push_cast at hcon; nlinarith
  have h4 : (-1 : ℝ) < ((a - b : ℤ) : ℝ) := by
    by_contra hcon; have hcon := not_lt.mp hcon; push_cast at hcon; nlinarith
  have h5 : a - b < 1 := by exact_mod_cast h3
  have h6 : -1 < a - b := by exact_mod_cast h4
  omega

private theorem p8b_P_exists {N : ℕ} (hN : 0 < N) (x : ℝ) : ∃ j : ℤ, p8b_P N j x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨-⌊x / N⌋, ?_, ?_⟩
  · have := Int.floor_le (x / N)
    rw [le_div_iff₀ hN'] at this
    push_cast; linarith
  · have := Int.lt_floor_add_one (x / N)
    rw [div_lt_iff₀ hN'] at this
    push_cast; linarith

/-! ### The periodic test function -/

private def p8b_h (N : ℕ) (m : ℤ) (Y : ℝ) (w : ℍ) : ℂ :=
  (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ)) w.im * ee (m * w.re / N)

private theorem p8b_measurable_h (N : ℕ) (m : ℤ) (Y : ℝ) : Measurable (p8b_h N m Y) := by
  unfold p8b_h
  have hre : Measurable (fun w : ℍ => w.re) := UpperHalfPlane.continuous_re.measurable
  have him : Measurable (fun w : ℍ => w.im) := UpperHalfPlane.continuous_im.measurable
  exact ((measurable_const.indicator measurableSet_Icc).comp him).mul
    (p8b_continuous_ee.measurable.comp ((hre.const_mul (m : ℝ)).div_const (N : ℝ)))

private theorem p8b_eNorm_h (N : ℕ) (m : ℤ) (Y : ℝ) (w : ℍ) :
    ‖p8b_h N m Y w‖ₑ = (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im := by
  unfold p8b_h
  rw [eNorm_mul, p8b_eNorm_ee, mul_one]
  by_cases h : w.im ∈ Set.Icc (1 / Y) (2 / Y)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, eNorm_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, eNorm_zero]

open scoped Classical in
private theorem p8b_u_T {N : ℕ} (hN : 0 < N) (m : ℤ) (Y : ℝ) (j : ℤ) (w : ℍ) :
    testFn N m Y (T ^ ((N : ℤ) * j) • w) = if p8b_P N j w.re then p8b_h N m Y w else 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold testFn p8b_h p8b_P
  rw [re_T_zpow_smul, im_T_zpow_smul]
  push_cast
  by_cases hP : 0 ≤ w.re + N * j ∧ w.re + N * j < N
  · rw [ite_eq_left hP]
    by_cases hI : 1 / Y ≤ w.im ∧ w.im ≤ 2 / Y
    · rw [ite_eq_left ⟨hP.1, hP.2, hI⟩,
        Set.indicator_of_mem (show w.im ∈ Set.Icc (1 / Y) (2 / Y) from hI), one_mul]
      have : (m : ℝ) * (w.re + N * j) / N = m * w.re / N + ((m * j : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, p8b_ee_add, p8b_ee_int, mul_one]
    · rw [ite_eq_right (fun h => hI h.2.2),
        Set.indicator_of_notMem (show w.im ∉ Set.Icc (1 / Y) (2 / Y) from hI), zero_mul]
  · rw [ite_eq_right hP, ite_eq_right (fun h => hP ⟨h.1, h.2.1⟩)]

/-! ### Möbius computation -/

private theorem p8b_mob (γ : SL(2, ℤ)) {c d : ℤ} (hc : c ≠ 0) (h10 : γ 1 0 = c)
    (h11 : γ 1 1 = d) (w : ℍ) :
    ((γ • ((-(d : ℝ) / c) +ᵥ w) : ℍ) : ℂ) = (γ 0 0 : ℂ) / c - 1 / ((c : ℂ) ^ 2 * w) := by
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hdet : (γ 0 0 : ℂ) * d - (γ 0 1 : ℂ) * c = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two, h10, h11] at this
    exact_mod_cast this
  rw [coe_specialLinearGroup_apply, coe_vadd]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast, h10, h11]
  push_cast
  have hden : (c : ℂ) * (-(d : ℂ) / c + w) + d = c * w := by field_simp; ring
  rw [hden]
  field_simp
  linear_combination -hdet

private theorem p8b_mob_aux (c a : ℤ) (w : ℍ) :
    (a : ℂ) / c - 1 / ((c : ℂ) ^ 2 * w) =
      (((a : ℝ) / c : ℝ) : ℂ) - ((1 / (c : ℝ) ^ 2 : ℝ) : ℂ) * (w : ℂ)⁻¹ := by
  push_cast; ring

private theorem p8b_mob_im (γ : SL(2, ℤ)) {c d : ℤ} (hc : c ≠ 0) (h10 : γ 1 0 = c)
    (h11 : γ 1 1 = d) (w : ℍ) :
    (γ • ((-(d : ℝ) / c) +ᵥ w)).im = w.im / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ)) := by
  rw [← UpperHalfPlane.coe_im, p8b_mob γ hc h10 h11 w, p8b_mob_aux c]
  rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im,
    UpperHalfPlane.coe_im]
  ring

private theorem p8b_mob_re (γ : SL(2, ℤ)) {c d : ℤ} (hc : c ≠ 0) (h10 : γ 1 0 = c)
    (h11 : γ 1 1 = d) (w : ℍ) :
    (γ • ((-(d : ℝ) / c) +ᵥ w)).re =
      (γ 0 0 : ℝ) / c - w.re / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ)) := by
  rw [← UpperHalfPlane.coe_re, p8b_mob γ hc h10 h11 w, p8b_mob_aux c]
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.inv_re,
    UpperHalfPlane.coe_re]
  ring

/-! ### Measurable equivalences -/

private def p8b_smulE (g : SL(2, ℤ)) : ℍ ≃ᵐ ℍ where
  toEquiv := MulAction.toPerm g
  measurable_toFun := (smul_mp g).measurable
  measurable_invFun := (smul_mp g⁻¹).measurable

private def p8b_vaddE (t : ℝ) : ℍ ≃ᵐ ℍ where
  toEquiv := AddAction.toPerm t
  measurable_toFun := (vadd_mp t).measurable
  measurable_invFun := (vadd_mp (-t)).measurable

/-! ### The class sum -/

private def p8b_F (N : ℕ) (m : ℤ) (Y : ℝ) (γ : SL(2, ℤ)) (w : ℍ) : ℂ :=
  conj (p8b_h N m Y w) * p8b_h N m Y (γ • w)

private def p8b_A (N : ℕ) (γ : SL(2, ℤ)) (kl : ℤ × ℤ) : Set ℍ :=
  {w | p8b_P N (-kl.2) w.re ∧ p8b_P N kl.1 (γ • w).re}

private theorem p8b_A_meas (N : ℕ) (γ : SL(2, ℤ)) (kl : ℤ × ℤ) : MeasurableSet (p8b_A N γ kl) := by
  have hre : Measurable (fun w : ℍ => w.re) := UpperHalfPlane.continuous_re.measurable
  have hre' : Measurable (fun w : ℍ => (γ • w).re) := hre.comp (smul_mp γ).measurable
  unfold p8b_A p8b_P
  simp only [Set.ofPred_and]
  exact ((measurableSet_le measurable_const (hre.add_const _)).inter
    (measurableSet_lt (hre.add_const _) measurable_const)).inter
    ((measurableSet_le measurable_const (hre'.add_const _)).inter
    (measurableSet_lt (hre'.add_const _) measurable_const))

private theorem p8b_A_disj {N : ℕ} (hN : 0 < N) (γ : SL(2, ℤ)) :
    Pairwise (Function.onFun Disjoint (p8b_A N γ)) := by
  intro kl kl' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨h1, h2⟩ ⟨h1', h2'⟩
  apply hne
  exact Prod.ext (p8b_P_unique hN h2 h2') (neg_inj.mp (p8b_P_unique hN h1 h1'))

private theorem p8b_A_union {N : ℕ} (hN : 0 < N) (γ : SL(2, ℤ)) :
    (⋃ kl, p8b_A N γ kl) = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨j, hj⟩ := p8b_P_exists hN w.re
  obtain ⟨k, hk⟩ := p8b_P_exists hN (γ • w).re
  refine Set.mem_iUnion.2 ⟨(k, -j), ?_, ?_⟩
  · change p8b_P N (-(-j)) w.re
    rwa [neg_neg]
  · exact hk

private theorem p8b_Phi_eq {N : ℕ} (hN : 0 < N) (m : ℤ) (Y : ℝ) (γ : SL(2, ℤ)) (kl : ℤ × ℤ) :
    ∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * kl.1) * γ * T ^ ((N : ℤ) * kl.2)) • z) =
      ∫ w in p8b_A N γ kl, p8b_F N m Y γ w := by
  obtain ⟨k, l⟩ := kl
  dsimp only
  have e : ∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * k) * γ * T ^ ((N : ℤ) * l)) • z) =
      ∫ w, conj (testFn N m Y ((T ^ ((N : ℤ) * l))⁻¹ • w)) *
        testFn N m Y ((T ^ ((N : ℤ) * k) * γ * T ^ ((N : ℤ) * l)) • ((T ^ ((N : ℤ) * l))⁻¹ • w)) :=
    ((smul_mp (T ^ ((N : ℤ) * l))⁻¹).integral_comp
      (p8b_smulE (T ^ ((N : ℤ) * l))⁻¹).measurableEmbedding
      (fun z => conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * k) * γ * T ^ ((N : ℤ) * l)) • z))).symm
  rw [e, ← integral_indicator (p8b_A_meas N γ (k, l))]
  congr 1; funext w
  have hinv : (T ^ ((N : ℤ) * l))⁻¹ = T ^ ((N : ℤ) * (-l)) := by rw [mul_neg, zpow_neg]
  rw [mul_smul, mul_smul, smul_inv_smul, hinv, p8b_u_T hN, p8b_u_T hN]
  by_cases h1 : p8b_P N (-l) w.re <;> by_cases h2 : p8b_P N k (γ • w).re
  · rw [ite_eq_left h1, ite_eq_left h2,
      Set.indicator_of_mem (show w ∈ p8b_A N γ (k, l) from ⟨h1, h2⟩)]
    rfl
  · rw [ite_eq_right h2, mul_zero,
      Set.indicator_of_notMem (fun h : w ∈ p8b_A N γ (k, l) => h2 h.2)]
  · rw [ite_eq_right h1, map_zero, zero_mul,
      Set.indicator_of_notMem (fun h : w ∈ p8b_A N γ (k, l) => h1 h.1)]
  · rw [ite_eq_right h1, map_zero, zero_mul,
      Set.indicator_of_notMem (fun h : w ∈ p8b_A N γ (k, l) => h1 h.1)]

private theorem p8b_F_meas (N : ℕ) (m : ℤ) (Y : ℝ) (γ : SL(2, ℤ)) :
    Measurable (p8b_F N m Y γ) := by
  unfold p8b_F
  exact (Complex.continuous_conj.measurable.comp (p8b_measurable_h N m Y)).mul
    ((p8b_measurable_h N m Y).comp (smul_mp γ).measurable)

private theorem p8b_lint_F {N : ℕ} (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) (γ : SL(2, ℤ)) {c d : ℤ}
    (hc : c ≠ 0) (h10 : γ 1 0 = c) (h11 : γ 1 1 = d) :
    ∫⁻ w, ‖p8b_F N m Y γ w‖ₑ ≤ ENNReal.ofReal (Real.sqrt 2 * Y / |(c : ℝ)|) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have him : Measurable (fun w : ℍ => w.im) := UpperHalfPlane.continuous_im.measurable
  have hpt : ∀ w, ‖p8b_F N m Y γ w‖ₑ =
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im *
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) (γ • w).im := by
    intro w
    unfold p8b_F
    rw [eNorm_mul, RCLike.eNorm_conj, p8b_eNorm_h, p8b_eNorm_h]
  have hmeas : Measurable (fun w : ℍ =>
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) w.im *
        (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℝ≥0∞)) (γ • w).im) :=
    ((measurable_const.indicator measurableSet_Icc).comp him).mul
      ((measurable_const.indicator measurableSet_Icc).comp (him.comp (smul_mp γ).measurable))
  rw [lintegral_congr hpt, ← (vadd_mp (-(d : ℝ) / c)).lintegral_comp hmeas]
  simp only [vadd_im, p8b_mob_im γ hc h10 h11]
  exact Ic_bound hY hc'

private theorem p8b_conj_ind (s : Set ℝ) (x : ℝ) :
    conj (s.indicator (fun _ => (1 : ℂ)) x) = s.indicator (fun _ => (1 : ℂ)) x := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h, map_one]
  · rw [Set.indicator_of_notMem h, map_zero]

private theorem p8b_F_vadd (N : ℕ) (m : ℤ) (Y : ℝ) (γ : SL(2, ℤ)) {c d : ℤ}
    (hc : c ≠ 0) (h10 : γ 1 0 = c) (h11 : γ 1 1 = d) (w : ℍ) :
    p8b_F N m Y γ ((-(d : ℝ) / c) +ᵥ w) =
      ee (m * ((γ 0 0 : ℝ) + d) / (N * c)) *
        ((Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ)) w.im *
          (Set.Icc (1 / Y) (2 / Y)).indicator (fun _ => (1 : ℂ))
            (w.im / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ))) *
          ee (-(m * (w.re + w.re / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ))) / N))) := by
  unfold p8b_F p8b_h
  rw [vadd_im, vadd_re, p8b_mob_im γ hc h10 h11, p8b_mob_re γ hc h10 h11, map_mul,
    p8b_conj_ind, p8b_conj_ee, mul_mul_mul_comm]
  have key : ee (-(m * (-(d : ℝ) / c + w.re) / N)) *
      ee (m * ((γ 0 0 : ℝ) / c - w.re / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ))) / N) =
      ee (m * ((γ 0 0 : ℝ) + d) / (N * c)) *
        ee (-(m * (w.re + w.re / ((c : ℝ) ^ 2 * Complex.normSq (w : ℂ))) / N)) := by
    rw [← p8b_ee_add, ← p8b_ee_add]
    congr 1
    ring
  rw [key]
  ring

private theorem p8b_int_F (N : ℕ) (m : ℤ) (Y : ℝ) (γ : SL(2, ℤ)) {c d : ℤ}
    (hc : c ≠ 0) (h10 : γ 1 0 = c) (h11 : γ 1 1 = d) :
    ∫ w, p8b_F N m Y γ w = ee (m * ((γ 0 0 : ℝ) + d) / (N * c)) * Jc N m Y c := by
  have e : ∫ w, p8b_F N m Y γ ((-(d : ℝ) / c) +ᵥ w) = ∫ w, p8b_F N m Y γ w :=
    (vadd_mp (-(d : ℝ) / c)).integral_comp (p8b_vaddE (-(d : ℝ) / c)).measurableEmbedding
      (p8b_F N m Y γ)
  rw [← e, Jc, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (p8b_F_vadd N m Y γ hc h10 h11))

private theorem p8b_F_zero (N : ℕ) (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) (γ : SL(2, ℤ)) {c d : ℤ}
    (hc : c ≠ 0) (h10 : γ 1 0 = c) (h11 : γ 1 1 = d) (hYc : Y < |(c : ℝ)|) (w : ℍ) :
    p8b_F N m Y γ w = 0 := by
  unfold p8b_F p8b_h
  by_cases h1 : w.im ∈ Set.Icc (1 / Y) (2 / Y)
  · have h2 : (γ • w).im ∉ Set.Icc (1 / Y) (2 / Y) := by
      have := p8b_mob_im γ hc h10 h11 ((-(-(d : ℝ) / c)) +ᵥ w)
      rw [vadd_neg_vadd] at this
      rw [this]
      exact Ic_zero hY hYc _ (by rw [vadd_im]; exact h1)
    rw [Set.indicator_of_notMem h2, zero_mul, mul_zero]
  · rw [Set.indicator_of_notMem h1, zero_mul, map_zero, zero_mul]

private theorem p8b_main {N : ℕ} (hN : 0 < N) (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) (γ : SL(2, ℤ))
    {c d : ℤ} (hc : c ≠ 0) (h10 : γ 1 0 = c) (h11 : γ 1 1 = d) :
    HasSum (fun kl : ℤ × ℤ => ∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * kl.1) * γ * T ^ ((N : ℤ) * kl.2)) • z))
      (ee (m * ((γ 0 0 : ℝ) + d) / (N * c)) * Jc N m Y c) ∧
    Summable (fun kl : ℤ × ℤ => ‖∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * kl.1) * γ * T ^ ((N : ℤ) * kl.2)) • z)‖) ∧
    ∑' kl : ℤ × ℤ, ‖∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * kl.1) * γ * T ^ ((N : ℤ) * kl.2)) • z)‖ ≤
      Real.sqrt 2 * Y / |(c : ℝ)| ∧
    (Y < |(c : ℝ)| → ∀ kl : ℤ × ℤ, ∫ z, conj (testFn N m Y z) *
        testFn N m Y ((T ^ ((N : ℤ) * kl.1) * γ * T ^ ((N : ℤ) * kl.2)) • z) = 0) := by
  have hΦ := p8b_Phi_eq hN m Y γ
  have hL := p8b_lint_F (N := N) m hY γ hc h10 h11
  have hInt : Integrable (p8b_F N m Y γ) :=
    ⟨(p8b_F_meas N m Y γ).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.2 (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hU := p8b_A_union hN γ
  have hmA := p8b_A_meas N γ
  have hdA := p8b_A_disj hN γ
  simp only [hΦ]
  set E : ℤ × ℤ → ℝ≥0∞ := fun kl => ∫⁻ w in p8b_A N γ kl, ‖p8b_F N m Y γ w‖ₑ with hEdef
  have hEsum : ∑' kl, E kl = ∫⁻ w, ‖p8b_F N m Y γ w‖ₑ := by
    rw [hEdef, ← lintegral_iUnion hmA hdA, hU, Measure.restrict_univ]
  have hEfin : ∑' kl, E kl ≠ ∞ := ((hEsum.trans_le hL).trans_lt ENNReal.ofReal_lt_top).ne
  have hEne : ∀ kl, E kl ≠ ∞ := fun kl => ne_top_of_le_ne_top hEfin (le_tsum _ kl)
  have hle : ∀ kl, ‖∫ w in p8b_A N γ kl, p8b_F N m Y γ w‖ ≤ (E kl).toReal := by
    intro kl
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    simp only [hEdef, ofReal_norm]
  have hsumE : Summable (fun kl => (E kl).toReal) := ENNReal.summable_toReal hEfin
  have hsumN : Summable (fun kl => ‖∫ w in p8b_A N γ kl, p8b_F N m Y γ w‖) :=
    hsumE.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨?_, hsumN, ?_, ?_⟩
  · have hs := hasSum_integral_iUnion hmA hdA hInt.integrableOn
    rw [hU, Measure.restrict_univ, p8b_int_F N m Y γ hc h10 h11] at hs
    exact hs
  · refine (hsumN.tsum_le_tsum hle hsumE).trans ?_
    rw [← ENNReal.tsum_toReal_eq hEne, hEsum]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hL
  · intro hYc kl
    simp only [p8b_F_zero N m hY γ hc h10 h11 hYc, integral_zero]

/-! ### The identity term -/

private theorem p8b_box_meas (N : ℕ) (Y : ℝ) :
    MeasurableSet {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧ z.im ∈ Set.Icc (1 / Y) (2 / Y)} :=
  (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Icc)

private theorem p8b_inv_sq_integral {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ y in Set.Icc (1 / Y) (2 / Y), ENNReal.ofReal (1 / y ^ 2) = ENNReal.ofReal (Y / 2) := by
  have hY0 : 0 < Y := by linarith
  have hab : 1 / Y ≤ 2 / Y := div_le_div_of_nonneg_right (by norm_num) hY0.le
  have hpos : ∀ y ∈ Set.Icc (1 / Y) (2 / Y), 0 < y :=
    fun y hy => lt_of_lt_of_le (by positivity) hy.1
  have hcont : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Set.Icc (1 / Y) (2 / Y)) :=
    continuousOn_const.div (continuousOn_pow 2) (fun y hy => pow_ne_zero 2 (hpos y hy).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_of_all _ (fun y => by simp only [Pi.zero_apply]; positivity))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc (1 / Y) (2 / Y),
      HasDerivAt (fun y : ℝ => -y⁻¹) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have := (hasDerivAt_inv hx0).neg
    convert this using 1
    rw [neg_neg, one_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by rw [Set.uIcc_of_le hab] at *; exact hcont.intervalIntegrable_of_Icc hab)]
  field_simp
  ring

private theorem p8b_box_volume {N : ℕ} {Y : ℝ} (hY : 1 ≤ Y) :
    volume {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧ z.im ∈ Set.Icc (1 / Y) (2 / Y)} =
      ENNReal.ofReal N * ENNReal.ofReal (Y / 2) := by
  have hY0 : 0 < Y := by linarith
  have hsub : Set.Icc (1 / Y) (2 / Y) ⊆ Set.Ioi 0 :=
    fun y hy => lt_of_lt_of_le (by positivity) hy.1
  rw [← lintegral_indicator_one (p8b_box_meas N Y),
    lintegral_coord _ (measurable_one.indicator (p8b_box_meas N Y))]
  have inner : ∀ x : ℝ, ∫⁻ y in Set.Ioi (0 : ℝ),
      {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧ z.im ∈ Set.Icc (1 / Y) (2 / Y)}.indicator 1 (pt x y) *
        ENNReal.ofReal (1 / y ^ 2) =
      (Set.Ico (0 : ℝ) N).indicator 1 x * ENNReal.ofReal (Y / 2) := by
    intro x
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun y => (Set.Ico (0 : ℝ) N).indicator 1 x *
      (Set.Icc (1 / Y) (2 / Y)).indicator (fun y => ENNReal.ofReal (1 / y ^ 2)) y) ?_]
    · rw [lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Icc),
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.2 hsub, p8b_inv_sq_integral hY]
    · intro y hy
      have hy' : 0 < y := hy
      beta_reduce
      by_cases hx : x ∈ Set.Ico (0 : ℝ) N
      · by_cases hyI : y ∈ Set.Icc (1 / Y) (2 / Y)
        · rw [Set.indicator_of_mem (show pt x y ∈ {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧
              z.im ∈ Set.Icc (1 / Y) (2 / Y)} from ⟨by rwa [pt_re hy'], by rwa [pt_im hy']⟩),
            Set.indicator_of_mem hx, Set.indicator_of_mem hyI]
          simp only [Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem (show pt x y ∉ {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧
              z.im ∈ Set.Icc (1 / Y) (2 / Y)} from
                fun h => hyI (by rw [← pt_im (x := x) hy']; exact h.2)),
            Set.indicator_of_notMem hyI]
          simp only [zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem (show pt x y ∉ {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧
            z.im ∈ Set.Icc (1 / Y) (2 / Y)} from
              fun h => hx (by rw [← pt_re (x := x) hy']; exact h.1)),
          Set.indicator_of_notMem hx]
        simp only [zero_mul]
  rw [lintegral_congr inner, lintegral_mul_const _ (measurable_one.indicator measurableSet_Ico),
    lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]

private theorem dc_zero_sum {N : ℕ} (hN : 3 ≤ N) (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) :
    HasSum (fun k : ℤ => ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inl k) • z))
      ((N * Y / 2 : ℝ) : ℂ) := by
  have hN0 : 0 < N := by omega
  have hY0 : 0 < Y := by linarith
  have hu0 : ∀ z, testFn N m Y z = testFn N m Y (T ^ ((N : ℤ) * 0) • z) := by
    intro z; rw [mul_zero, zpow_zero, one_smul]
  have hzero : ∀ k ≠ (0 : ℤ),
      ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inl k) • z) = 0 := by
    intro k hk
    have hpt : ∀ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inl k) • z) = 0 := by
      intro z
      change conj (testFn N m Y z) * testFn N m Y (T ^ ((N : ℤ) * k) • z) = 0
      rw [hu0 z, p8b_u_T hN0, p8b_u_T hN0]
      by_cases h1 : p8b_P N 0 z.re
      · rw [ite_eq_right (fun h2 => hk (p8b_P_unique hN0 h2 h1)), mul_zero]
      · rw [ite_eq_right h1, map_zero, zero_mul]
    simp only [hpt, integral_zero]
  have h0 : ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inl 0) • z) =
      ((N * Y / 2 : ℝ) : ℂ) := by
    have hpt : ∀ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inl 0) • z) =
        {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧ z.im ∈ Set.Icc (1 / Y) (2 / Y)}.indicator
          (fun _ => (1 : ℂ)) z := by
      intro z
      change conj (testFn N m Y z) * testFn N m Y (T ^ ((N : ℤ) * 0) • z) = _
      rw [mul_zero, zpow_zero, one_smul]
      unfold testFn
      by_cases hz : z ∈ {z : ℍ | z.re ∈ Set.Ico (0 : ℝ) N ∧ z.im ∈ Set.Icc (1 / Y) (2 / Y)}
      · rw [Set.indicator_of_mem hz, ite_eq_left ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩,
          p8b_conj_ee_mul]
      · rw [Set.indicator_of_notMem hz,
          ite_eq_right (fun h => hz ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩), map_zero, zero_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_indicator_const _ (p8b_box_meas N Y), measureReal_def, p8b_box_volume hY,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg N),
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_one]
    push_cast
    ring
  rw [← h0]
  exact hasSum_single 0 hzero

private theorem dc_class_sum {N : ℕ} (hN : 3 ≤ N) (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) (p : DCidx N) :
    HasSum (fun kl : ℤ × ℤ =>
        ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inr (p, kl)) • z))
      (ee (m * ((gamDC N p.1.1 p.1.2 0 0 : ℝ) + p.1.2) / (N * p.1.1)) * Jc N m Y p.1.1) ∧
    Summable (fun kl : ℤ × ℤ =>
      ‖∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inr (p, kl)) • z)‖) ∧
    ∑' kl : ℤ × ℤ,
        ‖∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inr (p, kl)) • z)‖ ≤
      Real.sqrt 2 * Y / |(p.1.1 : ℝ)| ∧
    (Y < |(p.1.1 : ℝ)| → ∀ kl : ℤ × ℤ,
      ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N (.inr (p, kl)) • z) = 0) := by
  obtain ⟨⟨c, d⟩, hc0, hNc, hd⟩ := p
  obtain ⟨-, h10, h11, -⟩ := gamDC_spec (by omega) hc0 hNc hd
  exact p8b_main (by omega) m hY _ hc0 h10 h11

end

section

/-- `ee (k / n)` is the standard additive character of `ZMod n` at `k`. -/
private lemma p8c_std (n : ℕ) [NeZero n] (k : ℤ) :
    ee ((k : ℝ) / n) = ZMod.stdAddChar (k : ZMod n) := by
  rw [ZMod.stdAddChar_coe]
  unfold ee
  congr 1
  push_cast
  ring

private lemma p8c_std_nat (n : ℕ) [NeZero n] (k : ℕ) :
    ee ((k : ℝ) / n) = ZMod.stdAddChar (k : ZMod n) := by
  have h := p8c_std n (k : ℤ)
  simpa using h

/-- Detecting `v = 1` in `ZMod N` by orthogonality. -/
private lemma p8c_orth (N : ℕ) [NeZero N] (v : ZMod N) (F : ℂ) :
    (if v = 1 then F else 0) =
      (1 / (N : ℂ)) * ∑ x : ZMod N,
        ZMod.stdAddChar (-x) * ZMod.stdAddChar (x * v) * F := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod N) ℂ)) (v - 1)
    (ZMod.isPrimitive_stdAddChar N)
  have e : ∀ x : ZMod N, (ZMod.stdAddChar (-x) * ZMod.stdAddChar (x * v) : ℂ) =
      ZMod.stdAddChar (x * (v - 1)) := by
    intro x
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [e]
  rw [← Finset.sum_mul, h, ZMod.card]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  by_cases hv : v = 1
  · simp [hv, hN]
  · have : v - 1 ≠ 0 := sub_ne_zero.2 hv
    simp [hv, this]

/-- Shifting the character from `ZMod N` to `ZMod (N * k)`. -/
private lemma p8c_shift (N k : ℕ) [NeZero N] [NeZero (N * k)] (hk : 0 < k) (x : ZMod N)
    (u : ZMod (N * k)) :
    (ZMod.stdAddChar (x * ((u.val : ℕ) : ZMod N)) : ℂ) =
      ZMod.stdAddChar (((x.val * k : ℕ) : ZMod (N * k)) * u) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e1 : x * ((u.val : ℕ) : ZMod N) = ((x.val * u.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have e2 : ((x.val * k : ℕ) : ZMod (N * k)) * u = ((x.val * k * u.val : ℕ) : ZMod (N * k)) := by
    rw [Nat.cast_mul (x.val * k) u.val, ZMod.natCast_zmod_val u]
  rw [e1, e2, ← p8c_std_nat, ← p8c_std_nat]
  congr 1
  push_cast
  field_simp

/-- The value of a term. -/
private lemma p8c_val {q : ℕ} [NeZero q] {N : ℕ} {m c σ : ℤ} (hqc : (N : ℝ) * c = σ * q)
    (hσ : σ * σ = 1) (d a : ℤ) (u : (ZMod q)ˣ) (hd : (d : ZMod q) = u)
    (ha : (a : ZMod q) = ↑u⁻¹) :
    ee (m * ((a : ℝ) + d) / (N * c)) =
      ZMod.stdAddChar (((σ * m : ℤ) : ZMod q) * (u : ZMod q) +
        ((σ * m : ℤ) : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hσR : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hσ0 : (σ : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hσR; exact zero_ne_one hσR
  have e : (m : ℝ) * ((a : ℝ) + d) / (N * c) = ((σ * m * (a + d) : ℤ) : ℝ) / q := by
    rw [hqc, div_eq_div_iff (mul_ne_zero hσ0 hq) hq]
    push_cast
    linear_combination (-((m : ℝ) * (a + d) * q)) * hσR
  rw [e, p8c_std]
  congr 1
  push_cast
  rw [ha, hd]
  ring

private lemma p8c_inv {N : ℕ} {c : ℤ} (A : ℤ → ℤ)
    (hA : ∀ d ∈ dcSet N c, A d * d ≡ 1 [ZMOD (N : ℤ) * |c|]) (d : ℤ) (hd : d ∈ dcSet N c) :
    (A d : ZMod (N * c.natAbs)) * (d : ZMod (N * c.natAbs)) = 1 := by
  have h1 : ((N * c.natAbs : ℕ) : ℤ) = (N : ℤ) * |c| := by
    rw [Nat.cast_mul, Int.natCast_natAbs]
  have h := (ZMod.intCast_eq_intCast_iff (A d * d) 1 (N * c.natAbs)).2 (by rw [h1]; exact hA d hd)
  push_cast at h
  exact h

private lemma p8c_mem {N : ℕ} {c : ℤ} [NeZero (N * c.natAbs)] (u : (ZMod (N * c.natAbs))ˣ)
    (hu : (((u : ZMod (N * c.natAbs)).val : ℕ) : ZMod N) = 1) :
    (((u : ZMod (N * c.natAbs)).val : ℕ) : ℤ) ∈ dcSet N c := by
  have h1 : ((N * c.natAbs : ℕ) : ℤ) = (N : ℤ) * |c| := by
    rw [Nat.cast_mul, Int.natCast_natAbs]
  have hlt := ZMod.val_lt (u : ZMod (N * c.natAbs))
  unfold dcSet
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨Int.natCast_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← h1]
    exact_mod_cast hlt
  · exact (ZMod.intCast_eq_intCast_iff ((u : ZMod (N * c.natAbs)).val : ℤ) 1 N).1
      (by rw [Int.cast_natCast, Int.cast_one]; exact hu)
  · have hcop := ZMod.val_coe_unit_coprime u
    have h2 : Nat.Coprime (u : ZMod (N * c.natAbs)).val c.natAbs :=
      Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _) hcop
    change Nat.gcd c.natAbs ((u : ZMod (N * c.natAbs)).val : ℤ).natAbs = 1
    rw [Int.natAbs_natCast]
    exact h2.symm

private lemma p8c_reindex {N : ℕ} {c : ℤ} [NeZero (N * c.natAbs)]
    (A : ℤ → ℤ) (hA : ∀ d ∈ dcSet N c, A d * d ≡ 1 [ZMOD (N : ℤ) * |c|])
    (f : ℤ → ℤ → ℂ) (G : (ZMod (N * c.natAbs))ˣ → ℂ)
    (hG : ∀ d a : ℤ, ∀ u : (ZMod (N * c.natAbs))ˣ, (d : ZMod (N * c.natAbs)) = u →
      (a : ZMod (N * c.natAbs)) = ↑u⁻¹ → f a d = G u) :
    ∑ d ∈ dcSet N c, f (A d) d = ∑ u : (ZMod (N * c.natAbs))ˣ,
      if (((u : ZMod (N * c.natAbs)).val : ℕ) : ZMod N) = 1 then G u else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ => (((u : ZMod (N * c.natAbs)).val : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro u hu
    exact p8c_mem u (Finset.mem_filter.1 hu).2
  · intro u1 _ u2 _ h
    exact Units.ext (ZMod.val_injective _ (by exact_mod_cast h))
  · intro d hd
    have hmul := p8c_inv A hA d hd
    have hd' := hd
    unfold dcSet at hd'
    rw [Finset.mem_filter, Finset.mem_Ico] at hd'
    obtain ⟨⟨h0, hlt⟩, hcong, -⟩ := hd'
    have h1 : ((N * c.natAbs : ℕ) : ℤ) = (N : ℤ) * |c| := by
      rw [Nat.cast_mul, Int.natCast_natAbs]
    let u : (ZMod (N * c.natAbs))ˣ :=
      ⟨(d : ZMod (N * c.natAbs)), (A d : ZMod (N * c.natAbs)), (mul_comm _ _).trans hmul, hmul⟩
    have hv : (((d : ZMod (N * c.natAbs)).val : ℕ) : ℤ) = d := by
      rw [ZMod.val_intCast]
      exact Int.emod_eq_of_lt h0 (by rw [h1]; exact hlt)
    refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hv⟩
    change (((d : ZMod (N * c.natAbs)).val : ℕ) : ZMod N) = 1
    rw [← Int.cast_natCast, hv]
    have h := (ZMod.intCast_eq_intCast_iff d 1 N).2 hcong
    rw [Int.cast_one] at h
    exact h
  · intro u hu
    have hmem := p8c_mem u (Finset.mem_filter.1 hu).2
    have hmul := p8c_inv A hA _ hmem
    have hd : ((((u : ZMod (N * c.natAbs)).val : ℕ) : ℤ) : ZMod (N * c.natAbs)) = u := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hd] at hmul
    exact (hG _ _ u hd (Units.eq_inv_of_mul_eq_one_right hmul)).symm

private lemma p8c_gcd {q : ℕ} [NeZero q] {m σ : ℤ} (hm : m ≠ 0) (hσ : σ * σ = 1) :
    Nat.gcd q ((σ * m : ℤ) : ZMod q).val ≤ m.natAbs := by
  have h1 : ((Nat.gcd q ((σ * m : ℤ) : ZMod q).val : ℕ) : ℤ) ∣ (q : ℤ) :=
    Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  have h2 : ((Nat.gcd q ((σ * m : ℤ) : ZMod q).val : ℕ) : ℤ) ∣ (σ * m) % (q : ℤ) := by
    rw [← ZMod.val_intCast]
    exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
  have h3 : ((Nat.gcd q ((σ * m : ℤ) : ZMod q).val : ℕ) : ℤ) ∣ σ * m := by
    have h6 := dvd_add h2 (dvd_mul_of_dvd_left h1 ((σ * m) / (q : ℤ)))
    rwa [Int.emod_add_mul_ediv] at h6
  have h4 : ((Nat.gcd q ((σ * m : ℤ) : ZMod q).val : ℕ) : ℤ) ∣ m := by
    have h5 := dvd_mul_of_dvd_right h3 σ
    rwa [← mul_assoc, hσ, one_mul] at h5
  exact Nat.le_of_dvd (Int.natAbs_pos.2 hm) (Int.natCast_dvd.1 h4)

private theorem kl_bound {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : m ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hNc : (N : ℤ) ∣ c) (A : ℤ → ℤ) (hA : ∀ d ∈ dcSet N c, A d * d ≡ 1 [ZMOD (N : ℤ) * |c|]) :
    ‖∑ d ∈ dcSet N c, ee (m * ((A d : ℝ) + d) / (N * c))‖ ≤
      ((N * c.natAbs).divisors.card : ℝ) * Real.sqrt (N * c.natAbs) * Real.sqrt m.natAbs := by
  obtain ⟨_, _⟩ := hNc
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N * c.natAbs) := ⟨(Nat.mul_pos hN hcpos).ne'⟩
  have hσ : c.sign * c.sign = 1 := by
    rcases hc.lt_or_gt with h | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign_eq_one_of_pos h]
  have hqc : (N : ℝ) * c = c.sign * ((N * c.natAbs : ℕ) : ℝ) := by
    conv_lhs => rw [← Int.sign_mul_natAbs c]
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    ring
  set b : ZMod (N * c.natAbs) := ((c.sign * m : ℤ) : ZMod (N * c.natAbs)) with hb
  have hstep1 := p8c_reindex (N := N) (c := c) A hA
    (fun a d => ee (m * ((a : ℝ) + d) / (N * c)))
    (fun u => ZMod.stdAddChar (b * (u : ZMod (N * c.natAbs)) +
      b * ((u⁻¹ : (ZMod (N * c.natAbs))ˣ) : ZMod (N * c.natAbs))))
    (fun d a u hd ha => p8c_val hqc hσ d a u hd ha)
  have key : ∑ d ∈ dcSet N c, ee (m * ((A d : ℝ) + d) / (N * c)) =
      (1 / (N : ℂ)) * ∑ x : ZMod N, ZMod.stdAddChar (-x) *
        MetaMathlibExt.Kloosterman.complete ZMod.stdAddChar
          ((((x.val * c.natAbs : ℕ) : ZMod (N * c.natAbs)) + b).val : ZMod (N * c.natAbs))
          ((b.val : ℕ) : ZMod (N * c.natAbs)) := by
    refine hstep1.trans ?_
    rw [Finset.sum_congr rfl (fun u _ => p8c_orth N _ _), ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [MetaMathlibExt.Kloosterman.complete, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [p8c_shift N c.natAbs hcpos, mul_assoc, ← AddChar.map_add_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    congr 2
    ring
  have hB : ∀ x : ZMod N, ‖ZMod.stdAddChar (-x) *
        MetaMathlibExt.Kloosterman.complete ZMod.stdAddChar
          ((((x.val * c.natAbs : ℕ) : ZMod (N * c.natAbs)) + b).val : ZMod (N * c.natAbs))
          ((b.val : ℕ) : ZMod (N * c.natAbs))‖ ≤
      ((N * c.natAbs).divisors.card : ℝ) * Real.sqrt ((N * c.natAbs : ℕ) : ℝ) *
        Real.sqrt (Nat.gcd (N * c.natAbs) b.val) := by
    intro x
    rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    exact MetaMathlibExt.Kloosterman.norm_complete _ ZMod.injective_stdAddChar _ _
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [key, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun x _ => hB x))
    (norm_nonneg _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc]
  have h1 : ‖(1 / (N : ℂ))‖ * (N : ℝ) = 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    field_simp
  rw [h1, one_mul]
  have hg := p8c_gcd (q := N * c.natAbs) hm hσ
  push_cast
  gcongr

end

section

open scoped Pointwise in
private lemma p8d_card_divisors_mul_le (N c : ℕ) :
    ((N * c).divisors.card : ℝ) ≤ (N.divisors.card : ℝ) * (c.divisors.card : ℝ) := by
  have h : (N * c).divisors.card ≤ N.divisors.card * c.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  exact_mod_cast h

private lemma p8d_harm_nonneg (K : ℕ) : 0 ≤ ∑ a ∈ Finset.Icc 1 K, ((a : ℝ))⁻¹ :=
  Finset.sum_nonneg fun a _ => inv_nonneg.mpr (Nat.cast_nonneg a)

private lemma p8d_harm_le (K : ℕ) :
    ∑ a ∈ Finset.Icc 1 K, ((a : ℝ))⁻¹ ≤ 1 + Real.log K := by
  have h := harmonic_le_one_add_log K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

private lemma p8d_tau_term (c : ℕ) :
    ((c.divisors.card : ℝ) / c) =
      ∑ x ∈ c.divisorsAntidiagonal, ((x.1 : ℝ))⁻¹ * ((x.2 : ℝ))⁻¹ := by
  rw [Nat.sum_divisorsAntidiagonal (fun a b => ((a : ℝ))⁻¹ * ((b : ℝ))⁻¹)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdc : d ∣ c := Nat.dvd_of_mem_divisors hd
  have hc : (c : ℝ) = (d : ℝ) * ((c / d : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdc]
  rw [hc, Nat.cast_one, one_div, mul_inv]

private lemma p8d_tau_sum (K : ℕ) :
    ∑ c ∈ Finset.Icc 1 K, ((c.divisors.card : ℝ) / c) ≤
      (∑ a ∈ Finset.Icc 1 K, ((a : ℝ))⁻¹) ^ 2 := by
  rw [Finset.sum_congr rfl fun c _ => p8d_tau_term c, Finset.sum_sigma', sq,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn (fun x => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, p⟩ hx ⟨b, q⟩ hy hxy
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
      Nat.mem_divisorsAntidiagonal] at hx hy
    simp only at hxy
    subst hxy
    have hab : a = b := by rw [← hx.2.1, ← hy.2.1]
    subst hab
    rfl
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hy
    obtain ⟨⟨a, p⟩, ⟨ha, hp, ha0⟩, rfl⟩ := hy
    simp only [Finset.mem_Icc] at ha
    simp only at hp ha0
    have h1 : p.1 ≠ 0 := fun h => ha0 (by rw [← hp, h, zero_mul])
    have h2 : p.2 ≠ 0 := fun h => ha0 (by rw [← hp, h, mul_zero])
    have h1' : p.1 ≤ a := by rw [← hp]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h2)
    have h2' : p.2 ≤ a := by rw [← hp]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · intro x _
    exact le_refl _
  · intro y _ _
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem divisor_sum (N : ℕ) (_hN : 0 < N) (K : ℕ) :
    ∑ c ∈ Finset.Icc 1 K, ((N * c).divisors.card : ℝ) / Real.sqrt c ≤
      (N.divisors.card : ℝ) * Real.sqrt K * (1 + Real.log K) ^ 2 := by
  have hpt : ∀ c ∈ Finset.Icc 1 K, ((N * c).divisors.card : ℝ) / Real.sqrt c ≤
      ((N.divisors.card : ℝ) * Real.sqrt K) * ((c.divisors.card : ℝ) / c) := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hc
    have hcpos : (0 : ℝ) < c := by exact_mod_cast h1
    have hsq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
    have hcK : Real.sqrt c ≤ Real.sqrt K := Real.sqrt_le_sqrt (by exact_mod_cast h2)
    have key : 1 / Real.sqrt c ≤ Real.sqrt K / c := by
      rw [div_le_div_iff₀ hsq hcpos]
      calc (1 : ℝ) * c = Real.sqrt c * Real.sqrt c := by
              rw [one_mul, Real.mul_self_sqrt hcpos.le]
        _ ≤ Real.sqrt K * Real.sqrt c := mul_le_mul_of_nonneg_right hcK hsq.le
    calc ((N * c).divisors.card : ℝ) / Real.sqrt c
        = ((N * c).divisors.card : ℝ) * (1 / Real.sqrt c) := by rw [mul_one_div]
      _ ≤ ((N.divisors.card : ℝ) * (c.divisors.card : ℝ)) * (Real.sqrt K / c) :=
          mul_le_mul (p8d_card_divisors_mul_le N c) key (by positivity) (by positivity)
      _ = ((N.divisors.card : ℝ) * Real.sqrt K) * ((c.divisors.card : ℝ) / c) := by ring
  have hA : 0 ≤ (N.divisors.card : ℝ) * Real.sqrt K := by positivity
  calc ∑ c ∈ Finset.Icc 1 K, ((N * c).divisors.card : ℝ) / Real.sqrt c
      ≤ ∑ c ∈ Finset.Icc 1 K,
          ((N.divisors.card : ℝ) * Real.sqrt K) * ((c.divisors.card : ℝ) / c) :=
        Finset.sum_le_sum hpt
    _ = ((N.divisors.card : ℝ) * Real.sqrt K) *
          ∑ c ∈ Finset.Icc 1 K, ((c.divisors.card : ℝ) / c) := by rw [Finset.mul_sum]
    _ ≤ ((N.divisors.card : ℝ) * Real.sqrt K) * (∑ a ∈ Finset.Icc 1 K, ((a : ℝ))⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (p8d_tau_sum K) hA
    _ ≤ ((N.divisors.card : ℝ) * Real.sqrt K) * (1 + Real.log K) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (p8d_harm_nonneg K) (p8d_harm_le K) 2) hA

end

section

/-- The terms of the Poincaré-series inner product, indexed by the double-coset parameters. -/
private def p8e_F (N : ℕ) (m : ℤ) (Y : ℝ) (x : ℤ ⊕ (DCidx N × ℤ × ℤ)) : ℂ :=
  ∫ z, conj (testFn N m Y z) * testFn N m Y (dcMap N x • z)

/-- The contribution of the double coset with parameters `q = (c, d)`. -/
private def p8e_w (N : ℕ) (m : ℤ) (Y : ℝ) (q : ℤ × ℤ) : ℂ :=
  ee (m * ((gamDC N q.1 q.2 0 0 : ℝ) + q.2) / (N * q.1)) * Jc N m Y q.1

/-- The admissible lower-left entries `c` with `|c| ≤ K`. -/
private def p8e_C (N K : ℕ) : Finset ℤ :=
  (Finset.Icc (-(K : ℤ)) K).filter (fun c => c ≠ 0 ∧ (N : ℤ) ∣ c)

/-- The double-coset parameters `(c, d)` with `|c| ≤ K`. -/
private def p8e_R (N K : ℕ) : Finset (ℤ × ℤ) :=
  (p8e_C N K).biUnion (fun c => (dcSet N c).image (Prod.mk c))

private lemma p8e_mem_R {N K : ℕ} {q : ℤ × ℤ} :
    q ∈ p8e_R N K ↔ q.1 ∈ p8e_C N K ∧ q.2 ∈ dcSet N q.1 := by
  unfold p8e_R
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨hc, hd⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, h1, q.2, h2, rfl⟩

private lemma p8e_mem_R_of {N : ℕ} {Y : ℝ} {q : ℤ × ℤ} (h0 : q.1 ≠ 0) (hN : (N : ℤ) ∣ q.1)
    (hd : q.2 ∈ dcSet N q.1) (hY : |(q.1 : ℝ)| ≤ Y) : q ∈ p8e_R N ⌊Y⌋₊ := by
  rw [p8e_mem_R]
  refine ⟨?_, hd⟩
  have hK : q.1.natAbs ≤ ⌊Y⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hY
  have hK' : |q.1| ≤ (⌊Y⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hK
  have h2 := abs_le.mp hK'
  simp only [p8e_C, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨h2, h0, hN⟩

private lemma p8e_inr_hasSum {N : ℕ} (hN : 3 ≤ N) (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) :
    HasSum (fun y : DCidx N × ℤ × ℤ => p8e_F N m Y (.inr y))
      (∑' p : DCidx N, p8e_w N m Y p.1) := by
  set g := fun y : DCidx N × ℤ × ℤ => p8e_F N m Y (.inr y) with hg
  have hcs := fun p => dc_class_sum hN m hY p
  have hfib : ∀ p : DCidx N, HasSum (fun kl => g (p, kl)) (p8e_w N m Y p.1) := fun p => (hcs p).1
  have hfin : {p : DCidx N | |(p.1.1 : ℝ)| ≤ Y}.Finite := by
    apply ((p8e_R N ⌊Y⌋₊).finite_toSet.preimage Subtype.val_injective.injOn).subset
    intro p hp
    exact p8e_mem_R_of p.2.1 p.2.2.1 p.2.2.2 hp
  have hnorm : Summable (fun y => ‖g y‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun p => (hcs p).2.1, ?_⟩
    apply summable_of_hasFiniteSupport
    apply hfin.subset
    intro p hp
    by_contra hc
    apply hp
    simp only [Set.mem_ofPred_eq, not_le] at hc
    have h0 := (hcs p).2.2.2 hc
    have : ∀ kl : ℤ × ℤ, ‖g (p, kl)‖ = 0 := fun kl => by
      rw [hg]
      simp only [p8e_F]
      rw [h0 kl, norm_zero]
    simp only [this, tsum_zero]
  have hsum : Summable g := hnorm.of_norm
  have := hsum.hasSum.prod_fiberwise hfib
  rw [this.tsum_eq]
  exact hsum.hasSum

private lemma p8e_tsum_w {N : ℕ} (m : ℤ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑' p : DCidx N, p8e_w N m Y p.1 =
      ∑ c ∈ p8e_C N ⌊Y⌋₊, Jc N m Y c *
        ∑ d ∈ dcSet N c, ee (m * ((gamDC N c d 0 0 : ℝ) + d) / (N * c)) := by
  have hS : ∑' p : DCidx N, p8e_w N m Y p.1 =
      ∑' q : ℤ × ℤ, Set.indicator {q : ℤ × ℤ | q.1 ≠ 0 ∧ (N : ℤ) ∣ q.1 ∧ q.2 ∈ dcSet N q.1}
        (p8e_w N m Y) q :=
    tsum_subtype {q : ℤ × ℤ | q.1 ≠ 0 ∧ (N : ℤ) ∣ q.1 ∧ q.2 ∈ dcSet N q.1} (p8e_w N m Y)
  rw [hS, tsum_eq_sum (s := p8e_R N ⌊Y⌋₊)]
  · rw [Finset.sum_finset_product (p8e_R N ⌊Y⌋₊) (p8e_C N ⌊Y⌋₊) (dcSet N) (fun q => p8e_mem_R)]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [p8e_C, Finset.mem_filter] at hc
    rw [Set.indicator_of_mem (show ((c, d) : ℤ × ℤ) ∈
        {q : ℤ × ℤ | q.1 ≠ 0 ∧ (N : ℤ) ∣ q.1 ∧ q.2 ∈ dcSet N q.1} from ⟨hc.2.1, hc.2.2, hd⟩)]
    simp only [p8e_w]
    ring
  · intro q hq
    by_cases hmem : q ∈ {q : ℤ × ℤ | q.1 ≠ 0 ∧ (N : ℤ) ∣ q.1 ∧ q.2 ∈ dcSet N q.1}
    · rw [Set.indicator_of_mem hmem]
      by_cases hYc : Y < |(q.1 : ℝ)|
      · simp only [p8e_w]
        rw [(Jc_bound N m hY (c := (q.1 : ℝ)) (by exact_mod_cast hmem.1)).2 hYc, mul_zero]
      · exact absurd (p8e_mem_R_of hmem.1 hmem.2.1 hmem.2.2 (not_lt.1 hYc)) hq
    · exact Set.indicator_of_notMem hmem _

private lemma p8e_alg (x t a k n : ℝ) (hn : 0 < n) :
    x / n * (t * (a * Real.sqrt n) * k) = x * a * k * (t / Real.sqrt n) := by
  have hs := Real.mul_self_sqrt hn.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  generalize Real.sqrt n = s at hs hs0 ⊢
  subst hs
  field_simp

private lemma p8e_term {N : ℕ} (hN : 3 ≤ N) {m : ℤ} (hm : m ≠ 0) {Y : ℝ} (hY : 1 ≤ Y) {c : ℤ}
    (hc : c ≠ 0) (hNc : (N : ℤ) ∣ c) :
    ‖Jc N m Y c * ∑ d ∈ dcSet N c, ee (m * ((gamDC N c d 0 0 : ℝ) + d) / (N * c))‖ ≤
      Real.sqrt 2 * Y * Real.sqrt N * Real.sqrt m.natAbs *
        (((N * c.natAbs).divisors.card : ℝ) / Real.sqrt c.natAbs) := by
  rw [norm_mul]
  have h1 := (Jc_bound N m hY (c := (c : ℝ)) (by exact_mod_cast hc)).1
  have h2 := kl_bound (by omega) hm hc hNc (fun d => gamDC N c d 0 0)
    (fun d hd => (gamDC_spec (by omega) hc hNc hd).2.2.2)
  have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs] at h1
  have hn : (0 : ℝ) < c.natAbs := by
    have : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    exact_mod_cast this
  calc _ ≤ (Real.sqrt 2 * Y / c.natAbs) * (((N * c.natAbs).divisors.card : ℝ) *
        Real.sqrt (N * c.natAbs) * Real.sqrt m.natAbs) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      exact p8e_alg _ _ _ _ _ hn

private lemma p8e_sum_abs (N K : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ c ∈ p8e_C N K, g c.natAbs ≤ 2 * ∑ n ∈ Finset.Icc 1 K, g n := by
  set A := (Finset.Icc 1 K).image (fun n : ℕ => (n : ℤ)) with hA
  set B := (Finset.Icc 1 K).image (fun n : ℕ => -(n : ℤ)) with hB
  have hsub : p8e_C N K ⊆ A ∪ B := by
    intro c hc
    simp only [p8e_C, Finset.mem_filter, Finset.mem_Icc] at hc
    simp only [hA, hB, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rcases lt_or_gt_of_ne hc.2.1 with h | h
    · right
      exact ⟨c.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · left
      exact ⟨c.natAbs, ⟨by omega, by omega⟩, by omega⟩
  have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun c : ℤ => g c.natAbs)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, g x.natAbs := Finset.sum_nonneg (fun _ _ => hg _)
  have hAs : ∑ x ∈ A, g x.natAbs = ∑ n ∈ Finset.Icc 1 K, g n := by
    rw [hA, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    simp
  have hBs : ∑ x ∈ B, g x.natAbs = ∑ n ∈ Finset.Icc 1 K, g n := by
    rw [hB, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    simp
  calc ∑ c ∈ p8e_C N K, g c.natAbs ≤ ∑ c ∈ A ∪ B, g c.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg _)
    _ ≤ ∑ x ∈ A, g x.natAbs + ∑ x ∈ B, g x.natAbs := by linarith
    _ = 2 * ∑ n ∈ Finset.Icc 1 K, g n := by rw [hAs, hBs]; ring

private lemma p8e_YK {Y : ℝ} (hY : 1 ≤ Y) :
    Y * (Real.sqrt ⌊Y⌋₊ * (1 + Real.log ⌊Y⌋₊) ^ 2) ≤ Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hK1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
    have : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hY)
    exact_mod_cast this
  have hKY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hlog0 : 0 ≤ Real.log ⌊Y⌋₊ := Real.log_nonneg hK1
  have hlog : Real.log ⌊Y⌋₊ ≤ Real.log Y := Real.log_le_log (by linarith) hKY
  have hsq : Real.sqrt ⌊Y⌋₊ ≤ Real.sqrt Y := Real.sqrt_le_sqrt hKY
  have hpow : (1 + Real.log ⌊Y⌋₊) ^ 2 ≤ (1 + Real.log Y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h32 : Y ^ (3 / 2 : ℝ) = Y * Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hY0,
      Real.rpow_one]
  rw [h32, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hY0.le
  exact mul_le_mul hsq hpow (sq_nonneg _) (Real.sqrt_nonneg _)

private lemma p8e_norm_bound {N : ℕ} (hN : 3 ≤ N) {m : ℤ} (hm : m ≠ 0) {Y : ℝ} (hY : 1 ≤ Y) :
    ‖∑ c ∈ p8e_C N ⌊Y⌋₊, Jc N m Y c *
        ∑ d ∈ dcSet N c, ee (m * ((gamDC N c d 0 0 : ℝ) + d) / (N * c))‖ ≤
      2 * Real.sqrt 2 * Real.sqrt N * Real.sqrt m.natAbs * (N.divisors.card : ℝ) *
        (Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) := by
  set K := ⌊Y⌋₊ with hK
  set B : ℝ := Real.sqrt 2 * Y * Real.sqrt N * Real.sqrt m.natAbs with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Y := by linarith
    positivity
  set g : ℕ → ℝ := fun n => ((N * n).divisors.card : ℝ) / Real.sqrt n with hgdef
  have hg : ∀ n, 0 ≤ g n := fun n => by positivity
  have hdiv := divisor_sum N (by omega) K
  have hYK := p8e_YK hY
  rw [← hK] at hYK
  calc _ ≤ ∑ c ∈ p8e_C N K, ‖Jc N m Y c *
        ∑ d ∈ dcSet N c, ee (m * ((gamDC N c d 0 0 : ℝ) + d) / (N * c))‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ p8e_C N K, B * g c.natAbs := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        simp only [p8e_C, Finset.mem_filter] at hc
        exact p8e_term hN hm hY hc.2.1 hc.2.2
    _ = B * ∑ c ∈ p8e_C N K, g c.natAbs := by rw [Finset.mul_sum]
    _ ≤ B * (2 * ∑ n ∈ Finset.Icc 1 K, g n) :=
        mul_le_mul_of_nonneg_left (p8e_sum_abs N K g hg) hB0
    _ ≤ B * (2 * ((N.divisors.card : ℝ) * Real.sqrt K * (1 + Real.log K) ^ 2)) := by
        gcongr
    _ = 2 * Real.sqrt 2 * Real.sqrt N * Real.sqrt m.natAbs * (N.divisors.card : ℝ) *
        (Y * (Real.sqrt K * (1 + Real.log K) ^ 2)) := by rw [hB]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hYK (by positivity)

private theorem kloosterman_side {N : ℕ} (hN : 3 ≤ N) {m : ℤ} (hm : m ≠ 0) :
    ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
      (∑' γ : Gamma N, ∫ z, conj (testFn N m Y z) * testFn N m Y ((γ : SL(2, ℤ)) • z)).re ≤
        C * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) := by
  set D : ℝ := 2 * Real.sqrt 2 * Real.sqrt N * Real.sqrt m.natAbs * (N.divisors.card : ℝ)
    with hDdef
  refine ⟨N / 2 + D, fun Y hY => ?_⟩
  set e := Equiv.ofBijective _ (dc_bij hN)
  have h1 : (∑' γ : Gamma N, ∫ z, conj (testFn N m Y z) * testFn N m Y ((γ : SL(2, ℤ)) • z)) =
      ∑' x, p8e_F N m Y x :=
    (Equiv.tsum_eq e (fun γ : Gamma N =>
      ∫ z, conj (testFn N m Y z) * testFn N m Y ((γ : SL(2, ℤ)) • z))).symm
  have hs : HasSum (p8e_F N m Y) (((N * Y / 2 : ℝ) : ℂ) + ∑' p : DCidx N, p8e_w N m Y p.1) :=
    HasSum.sum (dc_zero_sum hN m hY) (p8e_inr_hasSum hN m hY)
  rw [h1, hs.tsum_eq, p8e_tsum_w m hY, Complex.add_re, Complex.ofReal_re]
  have hb := p8e_norm_bound hN hm hY
  have hre := Complex.re_le_norm (∑ c ∈ p8e_C N ⌊Y⌋₊, Jc N m Y c *
        ∑ d ∈ dcSet N c, ee (m * ((gamDC N c d 0 0 : ℝ) + d) / (N * c)))
  have hA : 0 ≤ Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  have hD : 0 ≤ D := by positivity
  have hDY : 0 ≤ D * Y := mul_nonneg hD (by linarith)
  have hNA : 0 ≤ (N / 2 : ℝ) * (Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) :=
    mul_nonneg (by positivity) hA
  rw [← hDdef] at hb
  nlinarith

end

section

/-- Growth comparison: `A Y^{2s}` cannot stay below `B (Y + Y^{3/2} (1 + log Y)^2)`. -/
private theorem mn_asymp {A B s : ℝ} (hA : 0 < A) (hs : 3 / 4 < s) (hs1 : s < 1) (Y₀ : ℝ)
    (h : ∀ Y : ℝ, Y₀ ≤ Y → A * Y ^ (2 * s) ≤ B * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2)) :
    False := by
  set δ := 2 * s - 3 / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by linarith
  -- bound on the right-hand side for Y ≥ 1
  have key : ∀ Y : ℝ, 1 ≤ Y →
      Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2 ≤ (1 + 4 / ε ^ 2) * Y ^ (3 / 2 + 2 * ε) := by
    intro Y hY
    have hY0 : 0 < Y := by linarith
    have hlog : Real.log Y ≤ Y ^ ε / ε := Real.log_le_rpow_div hY0.le hε0
    have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg hY
    have hYε : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε0.le
    have h1 : 1 + Real.log Y ≤ 2 * Y ^ ε / ε := by
      have : 1 ≤ Y ^ ε / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      have : 1 + Real.log Y ≤ Y ^ ε / ε + Y ^ ε / ε := by linarith
      linarith [show Y ^ ε / ε + Y ^ ε / ε = 2 * Y ^ ε / ε by ring]
    have h2 : (1 + Real.log Y) ^ 2 ≤ 4 / ε ^ 2 * Y ^ (2 * ε) := by
      have := pow_le_pow_left₀ (by linarith) h1 2
      calc (1 + Real.log Y) ^ 2 ≤ (2 * Y ^ ε / ε) ^ 2 := this
        _ = 4 / ε ^ 2 * (Y ^ ε) ^ 2 := by field_simp; ring
        _ = 4 / ε ^ 2 * Y ^ (2 * ε) := by
          congr 1
          rw [show (2 : ℝ) * ε = ε + ε by ring, Real.rpow_add hY0, sq]
    have h3 : Y ≤ Y ^ (3 / 2 + 2 * ε) := by
      calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ (3 / 2 + 2 * ε) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    have h4 : Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2 ≤ 4 / ε ^ 2 * Y ^ (3 / 2 + 2 * ε) := by
      calc Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2
          ≤ Y ^ (3 / 2 : ℝ) * (4 / ε ^ 2 * Y ^ (2 * ε)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 / ε ^ 2 * Y ^ (3 / 2 + 2 * ε) := by
          rw [Real.rpow_add hY0]; ring
    nlinarith
  -- pick Y large
  set B' := |B| * (1 + 4 / ε ^ 2) with hB'
  have hB'0 : 0 ≤ B' := by positivity
  -- Y ^ (2s) = Y ^ (3/2 + 2ε) * Y ^ (δ/2)
  obtain ⟨Y, hY1, hYY₀, hYbig⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ Y₀ ≤ Y ∧ B' < A * Y ^ (δ / 2) := by
    have ht : Filter.Tendsto (fun Y : ℝ => A * Y ^ (δ / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity)).const_mul_atTop hA
    obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
      ((ht.eventually_gt_atTop B').and (Filter.eventually_ge_atTop (max 1 Y₀)))
    exact ⟨max Y (max 1 Y₀), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _),
      (hY _ (le_max_left _ _)).1⟩
  have hY0 : 0 < Y := by linarith
  have hsplit : Y ^ (2 * s) = Y ^ (3 / 2 + 2 * ε) * Y ^ (δ / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; rw [hε, hδ]; ring
  have hpos : 0 < Y ^ (3 / 2 + 2 * ε) := Real.rpow_pos_of_pos hY0 _
  have hmain := h Y hYY₀
  have hR := key Y hY1
  have : A * Y ^ (2 * s) ≤ B' * Y ^ (3 / 2 + 2 * ε) := by
    calc A * Y ^ (2 * s) ≤ B * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) := hmain
      _ ≤ |B| * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) := by
        apply mul_le_mul_of_nonneg_right (le_abs_self B)
        have : 0 ≤ Y ^ (3 / 2 : ℝ) := by positivity
        positivity
      _ ≤ |B| * ((1 + 4 / ε ^ 2) * Y ^ (3 / 2 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left hR (abs_nonneg B)
      _ = B' * Y ^ (3 / 2 + 2 * ε) := by rw [hB']; ring
  rw [hsplit] at this
  nlinarith

/-- The two real components of the Fourier coefficient: whichever is nonzero at `y₀`
satisfies the same ODE and the comparison with the complex pairing. -/
private theorem mn_component {F : ℂ → ℂ} {N : ℕ} {m : ℤ} {c1 : ℝ → ℂ} {q : ℝ → ℝ}
    (hc1 : ∀ y : ℝ, 0 < y → HasDerivAt (coeff F N m) (c1 y) y ∧
      HasDerivAt c1 ((q y : ℂ) * coeff F N m y) y)
    (hL2 : IntegrableOn (fun y : ℝ => ‖coeff F N m y‖ ^ 2 / y ^ 2) (Set.Ioi 1))
    {y₀ : ℝ} (hne : coeff F N m y₀ ≠ 0) :
    ∃ u u' : ℝ → ℝ, (∀ y : ℝ, 0 < y → HasDerivAt u (u' y) y) ∧
      (∀ y : ℝ, 0 < y → HasDerivAt u' (q y * u y) y) ∧
      IntegrableOn (fun y : ℝ => u y ^ 2 / y ^ 2) (Set.Ioi 1) ∧ u y₀ ≠ 0 ∧
      ∀ A B : ℝ, 0 < A → A ≤ B →
        |∫ y in A..B, u y / y ^ 2| ≤
          ‖∫ y in A..B, ((1 / y ^ 2 : ℝ) : ℂ) * conj (coeff F N m y)‖ := by
  have hcont : ContinuousOn (coeff F N m) (Set.Ioi 0) := fun y hy =>
    (hc1 y hy).1.continuousAt.continuousWithinAt
  have hII : ∀ A B : ℝ, 0 < A → A ≤ B → IntervalIntegrable
      (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ) * conj (coeff F N m y)) MeasureTheory.volume A B := by
    intro A B hA hAB
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAB]
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hA hy.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0.ne'))
    · exact Complex.continuous_conj.continuousAt.comp (hcont.continuousAt (Ioi_mem_nhds hy0))
  have hmeas : MeasureTheory.AEStronglyMeasurable (coeff F N m)
      (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
    (hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  have hcm : ∀ g : ℂ → ℝ, Continuous g → MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ => g (coeff F N m y) ^ 2 / y ^ 2) (MeasureTheory.volume.restrict (Set.Ioi 1)) := by
    intro g hg
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro y hy
    have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div _ (continuousAt_id.pow 2) (pow_ne_zero 2 hy0.ne')
    exact (hg.continuousAt.comp (hcont.continuousAt (Ioi_mem_nhds hy0))).pow 2
  by_cases hre : (coeff F N m y₀).re ≠ 0
  · refine ⟨fun y => (coeff F N m y).re, fun y => (c1 y).re, ?_, ?_, ?_, hre, ?_⟩
    · intro y hy
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hc1 y hy).1
      simp only [Complex.reCLM_apply] at h
      convert h using 1
      rfl
    · intro y hy
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hc1 y hy).2
      simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at h
      convert h using 1
      rfl
    · refine hL2.mono' ?_ ?_
      · exact hcm Complex.re Complex.continuous_re
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    · intro A B hA hAB
      have h := Complex.reCLM.intervalIntegral_comp_comm (hII A B hA hAB)
      have : ∫ y in A..B, (coeff F N m y).re / y ^ 2 =
          Complex.re (∫ y in A..B, ((1 / y ^ 2 : ℝ) : ℂ) * conj (coeff F N m y)) := by
        rw [← Complex.reCLM_apply, ← h]
        congr 1; funext y
        simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, Complex.conj_re]
        ring
      rw [this]
      exact Complex.abs_re_le_norm _
  · push Not at hre
    have him : (coeff F N m y₀).im ≠ 0 := by
      intro h; exact hne (Complex.ext hre h)
    refine ⟨fun y => (coeff F N m y).im, fun y => (c1 y).im, ?_, ?_, ?_, him, ?_⟩
    · intro y hy
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hc1 y hy).1
      simp only [Complex.imCLM_apply] at h
      convert h using 1
      rfl
    · intro y hy
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hc1 y hy).2
      simp only [Complex.imCLM_apply, Complex.im_ofReal_mul] at h
      convert h using 1
      rfl
    · refine hL2.mono' ?_ ?_
      · exact hcm Complex.im Complex.continuous_im
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    · intro A B hA hAB
      have h := Complex.imCLM.intervalIntegral_comp_comm (hII A B hA hAB)
      have : ∫ y in A..B, (coeff F N m y).im / y ^ 2 =
          -Complex.im (∫ y in A..B, ((1 / y ^ 2 : ℝ) : ℂ) * conj (coeff F N m y)) := by
        rw [← Complex.imCLM_apply, ← h, ← intervalIntegral.integral_neg]
        congr 1; funext y
        simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, Complex.conj_im]
        ring
      rw [this, abs_neg]
      exact Complex.abs_im_le_norm _

/-- Selberg's `3/16` theorem in the model: no congruence subgroup has an eigenvalue in
`(0, 3/16)`. -/
private theorem mn_key (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ) (lam : ℝ)
    (hlam : IsEigenvalue Γ lam) (h0 : 0 < lam) (h1 : lam < 3 / 16) : False := by
  obtain ⟨N₀, hN₀, hΓN⟩ := hΓ
  set N : ℕ := 3 * N₀ with hNdef
  have hN : 3 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hGN : ∀ γ ∈ Gamma N, γ ∈ Γ := by
    intro γ hγ
    rw [CongruenceSubgroup.Gamma_mem] at hγ
    obtain ⟨h00, h01, h10, h11⟩ := hγ
    have hmod : ∀ x b : ℤ, (x : ZMod N) = (b : ZMod N) → x ≡ b [ZMOD (N₀ : ℤ)] := by
      intro x b hx
      have h := (ZMod.intCast_eq_intCast_iff x b N).mp hx
      have h3 : ((N : ℕ) : ℤ) = 3 * (N₀ : ℤ) := by rw [hNdef]; push_cast; ring
      rw [h3] at h
      exact Int.ModEq.of_mul_left 3 h
    apply hΓN
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hmod _ 1 (by simpa using h00)
    · simpa using hmod _ 0 (by simpa using h01)
    · simpa using hmod _ 0 (by simpa using h10)
    · simpa using hmod _ 1 (by simpa using h11)
  obtain ⟨f, hf0, ⟨F, hF, hfF⟩, hinvΓ, hL2, heig⟩ := hlam
  have hinv : ∀ γ ∈ Gamma N, ∀ z, f (γ • z) = f z := fun γ hγ => hinvΓ γ (hGN γ hγ)
  have hFc : ContinuousOn F {z | 0 < z.im} := hF.continuousOn
  have hfc : Continuous f := by
    have hfe : f = fun z : ℍ => F (z : ℂ) := funext hfF
    rw [hfe]
    exact hFc.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  have hL2' := l2_translate hfc hinvΓ hL2
  have hTN : T ^ (N : ℤ) ∈ Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
    simp
  have hper : ∀ z : ℍ, f ((T ^ (N : ℤ)) • z) = f z := hinv _ hTN
  obtain ⟨m, hm, y₀, hy₀, hne⟩ := exists_nonzero_mode hFc hfF hNpos hinv h0.ne' heig hf0
  obtain ⟨c1, hc1⟩ := coeff_ode hF hfF hNpos hper heig m
  have hL2c := coeff_L2 hFc hfF hNpos hL2' m
  set r : ℝ := Real.sqrt (1 / 4 - lam) with hrdef
  have hsq : r ^ 2 = 1 / 4 - lam := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 / 2 := by nlinarith
  have hr2 : 1 / 4 < r := by nlinarith
  set s : ℝ := 1 / 2 + r with hsdef
  have hs34 : 3 / 4 < s := by rw [hsdef]; linarith
  have hs1 : s < 1 := by rw [hsdef]; linarith
  have hlam_s : lam = s * (1 - s) := by rw [hsdef]; linear_combination hsq
  set a : ℝ := 2 * π * m / N with ha_def
  have ha : a ≠ 0 := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    rw [ha_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm') hN'
  have hc1' : ∀ y : ℝ, 0 < y → HasDerivAt (coeff F N m) (c1 y) y ∧
      HasDerivAt c1 ((((fun y : ℝ => a ^ 2 - s * (1 - s) / y ^ 2) y : ℝ) : ℂ) *
        coeff F N m y) y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hc1 y hy
    refine ⟨h1, ?_⟩
    simp only [← hlam_s]
    exact h2
  obtain ⟨u, u', hu, hu', huL2, hune, hcomp⟩ := mn_component hc1' hL2c hne
  obtain ⟨ε, hε, v, hv, hlow⟩ := ode_lower ha hs1 hu hu' huL2 hy₀ hune
  obtain ⟨M, hM0, hM⟩ := unfold_cs hNpos hfc hinv hL2'
  obtain ⟨C, hC⟩ := kloosterman_side hN hm
  refine mn_asymp (A := ((N : ℝ) * v / 2 ^ (1 + s)) ^ 2) (B := M * C) ?_ hs34 hs1
    (max 1 (2 / y₀)) ?_
  · have : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  intro Y hY
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := by linarith
  have hYy : 2 / Y ≤ y₀ := by
    have h2 := le_trans (le_max_right _ _) hY
    rw [div_le_iff₀ hY0]
    rw [div_le_iff₀ hy₀] at h2
    linarith
  obtain ⟨hmeas, hbd, hK⟩ := testFn_props hNpos m hY0
  obtain ⟨-, hineq⟩ := hM (testFn N m Y) hmeas ⟨1, hbd⟩ hK
  have hpair := pairing_eq hFc hfF hNpos m hY0
  have hRe := hC Y hY1
  have hA : 0 < 1 / Y := by positivity
  have hAB : 1 / Y ≤ 2 / Y := div_le_div_of_nonneg_right (by norm_num) hY0.le
  have hucont : ContinuousOn u (Set.Ioi 0) := fun y hy =>
    (hu y hy).continuousAt.continuousWithinAt
  have hlowint : v * Y ^ s / 2 ^ (1 + s) ≤ |∫ y in (1 / Y)..(2 / Y), u y / y ^ 2| := by
    have hint : ∫ _ in (1 / Y)..(2 / Y), v * (2 / Y) ^ (-(1 + s)) ≤
        ∫ y in (1 / Y)..(2 / Y), ε * (u y / y ^ 2) := by
      apply intervalIntegral.integral_mono_on hAB intervalIntegrable_const
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hAB]
        intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le hA hy.1
        apply ContinuousAt.continuousWithinAt
        apply continuousAt_const.mul
        exact (hucont.continuousAt (Ioi_mem_nhds hy0)).div (continuousAt_id.pow 2)
          (pow_ne_zero 2 hy0.ne')
      · intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le hA hy.1
        have hl := hlow y hy0 (le_trans hy.2 hYy)
        calc v * (2 / Y) ^ (-(1 + s)) ≤ v * y ^ (-(1 + s)) := by
              apply mul_le_mul_of_nonneg_left _ hv.le
              exact Real.rpow_le_rpow_of_nonpos hy0 hy.2 (by linarith)
          _ = v * y ^ (1 - s) / y ^ 2 := by
              rw [mul_div_assoc]
              congr 1
              rw [show -(1 + s) = (1 - s) - 2 by ring, Real.rpow_sub hy0]
              norm_cast
          _ ≤ ε * u y / y ^ 2 := div_le_div_of_nonneg_right hl (sq_nonneg _)
          _ = ε * (u y / y ^ 2) := by ring
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hint
    have hval : (2 / Y - 1 / Y) • (v * (2 / Y) ^ (-(1 + s))) = v * Y ^ s / 2 ^ (1 + s) := by
      rw [smul_eq_mul, Real.rpow_neg (by positivity), Real.div_rpow (by norm_num) hY0.le,
        Real.rpow_add hY0, Real.rpow_one]
      have h2 : (0 : ℝ) < 2 ^ (1 + s) := by positivity
      have hYs : (0 : ℝ) < Y ^ s := by positivity
      field_simp
      ring
    rw [hval] at hint
    refine hint.trans ?_
    rcases hε with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have hnorm : (N : ℝ) * (v * Y ^ s / 2 ^ (1 + s)) ≤ ‖∫ z, testFn N m Y z * conj (f z)‖ := by
    rw [hpair, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hlowint.trans (hcomp _ _ hA hAB)) (Nat.cast_nonneg N)
  have hsq2 : ((N : ℝ) * v / 2 ^ (1 + s)) ^ 2 * Y ^ (2 * s) =
      ((N : ℝ) * (v * Y ^ s / 2 ^ (1 + s))) ^ 2 := by
    rw [show (2 * s) = s + s by ring, Real.rpow_add hY0]; ring
  have hpos : 0 ≤ (N : ℝ) * (v * Y ^ s / 2 ^ (1 + s)) := by positivity
  calc ((N : ℝ) * v / 2 ^ (1 + s)) ^ 2 * Y ^ (2 * s)
      ≤ ‖∫ z, testFn N m Y z * conj (f z)‖ ^ 2 := by
        rw [hsq2]; exact pow_le_pow_left₀ hpos hnorm 2
    _ ≤ M * (∑' γ : Gamma N, ∫ z, conj (testFn N m Y z) *
          testFn N m Y ((γ : SL(2, ℤ)) • z)).re := hineq
    _ ≤ M * (C * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hRe hM0
    _ = M * C * (Y + Y ^ (3 / 2 : ℝ) * (1 + Real.log Y) ^ 2) := by ring

end

end

@[expose] public section

/-- **Selberg's bound on the spectral-gap constant.** Selberg's congruence spectral-gap constant
$C_{61}$ is at most $1/4$.

Source: Selberg's theorem `λ₁(Γ) ≥ 3/16`, catalogue upper row
`C₆₁ ≤ 1/4`. -/
theorem selbergUpperBound_wanted :
    selbergConstant ≤ 1 / 4 := by
  apply csSup_le selbergGaps_nonempty
  rintro y ⟨Γ, hΓ, rfl⟩
  apply csSup_le (exceptionalGaps_nonempty Γ)
  rintro t (rfl | ⟨lam, hlam, hpos, hlt, rfl⟩)
  · norm_num
  · have h316 : 3 / 16 ≤ lam := by
      by_contra h
      exact mn_key Γ hΓ lam hlam hpos (lt_of_not_ge h)
    have h16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (1 / 4 - lam) ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 := h16

end

end MathlibExt.NumberTheory.SelbergSpectralGap
