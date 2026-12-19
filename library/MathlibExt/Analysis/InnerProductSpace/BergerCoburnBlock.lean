/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A Berger–Coburn block: nonnegative heat transform, small Toeplitz form

In the normalization of `FockBergerCoburn` (`dμ = (2π)^{-1} e^{-|z|²/2} dA`,
`H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`), we build for every `R > 0` a bounded measurable
symbol `g_R` whose heat transform is a nonnegative kernel with `H_{1/4} g_R(0) = 1`, while its
Toeplitz form is at most `√2 / R` on the span of the coherent states. The heat transform of a plane
wave is `H_{1/4} e_ξ = e^{-|ξ|²/4} e_ξ`, so
`g_R = (πR²)^{-2} ∫_{B_R × B_R} e^{|ξ-η|²/4} e_{ξ-η} dξ dη`
has `H_{1/4} g_R = |∫_{B_R} e_ξ dξ|² / (πR²)²` (on the Fourier side, the tent `1_{B_R} ⋆ 1_{-B_R}`
normalized to mass one). For the Toeplitz form, Fubini gives
`∫ g_R f φ̄ dμ = (πR²)^{-2} ∫_{B_R × B_R} e^{|ξ-η|²/4} ⟨e_{ξ-η} f, φ⟩ dξ dη`, and Cauchy–Schwarz on
`B_R × B_R` together with the **Moyal identity**
`∫ e^{|ζ|²/2} |⟨e_ζ f, φ⟩|² dζ = 2π ‖f‖² ‖φ‖²` (proved on the span of the coherent states by
Gaussian integrals, with no Bargmann transform) gives the bound `√2 / R`.

## Main results

* `integral_gaussC` : `∫ e^{-b|z|² + αz + βz̄} dA = (π/b) e^{αβ/b}`.
* `matrixCoeff_eq` : `⟨e_ξ k_a, k_b⟩ = e^{(ā + iξ̄)(b + iξ)/2 - |a|²/4 - |b|²/4}`.
* `integral_moyal_term`, `integral_moyalDensity` : the Moyal identity, for coherent states and
  for finite combinations of them.
* `heatTransform_blockSymbol`, `heatTransform_blockSymbol_nonneg`,
  `heatTransform_blockSymbol_zero` : `H_{1/4} g_R = |∫_{B_R} e_ξ|² / (πR²)² ≥ 0`, equal to `1` at
  the origin.
* `norm_integral_blockSymbol_combo_le`, `toeplitzBounded_blockSymbol` : the Toeplitz form of
  `g_R` is bounded by `√2 / R`.
* `norm_blockSymbol_le`, `integrable_blockSymbol_mul_coherent_sq` : `|g_R| ≤ e^{R²}`, so `g_R` is
  admissible.
* `bergerCoburn_block` : the package of the above; `exists_block_heat_gt` : no constant bounds
  `H_{1/4} g` by a multiple of the Toeplitz norm.

These blocks are the input of the summation step in `BergerCoburnSum`
(cf. Looi, arXiv:2601.20859v1): translated far apart and weighted so that the Toeplitz norms are
summable while the heat transforms add up to an unbounded function.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock

open MeasureTheory Complex MathlibExt.Analysis.BergerCoburnHeatFlowWanted
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open scoped ComplexOrder

/-! ### Gaussian integrals on `ℂ` with holomorphic and antiholomorphic linear terms -/

/-- The Gaussian `e^{-b|z|² + αz + βz̄}` read in real coordinates `z = v₀ + v₁ i`. -/
theorem gaussC_comp_equivPi (b : ℝ) (α β : ℂ) (v : Fin 2 → ℝ) :
    cexp (-(b : ℂ) * (‖measurableEquivPi.symm v‖ : ℂ) ^ 2 + α * measurableEquivPi.symm v +
        β * (starRingEnd ℂ) (measurableEquivPi.symm v)) =
      cexp (-(b : ℂ) * ∑ i, ((v i : ℝ) : ℂ) ^ 2 +
        ∑ i, (![α + β, I * (α - β)] : Fin 2 → ℂ) i * (v i : ℝ)) := by
  rw [measurableEquivPi_symm_apply]
  have hn : (‖((v 0 : ℝ) : ℂ) + (v 1 : ℝ) * I‖ : ℂ) ^ 2 = (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    push_cast; ring
  rw [hn]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem integrable_gaussC {b : ℝ} (hb : 0 < b) (α β : ℂ) :
    Integrable (fun z : ℂ => cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z)) := by
  rw [← (Complex.volume_preserving_equiv_pi.symm _).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp only [Function.comp_def, gaussC_comp_equivPi]
  exact GaussianFourier.integrable_cexp_neg_mul_sum_add (by simpa using hb) _

/-- For `0 < b`, `∫ e^{-b|z|² + αz + βz̄} dA = (π/b) e^{αβ/b}`. -/
theorem integral_gaussC {b : ℝ} (hb : 0 < b) (α β : ℂ) :
    ∫ z : ℂ, cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z) =
      (Real.pi / b : ℂ) * cexp (α * β / b) := by
  rw [← (Complex.volume_preserving_equiv_pi.symm _).integral_comp'
    (fun z : ℂ => cexp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 + α * z + β * (starRingEnd ℂ) z))]
  simp only [gaussC_comp_equivPi]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hb)]
  have hcard : ((Fintype.card (Fin 2) : ℂ) / 2) = 1 := by simp
  rw [hcard, Complex.cpow_one]
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  congr 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Plane waves against coherent states -/

/-- The plane wave `e_ξ(z) = e^{i⟨ξ, z⟩}` (real inner product on `ℂ ≅ ℝ²`). -/
noncomputable def planeWave (ξ z : ℂ) : ℂ := cexp (I * (inner ℝ ξ z : ℝ))

@[fun_prop]
theorem Continuous.planeWave {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => planeWave (f x) (g x) := by
  unfold BergerCoburnBlock.planeWave; fun_prop

theorem continuous_planeWave : Continuous fun p : ℂ × ℂ => planeWave p.1 p.2 := by
  fun_prop

theorem norm_planeWave (ξ z : ℂ) : ‖planeWave ξ z‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem planeWave_zero_right (ξ : ℂ) : planeWave ξ 0 = 1 := by simp [planeWave]

theorem planeWave_zero_left (z : ℂ) : planeWave 0 z = 1 := by simp [planeWave]

theorem ofReal_inner (ξ z : ℂ) :
    ((inner ℝ ξ z : ℝ) : ℂ) = ((starRingEnd ℂ) ξ * z + ξ * (starRingEnd ℂ) z) / 2 := by
  rw [Complex.inner, Complex.re_eq_add_conj]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- `e_{ξ - η}(z) = e_ξ(z) · conj (e_η(z))`. -/
theorem planeWave_sub (ξ η z : ℂ) :
    planeWave (ξ - η) z = planeWave ξ z * (starRingEnd ℂ) (planeWave η z) := by
  unfold planeWave
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The plane-wave matrix coefficient `⟨e_ξ k_a, k_b⟩ = ∫ e_ξ k_a k̄_b dμ`. -/
noncomputable def matrixCoeff (ξ a b : ℂ) : ℂ :=
  ∫ z, planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z) ∂fockMeasure

/-- The integrand of `matrixCoeff` against Lebesgue measure is a Gaussian. -/
theorem fockDensity_smul_planeWave_coherent (ξ a b z : ℂ) :
    fockDensity z • (planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z)) =
      ((2 * Real.pi)⁻¹ : ℂ) * cexp (-(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) *
        cexp (-((1 / 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) / 2 * z +
          (b + I * ξ) / 2 * (starRingEnd ℂ) z) := by
  simp only [fockDensity, planeWave, coherent, Complex.real_smul, ← Complex.exp_conj, ofReal_inner]
  simp only [map_sub, map_mul, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
    map_ofNat]
  push_cast
  rw [mul_assoc ((2 * (Real.pi : ℂ))⁻¹), mul_assoc ((2 * (Real.pi : ℂ))⁻¹)]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem integrable_planeWave_coherent (ξ a b : ℂ) :
    Integrable (fun z => planeWave ξ z * coherent a z * (starRingEnd ℂ) (coherent b z))
      fockMeasure := by
  rw [integrable_fockMeasure_iff]
  simp only [fockDensity_smul_planeWave_coherent]
  exact (integrable_gaussC (by norm_num) _ _).const_mul _

/-- **Plane-wave matrix coefficients of coherent states:**
`⟨e_ξ k_a, k_b⟩ = e^{(ā + i ξ̄)(b + i ξ)/2 - |a|²/4 - |b|²/4}`. -/
theorem matrixCoeff_eq (ξ a b : ℂ) :
    matrixCoeff ξ a b = cexp (((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 -
      (‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) := by
  rw [matrixCoeff, integral_fockMeasure]
  simp only [fockDensity_smul_planeWave_coherent]
  rw [integral_const_mul, integral_gaussC (by norm_num)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (-(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) =
      ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 - (‖a‖ : ℂ) ^ 2 / 4 -
        (‖b‖ : ℂ) ^ 2 / 4 - ((starRingEnd ℂ) a + I * (starRingEnd ℂ) ξ) * (b + I * ξ) / 2 by ring,
    Complex.exp_sub (_ - _ - _)]
  push_cast
  field_simp

theorem continuous_matrixCoeff (a b : ℂ) : Continuous fun ξ => matrixCoeff ξ a b := by
  simp only [matrixCoeff_eq]; fun_prop

/-! ### The Moyal identity for coherent states -/

/-- The Gaussian weight `e^{|ζ|²/2}` that undoes the plane-wave damping. -/
noncomputable def moyalWeight (ζ : ℂ) : ℂ := (Real.exp (‖ζ‖ ^ 2 / 2) : ℂ)

theorem moyal_term_pointwise (ξ a b c d : ℂ) :
    moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) =
      cexp (((starRingEnd ℂ) a * b + c * (starRingEnd ℂ) d) / 2 -
          ((‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2 + (‖c‖ : ℂ) ^ 2 + (‖d‖ : ℂ) ^ 2) / 4) *
        cexp (-((1 / 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          I * ((starRingEnd ℂ) a - (starRingEnd ℂ) d) / 2 * ξ +
          I * (b - c) / 2 * (starRingEnd ℂ) ξ) := by
  simp only [moyalWeight, matrixCoeff_eq, ← Complex.exp_conj, Complex.ofReal_exp]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_mul, map_add, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  have hI := Complex.I_sq
  have hξ := Complex.mul_conj' ξ
  push_cast
  linear_combination (ξ * (starRingEnd ℂ) ξ) * hI - hξ

theorem integrable_moyal_term (a b c d : ℂ) :
    Integrable fun ξ =>
      moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) := by
  simp only [moyal_term_pointwise]
  exact (integrable_gaussC (by norm_num) _ _).const_mul _

/-- **Moyal identity, coherent-state form:**
`∫ e^{|ξ|²/2} ⟨e_ξ k_a, k_b⟩ conj ⟨e_ξ k_c, k_d⟩ dξ = 2π ⟨k_a, k_c⟩ conj ⟨k_b, k_d⟩`. -/
theorem integral_moyal_term (a b c d : ℂ) :
    ∫ ξ, moyalWeight ξ * matrixCoeff ξ a b * (starRingEnd ℂ) (matrixCoeff ξ c d) =
      2 * Real.pi * (∫ z, coherent a z * (starRingEnd ℂ) (coherent c z) ∂fockMeasure) *
        (starRingEnd ℂ) (∫ z, coherent b z * (starRingEnd ℂ) (coherent d z) ∂fockMeasure) := by
  simp only [moyal_term_pointwise]
  rw [integral_const_mul, integral_gaussC (by norm_num), integral_coherent_mul_conj,
    integral_coherent_mul_conj, ← Complex.exp_conj]
  push_cast
  rw [mul_comm (cexp _) _, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  · ring
  · simp only [map_sub, map_mul, map_div₀, Complex.conj_conj, map_pow, Complex.conj_ofReal,
      map_ofNat]
    have hI := Complex.I_sq
    field_simp
    linear_combination ((4 : ℂ) * ((starRingEnd ℂ) a - (starRingEnd ℂ) d) * (b - c)) * hI

/-! ### The Moyal identity on the span of the coherent states -/

/-- The plane-wave form `⟨e_ξ f, φ⟩ = ∫ e_ξ f φ̄ dμ`. -/
noncomputable def formCoeff (f φ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∫ z, planeWave ξ z * f z * (starRingEnd ℂ) (φ z) ∂fockMeasure

theorem matrixCoeff_zero (a b : ℂ) :
    matrixCoeff 0 a b = ∫ z, coherent a z * (starRingEnd ℂ) (coherent b z) ∂fockMeasure := by
  simp [matrixCoeff, planeWave_zero_left]

theorem formCoeff_zero (f : ℂ → ℂ) :
    formCoeff f f 0 = ((∫ z, ‖f z‖ ^ 2 ∂fockMeasure : ℝ) : ℂ) := by
  simp only [formCoeff, planeWave_zero_left, one_mul, Complex.mul_conj', ← Complex.ofReal_pow]
  exact integral_ofReal

theorem formCoeff_combo {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) (ξ : ℂ) :
    formCoeff (combo a c) (combo b d) ξ =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (d j) * matrixCoeff ξ (a i) (b j) := by
  have hpt : ∀ z, planeWave ξ z * combo a c z * (starRingEnd ℂ) (combo b d z) =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (d j) *
        (planeWave ξ z * coherent (a i) z * (starRingEnd ℂ) (coherent (b j) z)) := by
    intro z
    simp only [combo, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [formCoeff]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_planeWave_coherent _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_planeWave_coherent _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, matrixCoeff]

theorem continuous_formCoeff_combo {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Continuous (formCoeff (combo a c) (combo b d)) := by
  have : formCoeff (combo a c) (combo b d) =
      fun ξ => ∑ i, ∑ j, c i * (starRingEnd ℂ) (d j) * matrixCoeff ξ (a i) (b j) :=
    funext (formCoeff_combo a c b d)
  rw [this]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_matrixCoeff _ _)

theorem moyal_combo_pointwise {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) (ξ : ℂ) :
    moyalWeight ξ * formCoeff (combo a c) (combo b d) ξ *
        (starRingEnd ℂ) (formCoeff (combo a c) (combo b d) ξ) =
      ∑ i', ∑ j', ∑ i, ∑ j, (c i * (starRingEnd ℂ) (d j) * ((starRingEnd ℂ) (c i') * d j')) *
        (moyalWeight ξ * matrixCoeff ξ (a i) (b j) *
          (starRingEnd ℂ) (matrixCoeff ξ (a i') (b j'))) := by
  simp only [formCoeff_combo, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_moyal_combo {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable fun ξ => moyalWeight ξ * formCoeff (combo a c) (combo b d) ξ *
      (starRingEnd ℂ) (formCoeff (combo a c) (combo b d) ξ) := by
  simp_rw [moyal_combo_pointwise]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ =>
      (integrable_moyal_term _ _ _ _).const_mul _

theorem sum_four_perm {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → ι → κ → ℂ) :
    ∑ i', ∑ j', ∑ i, ∑ j, F i j i' j' = ∑ j, ∑ j', ∑ i, ∑ i', F i j i' j' := by
  calc _ = ∑ j', ∑ i', ∑ i, ∑ j, F i j i' j' := Finset.sum_comm
    _ = ∑ j', ∑ i, ∑ i', ∑ j, F i j i' j' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j', ∑ i, ∑ j, ∑ i', F i j i' j' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j', ∑ j, ∑ i, ∑ i', F i j i' j' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **Moyal identity on the span of the coherent states:**
`∫ e^{|ξ|²/2} |⟨e_ξ f, φ⟩|² dξ = 2π ‖f‖² ‖φ‖²` (complex form). -/
theorem integral_moyal_combo {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ∫ ξ, moyalWeight ξ * formCoeff (combo a c) (combo b d) ξ *
        (starRingEnd ℂ) (formCoeff (combo a c) (combo b d) ξ) =
      2 * Real.pi * formCoeff (combo a c) (combo a c) 0 *
        (starRingEnd ℂ) (formCoeff (combo b d) (combo b d) 0) := by
  set Ia : Fin m → Fin m → ℂ := fun i i' =>
    ∫ z, coherent (a i) z * (starRingEnd ℂ) (coherent (a i') z) ∂fockMeasure with hIa
  set Ib : Fin m' → Fin m' → ℂ := fun j j' =>
    ∫ z, coherent (b j) z * (starRingEnd ℂ) (coherent (b j') z) ∂fockMeasure with hIb
  have hL : ∀ i' j', ∫ ξ, ∑ i, ∑ j,
      (c i * (starRingEnd ℂ) (d j) * ((starRingEnd ℂ) (c i') * d j')) *
        (moyalWeight ξ * matrixCoeff ξ (a i) (b j) *
          (starRingEnd ℂ) (matrixCoeff ξ (a i') (b j'))) =
      ∑ i, ∑ j, (c i * (starRingEnd ℂ) (d j) * ((starRingEnd ℂ) (c i') * d j')) *
        (2 * Real.pi * Ia i i' * (starRingEnd ℂ) (Ib j j')) := by
    intro i' j'
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_moyal_term _ _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (integrable_moyal_term _ _ _ _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_moyal_term]
  simp_rw [moyal_combo_pointwise]
  rw [integral_finsetSum _ fun i' _ => integrable_finsetSum _ fun j' _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_moyal_term _ _ _ _).const_mul _]
  rw [Finset.sum_congr rfl fun i' _ => (integral_finsetSum _ fun j' _ =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_moyal_term _ _ _ _).const_mul _)]
  simp only [hL]
  rw [sum_four_perm]
  simp only [formCoeff_combo, matrixCoeff_zero, map_sum, map_mul, Complex.conj_conj,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

/-- The weighted plane-wave energy `h(ξ) = e^{|ξ|²/2} |⟨e_ξ f, φ⟩|²`. -/
noncomputable def moyalDensity (f φ : ℂ → ℂ) (ξ : ℂ) : ℝ :=
  Real.exp (‖ξ‖ ^ 2 / 2) * ‖formCoeff f φ ξ‖ ^ 2

theorem moyalDensity_nonneg (f φ : ℂ → ℂ) (ξ : ℂ) : 0 ≤ moyalDensity f φ ξ := by
  unfold moyalDensity; positivity

theorem ofReal_moyalDensity (f φ : ℂ → ℂ) (ξ : ℂ) :
    ((moyalDensity f φ ξ : ℝ) : ℂ) =
      moyalWeight ξ * formCoeff f φ ξ * (starRingEnd ℂ) (formCoeff f φ ξ) := by
  rw [moyalDensity, mul_assoc, Complex.mul_conj', moyalWeight]
  push_cast; ring

theorem integrable_moyalDensity {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable (moyalDensity (combo a c) (combo b d)) := by
  have h := (integrable_moyal_combo a c b d).re
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← ofReal_moyalDensity]
  exact Complex.ofReal_re _

theorem continuous_moyalDensity {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Continuous (moyalDensity (combo a c) (combo b d)) := by
  have := continuous_formCoeff_combo a c b d
  unfold moyalDensity; fun_prop

/-- **Moyal identity**, real form:
`∫ e^{|ξ|²/2} |⟨e_ξ f, φ⟩|² dξ = 2π ‖f‖²_{L²(μ)} ‖φ‖²_{L²(μ)}` for `f, φ` in the span. -/
theorem integral_moyalDensity {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ∫ ξ, moyalDensity (combo a c) (combo b d) ξ =
      2 * Real.pi * (∫ z, ‖combo a c z‖ ^ 2 ∂fockMeasure) *
        ∫ z, ‖combo b d z‖ ^ 2 ∂fockMeasure := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [ofReal_moyalDensity]
  rw [integral_moyal_combo, formCoeff_zero, formCoeff_zero, Complex.conj_ofReal]
  push_cast; ring

/-! ### The block -/

/-- Lebesgue measure on `Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R`. -/
noncomputable def blockMeasure (R : ℝ) : Measure (ℂ × ℂ) :=
  (volume : Measure (ℂ × ℂ)).restrict (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R)

/-- The area `πR²` of `B_R`. -/
noncomputable def blockArea (R : ℝ) : ℝ := Real.pi * R ^ 2

/-- The amplitude `e^{|ξ - η|²/4}`, which undoes the heat damping of `e_{ξ-η}`. -/
noncomputable def blockAmp (p : ℂ × ℂ) : ℂ := (Real.exp (‖p.1 - p.2‖ ^ 2 / 4) : ℂ)

/-- **The Berger–Coburn block**
`g_R(z) = (πR²)^{-2} ∫_{B_R × B_R} e^{|ξ-η|²/4} e^{i⟨ξ-η, z⟩} dξ dη`.
Its heat transform is the Fejér-type kernel `|∫_{B_R} e_ξ(z) dξ|² / (πR²)²` (the tent
`1_{B_R} ⋆ 1_{-B_R}` on the Fourier side), while its Toeplitz form is `O(1/R)`. -/
noncomputable def blockSymbol (R : ℝ) (z : ℂ) : ℂ :=
  ((blockArea R ^ 2)⁻¹ : ℝ) * ∫ p, blockAmp p * planeWave (p.1 - p.2) z ∂blockMeasure R

theorem blockMeasure_eq_prod (R : ℝ) :
    blockMeasure R =
      (volume.restrict (Metric.ball (0 : ℂ) R)).prod (volume.restrict (Metric.ball (0 : ℂ) R)) := by
  rw [blockMeasure, Measure.prod_restrict, Measure.volume_eq_prod]

instance (R : ℝ) : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

instance (R : ℝ) : IsFiniteMeasure (blockMeasure R) := by
  rw [blockMeasure_eq_prod]; infer_instance

theorem real_disk_univ {R : ℝ} (hR : 0 < R) :
    (volume.restrict (Metric.ball (0 : ℂ) R)).real Set.univ = blockArea R := by
  rw [measureReal_def, Measure.restrict_apply_univ, Complex.volume_ball, blockArea,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]
  simp [mul_comm]

theorem real_blockMeasure_univ {R : ℝ} (hR : 0 < R) :
    (blockMeasure R).real Set.univ = blockArea R ^ 2 := by
  rw [blockMeasure_eq_prod, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, real_disk_univ hR, sq]

theorem blockArea_pos {R : ℝ} (hR : 0 < R) : 0 < blockArea R := by
  unfold blockArea; positivity

theorem ae_blockMeasure_mem (R : ℝ) :
    ∀ᵐ p ∂blockMeasure R, p.1 ∈ Metric.ball (0 : ℂ) R ∧ p.2 ∈ Metric.ball (0 : ℂ) R :=
  ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)

theorem norm_sub_lt_of_mem_disk {R : ℝ} {ξ η : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) R) (hη : η ∈ Metric.ball (0 : ℂ) R) :
    ‖ξ - η‖ < 2 * R := by
  simp only [Metric.mem_ball, dist_zero_right] at hξ hη
  linarith [norm_sub_le ξ η]

theorem norm_blockAmp_le {R : ℝ} {p : ℂ × ℂ}
    (hp : p.1 ∈ Metric.ball (0 : ℂ) R ∧ p.2 ∈ Metric.ball (0 : ℂ) R) :
    ‖blockAmp p‖ ≤ Real.exp (R ^ 2) := by
  rw [blockAmp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  have h := norm_sub_lt_of_mem_disk hp.1 hp.2
  have h0 := norm_nonneg (p.1 - p.2)
  nlinarith

theorem continuous_blockAmp : Continuous blockAmp := by unfold blockAmp; fun_prop

theorem integrable_blockAmp (R : ℝ) : Integrable blockAmp (blockMeasure R) :=
  Integrable.of_bound continuous_blockAmp.aestronglyMeasurable (Real.exp (R ^ 2))
    ((ae_blockMeasure_mem R).mono fun _ hp => norm_blockAmp_le hp)

theorem blockAmp_mul_exp (p : ℂ × ℂ) :
    blockAmp p * (Real.exp (-‖p.1 - p.2‖ ^ 2 / 4) : ℂ) = 1 := by
  rw [blockAmp, ← Complex.ofReal_mul, ← Real.exp_add]
  simp [neg_div]

/-! ### Its heat transform is a nonnegative kernel with value `1` at the origin -/

theorem integral_planeWave_mul_heat (ξ z : ℂ) :
    ∫ w, planeWave ξ w * (Real.exp (-‖z - w‖ ^ 2) : ℂ) =
      Real.pi * ((Real.exp (-‖ξ‖ ^ 2 / 4) : ℂ) * planeWave ξ z) := by
  have h := heatTransform_planeWave ξ z
  rw [heatTransform] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold planeWave
  rw [← h]
  push_cast
  field_simp

theorem integrable_heatKernel (z : ℂ) :
    Integrable fun w : ℂ => Real.exp (-‖z - w‖ ^ 2) := by
  refine (integrable_exp_neg_mul_sq_norm_sub (c := 1) one_pos z).congr
    (Filter.Eventually.of_forall fun w => ?_)
  simp only [neg_mul, one_mul, norm_sub_rev w z]

theorem integrable_block_heat (R : ℝ) (z : ℂ) :
    Integrable (Function.uncurry fun (w : ℂ) (p : ℂ × ℂ) =>
      blockAmp p * planeWave (p.1 - p.2) w * (Real.exp (-‖z - w‖ ^ 2) : ℂ))
      ((volume : Measure ℂ).prod (blockMeasure R)) := by
  have hb := (integrable_heatKernel z).mul_prod (integrable_blockAmp R).norm
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have := continuous_blockAmp
    change Continuous fun q : ℂ × (ℂ × ℂ) =>
      blockAmp q.2 * planeWave (q.2.1 - q.2.2) q.1 * (Real.exp (-‖z - q.1‖ ^ 2) : ℂ)
    fun_prop
  · obtain ⟨w, p⟩ := q
    simp only [Function.uncurry_apply_pair, norm_mul, norm_planeWave, Complex.norm_real,
      Real.norm_eq_abs, Real.abs_exp, mul_one]
    exact (mul_comm _ _).le

/-- **Heat transform of the block:** `H_{1/4} g_R(z) = |∫_{B_R} e_ξ(z) dξ|² / (πR²)²`. -/
theorem heatTransform_blockSymbol (R : ℝ) (z : ℂ) :
    heatTransform (blockSymbol R) z =
      ((‖∫ ξ in Metric.ball (0 : ℂ) R, planeWave ξ z‖ ^ 2 / blockArea R ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ w, blockSymbol R w * (Real.exp (-‖z - w‖ ^ 2) : ℂ) =
      ((blockArea R ^ 2)⁻¹ : ℝ) * ∫ p, blockAmp p * planeWave (p.1 - p.2) w *
        (Real.exp (-‖z - w‖ ^ 2) : ℂ) ∂blockMeasure R := by
    intro w
    rw [blockSymbol, mul_assoc, ← integral_mul_const]
  have h2 : ∀ p : ℂ × ℂ, ∫ w, blockAmp p * planeWave (p.1 - p.2) w *
      (Real.exp (-‖z - w‖ ^ 2) : ℂ) = Real.pi * planeWave (p.1 - p.2) z := by
    intro p
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_planeWave_mul_heat, ← mul_assoc (Real.pi : ℂ),
      mul_comm (Real.pi : ℂ), ← mul_assoc, ← mul_assoc, blockAmp_mul_exp, one_mul]
  rw [heatTransform]
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap (integrable_block_heat R z)]
  simp_rw [h2]
  rw [integral_const_mul]
  simp_rw [planeWave_sub]
  rw [blockMeasure_eq_prod, integral_prod_mul (fun ξ => planeWave ξ z)
    (fun η => (starRingEnd ℂ) (planeWave η z)), integral_conj, Complex.mul_conj']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The heat transform of the block is nonnegative. -/
theorem heatTransform_blockSymbol_nonneg (R : ℝ) (z : ℂ) : 0 ≤ heatTransform (blockSymbol R) z := by
  rw [heatTransform_blockSymbol]
  exact Complex.zero_le_real.2 (by positivity)

theorem heatTransform_blockSymbol_zero {R : ℝ} (hR : 0 < R) :
    heatTransform (blockSymbol R) 0 = 1 := by
  rw [heatTransform_blockSymbol]
  simp only [planeWave_zero_right, integral_const, Complex.real_smul, mul_one]
  rw [real_disk_univ hR]
  have h := (blockArea_pos hR).ne'
  push_cast
  rw [Complex.norm_real, Real.norm_of_nonneg (blockArea_pos hR).le]
  field_simp

/-! ### Its Toeplitz form is `O(1/R)` -/

theorem continuous_combo {m : ℕ} (a c : Fin m → ℂ) : Continuous (combo a c) := by
  unfold combo coherent; fun_prop

theorem integrable_norm_combo_mul {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable (fun z => ‖combo a c z‖ * ‖combo b d z‖) fockMeasure := by
  have := (memLp_combo a c).norm.integrable_mul (memLp_combo b d).norm
  simpa [Pi.mul_def] using this

theorem integrable_block_toeplitz (R : ℝ) {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Integrable (Function.uncurry fun (z : ℂ) (p : ℂ × ℂ) =>
      blockAmp p * planeWave (p.1 - p.2) z * combo a c z * (starRingEnd ℂ) (combo b d z))
      (fockMeasure.prod (blockMeasure R)) := by
  have hb := (integrable_norm_combo_mul a c b d).mul_prod (integrable_blockAmp R).norm
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    have := continuous_blockAmp
    have := continuous_combo a c
    have := continuous_combo b d
    change Continuous fun q : ℂ × (ℂ × ℂ) =>
      blockAmp q.2 * planeWave (q.2.1 - q.2.2) q.1 * combo a c q.1 *
        (starRingEnd ℂ) (combo b d q.1)
    fun_prop
  · obtain ⟨z, p⟩ := q
    simp only [Function.uncurry_apply_pair, norm_mul, norm_planeWave, Complex.norm_conj,
      mul_one]
    exact le_of_eq (by ring)

/-- The Toeplitz form of the block, written through the plane-wave form `⟨e_ζ f, φ⟩`. -/
theorem integral_blockSymbol_combo (R : ℝ) {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    ∫ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure =
      ((blockArea R ^ 2)⁻¹ : ℝ) *
        ∫ p, blockAmp p * formCoeff (combo a c) (combo b d) (p.1 - p.2) ∂blockMeasure R := by
  have h1 : ∀ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) =
      ((blockArea R ^ 2)⁻¹ : ℝ) * ∫ p, blockAmp p * planeWave (p.1 - p.2) z * combo a c z *
        (starRingEnd ℂ) (combo b d z) ∂blockMeasure R := by
    intro z
    rw [blockSymbol, mul_assoc, mul_assoc, ← integral_mul_const]
    congr 2 with p
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap (integrable_block_toeplitz R a c b d)]
  congr 2 with p
  rw [formCoeff, ← integral_const_mul]
  congr 1 with z
  ring

theorem continuous_moyalDensity_comp_sub {m m' : ℕ} (a c : Fin m → ℂ) (b d : Fin m' → ℂ) :
    Continuous fun p : ℂ × ℂ => moyalDensity (combo a c) (combo b d) (p.1 - p.2) :=
  (continuous_moyalDensity a c b d).comp (continuous_fst.sub continuous_snd)

theorem integrable_moyalDensity_comp_sub (R : ℝ) {m m' : ℕ} (a c : Fin m → ℂ)
    (b d : Fin m' → ℂ) :
    Integrable (fun p : ℂ × ℂ => moyalDensity (combo a c) (combo b d) (p.1 - p.2))
      (blockMeasure R) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * R)).exists_bound_of_continuousOn
    (continuous_moyalDensity a c b d).continuousOn
  refine Integrable.of_bound (continuous_moyalDensity_comp_sub a c b d).aestronglyMeasurable M
    ((ae_blockMeasure_mem R).mono fun p hp => hM _ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_sub_lt_of_mem_disk hp.1 hp.2).le

/-- For `0 < R`, `∫_{B_R × B_R} h(ξ - η) ≤ πR² ∫ h` for the Moyal density `h`. -/
theorem integral_moyalDensity_comp_sub_le {R : ℝ} (hR : 0 < R) {m m' : ℕ} (a c : Fin m → ℂ)
    (b d : Fin m' → ℂ) :
    ∫ p, moyalDensity (combo a c) (combo b d) (p.1 - p.2) ∂blockMeasure R ≤
      blockArea R * ∫ ξ, moyalDensity (combo a c) (combo b d) ξ := by
  have hint := integrable_moyalDensity_comp_sub R a c b d
  rw [blockMeasure_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hinner : ∀ ξ, ∫ η in Metric.ball (0 : ℂ) R,
      moyalDensity (combo a c) (combo b d) (ξ - η) ≤
      ∫ ζ, moyalDensity (combo a c) (combo b d) ζ := by
    intro ξ
    refine (setIntegral_le_integral ((integrable_moyalDensity a c b d).comp_sub_left ξ)
      (Filter.Eventually.of_forall fun η => moyalDensity_nonneg _ _ _)).trans (le_of_eq ?_)
    exact integral_sub_left_eq_self (moyalDensity (combo a c) (combo b d)) volume ξ
  calc ∫ ξ in Metric.ball (0 : ℂ) R, ∫ η in Metric.ball (0 : ℂ) R,
        moyalDensity (combo a c) (combo b d) (ξ - η)
      ≤ ∫ ξ in Metric.ball (0 : ℂ) R, ∫ ζ, moyalDensity (combo a c) (combo b d) ζ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ξ => integral_nonneg fun η => moyalDensity_nonneg _ _ _)
          (integrable_const _) (Filter.Eventually.of_forall hinner)
    _ = blockArea R * ∫ ξ, moyalDensity (combo a c) (combo b d) ξ := by
        rw [integral_const, smul_eq_mul, real_disk_univ hR]

/-- `√(πR² · 2π X Y) / (πR²) = (√2 / R) √X √Y`. -/
theorem block_constant_identity {R X Y : ℝ} (hR : 0 < R) (hX : 0 ≤ X) :
    (blockArea R ^ 2)⁻¹ * blockArea R * Real.sqrt (blockArea R * (2 * Real.pi * X * Y)) =
      Real.sqrt 2 / R * Real.sqrt X * Real.sqrt Y := by
  have hpi := Real.pi_pos
  have hm := blockArea_pos hR
  have h1 : blockArea R * (2 * Real.pi * X * Y) = (Real.pi * R) ^ 2 * (2 * (X * Y)) := by
    unfold blockArea; ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_mul hX]
  unfold blockArea
  field_simp

/-- **Toeplitz bound for the block:** for `0 < R` and finite combinations `combo a c`,
`combo b d` of coherent states,
`‖∫ z, blockSymbol R z * combo a c z * conj (combo b d z) ∂fockMeasure‖ ≤`
`Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d)`. -/
theorem norm_integral_blockSymbol_combo_le {R : ℝ} (hR : 0 < R) {m m' : ℕ} (a c : Fin m → ℂ)
    (b d : Fin m' → ℂ) :
    ‖∫ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d) := by
  set h := moyalDensity (combo a c) (combo b d) with hh
  set X := ∫ z, ‖combo a c z‖ ^ 2 ∂fockMeasure
  set Y := ∫ z, ‖combo b d z‖ ^ 2 ∂fockMeasure
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  set H : ℂ × ℂ → ℝ := fun p =>
    Real.exp (‖p.1 - p.2‖ ^ 2 / 4) * ‖formCoeff (combo a c) (combo b d) (p.1 - p.2)‖ with hHdef
  have hH0 : ∀ p, 0 ≤ H p := fun p => by positivity
  have hH2 : ∀ p, ‖H p‖ ^ 2 = h (p.1 - p.2) := by
    intro p
    rw [Real.norm_of_nonneg (hH0 p), hHdef, hh, moyalDensity, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  have hHm : AEStronglyMeasurable H (blockMeasure R) := by
    refine Continuous.aestronglyMeasurable ?_
    have := continuous_formCoeff_combo a c b d
    rw [hHdef]; fun_prop
  have hHL : MemLp H (ENNReal.ofReal 2) (blockMeasure R) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hHm]
    simp only [hH2]
    exact integrable_moyalDensity_comp_sub R a c b d
  have h1L : MemLp (fun _ : ℂ × ℂ => (1 : ℝ)) (ENNReal.ofReal 2) (blockMeasure R) :=
    memLp_const 1
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => zero_le_one) (Filter.Eventually.of_forall hH0) h1L hHL
  simp only [one_mul, integral_const, smul_eq_mul, real_blockMeasure_univ hR] at hCS
  have hsq : ∀ p, H p ^ 2 = h (p.1 - p.2) := fun p => by
    rw [← hH2, Real.norm_of_nonneg (hH0 p)]
  simp only [Real.rpow_two, hsq, one_pow, mul_one] at hCS
  have hmK := integral_moyalDensity_comp_sub_le hR a c b d
  rw [integral_moyalDensity] at hmK
  have hm := blockArea_pos hR
  have hnorm : ‖∫ p, blockAmp p * formCoeff (combo a c) (combo b d) (p.1 - p.2)
      ∂blockMeasure R‖ ≤ ∫ p, H p ∂blockMeasure R := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1 with p
    rw [norm_mul, blockAmp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [integral_blockSymbol_combo, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc (blockArea R ^ 2)⁻¹ * ‖∫ p, blockAmp p * formCoeff (combo a c) (combo b d) (p.1 - p.2)
        ∂blockMeasure R‖
      ≤ (blockArea R ^ 2)⁻¹ * ((blockArea R ^ 2) ^ (1 / 2 : ℝ) *
          (∫ p, h (p.1 - p.2) ∂blockMeasure R) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact hnorm.trans hCS
    _ ≤ (blockArea R ^ 2)⁻¹ * ((blockArea R ^ 2) ^ (1 / 2 : ℝ) *
          (blockArea R * (2 * Real.pi * X * Y)) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact integral_nonneg fun p => moyalDensity_nonneg _ _ _
    _ = Real.sqrt 2 / R * Real.sqrt X * Real.sqrt Y := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hm.le, ← mul_assoc]
        exact block_constant_identity hR hX0
    _ = Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d) := by
        rw [l2Norm, l2Norm, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

/-- For `0 < R`, `ToeplitzBounded (blockSymbol R)` holds. -/
theorem toeplitzBounded_blockSymbol {R : ℝ} (hR : 0 < R) : ToeplitzBounded (blockSymbol R) :=
  ⟨Real.sqrt 2 / R, fun _ _ a c b d => norm_integral_blockSymbol_combo_le hR a c b d⟩

/-! ### The block is a bounded measurable (hence admissible) symbol -/

theorem stronglyMeasurable_blockSymbol (R : ℝ) : StronglyMeasurable (blockSymbol R) := by
  have hc : Continuous fun q : ℂ × (ℂ × ℂ) => blockAmp q.2 * planeWave (q.2.1 - q.2.2) q.1 := by
    have := continuous_blockAmp; fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := blockMeasure R)).const_mul _

theorem measurable_blockSymbol (R : ℝ) : Measurable (blockSymbol R) :=
  (stronglyMeasurable_blockSymbol R).measurable

/-- For `0 < R` and every `z : ℂ`, `‖blockSymbol R z‖ ≤ Real.exp (R ^ 2)`. -/
theorem norm_blockSymbol_le {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖blockSymbol R z‖ ≤ Real.exp (R ^ 2) := by
  have hm := blockArea_pos hR
  rw [blockSymbol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := norm_integral_le_of_norm_le_const (μ := blockMeasure R)
    (f := fun p => blockAmp p * planeWave (p.1 - p.2) z) (C := Real.exp (R ^ 2))
    ((ae_blockMeasure_mem R).mono fun p hp => by
      rw [norm_mul, norm_planeWave, mul_one]; exact norm_blockAmp_le hp)
  rw [real_blockMeasure_univ hR] at h
  calc (blockArea R ^ 2)⁻¹ * ‖∫ p, blockAmp p * planeWave (p.1 - p.2) z ∂blockMeasure R‖
      ≤ (blockArea R ^ 2)⁻¹ * (Real.exp (R ^ 2) * blockArea R ^ 2) := by gcongr
    _ = Real.exp (R ^ 2) := by field_simp

/-- For `0 < R` and every `a : ℂ`, `‖blockSymbol R · * coherent a ·‖ ^ 2` is
`fockMeasure`-integrable. -/
theorem integrable_blockSymbol_mul_coherent_sq {R : ℝ} (hR : 0 < R) (a : ℂ) :
    Integrable (fun z => ‖blockSymbol R z * coherent a z‖ ^ 2) fockMeasure :=
  integrable_norm_mul_coherent_sq_of_norm_le _ (measurable_blockSymbol R) _
    (norm_blockSymbol_le hR) a

/-! ### Summary -/

/-- **The Berger–Coburn block.** For every `0 < R`, `blockSymbol R` is measurable,
`‖blockSymbol R · * coherent a ·‖ ^ 2` is `fockMeasure`-integrable for every `a`,
`0 ≤ heatTransform (blockSymbol R) z` for every `z`, `heatTransform (blockSymbol R) 0 = 1`, and
the Toeplitz form on finite coherent-state combinations is bounded by
`Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d)`. -/
theorem bergerCoburn_block {R : ℝ} (hR : 0 < R) :
    Measurable (blockSymbol R) ∧
      (∀ a, Integrable (fun z => ‖blockSymbol R z * coherent a z‖ ^ 2) fockMeasure) ∧
      (∀ z, 0 ≤ heatTransform (blockSymbol R) z) ∧
      heatTransform (blockSymbol R) 0 = 1 ∧
      ∀ (m m' : ℕ) (a c : Fin m → ℂ) (b d : Fin m' → ℂ),
        ‖∫ z, blockSymbol R z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
          Real.sqrt 2 / R * l2Norm (combo a c) * l2Norm (combo b d) :=
  ⟨measurable_blockSymbol R, integrable_blockSymbol_mul_coherent_sq hR,
    heatTransform_blockSymbol_nonneg R, heatTransform_blockSymbol_zero hR,
    fun _ _ a c b d => norm_integral_blockSymbol_combo_le hR a c b d⟩

/-- For every `C : ℝ`, there exists `R > 0` such that
`C * (Real.sqrt 2 / R) < ‖heatTransform (blockSymbol R) 0‖`. -/
theorem exists_block_heat_gt (C : ℝ) :
    ∃ R > 0, C * (Real.sqrt 2 / R) < ‖heatTransform (blockSymbol R) 0‖ := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hC : 0 < |C| + 1 := by positivity
  refine ⟨Real.sqrt 2 * (|C| + 1), by positivity, ?_⟩
  rw [heatTransform_blockSymbol_zero (by positivity), norm_one]
  rw [show C * (Real.sqrt 2 / (Real.sqrt 2 * (|C| + 1))) = C / (|C| + 1) by
    field_simp]
  rw [div_lt_one hC]
  linarith [le_abs_self C]

end MathlibExt.Analysis.InnerProductSpace.BergerCoburnBlock
