/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-ANALYSIS-0004`), CC BY 4.0.
# The Berger–Coburn heat-flow criterion for Toeplitz operators on the Fock space

AIM problem list "Riemann-Hilbert problems, Toeplitz matrices, and applications", Conjecture 1.4 (M.
Hitrik; Berger–Coburn 1994).

On the Fock space, `T_p f = Π(p f)` is bounded iff the solution of `u_t = Δu`, `u|_{t=0} = p`, is
bounded at `t = 1/4`. The source's normalization (weight `e^{-|z|²}` with time `1/4`) is off by a
factor two; the record recovers Berger–Coburn's normalization, which is formalized: the Fock space
`F²` of entire functions in `L²(dμ)`, `dμ = (2π)^{-1} e^{-|z|²/2} dA`, with normalized coherent
states `k_a(z) = e^{z ā/2 - |a|²/4}`, a measurable symbol `g` with `g k_a ∈ L²(dμ)` for all `a`, and
the heat transform `H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`. `T_g` extends boundedly from
the span of the coherent states exactly when the form `(f, φ) ↦ ∫ g f φ̄ dμ` is bounded on that span
(as `⟨T_g f, φ⟩ = ∫ g f φ̄ dμ` and the span is dense), which is the boundedness formalized.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Preliminaries for the Berger–Coburn heat-flow problem on the Fock space

The definitions of the Berger–Coburn heat-flow problem (`fockMeasure`, `coherent`, `combo`,
`l2Norm`, `ToeplitzBounded`, `heatTransform`, `conjecture`) live here in the namespace
`MathlibExt.Analysis.BergerCoburnHeatFlowWanted`, in the Berger–Coburn normalization
`dμ = (2π)^{-1} e^{-|z|²/2} dA`, `k_a(z) = e^{z ā/2 - |a|²/4}`,
`H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`, and the basic facts about them are proved.

## Main results

* `integral_fockMeasure` : `∫ f dμ = ∫ (2π)^{-1} e^{-|z|²/2} f(z) dA(z)`.
* `l2Norm_coherent`, `memLp_combo` : coherent states are unit vectors of `L²(dμ)`, and their
  finite combinations lie in `L²(dμ)`.
* `integral_coherent_mul_conj` : the coherent-state inner product
  `∫ k_a k̄_b dμ = e^{ā b/2 - |a|²/4 - |b|²/4}`, and `norm_integral_coherent_mul_conj` :
  its modulus is `e^{-|a-b|²/4}`.
* `norm_heatTransform_le` (Looi, arXiv:2601.20859v1, eq. (7)) : for measurable `g` with
  `g k_a ∈ L²(dμ)`,
  `|H_{1/4} g(a)| ≤ 2 ‖g k_a‖_{L²(dμ)}`; the sharper constant `2/√3` is
  `norm_heatTransform_le_two_div_sqrt_three`.
* `heatTransform_planeWave` : `H_{1/4} e^{i⟨ξ,·⟩} = e^{-|ξ|²/4} e^{i⟨ξ,·⟩}`.
* `weyl_coherent`, `weyl_combo`, `l2Norm_weyl`, `integral_comp_sub_eq_weyl` : the Fock Weyl
  operator `W_a f(w) = k_{-a}(w) f(w + a)` is an `L²(dμ)` isometry, maps `k_b` to a unimodular
  multiple of `k_{b-a}`, and intertwines translation of the symbol with the Toeplitz form, all
  directly on `L²(dμ)` (no Bargmann transform).
* `toeplitzBounded_comp_sub_iff`, `heatTransform_comp_sub`, `heatTransform_bounded_comp_sub_iff` :
  both sides of the Berger–Coburn equivalence are translation invariant.
* `bounded_symbol_baseline` : a bounded symbol satisfies both sides
  (`toeplitzBounded_of_norm_le`, `norm_heatTransform_le_of_norm_le`), and
  `integrable_norm_mul_coherent_sq_of_norm_le` : a bounded measurable symbol is admissible.

Reference: Sam Looi, *A counterexample to the Berger–Coburn conjecture*, arXiv:2601.20859v1 (2026);
C. A. Berger and L. A. Coburn, *Heat flow and Berezin–Toeplitz estimates*, Amer. J. Math. 116
(1994).
-/

@[expose] public section

namespace MathlibExt.Analysis.BergerCoburnHeatFlowWanted

open MeasureTheory Complex

/-- The Gaussian measure `dμ = (2π)^{-1} e^{-|z|²/2} dA` on `ℂ`. -/
noncomputable def fockMeasure : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2))

instance : SFinite fockMeasure := by rw [fockMeasure]; infer_instance

/-- The normalized coherent state `k_a(z) = e^{z ā/2 - |a|²/4}`. -/
noncomputable def coherent (a z : ℂ) : ℂ := exp (z * (starRingEnd ℂ) a / 2 - ‖a‖ ^ 2 / 4)

/-- The finite combination `∑ cᵢ k_{aᵢ}` of coherent states. -/
noncomputable def combo {m : ℕ} (a c : Fin m → ℂ) (z : ℂ) : ℂ := ∑ i, c i * coherent (a i) z

/-- The `L²(dμ)` norm. -/
noncomputable def l2Norm (f : ℂ → ℂ) : ℝ := (∫ z, ‖f z‖ ^ 2 ∂fockMeasure) ^ (1 / 2 : ℝ)

/-- `T_g` is bounded: `|∫ g f φ̄ dμ| ≤ C ‖f‖ ‖φ‖` for all finite combinations of coherent states.
The integral is a Bochner integral, read as `0` when `g f φ̄` is not `μ`-integrable, so for an
arbitrary `g` the inequality need not concern the classical form `⟨T_g f, φ⟩`. Under the
admissibility hypothesis of `conjecture` (`g` measurable with `g k_a ∈ L²(dμ)` for every `a`), each
such `g f` lies in `L²(dμ)`, so `g f φ̄` is integrable by the Cauchy–Schwarz inequality and the
integral is the classical form `⟨T_g f, φ⟩ = ∫ g f φ̄ dμ`; the inequality then says that `T_g`
extends from the span of the coherent states, which is dense in the Fock space, to a bounded
operator. -/
def ToeplitzBounded (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ (m m' : ℕ) (a c : Fin m → ℂ) (b d : Fin m' → ℂ),
    ‖∫ z, g z * combo a c z * (starRingEnd ℂ) (combo b d z) ∂fockMeasure‖ ≤
      C * l2Norm (combo a c) * l2Norm (combo b d)

/-- The heat transform `H_{1/4} g(z) = π^{-1} ∫ g(w) e^{-|z-w|²} dA(w)`. The integral is a Bochner
integral, read as `0` when `w ↦ g(w) e^{-|z-w|²}` is not integrable, so for an arbitrary `g` this is
not the classical heat transform: for `g(w) = e^{|w|²}` and `z = 0` the integrand is identically
`1`, its classical integral diverges, and the definition gives `0`. Under the admissibility
hypothesis of `conjecture` (`g` measurable with `g k_a ∈ L²(dμ)` for every `a`), the integral
converges absolutely for every `z` and has its classical meaning: as
`|k_a(w)|² e^{-|w|²/2} = e^{-|w-a|²/2}`, the Cauchy–Schwarz inequality with `a = z` bounds
`∫ |g(w)| e^{-|z-w|²} dA(w)` by `(∫ |g(w)|² e^{-|z-w|²/2} dA(w))^{1/2}` times
`(∫ e^{-3|z-w|²/2} dA(w))^{1/2}`. -/
noncomputable def heatTransform (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi⁻¹ : ℂ) * ∫ w, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)

/-- The Berger–Coburn conjecture. -/
def conjecture : Prop :=
  ∀ g : ℂ → ℂ, Measurable g → (∀ a, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) →
    (ToeplitzBounded g ↔ ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M)

end MathlibExt.Analysis.BergerCoburnHeatFlowWanted

namespace MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

open MeasureTheory Complex MathlibExt.Analysis.BergerCoburnHeatFlowWanted

/-! ### The density -/

/-- The Gaussian density of `fockMeasure` against Lebesgue measure. -/
noncomputable def fockDensity (z : ℂ) : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-‖z‖ ^ 2 / 2)

theorem fockDensity_nonneg (z : ℂ) : 0 ≤ fockDensity z := by
  unfold fockDensity; positivity

theorem measurable_fockDensity : Measurable fockDensity := by
  unfold fockDensity; fun_prop

theorem fockMeasure_eq :
    fockMeasure = volume.withDensity fun z => ((fockDensity z).toNNReal : ENNReal) := rfl

/-- Integrals against `fockMeasure` are Lebesgue integrals against the density. -/
theorem integral_fockMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : ∫ z, f z ∂fockMeasure = ∫ z, fockDensity z • f z := by
  rw [fockMeasure_eq, integral_withDensity_eq_integral_smul
    (measurable_fockDensity.real_toNNReal)]
  congr 1 with z
  rw [NNReal.smul_def, Real.coe_toNNReal _ (fockDensity_nonneg z)]

theorem integrable_fockMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} : Integrable f fockMeasure ↔ Integrable (fun z => fockDensity z • f z) := by
  rw [fockMeasure_eq, integrable_withDensity_iff_integrable_smul
    (measurable_fockDensity.real_toNNReal)]
  refine integrable_congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (fockDensity_nonneg z)]

/-! ### Gaussian identities for coherent states -/

/-- `|k_a(z)| e^{-|z|²/4} = e^{-|z-a|²/4}`. -/
theorem norm_coherent_mul_exp (a z : ℂ) :
    ‖coherent a z‖ * Real.exp (-‖z‖ ^ 2 / 4) = Real.exp (-‖z - a‖ ^ 2 / 4) := by
  rw [coherent, norm_exp, ← Real.exp_add]
  congr 1
  have h1 : (z * (starRingEnd ℂ) a / 2 - (‖a‖ : ℂ) ^ 2 / 4).re =
      (z * (starRingEnd ℂ) a).re / 2 - ‖a‖ ^ 2 / 4 := by
    simp [Complex.sub_re, ← Complex.ofReal_pow]
  have h2 : ‖z - a‖ ^ 2 = ‖z‖ ^ 2 + ‖a‖ ^ 2 - 2 * (z * (starRingEnd ℂ) a).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  rw [h1, h2]; ring

/-- `|k_a(z)|² e^{-|z|²/2} = e^{-|z-a|²/2}`. -/
theorem norm_coherent_sq_mul_exp (a z : ℂ) :
    ‖coherent a z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2) = Real.exp (-‖z - a‖ ^ 2 / 2) := by
  have hsq : ∀ x : ℝ, Real.exp (-x / 2) = Real.exp (-x / 4) ^ 2 := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, hsq, ← norm_coherent_mul_exp a z]; ring

/-! ### Gaussian integrals on `ℂ` -/

theorem integrable_exp_neg_mul_sq_norm_sub {c : ℝ} (hc : 0 < c) (a : ℂ) :
    Integrable (fun z : ℂ => Real.exp (-c * ‖z - a‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
    (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  have h' : Integrable (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) := by
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [zero_mul, add_zero, norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  exact h'.comp_sub_right a

theorem integral_exp_neg_mul_sq_norm_sub {c : ℝ} (hc : 0 < c) (a : ℂ) :
    ∫ z : ℂ, Real.exp (-c * ‖z - a‖ ^ 2) = Real.pi / c := by
  rw [integral_sub_right_eq_self (fun z : ℂ => Real.exp (-c * ‖z‖ ^ 2)) a,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hc, Complex.finrank_real_complex]
  norm_num

/-- The Gaussian density `fockDensity` integrates to `1` over `ℂ`: `∫ z, fockDensity z = 1`. -/
theorem integral_fockDensity : ∫ z, fockDensity z = 1 := by
  have h := integral_exp_neg_mul_sq_norm_sub (c := 1 / 2) (by norm_num) 0
  simp only [sub_zero] at h
  unfold fockDensity
  rw [integral_const_mul]
  have : (fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)) = fun z => Real.exp (-(1 / 2) * ‖z‖ ^ 2) := by
    ext z; congr 1; ring
  rw [this, h]
  field_simp

/-- `|k_a|² dμ` is the Gaussian `(2π)^{-1} e^{-|z-a|²/2} dA`. -/
theorem fockDensity_mul_norm_coherent_sq (a z : ℂ) :
    fockDensity z * ‖coherent a z‖ ^ 2 = fockDensity (z - a) := by
  unfold fockDensity
  rw [mul_assoc, mul_comm (Real.exp _), norm_coherent_sq_mul_exp]

theorem memLp_coherent (a : ℂ) : MemLp (coherent a) 2 fockMeasure := by
  have hm : Continuous (coherent a) := by unfold coherent; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  rw [integrable_fockMeasure_iff]
  simp only [smul_eq_mul, fockDensity_mul_norm_coherent_sq]
  unfold fockDensity
  refine ((integrable_exp_neg_mul_sq_norm_sub (c := 1 / 2) (by norm_num) a).const_mul
    (2 * Real.pi)⁻¹).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only; congr 2; ring

theorem integral_norm_coherent_sq (a : ℂ) : ∫ z, ‖coherent a z‖ ^ 2 ∂fockMeasure = 1 := by
  rw [integral_fockMeasure]
  simp only [smul_eq_mul, fockDensity_mul_norm_coherent_sq]
  rw [integral_sub_right_eq_self fockDensity a, integral_fockDensity]

/-- Coherent states are unit vectors of `L²(dμ)`. -/
theorem l2Norm_coherent (a : ℂ) : l2Norm (coherent a) = 1 := by
  rw [l2Norm, integral_norm_coherent_sq, Real.one_rpow]

theorem memLp_combo {m : ℕ} (a c : Fin m → ℂ) : MemLp (combo a c) 2 fockMeasure := by
  have : combo a c = ∑ i, fun z => c i * coherent (a i) z := by
    ext z; simp [combo]
  rw [this]
  exact memLp_finsetSum' _ fun i _ => (memLp_coherent (a i)).const_mul (c i)

/-! ### Admissibility bounds the heat transform (Looi, arXiv:2601.20859v1, eq. (7)) -/

/-- The weight `2π · fockDensity` is `e^{-|z|²/2}`. -/
theorem two_pi_mul_fockDensity (z : ℂ) :
    2 * Real.pi * fockDensity z = Real.exp (-‖z‖ ^ 2 / 2) := by
  unfold fockDensity
  field_simp

/-- **Admissibility controls the heat transform.** If `g` is measurable and
`‖g · * coherent a ·‖ ^ 2` is `fockMeasure`-integrable, then
`‖heatTransform g a‖ ≤ (2 / √3) * l2Norm (fun z => g z * coherent a z)`. -/
theorem norm_heatTransform_le_two_div_sqrt_three (g : ℂ → ℂ) (hg : Measurable g) (a : ℂ)
    (hint : Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) :
    ‖heatTransform g a‖ ≤ 2 / Real.sqrt 3 * l2Norm (fun z => g z * coherent a z) := by
  set I := ∫ z, ‖g z * coherent a z‖ ^ 2 ∂fockMeasure with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  set u : ℂ → ℝ := fun w => ‖g w * coherent a w‖ * Real.exp (-‖w‖ ^ 2 / 4) with hu
  set v : ℂ → ℝ := fun w => Real.exp (-(3 / 4) * ‖w - a‖ ^ 2) with hv
  have hcoh : Continuous (coherent a) := by unfold coherent; fun_prop
  have hum : AEStronglyMeasurable u := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hu]
    exact ((hg.mul hcoh.measurable).norm).mul (by fun_prop)
  have hvm : AEStronglyMeasurable v := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hv]; fun_prop
  -- pointwise factorisation of the heat kernel against `g`
  have hpt : ∀ w, ‖g w * ((Real.exp (-‖a - w‖ ^ 2) : ℝ) : ℂ)‖ = u w * v w := by
    intro w
    simp only [hu, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_assoc (‖g w‖), mul_assoc (‖g w‖), norm_coherent_mul_exp, ← Real.exp_add,
      norm_sub_rev a w]
    congr 2; ring
  -- `u² = ‖g k_a‖² e^{-|w|²/2}`
  have hu2 : ∀ w, u w ^ 2 = 2 * Real.pi * (fockDensity w * ‖g w * coherent a w‖ ^ 2) := by
    intro w
    rw [← mul_assoc, two_pi_mul_fockDensity]
    simp only [hu, mul_pow, ← Real.exp_nat_mul]
    rw [mul_comm]; congr 2; push_cast; ring
  have hv2 : ∀ w, v w ^ 2 = Real.exp (-(3 / 2) * ‖w - a‖ ^ 2) := by
    intro w; simp only [hv, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hint' : Integrable (fun w => fockDensity w * ‖g w * coherent a w‖ ^ 2) := by
    simpa [smul_eq_mul] using integrable_fockMeasure_iff.1 hint
  have huL : MemLp u (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hum]
    refine (hint'.const_mul (2 * Real.pi)).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ u w), hu2]
  have hvL : MemLp v (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hvm]
    refine (integrable_exp_neg_mul_sq_norm_sub (c := 3 / 2) (by norm_num) a).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Real.norm_of_nonneg (by positivity : 0 ≤ v w), hv2]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun w => (by positivity : 0 ≤ u w))
    (Filter.Eventually.of_forall fun w => (by positivity : 0 ≤ v w)) huL hvL
  simp only [Real.rpow_two, hu2, hv2] at hCS
  have hdens : ∫ w, fockDensity w * ‖g w * coherent a w‖ ^ 2 = I := by
    rw [hI, integral_fockMeasure]; simp only [smul_eq_mul]
  rw [integral_const_mul, integral_exp_neg_mul_sq_norm_sub (by norm_num : (0 : ℝ) < 3 / 2),
    hdens] at hCS
  -- assemble
  have hstep : ‖heatTransform g a‖ ≤ Real.pi⁻¹ * ∫ w, u w * v w := by
    rw [heatTransform, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1 with w
    exact hpt w
  refine hstep.trans ?_
  rw [l2Norm, ← hI]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  calc Real.pi⁻¹ * ∫ w, u w * v w
      ≤ Real.pi⁻¹ * ((2 * Real.pi * I) ^ (1 / 2 : ℝ) * (Real.pi / (3 / 2)) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = 2 / Real.sqrt 3 * I ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        have h2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt (by positivity)
        have h32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := Real.sqrt_div' _ (by norm_num)
        have hs2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
          Real.sqrt_mul (by norm_num) _
        have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [h32, hs2]
        have : 0 < Real.sqrt Real.pi := by positivity
        have : 0 < Real.sqrt 2 := by positivity
        field_simp
        rw [hpi, h22]; ring

/-- **Looi, arXiv:2601.20859v1, eq. (7).** If `g` is measurable and
`‖g · * coherent a ·‖ ^ 2` is `fockMeasure`-integrable, then
`‖heatTransform g a‖ ≤ 2 * l2Norm (fun z => g z * coherent a z)`. -/
theorem norm_heatTransform_le (g : ℂ → ℂ) (hg : Measurable g) (a : ℂ)
    (hint : Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) :
    ‖heatTransform g a‖ ≤ 2 * l2Norm (fun z => g z * coherent a z) := by
  refine (norm_heatTransform_le_two_div_sqrt_three g hg a hint).trans ?_
  have hl : 0 ≤ l2Norm (fun z => g z * coherent a z) := by
    unfold l2Norm; exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have h1 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  gcongr
  exact div_le_self (by norm_num) h1

/-! ### Plane waves -/

/-- **Heat transform of a plane wave.** For `e_ξ(w) = e^{i⟨ξ, w⟩}` (real inner product on `ℂ ≅ ℝ²`),
`H_{1/4} e_ξ = e^{-|ξ|²/4} e_ξ`. -/
theorem heatTransform_planeWave (ξ z : ℂ) :
    heatTransform (fun w => exp (I * (inner ℝ ξ w : ℝ))) z =
      (Real.exp (-‖ξ‖ ^ 2 / 4) : ℂ) * exp (I * (inner ℝ ξ z : ℝ)) := by
  rw [heatTransform,
    ← integral_add_right_eq_self
      (fun w => exp (I * (inner ℝ ξ w : ℝ)) * (Real.exp (-‖z - w‖ ^ 2) : ℂ)) z]
  have hpt : ∀ v : ℂ, exp (I * (inner ℝ ξ (v + z) : ℝ)) * (Real.exp (-‖z - (v + z)‖ ^ 2) : ℂ) =
      exp (I * (inner ℝ ξ z : ℝ)) * exp (-1 * (‖v‖ : ℂ) ^ 2 + I * (inner ℝ ξ v : ℝ)) := by
    intro v
    have hn : ‖z - (v + z)‖ = ‖v‖ := by rw [show z - (v + z) = -v by ring, norm_neg]
    rw [hn, inner_add_right, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hpt]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num : (0 : ℝ) < (1 : ℂ).re) I ξ,
    Complex.finrank_real_complex]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ((((2 : ℕ) : ℂ)) / 2) = 1 := by norm_num
  rw [h1, Complex.cpow_one, div_one, Complex.ofReal_exp]
  have h2 : I ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * 1) = ((-‖ξ‖ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; rw [Complex.I_sq]; ring
  rw [h2]
  field_simp

/-! ### Translation invariance -/

/-- The heat transform commutes with translations. -/
theorem heatTransform_comp_sub (g : ℂ → ℂ) (a z : ℂ) :
    heatTransform (fun w => g (w - a)) z = heatTransform g (z - a) := by
  unfold heatTransform
  congr 1
  rw [← integral_add_right_eq_self (fun w => g (w - a) * (Real.exp (-‖z - w‖ ^ 2) : ℂ)) a]
  congr 1 with v
  simp only [add_sub_cancel_right]
  rw [show z - (v + a) = z - a - v by ring]

/-- Boundedness of the heat transform is translation invariant. -/
theorem heatTransform_bounded_comp_sub_iff (g : ℂ → ℂ) (a : ℂ) :
    (∃ M : ℝ, ∀ z, ‖heatTransform (fun w => g (w - a)) z‖ ≤ M) ↔
      ∃ M : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M := by
  simp only [heatTransform_comp_sub]
  constructor
  · rintro ⟨M, hM⟩; exact ⟨M, fun z => by simpa using hM (z + a)⟩
  · rintro ⟨M, hM⟩; exact ⟨M, fun z => hM (z - a)⟩

/-- The unimodular phase in the Weyl action on coherent states. -/
noncomputable def weylPhase (a b : ℂ) : ℂ :=
  exp (a * (starRingEnd ℂ) b / 2 - ‖b‖ ^ 2 / 4 - ‖a‖ ^ 2 / 4 + ‖b - a‖ ^ 2 / 4)

/-- The Fock **Weyl operator** `(W_a f)(w) = k_{-a}(w) f(w + a)`. -/
noncomputable def weyl (a : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ := coherent (-a) w * f (w + a)

/-- **Weyl displacement of a coherent state:** `W_a k_b = θ(a, b) k_{b - a}`. -/
theorem weyl_coherent (a b : ℂ) :
    weyl a (coherent b) = fun w => weylPhase a b * coherent (b - a) w := by
  funext w
  unfold weyl coherent weylPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_sub, norm_neg]
  ring

/-- `W_a` maps finite combinations of coherent states to finite combinations. -/
theorem weyl_combo {m : ℕ} (a : ℂ) (b c : Fin m → ℂ) :
    weyl a (combo b c) = combo (fun i => b i - a) (fun i => c i * weylPhase a (b i)) := by
  funext w
  have h := fun i => congrFun (weyl_coherent a (b i)) w
  unfold weyl at h
  simp only [weyl, combo, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, h i, mul_assoc]

theorem fockDensity_add (a w : ℂ) :
    fockDensity (w + a) = fockDensity w * ‖coherent (-a) w‖ ^ 2 := by
  rw [fockDensity_mul_norm_coherent_sq, sub_neg_eq_add]

/-- `W_a` is an isometry of `L²(dμ)` (for every function, as an identity of integrals). -/
theorem integral_norm_weyl_sq (a : ℂ) (f : ℂ → ℂ) :
    ∫ w, ‖weyl a f w‖ ^ 2 ∂fockMeasure = ∫ z, ‖f z‖ ^ 2 ∂fockMeasure := by
  rw [integral_fockMeasure, integral_fockMeasure,
    ← integral_add_right_eq_self (fun z => fockDensity z • ‖f z‖ ^ 2) a]
  congr 1 with w
  simp only [weyl, smul_eq_mul, norm_mul, mul_pow, fockDensity_add]
  ring

theorem l2Norm_weyl (a : ℂ) (f : ℂ → ℂ) : l2Norm (weyl a f) = l2Norm f := by
  unfold l2Norm; rw [integral_norm_weyl_sq]

/-- **Weyl covariance of the Toeplitz form:**
`∫ g(z - a) f φ̄ dμ = ∫ g (W_a f) (W_a φ)‾ dμ`, for all `g`, `f`, `φ`. -/
theorem integral_comp_sub_eq_weyl (g f φ : ℂ → ℂ) (a : ℂ) :
    ∫ z, g (z - a) * f z * (starRingEnd ℂ) (φ z) ∂fockMeasure =
      ∫ w, g w * weyl a f w * (starRingEnd ℂ) (weyl a φ w) ∂fockMeasure := by
  rw [integral_fockMeasure, integral_fockMeasure,
    ← integral_add_right_eq_self
      (fun z => fockDensity z • (g (z - a) * f z * (starRingEnd ℂ) (φ z))) a]
  congr 1 with w
  simp only [add_sub_cancel_right, Complex.real_smul, weyl, map_mul, fockDensity_add]
  have hE := Complex.mul_conj' (coherent (-a) w)
  push_cast
  linear_combination (-(fockDensity w : ℂ) * g w * f (w + a) * (starRingEnd ℂ) (φ (w + a))) * hE

/-- Toeplitz boundedness is preserved by translating the symbol. -/
theorem ToeplitzBounded.comp_sub {g : ℂ → ℂ} (hg : ToeplitzBounded g) (a : ℂ) :
    ToeplitzBounded fun z => g (z - a) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, fun m m' b c b' d => ?_⟩
  have h := hC m m' (fun i => b i - a) (fun i => c i * weylPhase a (b i))
    (fun i => b' i - a) (fun i => d i * weylPhase a (b' i))
  rw [← weyl_combo, ← weyl_combo, l2Norm_weyl, l2Norm_weyl] at h
  rw [integral_comp_sub_eq_weyl]
  exact h

/-- **Translation invariance of Toeplitz boundedness.** -/
theorem toeplitzBounded_comp_sub_iff (g : ℂ → ℂ) (a : ℂ) :
    ToeplitzBounded (fun z => g (z - a)) ↔ ToeplitzBounded g := by
  refine ⟨fun h => ?_, fun h => ToeplitzBounded.comp_sub h a⟩
  simpa using ToeplitzBounded.comp_sub h (-a)

/-! ### Bounded symbols -/

/-- Cauchy–Schwarz for `fockMeasure`: `∫ |f| |φ| dμ ≤ ‖f‖ ‖φ‖` for `f, φ ∈ L²(dμ)`. -/
theorem integral_norm_mul_norm_le {f φ : ℂ → ℂ} (hf : MemLp f 2 fockMeasure)
    (hφ : MemLp φ 2 fockMeasure) :
    ∫ z, ‖f z‖ * ‖φ z‖ ∂fockMeasure ≤ l2Norm f * l2Norm φ := by
  have hf' : MemLp (fun z => ‖f z‖) (ENNReal.ofReal 2) fockMeasure := by
    rw [ENNReal.ofReal_ofNat]; exact hf.norm
  have hφ' : MemLp (fun z => ‖φ z‖) (ENNReal.ofReal 2) fockMeasure := by
    rw [ENNReal.ofReal_ofNat]; exact hφ.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z => norm_nonneg (f z))
    (Filter.Eventually.of_forall fun z => norm_nonneg (φ z)) hf' hφ'
  simpa only [Real.rpow_two, l2Norm] using h

/-- **Bounded symbols give bounded Toeplitz forms**, with constant `sup |g|`
(no measurability of `g` is needed: the Bochner integral is `0` otherwise). -/
theorem toeplitzBounded_of_norm_le (g : ℂ → ℂ) (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) :
    ToeplitzBounded g := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, fun m m' b c b' d => ?_⟩
  have hf := memLp_combo b c
  have hφ := memLp_combo b' d
  have hint : Integrable (fun z => ‖combo b c z‖ * ‖combo b' d z‖) fockMeasure := by
    have := hf.norm.integrable_mul hφ.norm
    simpa [Pi.mul_def] using this
  calc ‖∫ z, g z * combo b c z * (starRingEnd ℂ) (combo b' d z) ∂fockMeasure‖
      ≤ ∫ z, ‖g z * combo b c z * (starRingEnd ℂ) (combo b' d z)‖ ∂fockMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * (‖combo b c z‖ * ‖combo b' d z‖) ∂fockMeasure := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (hint.const_mul M) (Filter.Eventually.of_forall fun z => ?_)
        simp only [norm_mul, Complex.norm_conj]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM z) (by positivity)
    _ = M * ∫ z, ‖combo b c z‖ * ‖combo b' d z‖ ∂fockMeasure := integral_const_mul _ _
    _ ≤ M * (l2Norm (combo b c) * l2Norm (combo b' d)) := by
        gcongr; exact integral_norm_mul_norm_le hf hφ
    _ = M * l2Norm (combo b c) * l2Norm (combo b' d) := by ring

/-- **Bounded symbols have bounded heat transforms**, with the same bound. -/
theorem norm_heatTransform_le_of_norm_le (g : ℂ → ℂ) (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) (z : ℂ) :
    ‖heatTransform g z‖ ≤ M := by
  have hG : Integrable (fun w : ℂ => Real.exp (-‖z - w‖ ^ 2)) := by
    refine (integrable_exp_neg_mul_sq_norm_sub (c := 1) one_pos z).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [neg_mul, one_mul, norm_sub_rev w z]
  have hGi : ∫ w : ℂ, Real.exp (-‖z - w‖ ^ 2) = Real.pi := by
    have h := integral_exp_neg_mul_sq_norm_sub (c := 1) one_pos z
    simp only [neg_mul, one_mul, div_one, norm_sub_rev _ z] at h
    exact h
  rw [heatTransform, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hle : ‖∫ w, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖ ≤ M * Real.pi := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hGi, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg _)
      (hG.const_mul M) (Filter.Eventually.of_forall fun w => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (hM w) (Real.exp_pos _).le
  calc Real.pi⁻¹ * ‖∫ w, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖
      ≤ Real.pi⁻¹ * (M * Real.pi) := by gcongr
    _ = M := by field_simp

/-- **Bounded-symbol baseline:** a bounded symbol satisfies both sides of the
Berger–Coburn equivalence. -/
theorem bounded_symbol_baseline (g : ℂ → ℂ) (M : ℝ) (hM : ∀ z, ‖g z‖ ≤ M) :
    ToeplitzBounded g ∧ ∃ M' : ℝ, ∀ z, ‖heatTransform g z‖ ≤ M' :=
  ⟨toeplitzBounded_of_norm_le g M hM, M, norm_heatTransform_le_of_norm_le g M hM⟩

/-- A bounded measurable symbol is admissible: `g k_a ∈ L²(dμ)` for every `a`. -/
theorem integrable_norm_mul_coherent_sq_of_norm_le (g : ℂ → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : ∀ z, ‖g z‖ ≤ M) (a : ℂ) :
    Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure := by
  have hcoh : Continuous (coherent a) := by unfold coherent; fun_prop
  have hgk : MemLp (fun z => g z * coherent a z) 2 fockMeasure :=
    (memLp_coherent a).of_le_mul (c := M)
      (hg.mul hcoh.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  exact (memLp_two_iff_integrable_sq_norm hgk.aestronglyMeasurable).1 hgk

/-! ### The coherent-state inner product -/

/-- **Coherent-state inner product** in `L²(dμ)`:
`∫ k_a k̄_b dμ = e^{ā b/2 - |a|²/4 - |b|²/4}`. -/
theorem integral_coherent_mul_conj (a b : ℂ) :
    ∫ z, coherent a z * (starRingEnd ℂ) (coherent b z) ∂fockMeasure =
      exp ((starRingEnd ℂ) a * b / 2 - ‖a‖ ^ 2 / 4 - ‖b‖ ^ 2 / 4) := by
  set c : Fin 2 → ℂ := ![((starRingEnd ℂ) a + b) / 2, I * ((starRingEnd ℂ) a - b) / 2] with hc
  set K : ℂ := ((2 * Real.pi)⁻¹ : ℝ) * exp (-‖a‖ ^ 2 / 4 - ‖b‖ ^ 2 / 4) with hK
  rw [integral_fockMeasure,
    ← (Complex.volume_preserving_equiv_pi.symm _).integral_comp'
      (fun z => fockDensity z • (coherent a z * (starRingEnd ℂ) (coherent b z)))]
  have hpt : ∀ v : Fin 2 → ℝ,
      fockDensity (Complex.measurableEquivPi.symm v) •
          (coherent a (Complex.measurableEquivPi.symm v) *
            (starRingEnd ℂ) (coherent b (Complex.measurableEquivPi.symm v))) =
        K * exp (-(1 / 2 : ℂ) * ∑ i, ((v i : ℝ) : ℂ) ^ 2 + ∑ i, c i * (v i : ℝ)) := by
    intro v
    rw [Complex.measurableEquivPi_symm_apply]
    have hn : ‖((v 0 : ℝ) : ℂ) + (v 1 : ℝ) * I‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    simp only [fockDensity, coherent, Complex.real_smul, ← Complex.exp_conj, hn, hK, hc,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [map_sub, map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_conj, map_pow, map_ofNat]
    push_cast
    rw [mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  simp only [hpt]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sum_add (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) c]
  have hsum : (∑ i, c i ^ 2) / (4 * (1 / 2 : ℂ)) = (starRingEnd ℂ) a * b / 2 := by
    simp only [hc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcard : ((Fintype.card (Fin 2) : ℂ) / 2) = 1 := by simp
  rw [hsum, hcard, Complex.cpow_one, hK]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (-‖a‖ ^ 2 / 4 - ‖b‖ ^ 2 / 4 : ℂ) = -(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4 by ring]
  rw [show (starRingEnd ℂ) a * b / 2 - (‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4 =
      (-(‖a‖ : ℂ) ^ 2 / 4 - (‖b‖ : ℂ) ^ 2 / 4) + (starRingEnd ℂ) a * b / 2 by ring,
    Complex.exp_add]
  push_cast
  field_simp

/-- The overlap of two coherent states has modulus `e^{-|a-b|²/4}`. -/
theorem norm_integral_coherent_mul_conj (a b : ℂ) :
    ‖∫ z, coherent a z * (starRingEnd ℂ) (coherent b z) ∂fockMeasure‖ =
      Real.exp (-‖a - b‖ ^ 2 / 4) := by
  rw [integral_coherent_mul_conj, norm_exp]
  congr 1
  have h2 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * (starRingEnd ℂ) b).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
  have h3 : ((starRingEnd ℂ) a * b).re = (a * (starRingEnd ℂ) b).re := by
    simp [Complex.mul_re]
  simp [Complex.sub_re, ← Complex.ofReal_pow, h2, h3]
  ring

end MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
