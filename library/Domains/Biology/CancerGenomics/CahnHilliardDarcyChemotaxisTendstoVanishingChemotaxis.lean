/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
import MathlibExt.Analysis.PDE.WeakMollification
import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous
import MathlibExt.Analysis.PDE.WeakPartialOrderCommutation
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Vanishing-chemotaxis limit of the Cahn–Hilliard–Darcy tumour model

For the Cahn–Hilliard–Darcy tumour model of H. Garcke and K. F. Lam
(`Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis`) on a bounded domain `Ω ⊆ ℝ³` with
`C³` boundary, under the data, coefficient, and positivity hypotheses on the model, `T > 0`,
`K > 0`, and the fixed exponents `(8/5, 5, 5/4, 8/5, 8/7)`, weak solutions with the regularity
(2.13) for parameters `K`, `χₙ`, `bₙ` whose estimate quantities (2.14) are uniformly bounded
converge along a subsequence, as `χₙ → 0` and `bₙ → 0`, to a weak solution with the regularity
(2.13) of the system without chemotaxis and active transport and without the boundary exchange.

## Main results

* `WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted.tendsto_vanishingChemotaxis`:
  the limit theorem, with convergence of the fields and of their weak derivatives against test
  functions on `(0, T) × Ω`, and convergence of the time-derivative and convection pairings.

## Proof outline

* A bounded sequence in `Lᵖ` of a finite measure, `p > 1`, has a subsequence that converges against
  bounded measurable functions. One subsequence serves all fields and all their weak derivatives.
  Countable families of test functions that are dense in the relevant norms show that the limits
  lie in the same Bochner–Sobolev classes, with the limits of the derivatives as derivatives.
* `Ω` is a bounded Lipschitz domain, so the closure of `Ω` has a finite cover by balls with cones of
  inward displacements. Averages over these cones give the embedding of `H¹(Ω)` into `L^{10/3}(Ω)`
  and show that a sequence that is bounded in `L²(0, T; H¹(Ω))` and `L^∞(0, T; L²(Ω))` and
  converges weakly in `L²(Ω)` at almost every time converges strongly in `L²((0, T) × Ω)`.
* The bounds on the time derivatives give the weak convergence at almost every time, hence the
  strong convergence of `φₙ`, `∇φₙ` and `σₙ`, and their convergence almost everywhere for `φₙ` and
  `σₙ` along a further subsequence.
* The velocity equation holds almost everywhere, and so does
  `A Ψ'(φₙ) = μₙ + B Δφₙ + χₙ σₙ`. The latter bounds the potential term `Ψ'(φₙ)` in `L²`, while
  the Darcy products `μₙ ∇φₙ` and `σₙ ∇φₙ` are controlled in `L¹` and converge against bounded
  test functions as both equations pass to the limit. The products of strongly and weakly
  convergent factors converge, and the convection
  terms are paired with test functions through the bounds of `φₙ` in `L²(0, T; L^∞(Ω))`, from the
  Sobolev embedding of `H²(Ω)`, and of `σₙ` in `L²(0, T; L^{10/3}(Ω))`.
* A trace inequality for smooth functions on `∂Ω` gives the limit of the nutrients a jointly
  measurable trace. Smooth functions are dense in `W^{1,5}(Ω)`, which embeds into the continuous
  functions on the closure of `Ω`, so every test function of the nutrient equation has a trace. The
  boundary term of that equation tends to `0` because `√bₙ` times the norm of the trace of `σₙ` is
  bounded.

## References

* H. Garcke and K. F. Lam, *Global weak solutions and asymptotic limits of a Cahn–Hilliard–Darcy
  system modelling tumour growth*, arXiv:1608.08758v2 (2016), https://arxiv.org/abs/1608.08758:
  Definition 2.1, Theorems 2.1–2.4, Sections 6 and 7.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn multiIndices IsCylinderTestFunction)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- Weak convergence against bounded measurable functions. -/
private def WTend {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ)
    (g : X → ℝ) : Prop :=
  ∀ θ : X → ℝ, Measurable θ → (∃ B : ℝ, ∀ x, |θ x| ≤ B) →
    Tendsto (fun n => ∫ x, f n x * θ x ∂μ) atTop (𝓝 (∫ x, g x * θ x ∂μ))

/-- Lebesgue measure on the cylinder `(0, T) × Ω`. -/
private noncomputable abbrev QM (Ω : Set (E 3)) (T : ℝ) : Measure (ℝ × E 3) :=
  volume.restrict (Ioo 0 T ×ˢ Ω)

/-- Lebesgue measure on `(0, T)`. -/
private noncomputable abbrev TM (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- Lebesgue measure on `Ω`. -/
private noncomputable abbrev OM (Ω : Set (E 3)) : Measure (E 3) := volume.restrict Ω

/-- The `W^{1,ℓ}(Ω)` distance of two witness families. -/
private noncomputable def wdist (ℓ : ℝ≥0∞) (Ω : Set (E 3)) (ζ ζ' : E 3 → ℝ)
    (D D' : (Fin 3 → ℕ) → E 3 → ℝ) : ℝ≥0∞ :=
  eLpNorm (ζ - ζ') ℓ (OM Ω) +
    ∑ i : Fin 3, eLpNorm (D (Pi.single i 1) - D' (Pi.single i 1)) ℓ (OM Ω)

/-- The solutions of the approximating problems. -/
private abbrev RS (M : Model 3) (K χ b : ℝ) (Ω : Set (E 3)) (T : ℝ)
    (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ) :=
  RegularWeakSolution M K χ b Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7) φ μ σ p v

/-! ### Weak convergence -/
section PartA
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private theorem pa_ae_bdd_test {f : ℕ → X → ℝ} {g : X → ℝ} (hw : WTend ν f g) {θ : X → ℝ}
    (hm : AEStronglyMeasurable θ ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |θ x| ≤ B) :
    Tendsto (fun n => ∫ x, f n x * θ x ∂ν) atTop (𝓝 (∫ x, g x * θ x ∂ν)) := by
  let θ' : X → ℝ := fun x => max (-B) (min B (hm.mk θ x))
  have hae : θ =ᵐ[ν] θ' := by
    filter_upwards [hB, hm.ae_eq_mk] with x hx hx'
    have h := abs_le.mp hx
    simp only [θ', ← hx']
    rw [min_eq_right h.2, max_eq_right h.1]
  have hmθ : Measurable θ' :=
    measurable_const.max (measurable_const.min hm.stronglyMeasurable_mk.measurable)
  have h := hw θ' hmθ ⟨|B|, fun x => abs_le.mpr ⟨(neg_le_neg (le_abs_self B)).trans
    (le_max_left _ _), max_le (neg_le_abs B) ((min_le_left _ _).trans (le_abs_self B))⟩⟩
  have e (k : X → ℝ) : ∫ x, k x * θ x ∂ν = ∫ x, k x * θ' x ∂ν :=
    integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
  simpa only [e] using h

omit [IsFiniteMeasure ν] in
private theorem pa_abs_integral_mul_le {f h : X → ℝ} (hf : MemLp f 2 ν) (hh : MemLp h 2 ν) :
    |∫ x, f x * h x ∂ν| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm h 2 ν).toReal := by
  have h1 : ∫ x, f x * h x ∂ν = inner ℝ (hh.toLp h) (hf.toLp f) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  rw [h1, ← Lp.norm_toLp f hf, ← Lp.norm_toLp h hh, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- Approximation of an `L²` function by its truncations. -/
private theorem pa_trunc_tendsto {h : X → ℝ} (hh : MemLp h 2 ν) :
    Tendsto (fun k : ℕ => eLpNorm (h - fun x => max (-(k : ℝ)) (min (k : ℝ) (h x))) 2 ν)
      atTop (𝓝 0) := by
  have hc (k : ℕ) : Continuous fun y : ℝ => max (-(k : ℝ)) (min (k : ℝ) y) := by fun_prop
  have hle (k : ℕ) (x : X) : ‖max (-(k : ℝ)) (min (k : ℝ) (h x))‖ ≤ ‖h x‖ := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    rcases le_total 0 (h x) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
        max_le (by linarith) (min_le_right _ _)⟩
    · rw [abs_of_nonpos h0]
      exact ⟨le_max_of_le_right (by rw [min_eq_right (by linarith)]; linarith),
        max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
  have hm (k : ℕ) := (hc k).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have ht := tendsto_Lp_finite_of_tendsto_ae (μ := ν) (p := 2) (by norm_num) (by norm_num)
    (f := fun (k : ℕ) x => max (-(k : ℝ)) (min (k : ℝ) (h x))) (g := h) hm hh ?_ ?_
  · refine ht.congr fun k => ?_
    rw [← eLpNorm_neg]
    congr 1
    ext x
    simp
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff.mp (unifIntegrable_const (ι := ℕ) (μ := ν) (p := 2)
      (by norm_num) (by norm_num) hh) ε hε
    exact ⟨δ, hδ, fun k s hs => (eLpNorm_mono (hm k).restrict (hle k)).trans (hd k s hs)⟩
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |h x|
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : |h x| ≤ k := hN.trans (by exact_mod_cast hk)
    have h2 := abs_le.mp hk'
    rw [min_eq_right h2.2, max_eq_right h2.1]

private theorem wTend_integral_mul {f : ℕ → X → ℝ} {g h : X → ℝ}
    (_hm : ∀ n, AEStronglyMeasurable (f n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) 2 ν ≤ C) (hg : MemLp g 2 ν) (hw : WTend ν f g)
    (hh : MemLp h 2 ν) :
    Tendsto (fun n => ∫ x, f n x * h x ∂ν) atTop (𝓝 (∫ x, g x * h x ∂ν)) := by
  have hf (n : ℕ) : MemLp (f n) 2 ν := (hb n).trans_lt hC.lt_top
  let t : ℕ → X → ℝ := fun k x => max (-(k : ℝ)) (min (k : ℝ) (h x))
  have hc (k : ℕ) : Continuous fun y : ℝ => max (-(k : ℝ)) (min (k : ℝ) y) := by fun_prop
  have htm (k : ℕ) : AEStronglyMeasurable (t k) ν :=
    (hc k).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have htb (k : ℕ) (x : X) : |t k x| ≤ k := by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htL (k : ℕ) : MemLp (t k) 2 ν :=
    MemLp.of_bound (htm k) k (ae_of_all _ fun x => by simpa using htb k x)
  have hd (k : ℕ) : MemLp (h - t k) 2 ν := hh.sub (htL k)
  have ht0 : Tendsto (fun k => (eLpNorm (h - t k) 2 ν).toReal) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (pa_trunc_tendsto hh)
  have hsplit {u : X → ℝ} (hu : MemLp u 2 ν) (k : ℕ) :
      ∫ x, u x * h x ∂ν = ∫ x, u x * t k x ∂ν + ∫ x, u x * (h - t k) x ∂ν := by
    have h := integral_add (hu.integrable_mul (htL k)) (hu.integrable_mul (hd k))
    simp only [Pi.mul_apply] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
  set A := C.toReal + (eLpNorm g 2 ν).toReal + 1 with hA
  have hApos : 0 < A := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (ht0.eventually (gt_mem_nhds (show 0 < ε / (3 * A) by positivity))).exists
  have h1 := pa_ae_bdd_test hw (htm k) (ae_of_all _ (htb k))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1 (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq] at h2 ⊢
  rw [hsplit (hf n) k, hsplit hg k]
  have h3 := pa_abs_integral_mul_le (hf n) (hd k)
  have h4 := pa_abs_integral_mul_le hg (hd k)
  have h5 : (eLpNorm (f n) 2 ν).toReal ≤ A :=
    (ENNReal.toReal_mono hC (hb n)).trans (by rw [hA]; linarith [ENNReal.toReal_nonneg (a :=
      eLpNorm g 2 ν)])
  have h6 : (eLpNorm g 2 ν).toReal ≤ A := by
    rw [hA]; linarith [ENNReal.toReal_nonneg (a := C)]
  have h0 : 0 ≤ (eLpNorm (h - t k) 2 ν).toReal := ENNReal.toReal_nonneg
  have h7 : A * (eLpNorm (h - t k) 2 ν).toReal < ε / 3 := by
    rw [lt_div_iff₀ (by positivity)] at hk
    linarith
  have h8 := h3.trans (mul_le_mul_of_nonneg_right h5 h0)
  have h9 := h4.trans (mul_le_mul_of_nonneg_right h6 h0)
  rw [abs_lt] at h2 ⊢
  rw [abs_le] at h8 h9
  constructor <;> linarith

private theorem wTend_strong_mul {a b : ℕ → X → ℝ} {a₀ b₀ : X → ℝ}
    (ha : ∀ n, MemLp (a n) 2 ν) (ha₀ : MemLp a₀ 2 ν)
    (hs : Tendsto (fun n => eLpNorm (a n - a₀) 2 ν) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (b n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (b n) 2 ν ≤ C) (hb₀ : MemLp b₀ 2 ν) (hw : WTend ν b b₀) :
    WTend ν (fun n x => a n x * b n x) (fun x => a₀ x * b₀ x) := by
  rintro θ hθ ⟨B, hB⟩
  have hbL (n : ℕ) : MemLp (b n) 2 ν := (hb n).trans_lt hC.lt_top
  have hθL {u : X → ℝ} (hu : MemLp u 2 ν) : MemLp (fun x => u x * θ x) 2 ν := by
    refine hu.of_le_mul (c := |B|) (hu.aestronglyMeasurable.mul hθ.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((by simpa using hB x : ‖θ x‖ ≤ B).trans (le_abs_self B))
      (norm_nonneg _)
  have h1 := wTend_integral_mul hm hC hb hb₀ hw (hθL ha₀)
  have hd (n : ℕ) : MemLp (a n - a₀) 2 ν := (ha n).sub ha₀
  have h2 : Tendsto (fun n => ∫ x, b n x * ((a n - a₀) x * θ x) ∂ν) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => C.toReal * (|B| * (eLpNorm (a n - a₀) 2 ν).toReal)) atTop
        (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
      simpa using (this.const_mul |B|).const_mul C.toReal
    refine squeeze_zero_norm (fun n => ?_) h3
    have h4 := pa_abs_integral_mul_le (hbL n) (hθL (hd n))
    refine (Real.norm_eq_abs _).le.trans (h4.trans ?_)
    have h5 : eLpNorm (fun x => (a n - a₀) x * θ x) 2 ν ≤
        ENNReal.ofReal |B| * eLpNorm (a n - a₀) 2 ν := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hθL (hd n)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_) 2
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((by simpa using hB x : ‖θ x‖ ≤ B).trans (le_abs_self B))
        (norm_nonneg _)
    have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hd n).ne) h5
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg B)] at h6
    exact mul_le_mul (ENNReal.toReal_mono hC (hb n)) h6 ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg
  have h7 := h1.add h2
  rw [add_zero] at h7
  have e : ∫ x, a₀ x * b₀ x * θ x ∂ν = ∫ x, b₀ x * (a₀ x * θ x) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [e]
  refine h7.congr fun n => ?_
  have h := integral_add ((hbL n).integrable_mul (hθL ha₀)) ((hbL n).integrable_mul (hθL (hd n)))
  simp only [Pi.mul_apply] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)

omit [IsFiniteMeasure ν] in
private theorem pa_unifIntegrable {f : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (f n) ν)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (f n) 2 ν ≤ C) : UnifIntegrable f 1 ν := by
  rw [unifIntegrable_iff]
  intro ε hε
  have hC1 : C + 1 ≠ ⊤ := by finiteness
  have hC0 : C + 1 ≠ 0 := by simp
  refine ⟨(ε / (C + 1)) ^ 2, by
    exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (ENNReal.div_ne_zero.mpr ⟨hε.ne', hC1⟩)),
    fun n s hs' => ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ν.restrict s) (p := 1) (q := 2)
    (by norm_num) (hm n).restrict
  refine h1.trans ?_
  have h2 : eLpNorm (f n) 2 (ν.restrict s) ≤ C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hb n)
  have h3 : ν s ^ (1 / 2 : ℝ) ≤ ε / (C + 1) := by
    refine (ENNReal.rpow_le_rpow hs' (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h4 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [h4, Measure.restrict_apply_univ]
  refine (mul_le_mul' (h2.trans (le_self_add : C ≤ C + 1)) h3).trans ?_
  rw [ENNReal.mul_div_cancel hC0 hC1]

private theorem wTend_of_ae_tendsto {f : ℕ → X → ℝ} {g : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) 2 ν ≤ C)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    MemLp g 2 ν ∧ WTend ν f g := by
  have hgm : AEStronglyMeasurable g ν := aestronglyMeasurable_of_tendsto_ae _ hm hae
  have hg : MemLp g 2 ν := by
    refine lt_of_le_of_lt ((Lp.eLpNorm_lim_le_liminf_eLpNorm hm g hgm hae).trans ?_) hC.lt_top
    exact liminf_le_of_le (by isBoundedDefault) fun b hb' =>
      hb'.exists.elim fun n hn => hn.trans (hb n)
  refine ⟨hg, ?_⟩
  rintro θ hθ ⟨B, hB⟩
  have h1 := tendsto_Lp_finite_of_tendsto_ae (μ := ν) (p := 1) le_rfl (by norm_num) hm
    (hg.mono_exponent (by norm_num)) (pa_unifIntegrable hm hC hb) hae
  have hf (n : ℕ) : Integrable (f n) ν :=
    MemLp.integrable (q := 2) (by norm_num) ((hb n).trans_lt hC.lt_top)
  have hg1 : Integrable g ν := hg.integrable (by norm_num)
  have hθi {u : X → ℝ} (hu : Integrable u ν) : Integrable (fun x => u x * θ x) ν :=
    hu.mul_bdd (c := B) hθ.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hB x)
  refine tendsto_integral_of_L1' _
    (Eventually.of_forall fun n => hθi (hf n)) ?_
  have h2 : Tendsto (fun n => ENNReal.ofReal |B| * eLpNorm (f n - g) 1 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun n => ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hθi (hf n)).sub (hθi hg1)).aestronglyMeasurable (ae_of_all _ fun x => ?_) 1
  simp only [Pi.sub_apply]
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((by simpa using hB x : ‖θ x‖ ≤ B).trans (le_abs_self B))
    (norm_nonneg _)

private theorem wTend_bdd_mul {m b : ℕ → X → ℝ} {m₀ b₀ : X → ℝ}
    (hmm : ∀ n, AEStronglyMeasurable (m n) ν) {B : ℝ} (hB : ∀ n x, |m n x| ≤ B)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n => m n x) atTop (𝓝 (m₀ x)))
    (hm : ∀ n, AEStronglyMeasurable (b n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (b n) 2 ν ≤ C) (hb₀ : MemLp b₀ 2 ν) (hw : WTend ν b b₀) :
    WTend ν (fun n x => m n x * b n x) (fun x => m₀ x * b₀ x) := by
  have hL (n : ℕ) : MemLp (m n) 2 ν :=
    MemLp.of_bound (hmm n) B (ae_of_all _ fun x => by simpa using hB n x)
  have hm₀ : AEStronglyMeasurable m₀ ν := aestronglyMeasurable_of_tendsto_ae _ hmm hae
  have hB₀ : ∀ᵐ x ∂ν, ‖m₀ x‖ ≤ B := by
    filter_upwards [hae] with x hx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun n => by simpa using hB n x)
  have hL₀ : MemLp m₀ 2 ν := MemLp.of_bound hm₀ B hB₀
  refine wTend_strong_mul hL hL₀ ?_ hm hC hb hb₀ hw
  refine tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hmm hL₀ ?_ hae
  rw [unifIntegrable_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff.mp (unifIntegrable_const (ι := ℕ) (μ := ν) (p := 2)
    (by norm_num) (by norm_num) (memLp_const (μ := ν) (p := 2) B)) ε hε
  exact ⟨δ, hδ, fun k s hs => (eLpNorm_mono (hmm k).restrict fun x =>
    (hB k x).trans (le_abs_self B)).trans (hd k s hs)⟩

omit [IsFiniteMeasure ν] in
private theorem pa_integrable_test {u θ : X → ℝ} (hu : Integrable u ν) (hθ : Measurable θ)
    {B : ℝ} (hB : ∀ x, |θ x| ≤ B) : Integrable (fun x => u x * θ x) ν :=
  hu.mul_bdd (c := B) hθ.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hB x)

omit [MeasurableSpace X] in
private theorem pa_ind_bdd {s : Set X} (x : X) : |s.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

omit [IsFiniteMeasure ν] in
private theorem pa_ind_integral (u : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    ∫ x, u x * s.indicator (fun _ => (1 : ℝ)) x ∂ν = ∫ x in s, u x ∂ν := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ s <;> simp [h]

omit [IsFiniteMeasure ν] in
private theorem pa_nonneg_of_wTend {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Integrable g ν)
    (hf : ∀ n, 0 ≤ᵐ[ν] f n) (hw : WTend ν f g) : 0 ≤ᵐ[ν] g := by
  refine ae_nonneg_of_forall_setIntegral_nonneg hg fun s hs _ => ?_
  have h := hw (s.indicator fun _ => 1) (measurable_const.indicator hs) ⟨1, pa_ind_bdd⟩
  rw [pa_ind_integral g hs] at h
  refine ge_of_tendsto' h fun n => ?_
  rw [pa_ind_integral (f n) hs]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (hf n))

omit [IsFiniteMeasure ν] in
private theorem wTend_abs_le {f N : ℕ → X → ℝ} {f₀ N₀ : X → ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hN : ∀ n, Integrable (N n) ν) (hf₀ : Integrable f₀ ν)
    (hN₀ : Integrable N₀ ν) (hle : ∀ n, ∀ᵐ x ∂ν, |f n x| ≤ N n x) (hwf : WTend ν f f₀)
    (hwN : WTend ν N N₀) : ∀ᵐ x ∂ν, |f₀ x| ≤ N₀ x := by
  have h1 : 0 ≤ᵐ[ν] fun x => N₀ x - f₀ x := by
    refine pa_nonneg_of_wTend (f := fun n x => N n x - f n x) (hN₀.sub hf₀) (fun n => ?_) ?_
    · filter_upwards [hle n] with x hx
      simpa using (le_abs_self _).trans hx
    · rintro θ hθ ⟨B, hB⟩
      have h := (hwN θ hθ ⟨B, hB⟩).sub (hwf θ hθ ⟨B, hB⟩)
      simp only [sub_mul]
      rw [integral_sub (pa_integrable_test hN₀ hθ hB) (pa_integrable_test hf₀ hθ hB)]
      refine h.congr fun n => ?_
      rw [integral_sub (pa_integrable_test (hN n) hθ hB) (pa_integrable_test (hf n) hθ hB)]
  have h2 : 0 ≤ᵐ[ν] fun x => N₀ x + f₀ x := by
    refine pa_nonneg_of_wTend (f := fun n x => N n x + f n x) (hN₀.add hf₀) (fun n => ?_) ?_
    · filter_upwards [hle n] with x hx
      have := (neg_le_abs (f n x)).trans hx
      simp only [Pi.zero_apply]
      linarith
    · rintro θ hθ ⟨B, hB⟩
      have h := (hwN θ hθ ⟨B, hB⟩).add (hwf θ hθ ⟨B, hB⟩)
      simp only [add_mul]
      rw [integral_add (pa_integrable_test hN₀ hθ hB) (pa_integrable_test hf₀ hθ hB)]
      refine h.congr fun n => ?_
      rw [integral_add (pa_integrable_test (hN n) hθ hB) (pa_integrable_test (hf n) hθ hB)]
  filter_upwards [h1, h2] with x h3 h4
  simp only [Pi.zero_apply] at h3 h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsFiniteMeasure ν] in
private theorem ae_eq_of_wTend {f : ℕ → X → ℝ} {g g' : X → ℝ} (hg : Integrable g ν)
    (hg' : Integrable g' ν) (h : WTend ν f g) (h' : WTend ν f g') : g =ᵐ[ν] g' := by
  refine hg.ae_eq_of_forall_setIntegral_eq g g' hg' fun s hs _ => ?_
  have h1 := h (s.indicator fun _ => 1) (measurable_const.indicator hs) ⟨1, pa_ind_bdd⟩
  have h2 := h' (s.indicator fun _ => 1) (measurable_const.indicator hs) ⟨1, pa_ind_bdd⟩
  rw [pa_ind_integral _ hs] at h1 h2
  exact tendsto_nhds_unique h1 h2

/-- The tangent inequality for `y ↦ |y| ^ r`. -/
private theorem pa_tangent {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) :
    |b| ^ r + r * ((a - b) * (|b| ^ (r - 1) * SignType.sign b)) ≤ |a| ^ r := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [abs_zero, sign_zero, SignType.coe_zero, mul_zero, add_zero]
    rw [Real.zero_rpow (by linarith)]
    positivity
  have hb' : 0 < |b| := abs_pos.mpr hb
  have h1 : a * SignType.sign b ≤ |a| := by
    rcases lt_or_gt_of_ne hb with h | h
    · simpa [h] using neg_le_abs a
    · simpa [h] using le_abs_self a
  have h2 : b * SignType.sign b = |b| := by rw [mul_comm]; exact sign_mul_self b
  have h3 := one_add_mul_self_le_rpow_one_add (s := |a| / |b| - 1)
    (by linarith [div_nonneg (abs_nonneg a) hb'.le]) hr
  rw [add_sub_cancel, Real.div_rpow (abs_nonneg a) hb'.le, le_div_iff₀ (by positivity)] at h3
  refine le_trans ?_ h3
  have h4 : |b| ^ r = |b| ^ (r - 1) * |b| := by
    rw [← Real.rpow_add_one hb'.ne', sub_add_cancel]
  have h5 : (1 + r * (|a| / |b| - 1)) * |b| ^ r =
      |b| ^ r + r * ((|a| - |b|) * |b| ^ (r - 1)) := by
    rw [add_mul, one_mul, h4]
    field_simp
  rw [h5]
  have h6 : (a - b) * (|b| ^ (r - 1) * SignType.sign b) ≤ (|a| - |b|) * |b| ^ (r - 1) := by
    have : (a - b) * (|b| ^ (r - 1) * SignType.sign b) =
        (a * SignType.sign b - |b|) * |b| ^ (r - 1) := by rw [← h2]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem pa_wTend_abs_le_const {f : ℕ → X → ℝ} {g : X → ℝ} (hg : Integrable g ν)
    (hf : ∀ n, Integrable (f n) ν) {B : ℝ} (hle : ∀ n, ∀ᵐ x ∂ν, |f n x| ≤ B)
    (hw : WTend ν f g) : ∀ᵐ x ∂ν, |g x| ≤ B :=
  wTend_abs_le (N := fun _ _ => B) hf (fun _ => integrable_const B) hg (integrable_const B) hle hw
    fun _ _ _ => tendsto_const_nhds

omit [IsFiniteMeasure ν] in
private theorem pa_integral_rpow_eq {f : X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p ν) : ∫ x, |f x| ^ p.toReal ∂ν = (eLpNorm f p ν).toReal ^ p.toReal := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : p.toReal ≠ 0 := (ENNReal.toReal_pos h0 hp').ne'
  have hn : 0 ≤ ∫ x, |f x| ^ p.toReal ∂ν := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm h0 hp']
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (by positivity), Real.rpow_inv_rpow hn hr]

private theorem pa_eLpNorm_trunc_le {f : ℕ → X → ℝ} {g : X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (hgm : Measurable g) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) p ν ≤ C) (hw : WTend ν f g) (R : ℕ) :
    eLpNorm ({x | |g x| ≤ R}.indicator g) p ν ≤ C := by
  set r := p.toReal with hr
  have hr1 : 1 ≤ r := by
    rw [hr]
    simpa using ENNReal.toReal_mono hp' hp
  have hr0 : 0 ≤ r - 1 := by linarith
  have hs : MeasurableSet {x | |g x| ≤ R} := measurableSet_le (by fun_prop) measurable_const
  set u := {x | |g x| ≤ (R : ℝ)}.indicator g with hu
  have hum : Measurable u := hgm.indicator hs
  have huR (x : X) : |u x| ≤ R := by
    by_cases h : |g x| ≤ R
    · simp [hu, h]
    · simp [hu, h]
  let θ : X → ℝ := fun x => |u x| ^ (r - 1) * SignType.sign (u x)
  have hsg (y : ℝ) : |((SignType.sign y : SignType) : ℝ)| ≤ 1 := by
    rcases lt_trichotomy y 0 with h | h | h <;> simp [h]
  have hθm : Measurable θ := by
    refine (hum.norm.pow_const (r - 1)).mul ?_
    have h1 : Measurable fun y : ℝ => ((SignType.sign y : SignType) : ℝ) := by
      have h2 : (fun y : ℝ => ((SignType.sign y : SignType) : ℝ)) =
          fun y => if 0 < y then 1 else if y < 0 then -1 else 0 := by
        ext y
        rcases lt_trichotomy y 0 with h | h | h <;> simp [h, not_lt_of_gt]
      rw [h2]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact h1.comp hum
  have hθB (x : X) : |θ x| ≤ (R : ℝ) ^ (r - 1) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |u x| ^ (r - 1))]
    refine (mul_le_of_le_one_right (by positivity) (hsg _)).trans ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (huR x) hr0
  have huθ (x : X) : u x * θ x = g x * θ x := by
    by_cases h : |g x| ≤ R
    · simp [hu, h]
    · simp [θ, hu, h]
  have hfL (n : ℕ) : MemLp (f n) p ν := (hb n).trans_lt hC.lt_top
  have hfi (n : ℕ) : Integrable (f n) ν := (hfL n).integrable hp
  have huL : MemLp u p ν :=
    MemLp.of_bound hum.aestronglyMeasurable R (ae_of_all _ fun x => by simpa using huR x)
  have hui : Integrable u ν := huL.integrable hp
  have hpi {k : X → ℝ} (hk : MemLp k p ν) : Integrable (fun x => |k x| ^ r) ν := by
    simpa using hk.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hp'
  have hkey (n : ℕ) : ∫ x, |u x| ^ r ∂ν + r * (∫ x, f n x * θ x ∂ν - ∫ x, g x * θ x ∂ν) ≤
      C.toReal ^ r := by
    have h1 : ∫ x, |f n x| ^ r ∂ν ≤ C.toReal ^ r := by
      rw [hr, pa_integral_rpow_eq hp hp' (hfL n)]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hC (hb n))
        ENNReal.toReal_nonneg
    refine le_trans ?_ h1
    have i1 := pa_integrable_test (hfi n) hθm hθB
    have i2 := pa_integrable_test hui hθm hθB
    have i3 : Integrable (fun x => r * (f n x * θ x - u x * θ x)) ν := (i1.sub i2).const_mul r
    rw [← integral_congr_ae (ae_of_all ν huθ), ← integral_sub i1 i2, ← integral_const_mul,
      ← integral_add (hpi huL) i3]
    refine integral_mono ((hpi huL).add i3) (hpi (hfL n)) fun x => ?_
    have h2 := pa_tangent hr1 (f n x) (u x)
    simpa only [θ, sub_mul] using h2
  have hlim : ∫ x, |u x| ^ r ∂ν ≤ C.toReal ^ r := by
    have h1 := ((hw θ hθm ⟨_, hθB⟩).sub_const (∫ x, g x * θ x ∂ν)).const_mul r
    have h2 := h1.const_add (∫ x, |u x| ^ r ∂ν)
    rw [sub_self, mul_zero, add_zero] at h2
    exact le_of_tendsto' h2 hkey
  rw [hr, pa_integral_rpow_eq hp hp' huL,
    Real.rpow_le_rpow_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by linarith)] at hlim
  exact (ENNReal.toReal_le_toReal huL.ne hC).mp hlim

private theorem wTend_eLpNorm_le {f : ℕ → X → ℝ} {g : X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : ∀ n, AEStronglyMeasurable (f n) ν) (hg : Integrable g ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) p ν ≤ C) (hw : WTend ν f g) : eLpNorm g p ν ≤ C := by
  have hfi (n : ℕ) : Integrable (f n) ν :=
    MemLp.integrable hp ((hb n).trans_lt hC.lt_top)
  by_cases hp' : p = ⊤
  · subst hp'
    have h1 (n : ℕ) : ∀ᵐ x ∂ν, |f n x| ≤ C.toReal := by
      have h2 := hb n
      rw [eLpNorm_exponent_top (hm n)] at h2
      filter_upwards [ae_le_eLpNormEssSup (f := f n) (μ := ν)] with x hx
      have h3 := ENNReal.toReal_mono hC (hx.trans h2)
      simpa using h3
    have h2 := pa_wTend_abs_le_const hg hfi h1 hw
    have h3 := eLpNorm_le_of_ae_bound (p := ⊤) hg.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using h2)
    simpa [ENNReal.ofReal_toReal hC] using h3
  · let g' := hg.aestronglyMeasurable.mk g
    have hae : g =ᵐ[ν] g' := hg.aestronglyMeasurable.ae_eq_mk
    have hgm : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hw' : WTend ν f g' := fun θ hθ hB => by
      rw [← integral_congr_ae (show (fun x => g x * θ x) =ᵐ[ν] fun x => g' x * θ x by
        filter_upwards [hae] with x hx; rw [hx])]
      exact hw θ hθ hB
    rw [eLpNorm_congr_ae hae]
    have hs (R : ℕ) : MeasurableSet {x | |g' x| ≤ R} :=
      measurableSet_le (by fun_prop) measurable_const
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun R : ℕ => {x | |g' x| ≤ R}.indicator g')
      (fun R => (hgm.indicator (hs R)).aestronglyMeasurable) g' hgm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)).trans ?_
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |g' x|
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : |g' x| ≤ k := hN.trans (by exact_mod_cast hk)
      simp [Set.indicator, hk']
    · exact liminf_le_of_le (by isBoundedDefault) fun b hb' =>
        hb'.exists.elim fun R hR => hR.trans (pa_eLpNorm_trunc_le hp hp' hgm hC hb hw' R)

/-- Simultaneous weak limits of countably many uniformly bounded sequences. -/
private theorem pa_exists_subseq_bdd {J : Type*} [Countable J] (F : J → ℕ → X → ℝ)
    (hF : ∀ j n, Measurable (F j n)) (B : J → ℝ) (hB : ∀ j n x, |F j n x| ≤ B j) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ G : J → X → ℝ, (∀ j, Integrable (G j) ν) ∧
      ∀ j, WTend ν (fun m => F j (ns m)) (G j) := by
  classical
  let : MeasurableSpace J := ⊤
  have : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
  let κ : Measure J := (Measure.count : Measure J).toFinite
  have hκ (j : J) : κ {j} ≠ 0 := fun h => by
    have h1 := absolutelyContinuous_toFinite (Measure.count : Measure J) h
    simp at h1
  let Φ : ℕ → J × X → ℝ := fun n z => F z.1 n z.2 / (|B z.1| + 1)
  have hΦm (n : ℕ) : Measurable (Φ n) := by
    refine measurable_from_prod_countable_right fun j => ?_
    exact (hF j n).div_const (|B j| + 1)
  have hΦb (n : ℕ) (z : J × X) : ‖Φ n z‖ ≤ 1 := by
    have h1 : 0 < |B z.1| + 1 := by positivity
    simp only [Φ, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos h1, div_le_one h1]
    exact (hB z.1 n z.2).trans ((le_abs_self _).trans (by linarith))
  have hΦL (n : ℕ) : MemLp (Φ n) 2 (κ.prod ν) :=
    MemLp.of_bound (hΦm n).aestronglyMeasurable 1 (ae_of_all _ (hΦb n))
  open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted in
  obtain ⟨ns, hns, y, hy⟩ := exists_subseq_tendsto_real_dual_of_norm_le
      (x := fun n => (hΦL n).toLp (Φ n)) (fun n => Lp.norm_le_of_ae_bound zero_le_one (by
        filter_upwards [(hΦL n).coeFn_toLp] with z hz
        rw [hz]
        exact hΦb n z))
  have hyL : MemLp (y : J × X → ℝ) 2 (κ.prod ν) := Lp.memLp y
  have hyi := (hyL.integrable (by norm_num)).prod_right_ae
  rw [ae_iff_of_countable] at hyi
  refine ⟨ns, hns, fun j x => (|B j| + 1) * y (j, x), fun j => (hyi j (hκ j)).const_mul _,
    fun j θ hθ => ?_⟩
  rintro ⟨A, hA⟩
  let h : J × X → ℝ := fun z => if z.1 = j then θ z.2 else 0
  have hhm : Measurable h := by
    refine measurable_from_prod_countable_right fun i => ?_
    by_cases hi : i = j
    · simpa [h, hi] using hθ
    · simp [h, hi]
  have hhL : MemLp h 2 (κ.prod ν) := by
    refine MemLp.of_bound hhm.aestronglyMeasurable |A| (ae_of_all _ fun z => ?_)
    by_cases hi : z.1 = j
    · simpa [h, hi] using (hA z.2).trans (le_abs_self A)
    · simp [h, hi]
  have hint {u : J × X → ℝ} (hu : MemLp u 2 (κ.prod ν)) :
      ∫ z, u z * h z ∂(κ.prod ν) = κ.real {j} * ∫ x, u (j, x) * θ x ∂ν := by
    have h1 := integral_prod _ (hu.integrable_mul hhL)
    simp only [Pi.mul_apply] at h1
    rw [h1]
    have h2 : (fun i => ∫ x, u (i, x) * h (i, x) ∂ν) =
        ({j} : Set J).indicator fun i => ∫ x, u (i, x) * θ x ∂ν := by
      ext i
      by_cases hi : i = j <;> simp [h, hi]
    rw [h2, integral_indicator (measurableSet_singleton j), integral_singleton, smul_eq_mul]
  have hc := hy (innerSL ℝ (hhL.toLp h))
  have hin {u : J × X → ℝ} (z : Lp ℝ 2 (κ.prod ν)) (hu : MemLp u 2 (κ.prod ν))
      (hz : z =ᵐ[κ.prod ν] u) :
      innerSL ℝ (hhL.toLp h) z = κ.real {j} * ∫ x, u (j, x) * θ x ∂ν := by
    rw [innerSL_apply_apply, L2.inner_def, ← hint hu]
    refine integral_congr_ae ?_
    filter_upwards [hhL.coeFn_toLp, hz] with w h1 h2
    simp [h1, h2]
  rw [hin y hyL EventuallyEq.rfl] at hc
  have hκr : κ.real {j} ≠ 0 := by
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using hκ j
  have hc' := hc.const_mul ((|B j| + 1) * (κ.real {j})⁻¹)
  have hB0 : (|B j| + 1) ≠ 0 := by positivity
  have e (a : ℝ) : (|B j| + 1) * (κ.real {j})⁻¹ * (κ.real {j} * a) = (|B j| + 1) * a := by
    field_simp
  rw [e, ← integral_const_mul] at hc'
  simp only [mul_assoc]
  refine hc'.congr fun m => ?_
  rw [hin _ (hΦL (ns m)) (hΦL (ns m)).coeFn_toLp, e, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Φ]
  field_simp

omit [IsFiniteMeasure ν] in
private theorem pa_abs_test_sub_le {u u' θ : X → ℝ} (hu : Integrable u ν) (hu' : Integrable u' ν)
    (hθ : Measurable θ) {A : ℝ} (hA : ∀ x, |θ x| ≤ A) :
    |∫ x, u x * θ x ∂ν - ∫ x, u' x * θ x ∂ν| ≤ |A| * (eLpNorm (u - u') 1 ν).toReal := by
  have h1 : (eLpNorm (u - u') 1 ν).toReal = ∫ x, |u x - u' x| ∂ν := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hu.sub hu').aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hu.sub hu').aestronglyMeasurable]
    rfl
  rw [h1, ← integral_sub (pa_integrable_test hu hθ hA) (pa_integrable_test hu' hθ hA),
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _) ((hu.sub hu').abs.const_mul |A|)
    (ae_of_all _ fun x => ?_))
  simp only [← sub_mul]
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hA x).trans (le_abs_self A)) (abs_nonneg _)

private noncomputable def pa_trunc (k : ℕ) (y : ℝ) : ℝ := max (-(k : ℝ)) (min (k : ℝ) y)

private theorem pa_abs_trunc_le (k : ℕ) (y : ℝ) : |pa_trunc k y| ≤ k := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem pa_sub_trunc_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 1 ≤ r) (y : ℝ) :
    |y - pa_trunc k y| ≤ |y| ^ r * (k : ℝ) ^ (-(r - 1)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h : |y| ≤ k
  · have h2 := abs_le.mp h
    rw [pa_trunc, min_eq_right h2.2, max_eq_right h2.1, sub_self, abs_zero]
    positivity
  · push Not at h
    have hy : 0 < |y| := hk'.trans h
    have h1 : |y - pa_trunc k y| ≤ |y| := by
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [pa_trunc, min_eq_left h.le, max_eq_right (by linarith), abs_le]
        constructor <;> linarith
      · rw [abs_of_nonpos h0] at h ⊢
        rw [pa_trunc, min_eq_right (by linarith), max_eq_left (by linarith), abs_le]
        constructor <;> linarith
    refine h1.trans ?_
    rw [Real.rpow_neg hk'.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc |y| * (k : ℝ) ^ (r - 1) ≤ |y| * |y| ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk'.le h.le (by linarith)) hy.le
      _ = |y| ^ r := by rw [mul_comm, ← Real.rpow_add_one hy.ne', sub_add_cancel]

/-- Truncation converges in `L¹`, uniformly on bounded sets of `Lʳ`, `r > 1`. -/
private theorem pa_exists_trunc_bound {f : ℕ → X → ℝ} {p : ℝ≥0∞} (hp : 1 < p)
    (hm : ∀ n, AEStronglyMeasurable (f n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) p ν ≤ C) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ n,
      (eLpNorm (f n - fun x => pa_trunc k (f n x)) 1 ν).toReal ≤ δ k := by
  set q := min p 2 with hq
  have hq1 : 1 < q := lt_min hp (by norm_num)
  have hq' : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right p 2)
  have hfp (n : ℕ) : MemLp (f n) p ν := (hb n).trans_lt hC.lt_top
  have hfq (n : ℕ) : MemLp (f n) q ν := (hfp n).mono_exponent (min_le_left _ _)
  have hr : 1 < q.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hq').mpr hq1
  set r := q.toReal with hr'
  set D := C * ν univ ^ (1 / q.toReal - 1 / p.toReal) with hD
  have hD' : D ≠ ⊤ := by
    refine ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))
    rw [sub_nonneg]
    by_cases hpt : p = ⊤
    · simp [hpt]
    · exact one_div_le_one_div_of_le (by linarith)
        (ENNReal.toReal_mono hpt (min_le_left _ _))
  have hbq (n : ℕ) : eLpNorm (f n) q ν ≤ D :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (min_le_left _ _) (hm n)).trans
      (mul_le_mul_left (hb n) _)
  refine ⟨fun k => D.toReal ^ r * (k : ℝ) ^ (-(r - 1)), ?_, ?_⟩
  · simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < r - 1)).comp
      tendsto_natCast_atTop_atTop).const_mul (D.toReal ^ r)
  · filter_upwards [eventually_gt_atTop 0] with k hk n
    have hTm : AEStronglyMeasurable (f n - fun x => pa_trunc k (f n x)) ν := by
      refine (hm n).sub ?_
      have : Continuous (pa_trunc k) := by unfold pa_trunc; fun_prop
      exact this.comp_aestronglyMeasurable (hm n)
    have hri : Integrable (fun x => |f n x| ^ r) ν := by
      simpa using (hfq n).integrable_norm_rpow (zero_lt_one.trans hq1).ne' hq'
    rw [eLpNorm_one_eq_lintegral_eNorm hTm, ← integral_norm_eq_lintegral_eNorm hTm]
    have h1 : ∫ x, ‖(f n - fun x => pa_trunc k (f n x)) x‖ ∂ν ≤
        ∫ x, |f n x| ^ r * (k : ℝ) ^ (-(r - 1)) ∂ν :=
      integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hri.mul_const _)
        (ae_of_all _ fun x => pa_sub_trunc_le hk hr.le (f n x))
    refine h1.trans ?_
    rw [integral_mul_const, hr', pa_integral_rpow_eq hq1.le hq' (hfq n)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hD' (hbq n)) (by linarith)) (by positivity)

/-- A weak limit from weak limits of all truncations. -/
private theorem pa_exists_limit {f : ℕ → X → ℝ} {p : ℝ≥0∞} (hp : 1 < p)
    (hm : ∀ n, AEStronglyMeasurable (f n) ν) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (f n) p ν ≤ C) {G : ℕ → X → ℝ} (hG : ∀ k, Integrable (G k) ν)
    (hw : ∀ k, WTend ν (fun n x => pa_trunc k (f n x)) (G k)) :
    ∃ g : X → ℝ, Measurable g ∧ Integrable g ν ∧ WTend ν f g := by
  obtain ⟨δ, hδ, hδb⟩ := pa_exists_trunc_bound hp hm hC hb
  have hfi (n : ℕ) : Integrable (f n) ν := MemLp.integrable hp.le ((hb n).trans_lt hC.lt_top)
  have hTc (k : ℕ) : Continuous (pa_trunc k) := by unfold pa_trunc; fun_prop
  have hTi (k n : ℕ) : Integrable (fun x => pa_trunc k (f n x)) ν :=
    (MemLp.of_bound (p := 1) ((hTc k).comp_aestronglyMeasurable (hm n)) k
      (ae_of_all _ fun x => pa_abs_trunc_le k (f n x))).integrable le_rfl
  have hfin {u u' : X → ℝ} (hu : Integrable u ν) (hu' : Integrable u' ν) :
      eLpNorm (u - u') 1 ν ≠ ⊤ := (memLp_one_iff_integrable.mpr (hu.sub hu')).ne
  have hGG {k l : ℕ} (hk : ∀ n, (eLpNorm (f n - fun x => pa_trunc k (f n x)) 1 ν).toReal ≤ δ k)
      (hl : ∀ n, (eLpNorm (f n - fun x => pa_trunc l (f n x)) 1 ν).toReal ≤ δ l) :
      (eLpNorm (G k - G l) 1 ν).toReal ≤ δ k + δ l := by
    have hpos : 0 ≤ δ k + δ l := add_nonneg (ENNReal.toReal_nonneg.trans (hk 0))
      (ENNReal.toReal_nonneg.trans (hl 0))
    refine ENNReal.toReal_le_of_le_ofReal hpos ?_
    refine wTend_eLpNorm_le (f := fun n => (fun x => pa_trunc k (f n x)) -
      fun x => pa_trunc l (f n x)) le_rfl (fun n => ((hTi k n).sub (hTi l n)).aestronglyMeasurable)
      ((hG k).sub (hG l)) ENNReal.ofReal_ne_top (fun n => ?_) ?_
    · have h1 : ((fun x => pa_trunc k (f n x)) - fun x => pa_trunc l (f n x)) =
          (f n - fun x => pa_trunc l (f n x)) - (f n - fun x => pa_trunc k (f n x)) := by
        ext x
        simp
      rw [h1]
      refine (eLpNorm_sub_le le_rfl).trans ?_
      rw [← ENNReal.ofReal_toReal (hfin (hfi n) (hTi l n)),
        ← ENNReal.ofReal_toReal (hfin (hfi n) (hTi k n)),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith [hk n, hl n])
    · rintro θ hθ ⟨A, hA⟩
      have h := (hw k θ hθ ⟨A, hA⟩).sub (hw l θ hθ ⟨A, hA⟩)
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (pa_integrable_test (hG k) hθ hA) (pa_integrable_test (hG l) hθ hA)]
      refine h.congr fun n => ?_
      rw [integral_sub (pa_integrable_test (hTi k n) hθ hA) (pa_integrable_test (hTi l n) hθ hA)]
  have hGL (k : ℕ) : MemLp (G k) 1 ν := memLp_one_iff_integrable.mpr (hG k)
  have hcau : CauchySeq fun k => (hGL k).toLp (G k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hδb.and (hδ.eventually (gt_mem_nhds (half_pos hε))))
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have := hGG (hN k hk).1 (hN l hl).1
    linarith [(hN k hk).2, (hN l hl).2]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  have hgi : Integrable (g : X → ℝ) ν := L1.integrable_coeFn g
  refine ⟨g, (Lp.stronglyMeasurable g).measurable, hgi, ?_⟩
  have hgG : Tendsto (fun k => (eLpNorm (G k - (g : X → ℝ)) 1 ν).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.mp hg
    refine h1.congr fun k => ?_
    rw [Lp.dist_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [(hGL k).coeFn_toLp] with x hx
    simp [hx]
  rintro θ hθ ⟨A, hA⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hA0 : 0 < |A| + 1 := by positivity
  have hε' : 0 < ε / (3 * (|A| + 1)) := by positivity
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hδb.and (hδ.eventually (gt_mem_nhds hε'))).and
    (hgG.eventually (gt_mem_nhds hε'))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hw k θ hθ ⟨A, hA⟩) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := pa_abs_test_sub_le (hfi n) (hTi k n) hθ hA
  have h3 := pa_abs_test_sub_le (hG k) hgi hθ hA
  rw [Real.dist_eq] at h1 ⊢
  have h4 {a : ℝ} (ha0 : 0 ≤ a) (ha : a < ε / (3 * (|A| + 1))) : |A| * a < ε / 3 := by
    rw [lt_div_iff₀ (by positivity)] at ha
    nlinarith [abs_nonneg A]
  have h5 := h4 ENNReal.toReal_nonneg ((hk1 n).trans_lt hk2)
  have h6 := h4 ENNReal.toReal_nonneg hk3
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h2 h3
  constructor <;> linarith

private theorem exists_subseq_wTend {ι : Type*} [Countable ι] (f : ι → ℕ → X → ℝ)
    (p : ι → ℝ≥0∞) (hp : ∀ i, 1 < p i) (hm : ∀ i n, AEStronglyMeasurable (f i n) ν)
    (C : ι → ℝ≥0∞) (hC : ∀ i, C i ≠ ⊤) (hb : ∀ i n, eLpNorm (f i n) (p i) ν ≤ C i) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ g : ι → X → ℝ, (∀ i, Measurable (g i)) ∧
      (∀ i, eLpNorm (g i) (p i) ν ≤ C i) ∧ ∀ i, WTend ν (fun j => f i (ns j)) (g i) := by
  have hTc (k : ℕ) : Continuous (pa_trunc k) := by unfold pa_trunc; fun_prop
  obtain ⟨ns, hns, G, hG, hw⟩ := pa_exists_subseq_bdd (ν := ν)
    (fun (j : ι × ℕ) n x => pa_trunc j.2 ((hm j.1 n).mk (f j.1 n) x))
    (fun j n => (hTc j.2).measurable.comp (hm j.1 n).stronglyMeasurable_mk.measurable)
    (fun j => j.2) (fun j n x => pa_abs_trunc_le _ _)
  have h (i : ι) : ∃ g : X → ℝ, Measurable g ∧ Integrable g ν ∧
      WTend ν (fun j => f i (ns j)) g := by
    refine pa_exists_limit (hp i) (fun n => hm i (ns n)) (hC i) (fun n => hb i (ns n))
      (fun k => hG (i, k)) fun k θ hθ hA => ?_
    refine (hw (i, k) θ hθ hA).congr fun n => integral_congr_ae ?_
    filter_upwards [(hm i (ns n)).ae_eq_mk] with x hx
    simp only [← hx]
  choose g hg1 hg2 hg3 using h
  exact ⟨ns, hns, g, hg1, fun i => wTend_eLpNorm_le (hp i).le (fun n => hm i (ns n)) (hg2 i)
    (hC i) (fun n => hb i (ns n)) (hg3 i), hg3⟩
end PartA

/-! ### Dense sequences of witnesses and test functions -/
section PartB
variable {Ω : Set (E 3)}

private theorem pb_partialDeriv_test {U : Set (E 3)} {φ : E 3 → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin 3) : IsTestFunctionOn U (partialDeriv i φ) := by
  have hsub : tsupport (partialDeriv i φ) ⊆ tsupport φ := by
    refine (closure_mono (t := Function.support (fderiv ℝ φ)) ?_).trans (tsupport_fderiv_subset ℝ)
    intro x hx
    by_contra hx'
    exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
  exact ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hφ.2.1.of_isClosed_subset isClosed_closure hsub, hsub.trans hφ.2.2⟩

private theorem pb_iterate_test {U : Set (E 3)} {φ : E 3 → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin 3) (n : ℕ) :
    IsTestFunctionOn U ((partialDeriv i)^[n] φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih => rw [Function.iterate_succ_apply']; exact pb_partialDeriv_test ih i

/-- Iterated partial derivatives along a list of coordinates. -/
private noncomputable def pb_fold (m : Fin 3 → ℕ) (l : List (Fin 3)) (φ : E 3 → ℝ) : E 3 → ℝ :=
  l.foldr (fun i ψ => (partialDeriv i)^[m i] ψ) φ

private theorem pb_fold_test {U : Set (E 3)} {φ : E 3 → ℝ} (hφ : IsTestFunctionOn U φ)
    (m : Fin 3 → ℕ) (l : List (Fin 3)) : IsTestFunctionOn U (pb_fold m l φ) := by
  induction l with
  | nil => exact hφ
  | cons i l ih => exact pb_iterate_test ih i (m i)

private theorem pb_partial_comm {φ : E 3 → ℝ} (h : IsTestFunctionOn univ φ) (i j : Fin 3) :
    partialDeriv i (partialDeriv j φ) = partialDeriv j (partialDeriv i φ) := by
  funext x
  unfold partialDeriv
  have hd := (h.1.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.1.contDiffAt.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

private theorem pb_partial_iterate {φ : E 3 → ℝ} (h : IsTestFunctionOn univ φ) (i j : Fin 3)
    (n : ℕ) :
    partialDeriv i ((partialDeriv j)^[n] φ) = (partialDeriv j)^[n] (partialDeriv i φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      pb_partial_comm (pb_iterate_test h j n)]

private theorem pb_partial_fold {φ : E 3 → ℝ} (h : IsTestFunctionOn univ φ) (i : Fin 3)
    (m : Fin 3 → ℕ) (l : List (Fin 3)) :
    partialDeriv i (pb_fold m l φ) = pb_fold m l (partialDeriv i φ) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change partialDeriv i ((partialDeriv j)^[m j] (pb_fold m l φ)) =
      (partialDeriv j)^[m j] (pb_fold m l (partialDeriv i φ))
    rw [pb_partial_iterate (pb_fold_test h m l), ih]

private theorem pb_iterate_fold {φ : E 3 → ℝ} (h : IsTestFunctionOn univ φ) (i : Fin 3)
    (m : Fin 3 → ℕ) (l : List (Fin 3)) (n : ℕ) :
    (partialDeriv i)^[n] (pb_fold m l φ) = pb_fold m l ((partialDeriv i)^[n] φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      pb_partial_fold (pb_iterate_test h i n)]

private theorem pb_test_integrable_mul {φ ψ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ)
    (hψ : IsTestFunctionOn univ ψ) : Integrable (fun x => φ x * ψ x) volume :=
  (hφ.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right

private theorem pb_ibp {φ ψ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ)
    (hψ : IsTestFunctionOn univ ψ) (i : Fin 3) :
    ∫ x, φ x * partialDeriv i ψ x = -∫ x, partialDeriv i φ x * ψ x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (pb_test_integrable_mul (pb_partialDeriv_test hφ i) hψ)
    (pb_test_integrable_mul hφ (pb_partialDeriv_test hψ i)) (pb_test_integrable_mul hφ hψ)
    (fun x _ => hφ.1.differentiable (by simp) x) (fun x _ => hψ.1.differentiable (by simp) x)

private theorem pb_ibp_iterate {φ ψ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ)
    (hψ : IsTestFunctionOn univ ψ) (i : Fin 3) (n : ℕ) :
    ∫ x, φ x * (partialDeriv i)^[n] ψ x =
      (-1) ^ n * ∫ x, (partialDeriv i)^[n] φ x * ψ x := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pb_ibp hφ (pb_iterate_test hψ i n),
      ih (pb_partialDeriv_test hφ i), Function.iterate_succ_apply]
    ring

private theorem pb_ibp_fold {φ ψ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ)
    (hψ : IsTestFunctionOn univ ψ) (m : Fin 3 → ℕ) (l : List (Fin 3)) :
    ∫ x, φ x * pb_fold m l ψ x =
      (-1) ^ (l.map m).sum * ∫ x, pb_fold m l φ x * ψ x := by
  induction l generalizing φ with
  | nil => simp [pb_fold]
  | cons i l ih =>
    change ∫ x, φ x * (partialDeriv i)^[m i] (pb_fold m l ψ) x =
      _ * ∫ x, (partialDeriv i)^[m i] (pb_fold m l φ) x * ψ x
    rw [pb_ibp_iterate hφ (pb_fold_test hψ m l), ih (pb_iterate_test hφ i (m i)),
      pb_iterate_fold hφ, List.map_cons, List.sum_cons, pow_add, mul_assoc]

private theorem pb_mixedDeriv_test {U : Set (E 3)} {φ : E 3 → ℝ}
    (hφ : IsTestFunctionOn U φ) (m : Fin 3 → ℕ) : IsTestFunctionOn U (mixedDeriv m φ) :=
  pb_fold_test hφ m _

private theorem pb_ibp_mixed {φ ψ : E 3 → ℝ} (hφ : IsTestFunctionOn univ φ)
    (hψ : IsTestFunctionOn univ ψ) (m : Fin 3 → ℕ) :
    ∫ x, φ x * mixedDeriv m ψ x = (-1) ^ (∑ i, m i) * ∫ x, mixedDeriv m φ x * ψ x := by
  have h := pb_ibp_fold hφ hψ m (List.finRange 3)
  rwa [← List.ofFn_eq_map, List.sum_ofFn] at h

private theorem pb_setIntegral {ψ : E 3 → ℝ} (hψ : tsupport ψ ⊆ Ω) (φ : E 3 → ℝ) :
    ∫ x in Ω, φ x * ψ x = ∫ x, φ x * ψ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ h), mul_zero]

private theorem mixedDeriv_single (i : Fin 3) (ψ : E 3 → ℝ) :
    mixedDeriv (Pi.single i 1) ψ = partialDeriv i ψ := by
  have h : List.finRange 3 = [0, 1, 2] := by decide
  fin_cases i <;> simp [mixedDeriv, h, Pi.single_apply]

private theorem smooth_isSobolevWitness (_hΩ : IsOpen Ω) (_hb : Bornology.IsBounded Ω)
    (k : ℕ) (ℓ : ℝ≥0∞) {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    IsSobolevWitness k ℓ Ω ψ (fun α => mixedDeriv α ψ) := by
  have h : IsTestFunctionOn univ ψ := ⟨hψ, hc, subset_univ _⟩
  refine ⟨(hψ.continuous.memLp_of_hasCompactSupport hc).restrict Ω, fun α _ => ?_⟩
  have hα := pb_mixedDeriv_test h α
  refine ⟨(hα.1.continuous.memLp_of_hasCompactSupport hα.2.1).restrict Ω,
    hψ.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    hα.1.continuous.locallyIntegrable.locallyIntegrableOn Ω, fun χ hχ => ?_⟩
  have hχ' : IsTestFunctionOn univ χ := ⟨hχ.1, hχ.2.1, subset_univ _⟩
  rw [pb_setIntegral (pb_mixedDeriv_test hχ α).2.2, pb_setIntegral hχ.2.2]
  exact pb_ibp_mixed h hχ' α

private theorem weakDeriv_unique (hΩ : IsOpen Ω) {α : Fin 3 → ℕ} {u g g' : E 3 → ℝ}
    (h : IsWeakDerivOn Ω α u g) (h' : IsWeakDerivOn Ω α u g') : g =ᵐ[OM Ω] g' := by
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → (g - g') x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.sub h'.2.1)
    intro φ hφ hc hs
    have hi (f : E 3 → ℝ) (hl : LocallyIntegrableOn f Ω) :
        IntegrableOn (fun x => φ x * f x) Ω := by
      have hK := (hl.integrableOn_compact_subset hs hc).continuousOn_mul
        hφ.continuous.continuousOn hc
      refine (IntegrableOn.of_forall_sdiff_eq_zero hK hΩ.measurableSet fun x hx => ?_)
      rw [image_eq_zero_of_notMem_tsupport hx.2, zero_mul]
    have he := (h.2.2 φ ⟨hφ, hc, hs⟩).symm.trans (h'.2.2 φ ⟨hφ, hc, hs⟩)
    have he' := mul_left_cancel₀ (pow_ne_zero (∑ i, α i) (by norm_num : (-1 : ℝ) ≠ 0)) he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), zero_smul]]
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub (hi g h.2.1) (hi g' h'.2.1), sub_eq_zero]
    simpa only [mul_comm] using he'
  apply (ae_restrict_iff' hΩ.measurableSet).2
  filter_upwards [hz] with x hx hxD
  exact sub_eq_zero.mp (hx hxD)

private theorem pb_weakDeriv_congr {α : Fin 3 → ℕ} {u v g g' : E 3 → ℝ} {ℓ : ℝ≥0∞}
    (hℓ : 1 ≤ ℓ) (hv : MemLp v ℓ (OM Ω)) (hg' : MemLp g' ℓ (OM Ω)) (huv : u =ᵐ[OM Ω] v)
    (hgg : g =ᵐ[OM Ω] g') (h : IsWeakDerivOn Ω α u g) : IsWeakDerivOn Ω α v g' := by
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable hℓ),
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg'.locallyIntegrable hℓ), fun ψ hψ => ?_⟩
  rw [← integral_congr_ae (huv.mono fun x hx => congrArg (· * mixedDeriv α ψ x) hx),
    ← integral_congr_ae (hgg.mono fun x hx => congrArg (· * ψ x) hx)]
  exact h.2.2 ψ hψ

private theorem pb_memSobolevOn {k : ℕ} {ℓ : ℝ≥0∞} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness k ℓ Ω u D) :
    MathlibExt.Analysis.PDE.CylinderSobolev.MemSobolevOn k ℓ Ω u := by
  refine ⟨h.1, ENNReal.sum_lt_top.mpr fun α hα => ?_⟩
  obtain ⟨h₁, h₂⟩ := h.2 α (Finset.mem_filter.mp hα).2
  exact (iInf₂_le (D α) ⟨h₁.aestronglyMeasurable, h₂⟩).trans_lt h₁

/-- The derivative witnesses of a weak derivative. -/
private theorem isSobolevWitness_deriv (hΩ : IsOpen Ω) {k : ℕ} {ℓ : ℝ≥0∞} (hℓ : 1 ≤ ℓ)
    {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness (k + 1) ℓ Ω u D)
    (i : Fin 3) :
    IsSobolevWitness k ℓ Ω (D (Pi.single i 1)) (fun α => D (α + Pi.single i 1)) := by
  have h1 : ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j = 1 := by simp
  obtain ⟨v, hv, -, hβ⟩ :=
    WantedExt.Analysis.WeakPartialOrderCommutationWanted.weak_partial_order_commute hΩ
      (Nat.le_add_left 1 k) hℓ (pb_memSobolevOn h) (Pi.single i 1) h1.ge (by omega)
  have hi := h.2 (Pi.single i 1) (by omega)
  refine ⟨hi.1, fun α hα => ?_⟩
  have hs : ∑ j, (α + Pi.single i 1 : Fin 3 → ℕ) j ≤ k + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  obtain ⟨-, w, w₁, -, -, hw, hw₁, -, hww, -⟩ := hβ α (by omega)
  have hα' := h.2 _ hs
  refine ⟨hα'.1, pb_weakDeriv_congr hℓ hi.1 hα'.1 (weakDeriv_unique hΩ hv hi.2) ?_ hw₁⟩
  exact hww.trans (weakDeriv_unique hΩ hw (add_comm α (Pi.single i 1) ▸ hα'.2))

/-- A family of tuples in `L^p` has a dense sequence. -/
private theorem pb_dense_seq {A κ : Type*} [Nonempty A] [Finite κ] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) (F : A → κ → E 3 → ℝ) (hF : ∀ a j, MemLp (F a j) p (OM Ω)) :
    ∃ s : ℕ → A, ∀ a, ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, ∀ j,
      eLpNorm (F a j - F (s k) j) p (OM Ω) < ε := by
  have := Fintype.ofFinite κ
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (p ≠ ⊤) := ⟨hp'⟩
  let Φ : A → κ → Lp ℝ p (OM Ω) := fun a j => (hF a j).toLp
  have : Nonempty (range Φ) := (range_nonempty Φ).to_subtype
  have hc (n : ℕ) : ∃ a, Φ a = (TopologicalSpace.denseSeq (range Φ) n).1 :=
    (TopologicalSpace.denseSeq (range Φ) n).2
  choose s hs using hc
  refine ⟨s, fun a ε hε => ?_⟩
  have hδ : 0 < (min ε 1).toReal :=
    ENNReal.toReal_pos (lt_min hε one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (range Φ)).exists_dist_lt
    (⟨Φ a, mem_range_self a⟩ : range Φ) hδ
  refine ⟨k, fun j => ?_⟩
  rw [Subtype.dist_eq, ← hs k] at hk
  have hj := (dist_le_pi_dist (Φ a) (Φ (s k)) j).trans_lt hk
  rw [← Lp.edist_toLp_toLp _ _ (hF a j) (hF (s k) j), edist_dist]
  exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg
    (min_lt_of_right_lt ENNReal.one_lt_top).ne).mpr hj |>.trans_le (min_le_left _ _)

private theorem pb_isSobolevWitness_zero (k : ℕ) (ℓ : ℝ≥0∞) :
    IsSobolevWitness k ℓ Ω (0 : E 3 → ℝ) (fun _ => 0) :=
  ⟨MemLp.zero, fun α _ => ⟨MemLp.zero,
    MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero Ω α⟩⟩

private theorem exists_dense_witness (_hΩ : IsOpen Ω) (_hb : Bornology.IsBounded Ω) {ℓ : ℝ≥0∞}
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≠ ⊤) :
    ∃ (ζ : ℕ → E 3 → ℝ) (D : ℕ → (Fin 3 → ℕ) → E 3 → ℝ),
      (∀ k, IsSobolevWitness 1 ℓ Ω (ζ k) (D k) ∧ witnessSobolevNorm 1 ℓ Ω (D k) ≤ 1) ∧
      ∀ ζ₀ D₀, IsSobolevWitness 1 ℓ Ω ζ₀ D₀ → witnessSobolevNorm 1 ℓ Ω D₀ ≤ 1 →
        ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, wdist ℓ Ω ζ₀ (ζ k) D₀ (D k) < ε := by
  let A := {x : (E 3 → ℝ) × ((Fin 3 → ℕ) → E 3 → ℝ) //
    IsSobolevWitness 1 ℓ Ω x.1 x.2 ∧ witnessSobolevNorm 1 ℓ Ω x.2 ≤ 1}
  have : Nonempty A := ⟨⟨(0, fun _ => 0), pb_isSobolevWitness_zero 1 ℓ, by
    simp [witnessSobolevNorm]⟩⟩
  let F : A → Option (Fin 3) → E 3 → ℝ := fun a j =>
    j.elim a.1.1 fun i => a.1.2 (Pi.single i 1)
  have hF : ∀ a j, MemLp (F a j) ℓ (OM Ω) := by
    rintro a (_ | i)
    · exact a.2.1.1
    · exact (a.2.1.2 (Pi.single i 1) (by simp)).1
  obtain ⟨s, hs⟩ := pb_dense_seq hℓ hℓ' F hF
  refine ⟨fun k => (s k).1.1, fun k => (s k).1.2, fun k => (s k).2, fun ζ₀ D₀ h₀ h₁ ε hε => ?_⟩
  have hε' : 0 < min ε 1 / 4 := ENNReal.div_pos (lt_min hε one_pos).ne' (by simp)
  obtain ⟨k, hk⟩ := hs ⟨(ζ₀, D₀), h₀, h₁⟩ _ hε'
  refine ⟨k, lt_of_lt_of_le ?_ (min_le_left ε 1)⟩
  have h4 : min ε 1 = min ε 1 / 4 + (min ε 1 / 4 + min ε 1 / 4 + min ε 1 / 4) := by
    calc min ε 1 = 4 * (min ε 1 / 4) :=
          (ENNReal.mul_div_cancel (by simp) (by simp)).symm
      _ = _ := by ring
  rw [h4, wdist, Fin.sum_univ_three]
  exact ENNReal.add_lt_add (hk none) (ENNReal.add_lt_add (ENNReal.add_lt_add (hk (some 0))
    (hk (some 1))) (hk (some 2)))

private theorem pb_test_zero : IsTestFunctionOn Ω (0 : E 3 → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private theorem pb_test_univ {ψ : E 3 → ℝ} (h : IsTestFunctionOn Ω ψ) :
    IsTestFunctionOn univ ψ := ⟨h.1, h.2.1, subset_univ _⟩

private theorem pb_test_memLp {ℓ : ℝ≥0∞} {ψ : E 3 → ℝ} (h : IsTestFunctionOn Ω ψ) :
    MemLp ψ ℓ (OM Ω) :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).restrict Ω

private theorem exists_dense_test (_hΩ : IsOpen Ω) (_hb : Bornology.IsBounded Ω)
    (α : Fin 3 → ℕ) :
    ∃ ψ : ℕ → E 3 → ℝ, (∀ k, IsTestFunctionOn Ω (ψ k)) ∧
      ∀ ψ₀, IsTestFunctionOn Ω ψ₀ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ k,
        eLpNorm (ψ₀ - ψ k) 2 (OM Ω) < ε ∧
        eLpNorm (mixedDeriv α ψ₀ - mixedDeriv α (ψ k)) 2 (OM Ω) < ε := by
  let A := {ψ : E 3 → ℝ // IsTestFunctionOn Ω ψ}
  have : Nonempty A := ⟨⟨0, pb_test_zero⟩⟩
  let F : A → Bool → E 3 → ℝ := fun a j => bif j then a.1 else mixedDeriv α a.1
  have hF : ∀ a j, MemLp (F a j) 2 (OM Ω) := by
    rintro a (_ | _)
    · exact pb_test_memLp (pb_mixedDeriv_test a.2 α)
    · exact pb_test_memLp a.2
  obtain ⟨s, hs⟩ := pb_dense_seq (by norm_num) (by norm_num) F hF
  refine ⟨fun k => (s k).1, fun k => (s k).2, fun ψ₀ h₀ ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hs ⟨ψ₀, h₀⟩ ε hε
  exact ⟨k, hk true, hk false⟩

/-- Classes of test functions in `L²(Ω)`. -/
private noncomputable def pb_testSub (Ω : Set (E 3)) : Submodule ℝ (Lp ℝ 2 (OM Ω)) where
  carrier := {f | ∃ ψ, IsTestFunctionOn Ω ψ ∧ f =ᵐ[OM Ω] ψ}
  zero_mem' := ⟨0, pb_test_zero, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨ψ, hψ, hf⟩ ⟨χ, hχ, hg⟩
    exact ⟨ψ + χ, ⟨hψ.1.add hχ.1, hψ.2.1.add hχ.2.1,
      (tsupport_add ψ χ).trans (union_subset hψ.2.2 hχ.2.2)⟩,
      (Lp.coeFn_add f g).trans (hf.add hg)⟩
  smul_mem' := by
    rintro c f ⟨ψ, hψ, hf⟩
    exact ⟨c • ψ, ⟨hψ.1.const_smul c, hψ.2.1.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) ψ).trans hψ.2.2⟩,
      (Lp.coeFn_smul c f).trans (hf.const_smul c)⟩

private theorem pb_testSub_dense (hΩ : IsOpen Ω) : (pb_testSub Ω).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → f x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp f).locallyIntegrable (by norm_num)))
    intro ψ hψ hc hs
    have ht : IsTestFunctionOn Ω ψ := ⟨hψ, hc, hs⟩
    have hm : MemLp ψ 2 (OM Ω) := pb_test_memLp ht
    have h := hf hm.toLp ⟨ψ, ht, hm.coeFn_toLp⟩
    rw [L2.inner_def] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), zero_smul], ← h]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun x hx => ?_)
    simp [hx, mul_comm]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (ae_restrict_iff' hΩ.measurableSet).2 hz

private theorem exists_dense_test_L2 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ ψ : ℕ → E 3 → ℝ, (∀ k, IsTestFunctionOn Ω (ψ k)) ∧
      ∀ f, MemLp f 2 (OM Ω) → ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, eLpNorm (f - ψ k) 2 (OM Ω) < ε := by
  obtain ⟨ψ, hψ, hd⟩ := exists_dense_test hΩ hb 0
  refine ⟨ψ, hψ, fun f hf ε hε => ?_⟩
  have hε' : 0 < min ε 1 / 2 := ENNReal.div_pos (lt_min hε one_pos).ne' (by simp)
  have hεt : min ε 1 / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (min_lt_of_right_lt ENNReal.one_lt_top).ne (by simp)
  have hmem : hf.toLp ∈ closure (pb_testSub Ω : Set (Lp ℝ 2 (OM Ω))) := by
    rw [← Submodule.topologicalClosure_coe, pb_testSub_dense hΩ]
    trivial
  obtain ⟨g, ⟨χ, hχ, hgχ⟩, hg⟩ :=
    Metric.mem_closure_iff.mp hmem _ (ENNReal.toReal_pos hε'.ne' hεt)
  have hg' : eLpNorm (f - χ) 2 (OM Ω) < min ε 1 / 2 := by
    rw [Lp.dist_def, ENNReal.toReal_lt_toReal ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top hεt]
      at hg
    refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) hg
    exact (hf.coeFn_toLp.sub hgχ).symm
  obtain ⟨k, hk, -⟩ := hd χ hχ _ hε'
  refine ⟨k, lt_of_lt_of_le ?_ (min_le_left ε 1)⟩
  have hsum : f - ψ k = (f - χ) + (χ - ψ k) := by abel
  rw [hsum]
  refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
  exact (ENNReal.add_lt_add hg' hk).trans_eq (ENNReal.add_halves _)
end PartB

/-! ### The domain, density of smooth functions, embeddings -/
section PartC
variable {Ω : Set (E 3)}

/-- Removing the component along a unit vector does not increase the norm. -/
private theorem pc_norm_proj_le {ν : E 3} (hν : ‖ν‖ = 1) (w : E 3) :
    ‖w - (inner ℝ w ν : ℝ) • ν‖ ≤ ‖w‖ := by
  have h : ‖w - (inner ℝ w ν : ℝ) • ν‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ w ν : ℝ) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hν, inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [h]
  linarith [sq_nonneg (inner ℝ w ν : ℝ)]

private theorem isBoundedLipschitzDomain_of_c3 (hΩ : IsBoundedC3Domain Ω) :
    IsBoundedLipschitzDomain Ω := by
  obtain ⟨-, hb, ho, hbd⟩ := hΩ
  refine ⟨ho, hb, fun x hx => ?_⟩
  obtain ⟨r, hr, ν, hν, g, hg, hinv, hset⟩ := hbd x hx
  have hgx : ContDiffAt ℝ 1 g x :=
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hgx.exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp ht
  let r' := min r ε
  have hr' : 0 < r' := lt_min hr hε
  have hsub : Metric.ball x r' ⊆ Metric.ball x r := Metric.ball_subset_ball (min_le_left _ _)
  have hsub' : Metric.ball x r' ⊆ t := (Metric.ball_subset_ball (min_le_right _ _)).trans hεt
  obtain ⟨G, hG, hGg⟩ := (hK.mono hsub').extend_real
  let P : E 3 → E 3 := fun y => y - (inner ℝ (y - x) ν : ℝ) • ν
  have hP : ∀ y ∈ Metric.ball x r', P y ∈ Metric.ball x r' := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have h : P y - x = (y - x) - (inner ℝ (y - x) ν : ℝ) • ν := by
      simp only [P]
      abel
    rw [h]
    exact (pc_norm_proj_le hν _).trans_lt hy
  have hgP : ∀ y ∈ Metric.ball x r', G (P y) = g y := by
    intro y hy
    rw [← hGg (hP y hy)]
    have h : P y = y + (-(inner ℝ (y - x) ν : ℝ)) • ν := by simp only [P, neg_smul, sub_eq_add_neg]
    rw [h, hinv]
  refine ⟨r', hr', -ν, by rwa [norm_neg], K, fun y => -G (P y), ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [dist_neg_neg]
    refine (hG.dist_le_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ K.2
    rw [dist_eq_norm, dist_eq_norm]
    have h : P y - P z = (y - z) - (inner ℝ (y - z) ν : ℝ) • ν := by
      have h1 : (inner ℝ (y - z) ν : ℝ) = inner ℝ (y - x) ν - inner ℝ (z - x) ν := by
        rw [← inner_sub_left]
        congr 1
        abel
      rw [h1, sub_smul]
      simp only [P]
      abel
    rw [h]
    exact pc_norm_proj_le hν _
  · intro y c
    have h : P (y + c • -ν) = P y := by
      have h1 : y + c • -ν - x = (y - x) - c • ν := by
        rw [smul_neg]
        abel
      simp only [P]
      rw [h1, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν, sub_smul, smul_neg]
      simp only [one_pow, mul_one, conj_trivial]
      abel
    change -G (P (y + c • -ν)) = -G (P y)
    rw [h]
  · ext y
    constructor
    · rintro ⟨hy, hyb⟩
      have h : y ∈ Ω ∩ Metric.ball x r := ⟨hy, hsub hyb⟩
      rw [hset] at h
      refine ⟨hyb, ?_⟩
      change -G (P y) < inner ℝ y (-ν)
      rw [hgP y hyb, inner_neg_right]
      exact neg_lt_neg h.2
    · rintro ⟨hyb, hy⟩
      refine ⟨?_, hyb⟩
      change -G (P y) < inner ℝ y (-ν) at hy
      rw [hgP y hyb, inner_neg_right] at hy
      have h : y ∈ Ω ∩ Metric.ball x r := by
        rw [hset]
        exact ⟨hsub hyb, neg_lt_neg_iff.mp hy⟩
      exact h.1

open scoped Convolution in
private theorem exists_smooth_tendsto (hΩ : IsBoundedLipschitzDomain Ω) {ℓ : ℝ≥0∞}
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≠ ⊤) {ζ : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    (h : IsSobolevWitness 1 ℓ Ω ζ D) :
    ∃ ψ : ℕ → E 3 → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      Tendsto (fun j => eLpNorm (ψ j - ζ) ℓ (OM Ω)) atTop (𝓝 0) ∧
      ∀ i : Fin 3, Tendsto (fun j => eLpNorm (partialDeriv i (ψ j) - D (Pi.single i 1)) ℓ
        (OM Ω)) atTop (𝓝 0) := by
  classical
  have hO : IsOpen Ω := hΩ.1
  have hms : NullMeasurableSet Ω volume := hO.measurableSet.nullMeasurableSet
  obtain ⟨I, ρ, a, δ, hcov, hI⟩ := MathlibExt.Analysis.PDE.WeakMollification.finite_cone_cover hΩ
  have hcov' : closure Ω ⊆ ⋃ b : I, Metric.ball (b.1 : E 3) (ρ b.1) := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (E 3))
    isClosed_closure (fun b : I => Metric.ball (b.1 : E 3) (ρ b.1))
    (fun _ => Metric.isOpen_ball) hcov'
  have hfs : ∀ b, ContDiff ℝ ∞ (f b) := fun b => (f b).contMDiff.contDiff
  have hfc : ∀ b, HasCompactSupport (f b) := fun b =>
    (isCompact_closedBall (b.1 : E 3) (ρ b.1)).of_isClosed_subset (isClosed_tsupport _)
      ((hf b).trans Metric.ball_subset_closedBall)
  have hsum : ∀ x ∈ closure Ω, ∑ b, f b x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one hx
  -- The kernels.
  choose ψ hψ hψc hψn hψm hψs using fun b : I =>
    MathlibExt.Analysis.PDE.WeakMollification.unit_mass_in_ball (a b.1) (hI b.1 b.2).2.1
  let e : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have he : ∀ n, e n ∈ Ioc (0 : ℝ) (1 / 2) :=
    MathlibExt.Analysis.PDE.WeakMollification.scale_sequence.1
  let k : I → ℕ → E 3 → ℝ := fun b n =>
    MathlibExt.Analysis.PDE.WeakMollification.inward_kernel (ψ b) (e n)
  have hk : ∀ b n, ContDiff ℝ ∞ (k b n) ∧ HasCompactSupport (k b n) := fun b n =>
    let hh := MathlibExt.Analysis.PDE.WeakMollification.inward_kernel_properties (hψ b) (hψc b)
      (hψn b) (hψm b) (he n).1
    ⟨hh.1, hh.2.1⟩
  let W : (E 3 → ℝ) → I → ℕ → E 3 → ℝ := fun u b n =>
    (Ω.indicator u) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (k b n)
  have hmem : ∀ {u : E 3 → ℝ}, MemLp u ℓ (OM Ω) → MemLp (Ω.indicator u) ℓ volume :=
    fun hu => (memLp_indicator_iff_restrict hms).mpr hu
  have hWs : ∀ {u : E 3 → ℝ}, MemLp u ℓ (OM Ω) → ∀ b n, ContDiff ℝ ∞ (W u b n) :=
    fun hu b n => (hk b n).2.contDiff_convolution_right _ ((hmem hu).locallyIntegrable hℓ)
      (hk b n).1
  have hWt : ∀ {u : E 3 → ℝ}, MemLp u ℓ (OM Ω) → ∀ b,
      Tendsto (fun n => eLpNorm (W u b n - u) ℓ (OM Ω)) atTop (𝓝 0) := by
    intro u hu b
    have h1 := (MathlibExt.Analysis.PDE.WeakMollification.smooth_tendsto hℓ hℓ' (hmem hu) (hψ b)
      (hψc b) (hψn b) (hψm b) (hψs b)).comp
        MathlibExt.Analysis.PDE.WeakMollification.scale_sequence.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _
      Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    simp only [W, k, e, Pi.sub_apply, indicator_of_mem hx]
  have hu := h.1
  have hDm : ∀ i : Fin 3, MemLp (D (Pi.single i 1)) ℓ (OM Ω) ∧
      IsWeakDerivOn Ω (Pi.single i 1) ζ (D (Pi.single i 1)) := fun i => h.2 _ (by simp)
  -- The derivative of the mollified function on the patch.
  have hder : ∀ (i : Fin 3) b n, ∀ x ∈ Ω, x ∈ Metric.ball (b.1 : E 3) (ρ b.1) →
      partialDeriv i (W ζ b n) x = W (D (Pi.single i 1)) b n x := by
    intro i b n x hx hxb
    rw [← mixedDeriv_single]
    refine MathlibExt.Analysis.PDE.WeakMollification.smooth_weak_mollification hO hℓ hu (hDm i).2
      (hk b n).1 (hk b n).2 x ?_
    refine MathlibExt.Analysis.PDE.WeakMollification.inward_kernel_supported (he n).1
      (fun w hw => ?_) (hψs b)
    exact (hI b.1 b.2).2.2 x ⟨subset_closure hx, hxb⟩ w hw _
      ⟨(he n).1, (he n).2.trans (by norm_num)⟩
  have hdiff : ∀ b n, Differentiable ℝ (W ζ b n) := fun b n =>
    (hWs hu b n).differentiable (by simp)
  have hfd : ∀ b, Differentiable ℝ (f b) := fun b => (hfs b).differentiable (by simp)
  let Ψ : ℕ → E 3 → ℝ := fun n x => ∑ b, f b x * W ζ b n x
  have hΨd : ∀ (i : Fin 3) n x, partialDeriv i (Ψ n) x =
      ∑ b, (f b x * partialDeriv i (W ζ b n) x + partialDeriv i (f b) x * W ζ b n x) := by
    intro i n x
    have h1 : HasFDerivAt (Ψ n) (∑ b, (f b x • fderiv ℝ (W ζ b n) x +
        W ζ b n x • fderiv ℝ (f b) x)) x := by
      refine HasFDerivAt.fun_sum fun b _ => ?_
      exact ((hfd b) x).hasFDerivAt.mul ((hdiff b n) x).hasFDerivAt
    simp only [partialDeriv, h1.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hdz : ∀ (i : Fin 3), ∀ x ∈ Ω, ∑ b, partialDeriv i (f b) x = 0 := by
    intro i x hx
    have h1 : HasFDerivAt (fun y => ∑ b, f b y) (∑ b, fderiv ℝ (f b) x) x :=
      HasFDerivAt.fun_sum fun b _ => ((hfd b) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => ∑ b, f b y) (0 : E 3 →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hx] with y hy
      exact hsum y (subset_closure hy)
    have h3 := congrArg (fun L : E 3 →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ)))
      (h1.unique h2)
    simpa [partialDeriv, FunLike.coe_sum, Finset.sum_apply] using h3
  have hbd : ∀ (i : Fin 3) b, ∃ B : ℝ, ∀ x, ‖partialDeriv i (f b) x‖ ≤ B := by
    intro i b
    have hc : Continuous (partialDeriv i (f b)) :=
      ((hfs b).continuous_fderiv (by simp)).clm_apply continuous_const
    refine hc.bounded_above_of_compact_support ?_
    exact (hfc b).fderiv_apply (𝕜 := ℝ) _
  choose B hB using hbd
  have hf1 : ∀ b x, ‖f b x‖ ≤ 1 := fun b x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (f.nonneg b x)]
    exact f.le_one b x
  have hmul : ∀ {g u : E 3 → ℝ} {c : ℝ}, AEStronglyMeasurable (fun x => g x * u x) (OM Ω) →
      (∀ x, ‖g x‖ ≤ c) →
      eLpNorm (fun x => g x * u x) ℓ (OM Ω) ≤ ENNReal.ofReal c * eLpNorm u ℓ (OM Ω) := by
    intro g u c hgu hg
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hgu (Eventually.of_forall fun x => ?_) ℓ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
  have hWm : ∀ {u : E 3 → ℝ}, MemLp u ℓ (OM Ω) → ∀ b n,
      AEStronglyMeasurable (W u b n - u) (OM Ω) := fun hu b n =>
    (hWs hu b n).continuous.aestronglyMeasurable.sub hu.aestronglyMeasurable
  refine ⟨Ψ, fun n => ⟨?_, ?_⟩, ?_, fun i => ?_⟩
  · exact ContDiff.sum fun b _ => (hfs b).mul (hWs hu b n)
  · refine HasCompactSupport.of_support_subset_isCompact
      (K := ⋃ b, tsupport (f b)) (isCompact_iUnion fun b => hfc b) fun x hx => ?_
    by_contra hcon
    refine hx (Finset.sum_eq_zero fun b _ => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun hxb => hcon (mem_iUnion.mpr ⟨b, hxb⟩), zero_mul]
  · have hle : ∀ n, eLpNorm (Ψ n - ζ) ℓ (OM Ω) ≤
        ∑ b, ENNReal.ofReal 1 * eLpNorm (W ζ b n - ζ) ℓ (OM Ω) := by
      intro n
      have h1 : Ψ n - ζ =ᵐ[OM Ω] ∑ b, fun x => f b x * (W ζ b n - ζ) x := by
        filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
        simp only [Ψ, Pi.sub_apply, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsum x (subset_closure hx), one_mul]
      rw [eLpNorm_congr_ae h1]
      refine (eLpNorm_sum_le hℓ).trans (Finset.sum_le_sum fun b _ => hmul ?_ (hf1 b))
      exact (hfs b).continuous.aestronglyMeasurable.mul (hWm hu b n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hle
    have h0 : (0 : ℝ≥0∞) = ∑ _b : I, ENNReal.ofReal 1 * 0 := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun b _ =>
      ENNReal.Tendsto.const_mul (hWt hu b) (Or.inr ENNReal.ofReal_ne_top)
  · have hle : ∀ n, eLpNorm (partialDeriv i (Ψ n) - D (Pi.single i 1)) ℓ (OM Ω) ≤
        ∑ b, (ENNReal.ofReal 1 * eLpNorm (W (D (Pi.single i 1)) b n - D (Pi.single i 1)) ℓ (OM Ω) +
          ENNReal.ofReal (B i b) * eLpNorm (W ζ b n - ζ) ℓ (OM Ω)) := by
      intro n
      have h1 : partialDeriv i (Ψ n) - D (Pi.single i 1) =ᵐ[OM Ω]
          ∑ b, ((fun x => f b x * (W (D (Pi.single i 1)) b n - D (Pi.single i 1)) x) +
            fun x => partialDeriv i (f b) x * (W ζ b n - ζ) x) := by
        filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
        have h2 : ∀ b, f b x * partialDeriv i (W ζ b n) x =
            f b x * W (D (Pi.single i 1)) b n x := by
          intro b
          by_cases hxb : x ∈ tsupport (f b)
          · rw [hder i b n x hx (hf b hxb)]
          · rw [image_eq_zero_of_notMem_tsupport hxb, zero_mul, zero_mul]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, hΨd, h2, mul_sub,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hsum x (subset_closure hx), hdz i x hx, one_mul, zero_mul, sub_zero]
        ring
      have hm1 : ∀ b, AEStronglyMeasurable
          (fun x => f b x * (W (D (Pi.single i 1)) b n - D (Pi.single i 1)) x) (OM Ω) := fun b =>
        (hfs b).continuous.aestronglyMeasurable.mul (hWm (hDm i).1 b n)
      have hm2 : ∀ b, AEStronglyMeasurable
          (fun x => partialDeriv i (f b) x * (W ζ b n - ζ) x) (OM Ω) := fun b =>
        (((hfs b).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable.mul (hWm hu b n)
      rw [eLpNorm_congr_ae h1]
      refine (eLpNorm_sum_le hℓ).trans
        (Finset.sum_le_sum fun b _ => ?_)
      exact (eLpNorm_add_le hℓ).trans
        (add_le_add (hmul (hm1 b) (hf1 b)) (hmul (hm2 b) (hB i b)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hle
    have h0 : (0 : ℝ≥0∞) = ∑ b : I, (ENNReal.ofReal 1 * 0 + ENNReal.ofReal (B i b) * 0) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun b _ =>
      (ENNReal.Tendsto.const_mul (hWt (hDm i).1 b) (Or.inr ENNReal.ofReal_ne_top)).add
        (ENNReal.Tendsto.const_mul (hWt hu b) (Or.inr ENNReal.ofReal_ne_top))

private theorem exists_linfty_bound (hΩ : IsBoundedLipschitzDomain Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u D, IsSobolevWitness 2 2 Ω u D →
      eLpNorm u ⊤ (OM Ω) ≤ C * witnessSobolevNorm 2 2 Ω D := by
  have hreg : ((3 : ℕ) : ℝ≥0∞) / 2 < ((2 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  obtain ⟨-, C, -, hC, -, hbd⟩ :=
    _root_.WantedExt.Analysis.SobolevEmbeddingContinuousWanted.sobolev_embedding_continuous 3
      (by norm_num) Ω hΩ hne 2 (by norm_num) 2 (by norm_num) (Or.inr ⟨by norm_num, hreg⟩)
  refine ⟨C, hC.ne, fun u D h => ?_⟩
  have hn : MathlibExt.Analysis.PDE.CylinderSobolev.sobolevNorm 2 2 Ω u =
      witnessSobolevNorm 2 2 Ω D := by
    refine Finset.sum_congr rfl fun α hα => ?_
    have hα' : ∑ i, α i ≤ 2 := (Finset.mem_filter.mp hα).2
    exact MathlibExt.Analysis.PDE.WeakMollification.norm_of_weak_deriv hΩ.1 (h.2 α hα').2
      (h.2 α hα').1.aestronglyMeasurable
  rw [← hn]
  refine hbd u ⟨h.1, ?_⟩
  rw [hn]
  refine ENNReal.sum_lt_top.mpr fun α hα => ?_
  exact (h.2 α (Finset.mem_filter.mp hα).2).1
end PartC

/-! ### The boundary measure is finite and dominates traces -/
section PartD1
open scoped RealInnerProductSpace NNReal
open MeasureTheory.Measure Module
variable {Ω : Set (E 3)}

/-- The quadratic density `ψ² + |∇ψ|²`. -/
private noncomputable def pd_density (ψ : E 3 → ℝ) (x : E 3) : ℝ≥0∞ :=
  ‖ψ x‖ₑ ^ 2 + ∑ i : Fin 3, ‖partialDeriv i ψ x‖ₑ ^ 2

/-- Pointwise bound at the end of an interval by the average over the interval. -/
private theorem pd_one_dim {h h' : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h' s) s)
    (hc : Continuous h') {δ : ℝ} (hδ : 0 < δ) :
    ‖h 0‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / δ + 1) *
      ∫⁻ s in Ioo 0 δ, (‖h s‖ₑ ^ 2 + ‖h' s‖ₑ ^ 2) := by
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hFc : Continuous fun s => h s ^ 2 + h' s ^ 2 := by fun_prop
  set I : ℝ := ∫ s in (0 : ℝ)..δ, (h s ^ 2 + h' s ^ 2) with hI
  have hstep : ∀ s ∈ Icc (0 : ℝ) δ, h 0 ^ 2 ≤ h s ^ 2 + I := by
    intro s hs
    have h1 : ∫ r in (0 : ℝ)..s, 2 * h r * h' r = h s ^ 2 - h 0 ^ 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => h r ^ 2)
      · intro r _
        simpa using (hd r).fun_pow 2
      · exact (by fun_prop : Continuous fun r => 2 * h r * h' r).intervalIntegrable _ _
    have h2 : -∫ r in (0 : ℝ)..s, 2 * h r * h' r ≤ ∫ r in (0 : ℝ)..s, (h r ^ 2 + h' r ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_mono_on hs.1
      · exact (by fun_prop : Continuous fun r => -(2 * h r * h' r)).intervalIntegrable _ _
      · exact hFc.intervalIntegrable _ _
      · intro r _
        nlinarith [sq_nonneg (h r + h' r)]
    have h3 : ∫ r in (0 : ℝ)..s, (h r ^ 2 + h' r ^ 2) ≤ I := by
      apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      · exact ae_of_all _ fun r => by positivity
      · exact hFc.intervalIntegrable _ _
    linarith
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hδ.le fun r _ => by positivity
  have hreal : h 0 ^ 2 ≤ (1 / δ + 1) * I := by
    have h1 : ∫ _s in (0 : ℝ)..δ, h 0 ^ 2 ≤ ∫ s in (0 : ℝ)..δ, (h s ^ 2 + I) := by
      apply intervalIntegral.integral_mono_on hδ.le
      · exact continuous_const.intervalIntegrable _ _
      · exact (by fun_prop : Continuous fun s => h s ^ 2 + I).intervalIntegrable _ _
      · exact hstep
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s => h s ^ 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at h1
    have h2 : ∫ s in (0 : ℝ)..δ, h s ^ 2 ≤ I := by
      apply intervalIntegral.integral_mono_on hδ.le
      · exact (by fun_prop : Continuous fun s => h s ^ 2).intervalIntegrable _ _
      · exact hFc.intervalIntegrable _ _
      · intro r _
        nlinarith [sq_nonneg (h' r)]
    simp only [sub_zero, smul_eq_mul] at h1
    have h3 : δ * h 0 ^ 2 ≤ δ * ((1 / δ + 1) * I) := by
      have : δ * ((1 / δ + 1) * I) = I + δ * I := by field_simp
      rw [this]
      linarith
    exact le_of_mul_le_mul_left h3 hδ
  have hconv : ∫⁻ s in Ioo 0 δ, (‖h s‖ₑ ^ 2 + ‖h' s‖ₑ ^ 2) = ENNReal.ofReal I := by
    rw [hI, intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · apply lintegral_congr
      intro s
      rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs]
    · exact (hFc.integrableOn_Icc (a := 0) (b := δ)).mono_set Ioo_subset_Icc_self
    · exact ae_of_all _ fun r => by positivity
  rw [hconv, ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A directional derivative is dominated by the partial derivatives. -/
private theorem pd_fderiv_le {ν : E 3} (hν : ‖ν‖ = 1) (ψ : E 3 → ℝ) (x : E 3) :
    ‖fderiv ℝ ψ x ν‖ₑ ^ 2 ≤ ∑ i : Fin 3, ‖partialDeriv i ψ x‖ₑ ^ 2 := by
  have h1 : fderiv ℝ ψ x ν = ∑ i : Fin 3, ν i * partialDeriv i ψ x := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr ν]
    simp [partialDeriv, _root_.map_sum]
  have h2 : (fderiv ℝ ψ x ν) ^ 2 ≤ ∑ i : Fin 3, partialDeriv i ψ x ^ 2 := by
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h3 : ∑ i : Fin 3, ν i ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq ν
      rw [hν] at this
      linarith
    rw [h3, one_mul]
  have e (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal h2

/-- The splitting of space along a unit vector. -/
private noncomputable def pd_split {ν : E 3} (hν : ‖ν‖ = 1) :
    ((ℝ ∙ ν)ᗮ × ℝ) ≃L[ℝ] E 3 :=
  ContinuousLinearEquiv.equivOfInverse
    ((ℝ ∙ ν)ᗮ.subtypeL.coprod (ContinuousLinearMap.toSpanSingleton ℝ ν))
    ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto.prod (innerSL ℝ ν))
    (by
      rintro ⟨w, s⟩
      have hw : ⟪ν, (w : E 3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
      have hn : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
      ext1
      · simp [map_add, map_smul,
          Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
      · simp [inner_add_right, inner_smul_right, hw, hν])
    (by
      intro x
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ ν) x
      rw [Submodule.starProjection_unit_singleton ℝ hν] at h
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Submodule.subtypeL_apply]
      rw [add_comm]
      exact h)

private theorem pd_split_apply {ν : E 3} (hν : ‖ν‖ = 1) (w : (ℝ ∙ ν)ᗮ) (s : ℝ) :
    pd_split hν (w, s) = (w : E 3) + s • ν := rfl

private theorem pd_finrank {ν : E 3} (hν : ‖ν‖ = 1) : finrank ℝ (ℝ ∙ ν)ᗮ = 2 := by
  have h := (pd_split hν).toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin] at h
  omega

private theorem pd_isHaar {ν : E 3} (hν : ‖ν‖ = 1) :
    IsAddHaarMeasure (μH[2] : Measure (ℝ ∙ ν)ᗮ) := by
  have h := isAddHaarMeasure_hausdorffMeasure (E := (ℝ ∙ ν)ᗮ)
  rw [pd_finrank hν] at h
  exact_mod_cast h

/-- A boundary chart: the boundary is a Lipschitz graph with an inward tube inside `Ω`. -/
private theorem pd_chart (hΩ : IsBoundedC3Domain Ω) {x₀ : E 3} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ δ > 0, ∃ ν : E 3, ‖ν‖ = 1 ∧ ∃ (K : ℝ≥0) (γ : (ℝ ∙ ν)ᗮ → ℝ), LipschitzWith K γ ∧
      ∃ V : Set (ℝ ∙ ν)ᗮ, MeasurableSet V ∧ Bornology.IsBounded V ∧
        (∀ y ∈ frontier Ω ∩ Metric.ball x₀ δ, ∃ w ∈ V, y = (w : E 3) + γ w • ν) ∧
        ∀ w ∈ V, ∀ s ∈ Ioo (0 : ℝ) δ, (w : E 3) + (γ w - s) • ν ∈ Ω := by
  obtain ⟨r, hr, ν, hν, g, hg, hinv, heq⟩ := hΩ.2.2.2 x₀ hx₀
  have hopen : IsOpen Ω := hΩ.2.2.1
  have hball : ∀ y ∈ Metric.ball x₀ r, y ∈ Ω ↔ ⟪y, ν⟫ < g y := by
    intro y hy
    have : y ∈ Ω ∩ Metric.ball x₀ r ↔ y ∈ {y ∈ Metric.ball x₀ r | ⟪y, ν⟫ < g y} := by rw [heq]
    simpa [Metric.mem_ball.mp hy] using this
  have hgc : ContinuousOn g (Metric.ball x₀ r) := hg.continuousOn
  have hbd : ∀ y ∈ frontier Ω ∩ Metric.ball x₀ r, ⟪y, ν⟫ = g y := by
    rintro y ⟨hyf, hyb⟩
    have hyn : y ∉ Ω := by
      rw [hopen.frontier_eq] at hyf
      exact hyf.2
    refine le_antisymm ?_ (not_lt.mp fun h => hyn ((hball y hyb).mpr h))
    by_contra hlt
    push Not at hlt
    have hca : ContinuousAt g y := hgc.continuousAt (Metric.isOpen_ball.mem_nhds hyb)
    have hev : ∀ᶠ z in 𝓝 y, g z < ⟪z, ν⟫ :=
      hca.eventually_lt (by fun_prop : Continuous fun z : E 3 => ⟪z, ν⟫).continuousAt hlt
    have hev2 := hev.and (Metric.isOpen_ball.mem_nhds hyb)
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (mem_closure_iff_nhds.mp hyf.1 _ hev2)
    exact absurd ((hball z hz2).mp hz3) (not_lt.mpr hz1.le)
  have hgat : ContDiffAt ℝ 1 g x₀ :=
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le (by norm_num)
  obtain ⟨K, s, hs, hlip⟩ := hgat.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (Metric.ball_mem_nhds x₀ hr))
  have hlip' : LipschitzOnWith K g (Metric.ball x₀ ρ) := hlip.mono fun y hy => (hρs hy).1
  have hρr : ∀ y ∈ Metric.ball x₀ ρ, y ∈ Metric.ball x₀ r := fun y hy => (hρs hy).2
  set c : ℝ := ⟪x₀, ν⟫ with hc
  have hgx : g x₀ = c := (hbd x₀ ⟨hx₀, Metric.mem_ball_self hr⟩).symm
  let π := (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto
  have hsplit : ∀ y : E 3, y = (π y : E 3) + ⟪y, ν⟫ • ν := by
    intro y
    have h := (pd_split hν).apply_symm_apply y
    have h' : (pd_split hν).symm y = (π y, ⟪ν, y⟫) := rfl
    rw [h', pd_split_apply, real_inner_comm] at h
    exact h.symm
  set δ : ℝ := ρ / (K + 3) with hδ
  have hKpos : (0 : ℝ) < K + 3 := by positivity
  have hδ0 : 0 < δ := div_pos hρ hKpos
  have hδρ : (K + 3) * δ = ρ := by rw [hδ]; field_simp
  have hδle : δ < ρ := by nlinarith [K.coe_nonneg]
  let V : Set (ℝ ∙ ν)ᗮ := Metric.ball (π x₀) δ
  have hVb : ∀ w ∈ V, ‖(w : E 3) + c • ν - x₀‖ < δ := by
    intro w hw
    have h1 : (w : E 3) + c • ν - x₀ = ((w - π x₀ : (ℝ ∙ ν)ᗮ) : E 3) := by
      conv_lhs => rw [hsplit x₀]
      simp [hc]
    rw [h1]
    change ‖w - π x₀‖ < δ
    rw [← dist_eq_norm]
    exact hw
  have hVball : ∀ w ∈ V, (w : E 3) + c • ν ∈ Metric.ball x₀ ρ := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hVb w hw).trans hδle
  have hlipV : LipschitzOnWith K (fun w : (ℝ ∙ ν)ᗮ => g ((w : E 3) + c • ν)) V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    have := hlip'.dist_le_mul _ (hVball w hw) _ (hVball w' hw')
    simpa [Subtype.dist_eq] using this
  obtain ⟨γ, hγ, hγeq⟩ := hlipV.extend_real
  have hgγ : ∀ w ∈ V, ∀ a : ℝ, g ((w : E 3) + a • ν) = γ w := by
    intro w hw a
    have h0 : g ((w : E 3) + c • ν) = γ w := hγeq hw
    rw [← h0]
    have := hinv ((w : E 3) + c • ν) (a - c)
    rw [← this]
    congr 1
    module
  refine ⟨δ, hδ0, ν, hν, K, γ, hγ, V, measurableSet_ball, Metric.isBounded_ball, ?_, ?_⟩
  · rintro y ⟨hyf, hyb⟩
    have hyr : y ∈ Metric.ball x₀ r := hρr y (Metric.ball_subset_ball hδle.le hyb)
    have hw : π y ∈ V := by
      rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
      refine lt_of_le_of_lt ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto.le_opNorm _) ?_
      rw [Metric.mem_ball, dist_eq_norm] at hyb
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (Submodule.orthogonalProjectionOnto_norm_le _)) hyb
    refine ⟨π y, hw, ?_⟩
    rw [← hgγ _ hw ⟪y, ν⟫, ← hsplit y, ← hbd y ⟨hyf, hyr⟩]
    exact hsplit y
  · intro w hw s hs
    have hwn : ⟪(w : E 3), ν⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    have hγc : |γ w - c| ≤ K * δ := by
      have := hlip'.dist_le_mul _ (hVball w hw) _ (Metric.mem_ball_self hρ)
      rw [hgγ w hw, hgx, Real.dist_eq, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hVb w hw).le K.coe_nonneg)
    have hmem : (w : E 3) + (γ w - s) • ν ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : (w : E 3) + (γ w - s) • ν - x₀ =
          ((w : E 3) + c • ν - x₀) + (γ w - c - s) • ν := by module
      rw [h1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
      have h2 : |γ w - c - s| ≤ K * δ + δ := by
        rw [abs_le] at hγc ⊢
        constructor <;> linarith [hs.1, hs.2, hγc.1, hγc.2]
      linarith [hVb w hw]
    rw [hball _ (hρr _ hmem), hgγ w hw, inner_add_left, hwn, inner_smul_left,
      real_inner_self_eq_norm_sq, hν]
    simp [hs.1]

private theorem pd_continuous_partial {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 3) :
    Continuous (partialDeriv i ψ) := by
  have h : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  exact h.clm_apply continuous_const

private theorem pd_density_measurable {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (pd_density ψ) := by
  have h1 : Measurable ψ := hψ.continuous.measurable
  have h2 : ∀ i, Measurable (partialDeriv i ψ) := fun i =>
    (pd_continuous_partial hψ i).measurable
  unfold pd_density
  exact (h1.eNorm.pow_const 2).add (Finset.measurable_sum _ fun i _ => (h2 i).eNorm.pow_const 2)

/-- The estimate along one inward segment. -/
private theorem pd_segment {ν : E 3} (hν : ‖ν‖ = 1) {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (y : E 3)
    (hy : ∀ s ∈ Ioo (0 : ℝ) δ, y + (a - s) • ν ∈ Ω) :
    ‖ψ (y + a • ν)‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / δ + 1) *
      ∫⁻ s : ℝ, Ω.indicator (pd_density ψ) (y + s • ν) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hd : ∀ s : ℝ, HasDerivAt (fun s => ψ (y + (a - s) • ν))
      (-(fderiv ℝ ψ (y + (a - s) • ν) ν)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => y + (a - s) • ν) (-ν) s := by
      have := (((hasDerivAt_id s).const_sub a).smul_const ν).const_add y
      simpa using this
    have h2 := (hψd (y + (a - s) • ν)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  have hc : Continuous fun s : ℝ => -(fderiv ℝ ψ (y + (a - s) • ν) ν) := by
    have h : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
    fun_prop
  have h := pd_one_dim hd hc hδ
  simp only [sub_zero] at h
  refine h.trans (mul_le_mul_right ?_ _)
  calc ∫⁻ s in Ioo 0 δ, (‖ψ (y + (a - s) • ν)‖ₑ ^ 2 +
        ‖-(fderiv ℝ ψ (y + (a - s) • ν) ν)‖ₑ ^ 2)
      ≤ ∫⁻ s in Ioo 0 δ, Ω.indicator (pd_density ψ) (y + (a - s) • ν) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        rw [indicator_of_mem (hy s hs), eNorm_neg]
        exact add_le_add_right (pd_fderiv_le hν ψ _) _
    _ ≤ ∫⁻ s, Ω.indicator (pd_density ψ) (y + (a - s) • ν) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s : ℝ, Ω.indicator (pd_density ψ) (y + s • ν) :=
        lintegral_sub_left_eq_self (fun s : ℝ => Ω.indicator (pd_density ψ) (y + s • ν)) a

/-- Local finiteness and the local trace estimate. -/
private theorem pd_local (hΩ : IsBoundedC3Domain Ω) {x₀ : E 3} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ δ > 0, μH[2] (frontier Ω ∩ Metric.ball x₀ δ) < ⊤ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ →
        ∫⁻ x in frontier Ω ∩ Metric.ball x₀ δ, ‖ψ x‖ₑ ^ 2 ∂μH[2] ≤
          C * ∫⁻ x in Ω, pd_density ψ x := by
  obtain ⟨δ, hδ, ν, hν, K, γ, hγ, V, hVm, hVb, hA, htube⟩ := pd_chart hΩ hx₀
  have hopen : IsOpen Ω := hΩ.2.2.1
  have := pd_isHaar hν
  set lam : Measure (ℝ ∙ ν)ᗮ := μH[2] with hlam
  let G : (ℝ ∙ ν)ᗮ → E 3 := fun w => (w : E 3) + γ w • ν
  have hG : LipschitzWith (1 + K) G := by
    apply LipschitzWith.of_dist_le_mul
    intro w w'
    have h1 : G w - G w' = ((w - w' : (ℝ ∙ ν)ᗮ) : E 3) + (γ w - γ w') • ν := by
      simp only [G, Submodule.coe_sub]
      module
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := hγ.dist_le_mul w w'
    rw [Real.dist_eq] at h2
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    refine add_le_add ?_ h2
    rw [dist_eq_norm]
    exact le_rfl
  have hGm : Measurable G := hG.continuous.measurable
  set L : ℝ≥0∞ := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) with hL
  have hLtop : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  set A := frontier Ω ∩ Metric.ball x₀ δ with hAdef
  have hmeas : ∀ S : Set (E 3), μH[2] (S ∩ A) ≤ L * lam (G ⁻¹' S ∩ V) := by
    intro S
    have hsub : S ∩ A ⊆ G '' (G ⁻¹' S ∩ V) := by
      rintro y ⟨hyS, hyA⟩
      obtain ⟨w, hwV, rfl⟩ := hA y hyA
      exact ⟨w, ⟨hyS, hwV⟩, rfl⟩
    exact (measure_mono hsub).trans (hG.hausdorffMeasure_image_le (by norm_num) _)
  refine ⟨δ, hδ, ?_, ?_⟩
  · have h := hmeas univ
    rw [univ_inter, preimage_univ, univ_inter] at h
    exact h.trans_lt (ENNReal.mul_lt_top hLtop.lt_top hVb.measure_lt_top)
  have hle : (μH[2]).restrict A ≤ L • (lam.restrict V).map G := by
    rw [Measure.le_iff]
    intro S hS
    rw [Measure.restrict_apply hS, smul_apply, Measure.map_apply hGm hS,
      Measure.restrict_apply (hGm hS), smul_eq_mul]
    exact hmeas S
  have hmap : IsAddHaarMeasure ((lam.prod (volume : Measure ℝ)).map (pd_split hν)) :=
    (pd_split hν).isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (lam.prod (volume : Measure ℝ)).map (pd_split hν) =
      c • (volume : Measure (E 3)) := ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨L * (ENNReal.ofReal (1 / δ + 1) * c), by finiteness, fun ψ hψ => ?_⟩
  have hψm : Measurable fun x => ‖ψ x‖ₑ ^ 2 := hψ.continuous.measurable.eNorm.pow_const 2
  have hFm : Measurable (Ω.indicator (pd_density ψ)) :=
    (pd_density_measurable hψ).indicator hopen.measurableSet
  calc ∫⁻ x in A, ‖ψ x‖ₑ ^ 2 ∂μH[2]
      ≤ ∫⁻ x, ‖ψ x‖ₑ ^ 2 ∂(L • (lam.restrict V).map G) := lintegral_mono' hle le_rfl
    _ = L * ∫⁻ w in V, ‖ψ (G w)‖ₑ ^ 2 ∂lam := by
        rw [lintegral_smul_measure, lintegral_map hψm hGm, smul_eq_mul]
    _ ≤ L * ∫⁻ w in V, ENNReal.ofReal (1 / δ + 1) *
          (∫⁻ s : ℝ, Ω.indicator (pd_density ψ) ((w : E 3) + s • ν)) ∂lam := by
        refine mul_le_mul_right ?_ _
        apply setLIntegral_mono' hVm
        intro w hw
        exact pd_segment hν hψ hδ (w : E 3) (htube w hw)
    _ ≤ L * ∫⁻ w, ENNReal.ofReal (1 / δ + 1) *
          (∫⁻ s : ℝ, Ω.indicator (pd_density ψ) ((w : E 3) + s • ν)) ∂lam :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = L * (ENNReal.ofReal (1 / δ + 1) * ∫⁻ z, Ω.indicator (pd_density ψ) (pd_split hν z)
          ∂(lam.prod (volume : Measure ℝ))) := by
        have hprod := lintegral_prod (μ := lam) (ν := (volume : Measure ℝ))
          (fun z => Ω.indicator (pd_density ψ) (pd_split hν z))
          (hFm.comp (pd_split hν).continuous.measurable).aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
        rfl
    _ = L * (ENNReal.ofReal (1 / δ + 1) * (c * ∫⁻ x in Ω, pd_density ψ x)) := by
        rw [← lintegral_map hFm (pd_split hν).continuous.measurable, hc,
          lintegral_smul_measure, lintegral_indicator hopen.measurableSet]
        rfl
    _ = L * (ENNReal.ofReal (1 / δ + 1) * c) * ∫⁻ x in Ω, pd_density ψ x := by ring

/-- The global estimate, by compactness of the boundary. -/
private theorem pd_global (hΩ : IsBoundedC3Domain Ω) :
    μH[2] (frontier Ω) < ⊤ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ →
      ∫⁻ x in frontier Ω, ‖ψ x‖ₑ ^ 2 ∂μH[2] ≤ C * ∫⁻ x in Ω, pd_density ψ x := by
  have hcomp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ.2.1.closure.subset frontier_subset_closure)
  refine hcomp.induction_on (p := fun s => μH[2] s < ⊤ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ →
      ∫⁻ x in s, ‖ψ x‖ₑ ^ 2 ∂μH[2] ≤ C * ∫⁻ x in Ω, pd_density ψ x) ?_ ?_ ?_ ?_
  · exact ⟨by simp, 0, by simp, fun ψ _ => by simp⟩
  · rintro s t hst ⟨h1, C, hC, h2⟩
    exact ⟨(measure_mono hst).trans_lt h1, C, hC, fun ψ hψ =>
      (lintegral_mono_set hst).trans (h2 ψ hψ)⟩
  · rintro s t ⟨h1, C, hC, h2⟩ ⟨h1', C', hC', h2'⟩
    refine ⟨(measure_union_le s t).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h1'⟩), C + C',
      ENNReal.add_ne_top.mpr ⟨hC, hC'⟩, fun ψ hψ => ?_⟩
    refine (lintegral_union_le _ s t).trans ?_
    rw [add_mul]
    exact add_le_add (h2 ψ hψ) (h2' ψ hψ)
  · intro x hx
    obtain ⟨δ, hδ, h1, C, hC, h2⟩ := pd_local hΩ hx
    exact ⟨frontier Ω ∩ Metric.ball x δ,
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)),
      h1, C, hC, h2⟩

private theorem pd_surface_eq (Ω : Set (E 3)) :
    ∃ κ : ℝ≥0∞, κ ≠ ⊤ ∧ surfaceMeasure Ω = κ • (μH[2]).restrict (frontier Ω) := by
  refine ⟨volume (Metric.ball (0 : E (3 - 1)) 1) / 2 ^ (3 - 1), ?_, ?_⟩
  · exact ENNReal.div_ne_top measure_ball_lt_top.ne (by simp)
  · unfold surfaceMeasure
    norm_num

private theorem surfaceMeasure_univ_lt_top (hΩ : IsBoundedC3Domain Ω) :
    surfaceMeasure Ω univ < ⊤ := by
  obtain ⟨κ, hκ, h⟩ := pd_surface_eq Ω
  rw [h, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top hκ.lt_top (pd_global hΩ).1

private theorem exists_trace_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      eLpNorm ψ 2 (surfaceMeasure Ω) ≤
        C * (eLpNorm ψ 2 (OM Ω) + ∑ i : Fin 3, eLpNorm (partialDeriv i ψ) 2 (OM Ω)) := by
  obtain ⟨κ, hκ, h⟩ := pd_surface_eq Ω
  obtain ⟨-, C, hC, hest⟩ := pd_global hΩ
  have hsq : ∀ (f : E 3 → ℝ) (ν : Measure (E 3)), Continuous f →
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := fun f ν hf => by
    have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (p := 2) (μ := ν) (by norm_num)
      hf.aestronglyMeasurable
    simpa using this.symm
  refine ⟨(κ * C) ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hκ hC), fun ψ hψ _ => ?_⟩
  set R := eLpNorm ψ 2 (OM Ω) + ∑ i : Fin 3, eLpNorm (partialDeriv i ψ) 2 (OM Ω) with hR
  have hψc : Continuous ψ := hψ.continuous
  have hpc := pd_continuous_partial hψ
  have h1 : ∫⁻ x in Ω, pd_density ψ x ≤ R ^ 2 := by
    unfold pd_density
    rw [lintegral_add_left (hψ.continuous.measurable.eNorm.pow_const 2),
      lintegral_finsetSum _ fun i _ =>
        ((hpc i).measurable.eNorm.pow_const 2), hsq _ _ hψc]
    simp only [hsq _ _ (hpc _), Fin.sum_univ_three, hR]
    generalize eLpNorm ψ 2 (OM Ω) = a
    generalize eLpNorm (partialDeriv 0 ψ) 2 (OM Ω) = b
    generalize eLpNorm (partialDeriv 1 ψ) 2 (OM Ω) = c
    generalize eLpNorm (partialDeriv 2 ψ) 2 (OM Ω) = d
    calc a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)
        ≤ a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2) +
          2 * (a * b + a * c + a * d + b * c + b * d + c * d) := le_self_add
      _ = (a + (b + c + d)) ^ 2 := by ring
  have h2 : eLpNorm ψ 2 (surfaceMeasure Ω) ^ 2 ≤ κ * C * R ^ 2 := by
    rw [← hsq _ _ hψc, h, lintegral_smul_measure, smul_eq_mul, mul_assoc]
    exact mul_le_mul_right ((hest ψ hψ).trans (mul_le_mul_right h1 _)) _
  have h3 : ((κ * C) ^ (1 / 2 : ℝ) * R) ^ 2 = κ * C * R ^ 2 := by
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [← h3] at h2
  exact (ENNReal.pow_le_pow_left_iff (by norm_num)).mp h2

end PartD1

/-! ### Traces of weak limits -/
section PartD2
variable {Ω : Set (E 3)}

/-- `IsTraceOn` in terms of the first derivatives only. -/
private def pt_Tr (Ω : Set (E 3)) (F : Option (Fin 3) → E 3 → ℝ) (g : E 3 → ℝ) : Prop :=
  MemLp g 2 (surfaceMeasure Ω) ∧
    ∃ ψ : ℕ → E 3 → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j)) ∧
      Tendsto (fun j => eLpNorm (ψ j - F none) 2 (OM Ω)) atTop (𝓝 0) ∧
      (∀ i : Fin 3, Tendsto (fun j => eLpNorm (partialDeriv i (ψ j) - F (some i)) 2
        (OM Ω)) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (ψ j - g) 2 (surfaceMeasure Ω)) atTop (𝓝 0)

private theorem pt_partialDeriv_add {f g : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) : partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := by
  funext x
  simp only [partialDeriv, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem pt_partialDeriv_smul {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (i : Fin 3) : partialDeriv i (c • f) = c • partialDeriv i f := by
  funext x
  simp only [partialDeriv, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp) x)]
  rfl

private theorem pt_add {F G : Option (Fin 3) → E 3 → ℝ} {g h : E 3 → ℝ} (hF : pt_Tr Ω F g)
    (hG : pt_Tr Ω G h) : pt_Tr Ω (F + G) (g + h) := by
  obtain ⟨hg, ψ, hψ, h1, h2, h3⟩ := hF
  obtain ⟨hh, ψ', hψ', h1', h2', h3'⟩ := hG
  have key {ν : Measure (E 3)} {a a' : ℕ → E 3 → ℝ} {b b' : E 3 → ℝ}
      (h : Tendsto (fun j => eLpNorm (a j - b) 2 ν) atTop (𝓝 0))
      (h' : Tendsto (fun j => eLpNorm (a' j - b') 2 ν) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (a j + a' j - (b + b')) 2 ν) atTop (𝓝 0) := by
    have hs := h.add h'
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) fun j => ?_
    rw [show a j + a' j - (b + b') = (a j - b) + (a' j - b') by abel]
    exact eLpNorm_add_le one_le_two
  refine ⟨hg.add hh, fun j => ψ j + ψ' j, fun j => ⟨(hψ j).1.add (hψ' j).1,
    (hψ j).2.add (hψ' j).2⟩, key h1 h1', fun i => ?_, key h3 h3'⟩
  have := key (h2 i) (h2' i)
  refine this.congr fun j => ?_
  rw [pt_partialDeriv_add (hψ j).1 (hψ' j).1]
  rfl

private theorem pt_smul {F : Option (Fin 3) → E 3 → ℝ} {g : E 3 → ℝ} (hF : pt_Tr Ω F g)
    (c : ℝ) : pt_Tr Ω (c • F) (c • g) := by
  obtain ⟨hg, ψ, hψ, h1, h2, h3⟩ := hF
  have key {ν : Measure (E 3)} {a : ℕ → E 3 → ℝ} {b : E 3 → ℝ}
      (h : Tendsto (fun j => eLpNorm (a j - b) 2 ν) atTop (𝓝 0)) :
      Tendsto (fun j => eLpNorm (c • a j - c • b) 2 ν) atTop (𝓝 0) := by
    have hs := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h (Or.inr eNorm_ne_top)
    rw [mul_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) fun j => ?_
    rw [← smul_sub]
    exact eLpNorm_const_smul_le
  refine ⟨hg.const_smul c, fun j => c • ψ j, fun j => ⟨contDiff_const.smul (hψ j).1,
    (hψ j).2.smul_left (f := fun _ => c)⟩, key h1, fun i => ?_, key h3⟩
  refine (key (h2 i)).congr fun j => ?_
  rw [pt_partialDeriv_smul (hψ j).1]
  rfl

private theorem pt_zero : pt_Tr Ω 0 0 := by
  have h0 (i : Fin 3) : partialDeriv i (0 : E 3 → ℝ) = 0 := by
    funext x
    simp [partialDeriv]
  refine ⟨MemLp.zero, fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩,
    ?_, fun i => ?_, ?_⟩
  · simp
  · simp [h0]
  · simp

private theorem pt_congr {F G : Option (Fin 3) → E 3 → ℝ} {g : E 3 → ℝ} (hF : pt_Tr Ω F g)
    (h : ∀ i, F i =ᵐ[OM Ω] G i) : pt_Tr Ω G g := by
  obtain ⟨hg, ψ, hψ, h1, h2, h3⟩ := hF
  refine ⟨hg, ψ, hψ, h1.congr fun j => eLpNorm_congr_ae ?_, fun i =>
    (h2 i).congr fun j => eLpNorm_congr_ae ?_, h3⟩
  · exact EventuallyEq.rfl.sub (h none)
  · exact EventuallyEq.rfl.sub (h (some i))

/-- The trace is controlled by the `H¹(Ω)` norm. -/
private theorem pt_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F g, pt_Tr Ω F g →
      eLpNorm g 2 (surfaceMeasure Ω) ≤ C * ∑ i, eLpNorm (F i) 2 (OM Ω) := by
  obtain ⟨C, hC, h⟩ := exists_trace_bound hΩ
  refine ⟨C, hC, fun F g hF => ?_⟩
  obtain ⟨hg, ψ, hψ, h1, h2, h3⟩ := hF
  have hle (j : ℕ) : eLpNorm g 2 (surfaceMeasure Ω) ≤
      eLpNorm (ψ j - g) 2 (surfaceMeasure Ω) +
        C * ((eLpNorm (ψ j - F none) 2 (OM Ω) + eLpNorm (F none) 2 (OM Ω)) +
          ∑ i : Fin 3, (eLpNorm (partialDeriv i (ψ j) - F (some i)) 2 (OM Ω) +
            eLpNorm (F (some i)) 2 (OM Ω))) := by
    have hg' : g = -(ψ j - g) + ψ j := by abel
    calc eLpNorm g 2 (surfaceMeasure Ω)
        ≤ eLpNorm (-(ψ j - g)) 2 (surfaceMeasure Ω) + eLpNorm (ψ j) 2 (surfaceMeasure Ω) := by
          conv_lhs => rw [hg']
          exact eLpNorm_add_le one_le_two
      _ ≤ _ := by
          rw [eLpNorm_neg]
          refine add_le_add le_rfl ((h (ψ j) (hψ j).1 (hψ j).2).trans ?_)
          refine mul_le_mul_right (add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)) _
          · conv_lhs => rw [show ψ j = (ψ j - F none) + F none by abel]
            exact eLpNorm_add_le one_le_two
          · conv_lhs => rw [show partialDeriv i (ψ j) =
              (partialDeriv i (ψ j) - F (some i)) + F (some i) by abel]
            exact eLpNorm_add_le one_le_two
  have hlim := h3.add (ENNReal.Tendsto.const_mul (a := C) ((h1.add_const
    (eLpNorm (F none) 2 (OM Ω))).add (tendsto_finsetSum Finset.univ fun i _ =>
      (h2 i).add_const (eLpNorm (F (some i)) 2 (OM Ω)))) (Or.inr hC))
  refine (ge_of_tendsto' hlim hle).trans (le_of_eq ?_)
  simp [Fintype.sum_option]

private theorem pt_sub {F G : Option (Fin 3) → E 3 → ℝ} {g h : E 3 → ℝ} (hF : pt_Tr Ω F g)
    (hG : pt_Tr Ω G h) : pt_Tr Ω (F - G) (g - h) := by
  have := pt_add hF (pt_smul hG (-1))
  simpa [sub_eq_add_neg] using this

/-- Traces are stable under `H¹(Ω)` and `L²(∂Ω)` limits. -/
private theorem pt_diag {Fs : ℕ → Option (Fin 3) → E 3 → ℝ} {gs : ℕ → E 3 → ℝ}
    {F : Option (Fin 3) → E 3 → ℝ} {g : E 3 → ℝ} (h : ∀ k, pt_Tr Ω (Fs k) (gs k))
    (hF : ∀ i, Tendsto (fun k => eLpNorm (Fs k i - F i) 2 (OM Ω)) atTop (𝓝 0))
    (hg : Tendsto (fun k => eLpNorm (gs k - g) 2 (surfaceMeasure Ω)) atTop (𝓝 0)) :
    pt_Tr Ω F g := by
  have hex (k : ℕ) : ∃ ψ : E 3 → ℝ, (ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ) ∧
      eLpNorm (ψ - Fs k none) 2 (OM Ω) ≤ (k : ℝ≥0∞)⁻¹ ∧
      (∀ i : Fin 3, eLpNorm (partialDeriv i ψ - Fs k (some i)) 2 (OM Ω) ≤ (k : ℝ≥0∞)⁻¹) ∧
      eLpNorm (ψ - gs k) 2 (surfaceMeasure Ω) ≤ (k : ℝ≥0∞)⁻¹ := by
    obtain ⟨-, ψ, hψ, h1, h2, h3⟩ := h k
    have hpos : (0 : ℝ≥0∞) < (k : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k)
    have e1 := h1.eventually_le_const hpos
    have e2 : ∀ᶠ j in atTop, ∀ i : Fin 3,
        eLpNorm (partialDeriv i (ψ j) - Fs k (some i)) 2 (OM Ω) ≤ (k : ℝ≥0∞)⁻¹ :=
      eventually_all.mpr fun i => (h2 i).eventually_le_const hpos
    have e3 := h3.eventually_le_const hpos
    obtain ⟨j, hj1, hj2, hj3⟩ := (e1.and (e2.and e3)).exists
    exact ⟨ψ j, hψ j, hj1, hj2, hj3⟩
  choose ψ hψ h1 h2 h3 using hex
  have key {ν : Measure (E 3)} {a b : ℕ → E 3 → ℝ} {c : E 3 → ℝ}
      (ha : ∀ k : ℕ, eLpNorm (a k - b k) 2 ν ≤ (k : ℝ≥0∞)⁻¹)
      (hb : Tendsto (fun k => eLpNorm (b k - c) 2 ν) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (a k - c) 2 ν) atTop (𝓝 0) := by
    have hs := ENNReal.tendsto_inv_nat_nhds_zero.add hb
    rw [add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) fun k => ?_
    rw [show a k - c = (a k - b k) + (b k - c) by abel]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (ha k) le_rfl)
  refine ⟨?_, ψ, hψ, key h1 (hF none), fun i => key (fun k => h2 k i) (hF (some i)), key h3 hg⟩
  obtain ⟨k, hk⟩ := (hg.eventually_lt_const ENNReal.zero_lt_top).exists
  have := (h k).1.sub (show MemLp (gs k - g) 2 (surfaceMeasure Ω) from hk)
  rwa [sub_sub_cancel] at this

private theorem pt_sq {X ε : Type*} [MeasurableSpace X] [TopologicalSpace ε] [ContinuousENorm ε]
    {ν : Measure X} {f : X → ε} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using this

private theorem pt_slice {ν : Measure (E 3)} [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {f : ℝ × E 3 → ℝ} (hf : AEStronglyMeasurable f (τ.prod ν)) :
    eLpNorm f 2 (τ.prod ν) ^ 2 = ∫⁻ t, eLpNorm (fun x => f (t, x)) 2 ν ^ 2 ∂τ ∧
      AEMeasurable (fun t => eLpNorm (fun x => f (t, x)) 2 ν ^ 2) τ := by
  have hm : AEMeasurable (fun z => ‖f z‖ₑ ^ 2) (τ.prod ν) := hf.eNorm.pow_const 2
  have hae : (fun t => eLpNorm (fun x => f (t, x)) 2 ν ^ 2) =ᵐ[τ]
      fun t => ∫⁻ x, ‖f (t, x)‖ₑ ^ 2 ∂ν := by
    filter_upwards [hf.prodMk_left] with t ht
    exact pt_sq ht
  refine ⟨?_, hm.lintegral_prod_right'.congr hae.symm⟩
  rw [pt_sq hf, lintegral_prod _ hm]
  exact lintegral_congr_ae hae.symm

private theorem pt_QM (Ω : Set (E 3)) (T : ℝ) : QM Ω T = (TM T).prod (OM Ω) := by
  rw [Measure.prod_restrict]
  rfl

private theorem pt_sq_sum (a : Option (Fin 3) → ℝ≥0∞) : (∑ i, a i) ^ 2 ≤ 4 * ∑ i, a i ^ 2 := by
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ a (p := 2) one_le_two
  norm_num at this
  simpa using this

private theorem pt_sum_sq (a : Option (Fin 3) → ℝ≥0∞) : ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
  calc ∑ i, a i ^ 2 ≤ ∑ i, a i * ∑ j, a j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_right (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)) _
    _ = (∑ i, a i) ^ 2 := by rw [← Finset.sum_mul, sq]

private theorem pt_le_of_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hab
  exact absurd (ENNReal.pow_lt_pow_left two_ne_zero (not_le.mp hab)) (not_lt.mpr h)

private theorem pt_tendsto_of_sq {a : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n => a n ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  refine this.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem pt_ae_sub {τ : Measure ℝ} {A : ℕ → ℝ → ℝ≥0∞} (hA : ∀ k, AEMeasurable (A k) τ)
    (h : Tendsto (fun k => ∫⁻ t, A k t ∂τ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂τ, Tendsto (fun k => A (ns k) t) atTop (𝓝 0) := by
  obtain ⟨ns, hns, hle⟩ := extraction_forall_of_eventually fun n : ℕ =>
    h.eventually_le_const (show (0 : ℝ≥0∞) < 2⁻¹ ^ n by simp [ENNReal.pow_pos])
  refine ⟨ns, hns, ?_⟩
  have hsum : ∫⁻ t, ∑' k, A (ns k) t ∂τ ≠ ⊤ := by
    rw [lintegral_tsum fun k => hA (ns k)]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_geometric]
    simp
  have hae := ae_lt_top' (AEMeasurable.tsum fun k => hA (ns k)) hsum
  filter_upwards [hae] with t ht
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne

/-- The family `F` on the cylinder has a jointly measurable trace. -/
private def pt_Tj (Ω : Set (E 3)) (T : ℝ) (F : Option (Fin 3) → ℝ × E 3 → ℝ) : Prop :=
  ∃ tr : ℝ × E 3 → ℝ, Measurable tr ∧
    ∀ᵐ t ∂(TM T), pt_Tr Ω (fun i x => F i (t, x)) (fun x => tr (t, x))

private theorem pt_joint_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (T : ℝ) (F : Option (Fin 3) → ℝ × E 3 → ℝ) (tr : ℝ × E 3 → ℝ),
      (∀ i, MemLp (F i) 2 (QM Ω T)) → Measurable tr →
      (∀ᵐ t ∂(TM T), pt_Tr Ω (fun i x => F i (t, x)) (fun x => tr (t, x))) →
      eLpNorm tr 2 ((TM T).prod (surfaceMeasure Ω)) ≤ C * ∑ i, eLpNorm (F i) 2 (QM Ω T) := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := ⟨surfaceMeasure_univ_lt_top hΩ⟩
  obtain ⟨C, hC, h⟩ := pt_bound hΩ
  refine ⟨2 * C, by finiteness, fun T F tr hF htr hae => pt_le_of_sq ?_⟩
  have hF' (i) : AEStronglyMeasurable (F i) ((TM T).prod (OM Ω)) := by
    rw [← pt_QM]
    exact (hF i).aestronglyMeasurable
  rw [(pt_slice htr.aestronglyMeasurable).1]
  calc ∫⁻ t, eLpNorm (fun x => tr (t, x)) 2 (surfaceMeasure Ω) ^ 2 ∂(TM T)
      ≤ ∫⁻ t, C ^ 2 * 4 * ∑ i, eLpNorm (fun x => F i (t, x)) 2 (OM Ω) ^ 2 ∂(TM T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        calc _ ≤ (C * ∑ i, eLpNorm (fun x => F i (t, x)) 2 (OM Ω)) ^ 2 := by
              gcongr
              exact h _ _ ht
          _ ≤ _ := by
              rw [mul_pow, mul_assoc]
              gcongr
              exact pt_sq_sum _
    _ = C ^ 2 * 4 * ∑ i, eLpNorm (F i) 2 (QM Ω T) ^ 2 := by
        rw [lintegral_const_mul' _ _ (by finiteness),
          lintegral_finsetSum' _ fun i _ => (pt_slice (hF' i)).2]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pt_QM, (pt_slice (hF' i)).1]
    _ ≤ (2 * C * ∑ i, eLpNorm (F i) 2 (QM Ω T)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_comm (2 ^ 2 : ℝ≥0∞), show (2 ^ 2 : ℝ≥0∞) = 4 by norm_num]
        gcongr
        exact pt_sum_sq _

/-- Families with a jointly measurable trace are closed under limits in `L²(0, T; H¹(Ω))`. -/
private theorem pt_closed (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    {w : ℕ → Option (Fin 3) → ℝ × E 3 → ℝ} {F : Option (Fin 3) → ℝ × E 3 → ℝ}
    (hw : ∀ k i, MemLp (w k i) 2 (QM Ω T)) (hF : ∀ i, MemLp (F i) 2 (QM Ω T))
    (hlim : ∀ i, Tendsto (fun k => eLpNorm (w k i - F i) 2 (QM Ω T)) atTop (𝓝 0))
    (ht : ∀ k, pt_Tj Ω T (w k)) : pt_Tj Ω T F := by
  have : IsFiniteMeasure (surfaceMeasure Ω) := ⟨surfaceMeasure_univ_lt_top hΩ⟩
  obtain ⟨C, hC, hbd⟩ := pt_joint_bound hΩ
  choose tr htr hae using ht
  have hmem (k : ℕ) : MemLp (tr k) 2 ((TM T).prod (surfaceMeasure Ω)) := by
    refine lt_of_le_of_lt (hbd T (w k) (tr k) (hw k) (htr k) (hae k)) ?_
    exact (ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.mpr fun i _ => (hw k i).ne)).lt_top
  have hdiff (k l : ℕ) : eLpNorm (tr k - tr l) 2 ((TM T).prod (surfaceMeasure Ω)) ≤
      C * ∑ i, (eLpNorm (w k i - F i) 2 (QM Ω T) + eLpNorm (w l i - F i) 2 (QM Ω T)) := by
    refine (hbd T (w k - w l) (tr k - tr l) (fun i => (hw k i).sub (hw l i))
      ((htr k).sub (htr l)) ?_).trans ?_
    · filter_upwards [hae k, hae l] with t h1 h2
      exact pt_sub h1 h2
    · gcongr with i
      rw [show (w k - w l) i = (w k i - F i) - (w l i - F i) by simp]
      exact eLpNorm_sub_le one_le_two
  have hzero : Tendsto (fun n : ℕ × ℕ => C * ∑ i, (eLpNorm (w n.1 i - F i) 2 (QM Ω T) +
      eLpNorm (w n.2 i - F i) 2 (QM Ω T))) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have := ENNReal.Tendsto.const_mul (a := C) (tendsto_finsetSum Finset.univ
      fun i (_ : i ∈ Finset.univ) => ((hlim i).comp tendsto_fst).add
        ((hlim i).comp (tendsto_snd (f := (atTop : Filter ℕ))))) (Or.inr hC)
    simpa using this
  have hcau : CauchySeq fun k => (hmem k).toLp (tr k) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ => zero_le) fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hdiff n.1 n.2)
    exact (hmem n.1).coeFn_toLp.sub (hmem n.2).coeFn_toLp
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
  have hg' : Tendsto (fun k => eLpNorm (tr k - ⇑g) 2 ((TM T).prod (surfaceMeasure Ω)))
      atTop (𝓝 0) := by
    refine hg.congr fun k => eLpNorm_congr_ae ?_
    exact (hmem k).coeFn_toLp.sub EventuallyEq.rfl
  have hgm : Measurable (g : ℝ × E 3 → ℝ) := (Lp.stronglyMeasurable g).measurable
  refine ⟨g, hgm, ?_⟩
  have hs1 (k : ℕ) := pt_slice (τ := TM T) (ν := surfaceMeasure Ω)
    (((htr k).sub hgm).aestronglyMeasurable)
  have hs2 (k : ℕ) (i) := pt_slice (τ := TM T) (ν := OM Ω) (f := w k i - F i)
    (by rw [← pt_QM]; exact ((hw k i).sub (hF i)).aestronglyMeasurable)
  have hA : Tendsto (fun k => ∫⁻ t, (eLpNorm (fun x => (tr k - ⇑g) (t, x)) 2
      (surfaceMeasure Ω) ^ 2 + ∑ i, eLpNorm (fun x => (w k i - F i) (t, x)) 2 (OM Ω) ^ 2)
        ∂(TM T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => eLpNorm (tr k - ⇑g) 2 ((TM T).prod (surfaceMeasure Ω)) ^ 2 +
        ∑ i, eLpNorm (w k i - F i) 2 (QM Ω T) ^ 2) atTop (𝓝 0) := by
      have h2 {a : ℕ → ℝ≥0∞} (h : Tendsto a atTop (𝓝 0)) :
          Tendsto (fun n => a n ^ 2) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.pow (n := 2) h
      have := (h2 hg').add (tendsto_finsetSum Finset.univ
        fun i (_ : i ∈ Finset.univ) => h2 (hlim i))
      simpa using this
    refine h1.congr fun k => ?_
    rw [lintegral_add_left' (hs1 k).2, lintegral_finsetSum' _ fun i _ => (hs2 k i).2]
    refine congr_arg₂ _ (hs1 k).1 (Finset.sum_congr rfl fun i _ => ?_)
    rw [pt_QM]
    exact (hs2 k i).1
  obtain ⟨ns, -, hns⟩ := pt_ae_sub (fun k => (hs1 k).2.add
    (Finset.aemeasurable_fun_sum _ fun i _ => (hs2 k i).2)) hA
  filter_upwards [hns, ae_all_iff.mpr hae] with t ht1 ht2
  refine pt_diag (fun k => ht2 (ns k)) (fun i => pt_tendsto_of_sq ?_) (pt_tendsto_of_sq ?_)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
      (fun _ => zero_le) fun k => ?_
    exact (Finset.single_le_sum (f := fun i => eLpNorm (fun x => (w (ns k) i - F i) (t, x)) 2
      (OM Ω) ^ 2) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
      (fun _ => zero_le) fun k => le_self_add

private theorem pt_Tj_congr {T : ℝ} {F G : Option (Fin 3) → ℝ × E 3 → ℝ} (h : pt_Tj Ω T F)
    (hFG : ∀ i, F i =ᵐ[QM Ω T] G i) : pt_Tj Ω T G := by
  obtain ⟨tr, htr, hae⟩ := h
  refine ⟨tr, htr, ?_⟩
  have h2 : ∀ᵐ t ∂(TM T), ∀ i, ∀ᵐ x ∂(OM Ω), F i (t, x) = G i (t, x) := by
    refine ae_all_iff.mpr fun i => ?_
    have h1 : F i =ᵐ[(TM T).prod (OM Ω)] G i := by
      rw [← pt_QM]
      exact hFG i
    exact Measure.ae_ae_of_ae_prod h1
  filter_upwards [hae, h2] with t h3 h4
  exact pt_congr h3 h4

/-- Weak limits of families with a jointly measurable trace have one. -/
private theorem pt_weak_limit (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    {f : ℕ → Option (Fin 3) → ℝ × E 3 → ℝ} {F : Option (Fin 3) → ℝ × E 3 → ℝ}
    (hf : ∀ k i, MemLp (f k i) 2 (QM Ω T)) (hF : ∀ i, MemLp (F i) 2 (QM Ω T))
    (hw : ∀ i h, MemLp h 2 (QM Ω T) →
      Tendsto (fun k => ∫ z, f k i z * h z ∂(QM Ω T)) atTop (𝓝 (∫ z, F i z * h z ∂(QM Ω T))))
    (ht : ∀ k, pt_Tj Ω T (f k)) : pt_Tj Ω T F := by
  let x (k : ℕ) : PiLp 2 fun _ : Option (Fin 3) => Lp ℝ 2 (QM Ω T) :=
    WithLp.toLp 2 fun i => (hf k i).toLp (f k i)
  let y : PiLp 2 fun _ : Option (Fin 3) => Lp ℝ 2 (QM Ω T) :=
    WithLp.toLp 2 fun i => (hF i).toLp (F i)
  let V : Submodule ℝ (PiLp 2 fun _ : Option (Fin 3) => Lp ℝ 2 (QM Ω T)) :=
    Submodule.span ℝ (range x)
  have hinner (a : Lp ℝ 2 (QM Ω T)) {b : ℝ × E 3 → ℝ} (hb : MemLp b 2 (QM Ω T)) :
      inner ℝ a (hb.toLp b) = ∫ z, b z * a z ∂(QM Ω T) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp] with z hz
    rw [hz]
    simp
  have hy : y ∈ V.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro a ha
    have h1 : Tendsto (fun k => inner ℝ a (x k)) atTop (𝓝 (inner ℝ a y)) := by
      simp only [PiLp.inner_apply]
      refine tendsto_finsetSum _ fun i _ => ?_
      have := hw i (a i) (Lp.memLp (a i))
      rw [← hinner (a i) (hF i)] at this
      exact this.congr fun k => (hinner (a i) (hf k i)).symm
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
    rw [real_inner_comm]
    exact ((Submodule.mem_orthogonal _ _).mp ha (x k)
      (Submodule.subset_span (mem_range_self k))).symm
  have hV : ∀ w ∈ V, pt_Tj Ω T fun i => (w i : ℝ × E 3 → ℝ) := by
    intro w hwV
    induction hwV using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact pt_Tj_congr (ht k) fun i => (hf k i).coeFn_toLp.symm
    | zero =>
      refine pt_Tj_congr (F := 0) ⟨0, measurable_const, ae_of_all _ fun t => pt_zero⟩ fun i => ?_
      exact (Lp.coeFn_zero ℝ 2 (QM Ω T)).symm
    | add a b _ _ ha hb =>
      obtain ⟨tr, htr, hae⟩ := ha
      obtain ⟨tr', htr', hae'⟩ := hb
      refine pt_Tj_congr (F := (fun i => (a i : ℝ × E 3 → ℝ)) + fun i => (b i : ℝ × E 3 → ℝ))
        ⟨tr + tr', htr.add htr', ?_⟩ fun i => (Lp.coeFn_add (a i) (b i)).symm
      filter_upwards [hae, hae'] with t h1 h2
      exact pt_add h1 h2
    | smul c a _ ha =>
      obtain ⟨tr, htr, hae⟩ := ha
      refine pt_Tj_congr (F := c • fun i => (a i : ℝ × E 3 → ℝ))
        ⟨c • tr, htr.const_smul c, ?_⟩ fun i => (Lp.coeFn_smul c (a i)).symm
      filter_upwards [hae] with t h1
      exact pt_smul h1 c
  obtain ⟨w, hwV, hwy⟩ := mem_closure_iff_seq_limit.mp
    (show y ∈ closure (V : Set (PiLp 2 fun _ : Option (Fin 3) => Lp ℝ 2 (QM Ω T))) from hy)
  refine pt_closed hΩ (w := fun k i => (w k i : ℝ × E 3 → ℝ)) (fun k i => Lp.memLp _) hF
    (fun i => ?_) fun k => hV (w k) (hwV k)
  have h1 : Tendsto (fun k => w k i) atTop (𝓝 (y i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Option (Fin 3) => Lp ℝ 2 (QM Ω T)) i).tendsto y).comp hwy
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  refine h1.congr fun k => eLpNorm_congr_ae ?_
  exact EventuallyEq.rfl.sub (hF i).coeFn_toLp

private theorem pt_memLp_witness {T : ℝ} {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (hu : IsBochnerSobolev 1 2 2 Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ 1) :
    eLpNorm (Function.uncurry (D α)) 2 (QM Ω T) ≤ bochnerSobolevNorm 1 2 2 Ω T D := by
  refine pt_le_of_sq ?_
  have hm : AEStronglyMeasurable (Function.uncurry (D α)) ((TM T).prod (OM Ω)) := by
    rw [← pt_QM]
    exact hu.2.1 α hα
  rw [pt_QM, (pt_slice hm).1, bochnerSobolevNorm,
    pt_sq (aestronglyMeasurable_of_eLpNorm_ne_top hu.2.2.2.ne)]
  refine lintegral_mono fun t => ?_
  rw [eNorm_eq_self]
  gcongr
  refine Finset.single_le_sum (f := fun α => eLpNorm (D α t) 2 (volume.restrict Ω))
    (fun _ _ => zero_le) ?_
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun i => Nat.lt_succ_of_le ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans hα), hα⟩

private theorem pt_ae_eq_zero (hΩ : IsOpen Ω) {T : ℝ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (hu : IsBochnerSobolev 1 2 2 Ω T u D) :
    Function.uncurry u =ᵐ[QM Ω T] Function.uncurry (D 0) := by
  have h : ∀ᵐ t ∂(TM T), ∀ᵐ x ∂(OM Ω), Function.uncurry u (t, x) =
      Function.uncurry (D 0) (t, x) := by
    filter_upwards [hu.2.2.1] with t ht
    exact weakDeriv_unique hΩ (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self
      (ht.2 0 (by simp)).2.1) (ht.2 0 (by simp)).2
  have hm : AEStronglyMeasurable (Function.uncurry u - Function.uncurry (D 0))
      ((TM T).prod (OM Ω)) := by
    rw [← pt_QM]
    exact hu.1.sub (hu.2.1 0 (by simp))
  have h0 : eLpNorm (Function.uncurry u - Function.uncurry (D 0)) 2
      ((TM T).prod (OM Ω)) ^ 2 = 0 := by
    rw [(pt_slice hm).1, lintegral_eq_zero_iff' (pt_slice hm).2]
    filter_upwards [h] with t ht
    have h2 : (fun x => (Function.uncurry u - Function.uncurry (D 0)) (t, x)) =ᵐ[OM Ω] 0 := by
      filter_upwards [ht] with x hx
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hx, sub_self]
    rw [eLpNorm_congr_ae h2]
    simp
  rw [pow_eq_zero_iff two_ne_zero, eLpNorm_eq_zero_iff two_ne_zero] at h0
  rw [pt_QM]
  filter_upwards [h0] with z hz
  exact sub_eq_zero.mp hz

/-- The limit of a weakly convergent sequence with traces has a jointly measurable trace. -/
private theorem exists_trace_of_wTend (hΩ : IsBoundedC3Domain Ω) {T : ℝ}
    {us trs : ℕ → ℝ → E 3 → ℝ} {Ds : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsBochnerSobolev 1 2 2 Ω T (us n) (Ds n))
    (hbd : ∀ n, bochnerSobolevNorm 1 2 2 Ω T (Ds n) ≤ C)
    (hmt : ∀ n, Measurable (Function.uncurry (trs n)))
    (htr : ∀ n, ∀ᵐ t ∂(TM T), IsTraceOn 2 Ω (us n t) (fun α => Ds n α t) (trs n t))
    (hu : IsBochnerSobolev 1 2 2 Ω T u D)
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (us n)) (Function.uncurry u))
    (hwD : ∀ i : Fin 3, WTend (QM Ω T) (fun n => Function.uncurry (Ds n (Pi.single i 1)))
      (Function.uncurry (D (Pi.single i 1)))) :
    ∃ tr : ℝ → E 3 → ℝ, Measurable (Function.uncurry tr) ∧
      ∀ᵐ t ∂(TM T), IsTraceOn 2 Ω (u t) (fun α => D α t) (tr t) := by
  have hopen : IsOpen Ω := hΩ.2.2.1
  have : IsFiniteMeasure (QM Ω T) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) hΩ.2.1.measure_lt_top.ne
  let G (u : ℝ → E 3 → ℝ) (D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) :
      Option (Fin 3) → ℝ × E 3 → ℝ := fun i =>
    i.elim (Function.uncurry u) fun i => Function.uncurry (D (Pi.single i 1))
  have hle {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
      (hu : IsBochnerSobolev 1 2 2 Ω T u D) (i : Option (Fin 3)) :
      eLpNorm (G u D i) 2 (QM Ω T) ≤ bochnerSobolevNorm 1 2 2 Ω T D := by
    cases i with
    | none =>
      exact (eLpNorm_congr_ae (pt_ae_eq_zero hopen hu)).le.trans
        (pt_memLp_witness hu (by simp))
    | some i => exact pt_memLp_witness hu (by simp [Finset.sum_pi_single'])
  have hmem {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
      (hu : IsBochnerSobolev 1 2 2 Ω T u D) (i : Option (Fin 3)) :
      MemLp (G u D i) 2 (QM Ω T) := (hle hu i).trans_lt hu.2.2.2
  have key : pt_Tj Ω T (G u D) := by
    refine pt_weak_limit hΩ (f := fun n => G (us n) (Ds n))
      (fun n => hmem (hus n)) (hmem hu) (fun i h hh => ?_) fun n => ?_
    · refine wTend_integral_mul (fun n => (hmem (hus n) i).aestronglyMeasurable) hC
        (fun n => (hle (hus n) i).trans (hbd n)) (hmem hu i) ?_ hh
      cases i with
      | none => exact hw
      | some i => exact hwD i
    · exact ⟨Function.uncurry (trs n), hmt n, htr n⟩
  obtain ⟨tr, h1, h2⟩ := key
  exact ⟨fun t x => tr (t, x), h1, h2⟩

end PartD2

/-! ### Segments inside the domain and the embedding into `L^{10/3}` -/
section PartE1
variable {Ω : Set (E 3)}

/-- The weak first derivative tested against a translated test function. -/
private theorem pe_weak_translate (hΩ : IsOpen Ω) {u g : E 3 → ℝ} {i : Fin 3}
    (hw : IsWeakDerivOn Ω (Pi.single i 1) u g) {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (c : E 3) (hs : ∀ x ∈ tsupport ψ, x + c ∈ Ω) :
    ∫ x, ψ (x - c) * Ω.indicator g x = -∫ x, Ω.indicator u x * partialDeriv i ψ (x - c) := by
  have ht : IsTestFunctionOn Ω (fun x => ψ (x - c)) := by
    refine ⟨hψ.comp (contDiff_id.sub contDiff_const),
      hc.comp_homeomorph (Homeomorph.subRight c), ?_⟩
    have he : tsupport (fun x => ψ (x - c)) = (Homeomorph.subRight c) ⁻¹' tsupport ψ :=
      tsupport_comp_eq_preimage ψ (Homeomorph.subRight c)
    rw [he]
    intro x hx
    have := hs _ hx
    simpa using this
  have h := hw.2.2 _ ht
  rw [mixedDeriv_single] at h
  have h1 : ∑ j : Fin 3, (Pi.single i 1 : Fin 3 → ℕ) j = 1 := by simp
  rw [h1, pow_one, neg_one_mul] at h
  have h2 : ∀ x, partialDeriv i (fun x => ψ (x - c)) x = partialDeriv i ψ (x - c) := fun x => by
    simp only [partialDeriv]
    rw [fderiv_comp_sub]
  simp only [h2] at h
  have e1 : ∫ x, ψ (x - c) * Ω.indicator g x = ∫ x in Ω, g x * ψ (x - c) := by
    rw [← integral_indicator hΩ.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ Ω <;> simp [hx, mul_comm]
  have e2 : ∫ x, Ω.indicator u x * partialDeriv i ψ (x - c) =
      ∫ x in Ω, u x * partialDeriv i ψ (x - c) := by
    rw [← integral_indicator hΩ.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ Ω <;> simp [hx]
  rw [e1, e2, h, neg_neg]

/-- Fundamental theorem of calculus along a segment for a test function. -/
private theorem pe_ftc {ψ : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h x : E 3) :
    ∫ t in Icc (0 : ℝ) 1, fderiv ℝ ψ (x - t • h) h = ψ x - ψ (x - h) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -ψ (x - t • h)) (fderiv ℝ ψ (x - t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x - t • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have h2 := ((hψ.differentiable (by simp)) (x - t • h)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := h2.neg
    rw [map_neg, neg_neg] at h3
    exact h3
  have hc : Continuous fun t : ℝ => fderiv ℝ ψ (x - t • h) h :=
    ((hψ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp [sub_eq_add_neg, add_comm]

/-- The Fréchet derivative in coordinates. -/
private theorem pe_fderiv_apply (ψ : E 3 → ℝ) (x h : E 3) :
    fderiv ℝ ψ x h = ∑ i, h i * partialDeriv i ψ x := by
  have hhs : h = ∑ i, h i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hhs, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, partialDeriv]

/-- Difference of a Sobolev function along a segment inside `Ω`. -/
private theorem translate_sub_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Set (E 3)} (hP : IsOpen P) (hPΩ : P ⊆ Ω) {h : E 3}
    (hh : ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (hu : IsSobolevWitness 1 2 Ω u D) :
    ∀ᵐ x ∂(volume.restrict P), ‖u (x + h) - u x‖ₑ ≤
      ‖h‖ₑ * ∑ i : Fin 3, ∫⁻ t in Icc (0 : ℝ) 1, ‖D (Pi.single i 1) (x + t • h)‖ₑ := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set I : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hI
  have hs1 : ∀ i : Fin 3, ∑ j : Fin 3, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => by simp
  set U := Ω.indicator u with hU
  set V : Fin 3 → E 3 → ℝ := fun i => Ω.indicator (D (Pi.single i 1)) with hV
  have hUi : Integrable U := (integrable_indicator_iff hΩ.measurableSet).2
    (hu.1.integrable (by norm_num))
  have hVi : ∀ i, Integrable (V i) := fun i => (integrable_indicator_iff hΩ.measurableSet).2
    ((hu.2 _ (hs1 i)).1.integrable (by norm_num))
  have hΦ : MeasurePreserving (fun q : ℝ × E 3 => (q.1, q.2 + q.1 • h)) (I.prod volume)
      (I.prod volume) := (MeasurePreserving.id I).skew_product
    (g := fun t x => x + t • h) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun t => (measurePreserving_add_right volume (t • h)).map_eq)
  have hVp : ∀ i, Integrable (fun q : ℝ × E 3 => V i (q.2 + q.1 • h)) (I.prod volume) :=
    fun i => hΦ.integrable_comp_of_integrable ((hVi i).comp_snd I)
  set H : ℝ × E 3 → ℝ := fun q => ∑ i, h i * V i (q.2 + q.1 • h) with hH
  have hHi : Integrable H (I.prod volume) := integrable_finsetSum _ fun i _ => (hVp i).const_mul _
  set F : E 3 → ℝ := fun x => U (x + h) - U x - ∫ t, H (t, x) ∂I with hF
  have hFi : Integrable F := ((hUi.comp_add_right h).sub hUi).sub hHi.integral_prod_right
  have hzero : ∀ᵐ x, x ∈ P → F x = 0 := by
    refine hP.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFi.locallyIntegrable.locallyIntegrableOn P) fun ψ hψ hc hs => ?_
    simp only [smul_eq_mul]
    obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support hc
    obtain ⟨B', hB'⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hc.fderiv ℝ)
    have i1 : Integrable fun x => ψ x * U (x + h) :=
      (hUi.comp_add_right h).bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have i2 : Integrable fun x => ψ x * U x :=
      hUi.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have i3 : Integrable fun x => ψ x * ∫ t, H (t, x) ∂I :=
      hHi.integral_prod_right.bdd_mul hψ.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have i2' : Integrable fun x => ψ (x - h) * U x :=
      hUi.bdd_mul (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x => hB _)
    have e1 : ∫ x, ψ x * U (x + h) = ∫ x, ψ (x - h) * U x := by
      rw [← integral_add_right_eq_self (fun y => ψ (y - h) * U y) h]
      simp
    have e2 : ∫ x, ψ x * ∫ t, H (t, x) ∂I = -∫ x, U x * (ψ x - ψ (x - h)) := by
      have j1 : Integrable (Function.uncurry fun (x : E 3) (t : ℝ) => ψ x * H (t, x))
          (volume.prod I) := by
        have := hHi.swap.bdd_mul (c := B) (f := fun q : E 3 × ℝ => ψ q.1)
          (hψ.continuous.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun q => hB _)
        exact this
      have j2 : Integrable (Function.uncurry fun (t : ℝ) (x : E 3) =>
          U x * fderiv ℝ ψ (x - t • h) h) (I.prod volume) := by
        have hcc : Continuous fun q : ℝ × E 3 => fderiv ℝ ψ (q.2 - q.1 • h) h :=
          ((hψ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
        refine (hUi.comp_snd I).mul_bdd (c := B' * ‖h‖) hcc.aestronglyMeasurable
          (ae_of_all _ fun q => ?_)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _))
      calc ∫ x, ψ x * ∫ t, H (t, x) ∂I = ∫ x, ∫ t, ψ x * H (t, x) ∂I := by
            simp only [integral_const_mul]
        _ = ∫ t, (∫ x, ψ x * H (t, x)) ∂I := integral_integral_swap j1
        _ = ∫ t, -(∫ x, U x * fderiv ℝ ψ (x - t • h) h) ∂I := by
            refine integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).2
              (ae_of_all _ fun t ht => ?_))
            have hsum : ∀ x, U x * fderiv ℝ ψ (x - t • h) h =
                ∑ i, h i * (U x * partialDeriv i ψ (x - t • h)) := fun x => by
              rw [pe_fderiv_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
            have k1 : ∀ i, Integrable fun x => ψ (x - t • h) * V i x := fun i =>
              (hVi i).bdd_mul (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable
                (ae_of_all _ fun x => hB _)
            have k2 : ∀ i, Integrable fun x => U x * partialDeriv i ψ (x - t • h) := fun i => by
              have hcc : Continuous fun x : E 3 => partialDeriv i ψ (x - t • h) :=
                ((hψ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
              refine hUi.mul_bdd (c := B' * ‖EuclideanSpace.single i (1 : ℝ)‖)
                hcc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _))
            calc ∫ x, ψ x * H (t, x) = ∫ x, ψ (x - t • h) * ∑ i, h i * V i x := by
                  rw [← integral_add_right_eq_self
                    (fun y => ψ (y - t • h) * ∑ i, h i * V i y) (t • h)]
                  simp [hH]
              _ = ∑ i, h i * ∫ x, ψ (x - t • h) * V i x := by
                  simp_rw [Finset.mul_sum, ← integral_const_mul]
                  rw [← integral_finsetSum _ fun i _ => (k1 i).const_mul _]
                  congr 1; ext x
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i, h i * -∫ x, U x * partialDeriv i ψ (x - t • h) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [pe_weak_translate hΩ (hu.2 _ (hs1 i)).2 hψ hc (t • h)
                    fun x hx => hh x (hs hx) t ht]
              _ = -∫ x, U x * fderiv ℝ ψ (x - t • h) h := by
                  simp_rw [hsum]
                  rw [integral_finsetSum _ fun i _ => (k2 i).const_mul _]
                  simp [integral_const_mul]
        _ = -∫ x, ∫ t, U x * fderiv ℝ ψ (x - t • h) h ∂I := by
            rw [integral_neg, integral_integral_swap j2]
        _ = -∫ x, U x * (ψ x - ψ (x - h)) := by
            simp only [integral_const_mul, hI, pe_ftc hψ]
    have e3 : ∫ x, U x * (ψ x - ψ (x - h)) = (∫ x, ψ x * U x) - ∫ x, ψ (x - h) * U x := by
      rw [← integral_sub i2 i2']
      congr 1; ext x; ring
    have e4 : ∫ x, ψ x * F x =
        (∫ x, ψ x * U (x + h)) - (∫ x, ψ x * U x) - ∫ x, ψ x * ∫ t, H (t, x) ∂I := by
      have i4 : Integrable fun x => ψ x * U (x + h) - ψ x * U x := i1.sub i2
      rw [← integral_sub i1 i2, ← integral_sub i4 i3]
      congr 1; ext x; simp only [hF]; ring
    rw [e4, e1, e2, e3]; ring
  rw [ae_restrict_iff' hP.measurableSet]
  filter_upwards [hzero, ae_all_iff.2 fun i => (hVp i).prod_left_ae] with x hx hxi hxP
  have hx0 := hx hxP
  have m0 : x ∈ Ω := hPΩ hxP
  have m1 : x + h ∈ Ω := by simpa using hh x hxP 1 (by simp)
  have hval : u (x + h) - u x = ∫ t, H (t, x) ∂I := by
    simp only [hF, hU, indicator_of_mem m0, indicator_of_mem m1] at hx0
    linarith
  rw [hval]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt : ∀ t, ‖H (t, x)‖ₑ ≤ ∑ i : Fin 3, ‖h‖ₑ * ‖V i (x + t • h)‖ₑ := fun t => by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eNorm_mul]
    gcongr
    exact eNorm_le_iff_norm_le.2 (PiLp.norm_apply_le h i)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ fun i _ => (hxi i).aestronglyMeasurable.eNorm.const_mul _,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_const_mul'' _ (hxi i).aestronglyMeasurable.eNorm]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun t ht => ?_) _
  simp only [hV, indicator_of_mem (hh x hxP t ht), le_refl]

/-- The averaged Riesz-type operator over the cone maps `L²` to `L^{10/3}`. -/
private theorem pe_kernel (a : E 3) (δ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : E 3 → ℝ≥0∞, Measurable f →
      ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w in Metric.ball a δ, f (x + t • w)) ^ (10 / 3 : ℝ) ≤
        K * (∫⁻ x, f x ^ (2 : ℝ)) ^ (5 / 3 : ℝ) := by
  set J : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hJ
  set W : Measure (E 3) := volume.restrict (Metric.ball a δ) with hW
  have hWf : IsFiniteMeasure W := ⟨by
    rw [hW, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set r : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t with hr
  have hrm : Measurable r := ENNReal.measurable_ofReal
  set c : ℝ≥0∞ := ∫⁻ t, r t ^ (-(3 / 4) : ℝ) ∂J with hc
  have hct : c ≠ ⊤ := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have h2 : c = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(3 / 4) : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hr, ENNReal.ofReal_rpow_of_pos ht.1]
    rw [h2]
    exact h1.lintegral_lt_top.ne
  set V : ℝ≥0∞ := W univ with hV
  have hVt : V ≠ ⊤ := measure_ne_top _ _
  refine ⟨(c * V) * (c * V) ^ (5 / 3 : ℝ), by finiteness, fun f hf => ?_⟩
  set N2 := ∫⁻ x, f x ^ (2 : ℝ) with hN2
  have hf2 : Measurable fun x => f x ^ (2 : ℝ) := hf.pow_const _
  set ν := J.prod W with hν
  have hshift : Measurable fun q : E 3 × ℝ × E 3 => q.1 + q.2.1 • q.2.2 := by fun_prop
  have hA : Measurable fun q : E 3 × ℝ × E 3 =>
      f (q.1 + q.2.1 • q.2.2) ^ (2 : ℝ) * r q.2.1 ^ (-(3 / 4) : ℝ) :=
    (hf2.comp hshift).mul ((hrm.comp (measurable_fst.comp measurable_snd)).pow_const _)
  have hB : Measurable fun q : E 3 × ℝ × E 3 =>
      f (q.1 + q.2.1 • q.2.2) ^ (2 : ℝ) * r q.2.1 ^ (3 : ℝ) :=
    (hf2.comp hshift).mul ((hrm.comp (measurable_fst.comp measurable_snd)).pow_const _)
  have hCm : Measurable fun q : ℝ × E 3 => r q.1 ^ (-(3 / 4) : ℝ) :=
    (hrm.comp measurable_fst).pow_const _
  have hCi : ∫⁻ q, r q.1 ^ (-(3 / 4) : ℝ) ∂ν = c * V := by
    rw [hν, lintegral_prod _ hCm.aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ (hrm.pow_const _)]
  have hBi : ∀ x, ∫⁻ q, f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (3 : ℝ) ∂ν ≤ N2 := fun x => by
    have hBx : Measurable fun q : ℝ × E 3 => f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (3 : ℝ) :=
      hB.comp (measurable_const.prodMk measurable_id)
    rw [hν, lintegral_prod _ hBx.aemeasurable]
    have h1 : ∀ t ∈ Ioc (0 : ℝ) 1,
        ∫⁻ w, f (x + t • w) ^ (2 : ℝ) * r t ^ (3 : ℝ) ∂W ≤ N2 := fun t ht => by
      have hm : Measurable fun w : E 3 => f (x + t • w) ^ (2 : ℝ) := hf2.comp (by fun_prop)
      rw [lintegral_mul_const _ hm]
      have h2 : ∫⁻ w, f (x + t • w) ^ (2 : ℝ) ∂W ≤ ENNReal.ofReal (t ^ 3)⁻¹ * N2 := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        have hmap := Measure.map_addHaar_smul (volume : Measure (E 3)) ht.1.ne'
        rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.2 (pow_nonneg ht.1.le 3))]
          at hmap
        have h3 : ∫⁻ w, f (x + t • w) ^ (2 : ℝ) =
            ENNReal.ofReal (t ^ 3)⁻¹ * ∫⁻ z, f (x + z) ^ (2 : ℝ) := by
          rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap]
          exact (lintegral_map_equiv (fun z => f (x + z) ^ (2 : ℝ))
            (MeasurableEquiv.smul₀ t ht.1.ne')).symm
        rw [h3, lintegral_add_left_eq_self (fun z => f z ^ (2 : ℝ)) x]
      refine (mul_le_mul_left h2 _).trans ?_
      have h4 : r t ^ (3 : ℝ) = ENNReal.ofReal (t ^ 3) := by
        simp only [hr]
        rw [ENNReal.ofReal_rpow_of_pos ht.1]; norm_cast
      rw [h4, mul_right_comm, ← ENNReal.ofReal_mul (by have := ht.1; positivity),
        inv_mul_cancel₀ (pow_ne_zero 3 ht.1.ne'), ENNReal.ofReal_one, one_mul]
    refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
    simp
  have hAi : ∫⁻ x, ∫⁻ q, f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ) ∂ν = c * V * N2 := by
    rw [lintegral_lintegral_swap hA.aemeasurable]
    have h1 : ∀ q : ℝ × E 3, ∫⁻ x, f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ) =
        r q.1 ^ (-(3 / 4) : ℝ) * N2 := fun q => by
      have hm : Measurable fun x : E 3 => f (x + q.1 • q.2) ^ (2 : ℝ) := hf2.comp (by fun_prop)
      rw [lintegral_mul_const _ hm, lintegral_add_right_eq_self (fun z => f z ^ (2 : ℝ)), mul_comm]
    simp_rw [h1]
    rw [lintegral_mul_const _ hCm, hCi]
  have hpt : ∀ x, ∫⁻ t, ∫⁻ w, f (x + t • w) ∂W ∂J ≤
      (∫⁻ q, f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ) ∂ν) ^ (3 / 10 : ℝ) *
        N2 ^ (1 / 5 : ℝ) * (c * V) ^ (1 / 2 : ℝ) := fun x => by
    have hfx : Measurable fun q : ℝ × E 3 => f (x + q.1 • q.2) := hf.comp (by fun_prop)
    have h0 : ∫⁻ t, ∫⁻ w, f (x + t • w) ∂W ∂J = ∫⁻ q, f (x + q.1 • q.2) ∂ν := by
      rw [hν, lintegral_prod _ hfx.aemeasurable]
    have hAx : Measurable fun q : ℝ × E 3 =>
        f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ) :=
      hA.comp (measurable_const.prodMk measurable_id)
    have hBx : Measurable fun q : ℝ × E 3 => f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (3 : ℝ) :=
      hB.comp (measurable_const.prodMk measurable_id)
    have hol := ENNReal.lintegral_prod_norm_pow_le (μ := ν) (Finset.univ : Finset (Fin 3))
      (f := ![fun q : ℝ × E 3 => f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ),
        fun q => f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (3 : ℝ),
        fun q => r q.1 ^ (-(3 / 4) : ℝ)]) (p := ![3 / 10, 1 / 5, 1 / 2])
      (by
        intro i _
        fin_cases i
        · exact hAx.aemeasurable
        · exact hBx.aemeasurable
        · exact hCm.aemeasurable)
      (by simp [Fin.sum_univ_three]; norm_num)
      (by intro i _; fin_cases i <;> norm_num)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hol
    rw [h0]
    have hpos : ∀ᵐ q ∂ν, f (x + q.1 • q.2) =
        (f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ)) ^ (3 / 10 : ℝ) *
          (f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (3 : ℝ)) ^ (1 / 5 : ℝ) *
          (r q.1 ^ (-(3 / 4) : ℝ)) ^ (1 / 2 : ℝ) := by
      have hae : ∀ᵐ q ∂ν, q.1 ∈ Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with q hq
      have hr0 : r q.1 ≠ 0 := by simpa [hr] using hq.1
      have hrt : r q.1 ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      have e1 : ∀ F A B C D : ℝ≥0∞, F * A * (B * C) * D = (F * B) * (A * C * D) := by
        intros; ring
      rw [e1, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add _ _ hr0 hrt, ← ENNReal.rpow_add _ _ hr0 hrt]
      norm_num
    calc ∫⁻ q, f (x + q.1 • q.2) ∂ν ≤ _ := (lintegral_congr_ae hpos).trans_le hol
      _ ≤ _ := by
          rw [hCi]
          gcongr
          exact hBi x
  calc ∫⁻ x, (∫⁻ t, ∫⁻ w, f (x + t • w) ∂W ∂J) ^ (10 / 3 : ℝ)
      ≤ ∫⁻ x, (∫⁻ q, f (x + q.1 • q.2) ^ (2 : ℝ) * r q.1 ^ (-(3 / 4) : ℝ) ∂ν) *
          (N2 ^ (2 / 3 : ℝ) * (c * V) ^ (5 / 3 : ℝ)) := by
        refine lintegral_mono fun x => ?_
        refine (ENNReal.rpow_le_rpow (hpt x) (by norm_num)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num [mul_assoc]
    _ = c * V * N2 * (N2 ^ (2 / 3 : ℝ) * (c * V) ^ (5 / 3 : ℝ)) := by
        rw [lintegral_mul_const _ hA.lintegral_prod_right', hAi]
    _ = (c * V) * (c * V) ^ (5 / 3 : ℝ) * N2 ^ (5 / 3 : ℝ) := by
        have : N2 ^ (5 / 3 : ℝ) = N2 * N2 ^ (2 / 3 : ℝ) := by
          conv_rhs => rw [← ENNReal.rpow_one N2]
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [this]; ring

/-- A Sobolev witness has a measurable representative. -/
private theorem pe_meas_witness {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    (hu : IsSobolevWitness 1 2 Ω u D) :
    ∃ u' D', IsSobolevWitness 1 2 Ω u' D' ∧ Measurable u' ∧
      (∀ i : Fin 3, Measurable (D' (Pi.single i 1))) ∧ u =ᵐ[OM Ω] u' ∧
      ∀ i : Fin 3, D (Pi.single i 1) =ᵐ[OM Ω] D' (Pi.single i 1) := by
  classical
  have h1 : ∀ i : Fin 3, ∑ j : Fin 3, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => by simp
  set D' : (Fin 3 → ℕ) → E 3 → ℝ := fun α =>
    if h : ∑ j, α j ≤ 1 then (hu.2 α h).1.aestronglyMeasurable.mk (D α) else D α with hD'
  have hDe : ∀ α, ∑ j, α j ≤ 1 → D α =ᵐ[OM Ω] D' α := fun α h => by
    simp only [hD', h, dite_eq_left]
    exact (hu.2 α h).1.aestronglyMeasurable.ae_eq_mk
  have hue := hu.1.aestronglyMeasurable.ae_eq_mk
  refine ⟨hu.1.aestronglyMeasurable.mk u, D', ⟨hu.1.ae_eq hue, fun α hα =>
    ⟨(hu.2 α hα).1.ae_eq (hDe α hα), ?_⟩⟩,
    hu.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable, fun i => ?_, hue,
    fun i => hDe _ (h1 i)⟩
  · obtain ⟨a1, a2, a3⟩ := (hu.2 α hα).2
    refine ⟨a1.congr hu.1.aestronglyMeasurable.ae_eq_mk, a2.congr (hDe α hα), fun ψ hψ => ?_⟩
    have b1 := integral_congr_ae (hu.1.aestronglyMeasurable.ae_eq_mk.mul
      (ae_eq_refl (mixedDeriv α ψ)))
    have b2 := integral_congr_ae ((hDe α hα).mul (ae_eq_refl ψ))
    exact b1.symm.trans ((a3 ψ hψ).trans (congrArg _ b2))
  · simp only [hD', h1 i, dite_eq_left]
    exact (hu.2 _ (h1 i)).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable

/-- The witness norm dominates the function and its first derivatives. -/
private theorem pe_norm_le (hΩ : IsOpen Ω) {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    (hu : IsSobolevWitness 1 2 Ω u D) :
    eLpNorm u 2 (OM Ω) ≤ witnessSobolevNorm 1 2 Ω D ∧
      ∀ i : Fin 3, eLpNorm (D (Pi.single i 1)) 2 (OM Ω) ≤ witnessSobolevNorm 1 2 Ω D := by
  have hmem : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 → α ∈ multiIndices 3 1 := fun α h => by
    simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun j => Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h), h⟩
  have hle : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 →
      eLpNorm (D α) 2 (OM Ω) ≤ witnessSobolevNorm 1 2 Ω D := fun α h =>
    Finset.single_le_sum (f := fun α => eLpNorm (D α) 2 (OM Ω)) (fun _ _ => zero_le)
      (hmem α h)
  have h0 := (hu.2 0 (by simp)).2
  refine ⟨?_, fun i => hle _ (by simp)⟩
  rw [eLpNorm_congr_ae (weakDeriv_unique hΩ
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self h0.1) h0)]
  exact hle 0 (by simp)

/-- The local estimate in one chart of the cone cover. -/
private theorem pe_local (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {b a : E 3} {ρ δ : ℝ}
    (hδ : 0 < δ) (hcone : ∀ x ∈ closure Ω ∩ Metric.ball b ρ, ∀ w ∈ Metric.ball a δ,
      ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u D, IsSobolevWitness 1 2 Ω u D →
      ∫⁻ x in Ω ∩ Metric.ball b ρ, ‖u x‖ₑ ^ (10 / 3 : ℝ) ≤
        C * witnessSobolevNorm 1 2 Ω D ^ (10 / 3 : ℝ) := by
  obtain ⟨K, hK, hker⟩ := pe_kernel a δ
  set P := Ω ∩ Metric.ball b ρ with hP
  have hPo : IsOpen P := hΩ.inter Metric.isOpen_ball
  set W : Measure (E 3) := volume.restrict (Metric.ball a δ) with hW
  have hWf : IsFiniteMeasure W := ⟨by
    rw [hW, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set V : ℝ≥0∞ := W univ with hV
  have hVt : V ≠ ⊤ := measure_ne_top _ _
  have hV0 : V ≠ 0 := by
    rw [hV, hW, Measure.restrict_apply_univ]
    exact (Metric.measure_ball_pos volume a hδ).ne'
  set m : ℝ≥0∞ := (volume.restrict Ω) univ with hm
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  set R : ℝ≥0∞ := ENNReal.ofReal (‖a‖ + δ) with hR
  have hRt : R ≠ ⊤ := ENNReal.ofReal_ne_top
  set q : ℝ := 10 / 3 with hq
  have hq0 : 0 ≤ q := by norm_num [hq]
  have hq1 : 1 ≤ q := by norm_num [hq]
  have hq2 : 0 ≤ q - 1 := by norm_num [hq]
  refine ⟨V⁻¹ ^ q * (2 ^ (q - 1) * ((m ^ (1 / 2 : ℝ)) ^ q * m +
    R ^ q * (3 ^ (q - 1) * (3 * K)))), ?_, fun u₀ D₀ hu₀ => ?_⟩
  · have hVi : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
    finiteness
  obtain ⟨u, D, hu, hum, hDm, hue, hDe⟩ := pe_meas_witness hu₀
  set N := witnessSobolevNorm 1 2 Ω D₀ with hN
  have hNu : eLpNorm u 2 (OM Ω) ≤ N := by
    rw [← eLpNorm_congr_ae hue]; exact (pe_norm_le hΩ hu₀).1
  have hND : ∀ i : Fin 3, eLpNorm (D (Pi.single i 1)) 2 (OM Ω) ≤ N := fun i => by
    rw [← eLpNorm_congr_ae (hDe i)]; exact (pe_norm_le hΩ hu₀).2 i
  have hcongr : ∫⁻ x in P, ‖u₀ x‖ₑ ^ q = ∫⁻ x in P, ‖u x‖ₑ ^ q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hue] with x hx
    rw [hx]
  rw [hcongr]
  set f₀ : E 3 → ℝ≥0∞ := Ω.indicator fun x => ‖u x‖ₑ with hf₀
  set f : Fin 3 → E 3 → ℝ≥0∞ := fun i => Ω.indicator fun x => ‖D (Pi.single i 1) x‖ₑ with hf
  have hf₀m : Measurable f₀ := hum.eNorm.indicator hΩ.measurableSet
  have hfm : ∀ i, Measurable (f i) := fun i => (hDm i).eNorm.indicator hΩ.measurableSet
  set A := ∫⁻ x, f₀ x with hA
  have hAN : A ≤ m ^ (1 / 2 : ℝ) * N := by
    have h1 : A = eLpNorm u 1 (OM Ω) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hu.1.aestronglyMeasurable, hA, hf₀,
        lintegral_indicator hΩ.measurableSet]
    rw [h1, mul_comm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      hu.1.aestronglyMeasurable).trans ?_
    have h2 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by norm_num
    rw [h2]
    gcongr
  set G : Fin 3 → E 3 → ℝ≥0∞ := fun i x =>
    ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w in Metric.ball a δ, f i (x + t • w) with hG
  have hG2 : ∀ i, ∫⁻ x, G i x ^ q ≤ K * N ^ q := fun i => by
    refine (hker (f i) (hfm i)).trans ?_
    have h1 : (∫⁻ x, f i x ^ (2 : ℝ)) ^ (5 / 3 : ℝ) =
        eLpNorm (D (Pi.single i 1)) 2 (OM Ω) ^ q := by
      have h2 : ∫⁻ x, f i x ^ (2 : ℝ) = ∫⁻ x in Ω, ‖D (Pi.single i 1) x‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_indicator hΩ.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Ω <;> simp [hf, hx]
      rw [h2, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hDm i).aestronglyMeasurable, ← ENNReal.rpow_mul]
      norm_num [hq]
    rw [h1]
    gcongr
    exact hND i
  have hGm : ∀ i, Measurable (G i) := fun i => by
    have h1 : Measurable fun r : (E 3 × ℝ) × E 3 => f i (r.1.1 + r.1.2 • r.2) :=
      (hfm i).comp (by fun_prop)
    exact (h1.lintegral_prod_right').lintegral_prod_right'
  -- the pointwise estimate
  have hkey : ∀ w ∈ Metric.ball a δ, ∀ᵐ x ∂(volume.restrict P), ‖u x‖ₑ ≤
      f₀ (x + w) + R * ∑ i, ∫⁻ t in Ioc (0 : ℝ) 1, f i (x + t • w) := fun w hw => by
    have hin : ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ Ω := fun x hx t ht => by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; simpa using hx.1
      · exact hcone x ⟨subset_closure hx.1, hx.2⟩ w hw t ⟨h, ht.2⟩
    filter_upwards [translate_sub_le hΩ hb hPo inter_subset_left hin hu,
      ae_restrict_mem hPo.measurableSet] with x hx hxP
    have hx1 : x + w ∈ Ω := by simpa using hin x hxP 1 (by simp)
    have h1 : ‖u x‖ₑ ≤ ‖u (x + w)‖ₑ + ‖u (x + w) - u x‖ₑ := by
      have : u x = u (x + w) - (u (x + w) - u x) := by ring
      conv_lhs => rw [this]
      exact eNorm_sub_le
    refine h1.trans (add_le_add (by simp [hf₀, hx1]) (hx.trans ?_))
    refine mul_le_mul' ?_ (Finset.sum_le_sum fun i _ => ?_)
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mem_ball_iff_norm.1 hw
      linarith [norm_le_norm_add_norm_sub' w a]
    · rw [← restrict_Ioc_eq_restrict_Icc]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      simp [hf, hin x hxP t ⟨ht.1.le, ht.2⟩]
  have hrhs : Measurable fun r : E 3 × E 3 =>
      f₀ (r.1 + r.2) + R * ∑ i, ∫⁻ t in Ioc (0 : ℝ) 1, f i (r.1 + t • r.2) := by
    refine (hf₀m.comp (by fun_prop)).add (Measurable.const_mul
      (Finset.measurable_sum _ fun i _ => ?_) _)
    have h1 : Measurable fun r : (E 3 × E 3) × ℝ => f i (r.1.1 + r.2 • r.1.2) :=
      (hfm i).comp (by fun_prop)
    exact h1.lintegral_prod_right'
  have hswap : ∀ᵐ x ∂(volume.restrict P), ∀ᵐ w ∂W, ‖u x‖ₑ ≤
      f₀ (x + w) + R * ∑ i, ∫⁻ t in Ioc (0 : ℝ) 1, f i (x + t • w) := by
    refine (Measure.ae_ae_comm (measurableSet_le (f := fun r : E 3 × E 3 => ‖u r.1‖ₑ)
      (hum.eNorm.comp measurable_fst) hrhs)).2 ?_
    exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hkey)
  have hpt : ∀ᵐ x ∂(volume.restrict P), ‖u x‖ₑ ≤ V⁻¹ * (A + R * ∑ i, G i x) := by
    filter_upwards [hswap] with x hx
    have h1 : V * ‖u x‖ₑ ≤ A + R * ∑ i, G i x := by
      calc V * ‖u x‖ₑ = ∫⁻ _, ‖u x‖ₑ ∂W := by rw [lintegral_const, mul_comm]
        _ ≤ ∫⁻ w, (f₀ (x + w) + R * ∑ i, ∫⁻ t in Ioc (0 : ℝ) 1, f i (x + t • w)) ∂W :=
            lintegral_mono_ae hx
        _ = ∫⁻ w, f₀ (x + w) ∂W + R * ∑ i, G i x := by
            have m1 : Measurable fun w : E 3 => f₀ (x + w) := hf₀m.comp (by fun_prop)
            have m2 : ∀ i, Measurable fun r : E 3 × ℝ => f i (x + r.2 • r.1) := fun i =>
              (hfm i).comp (by fun_prop)
            have m3 : ∀ i, Measurable fun w => ∫⁻ t in Ioc (0 : ℝ) 1, f i (x + t • w) :=
              fun i => (m2 i).lintegral_prod_right'
            rw [lintegral_add_left m1, lintegral_const_mul _ (Finset.measurable_sum _
              fun i _ => m3 i), lintegral_finsetSum _ fun i _ => m3 i]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            exact lintegral_lintegral_swap (m2 i).aemeasurable
        _ ≤ A + R * ∑ i, G i x := by
            gcongr
            refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
            rw [hA, lintegral_add_left_eq_self f₀ x]
    calc ‖u x‖ₑ = V⁻¹ * (V * ‖u x‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      _ ≤ _ := by gcongr
  have hPm : (volume.restrict P) univ ≤ m := by
    rw [hm, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact measure_mono inter_subset_left
  calc ∫⁻ x in P, ‖u x‖ₑ ^ q
      ≤ ∫⁻ x in P, V⁻¹ ^ q * (2 ^ (q - 1) * (A ^ q +
          R ^ q * (3 ^ (q - 1) * ∑ i, G i x ^ q))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with x hx
        refine (ENNReal.rpow_le_rpow hx hq0).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        gcongr
        refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        gcongr
        simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => G i x) hq1
    _ = V⁻¹ ^ q * (2 ^ (q - 1) * (A ^ q * (volume.restrict P) univ +
          R ^ q * (3 ^ (q - 1) * ∑ i, ∫⁻ x in P, G i x ^ q))) := by
        have m1 : ∀ i, Measurable fun x => G i x ^ q := fun i => (hGm i).pow_const _
        have m2 : Measurable fun x => ∑ i, G i x ^ q := Finset.measurable_sum _ fun i _ => m1 i
        rw [lintegral_const_mul _ (((m2.const_mul _).const_mul _).const_add _ |>.const_mul _),
          lintegral_const_mul _ (((m2.const_mul _).const_mul _).const_add _),
          lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
          (m2.const_mul _), lintegral_const_mul _ m2, lintegral_finsetSum _ fun i _ => m1 i]
    _ ≤ V⁻¹ ^ q * (2 ^ (q - 1) * ((m ^ (1 / 2 : ℝ) * N) ^ q * m +
          R ^ q * (3 ^ (q - 1) * ∑ _i : Fin 3, K * N ^ q))) := by
        gcongr with i _
        exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hG2 i)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem exists_l103_bound (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u D, IsSobolevWitness 1 2 Ω u D →
      eLpNorm u (10 / 3) (OM Ω) ≤ C * witnessSobolevNorm 1 2 Ω D := by
  classical
  obtain ⟨I, ρ, a, δ, hcov, hI⟩ := MathlibExt.Analysis.PDE.WeakMollification.finite_cone_cover hΩ
  have hloc : ∀ b : closure Ω, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (b ∈ I → ∀ u D, IsSobolevWitness 1 2 Ω u D →
      ∫⁻ x in Ω ∩ Metric.ball (b : E 3) (ρ b), ‖u x‖ₑ ^ (10 / 3 : ℝ) ≤
        C * witnessSobolevNorm 1 2 Ω D ^ (10 / 3 : ℝ)) := fun b => by
    by_cases hbI : b ∈ I
    · obtain ⟨-, h2, h3⟩ := hI b hbI
      obtain ⟨C, hC, h⟩ := pe_local hΩ.1 hΩ.2.1 h2 h3
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨0, by simp, fun h => absurd h hbI⟩
  choose C hC hbd using hloc
  have hSt : ∑ b ∈ I, C b ≠ ⊤ := ENNReal.sum_ne_top.2 fun b _ => hC b
  refine ⟨(∑ b ∈ I, C b) ^ (3 / 10 : ℝ), by finiteness, fun u D hu => ?_⟩
  have h103 : ((10 / 3 : ℝ≥0∞)).toReal = 10 / 3 := by
    rw [ENNReal.toReal_div]; norm_num
  have hsub : Ω ⊆ ⋃ b : I, Ω ∩ Metric.ball (b.1 : E 3) (ρ b.1) := fun x hx => by
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
    exact mem_iUnion.2 ⟨⟨b, hb⟩, hx, hxb⟩
  have hint : ∫⁻ x in Ω, ‖u x‖ₑ ^ (10 / 3 : ℝ) ≤
      (∑ b ∈ I, C b) * witnessSobolevNorm 1 2 Ω D ^ (10 / 3 : ℝ) := by
    calc ∫⁻ x in Ω, ‖u x‖ₑ ^ (10 / 3 : ℝ)
        ≤ ∫⁻ x in ⋃ b : I, Ω ∩ Metric.ball (b.1 : E 3) (ρ b.1), ‖u x‖ₑ ^ (10 / 3 : ℝ) :=
          lintegral_mono_set hsub
      _ ≤ ∑ b ∈ I, ∫⁻ x in Ω ∩ Metric.ball (b : E 3) (ρ b), ‖u x‖ₑ ^ (10 / 3 : ℝ) := by
          refine (lintegral_iUnion_le _ _).trans_eq ?_
          rw [tsum_fintype]
          exact Finset.sum_coe_sort I fun b =>
            ∫⁻ x in Ω ∩ Metric.ball (b : E 3) (ρ b), ‖u x‖ₑ ^ (10 / 3 : ℝ)
      _ ≤ _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun b hb => hbd b hb u D hu
  have hne : (10 / 3 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hn0 : (10 / 3 : ℝ≥0∞) ≠ 0 := by
    intro h; rw [h] at h103; norm_num at h103
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hn0 hne hu.1.aestronglyMeasurable, h103]
  refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num
end PartE1

/-! ### Strong convergence from weak convergence of the slices -/
section PartE2
variable {Ω : Set (E 3)}

private theorem ps_eLpNorm_sq {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [ENorm Y] {ν : Measure X} {f : X → Y} (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (f := f) (p := 2) (by norm_num) hf
  simpa using h

private theorem ps_lintegral_sq_le {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [ENorm Y] {ν : Measure X} (f : X → Y) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≤ eLpNorm f 2 ν ^ 2 := by
  by_cases hf : AEStronglyMeasurable f ν
  · exact (ps_eLpNorm_sq hf).ge
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]

/-- Cauchy–Schwarz against the constant function. -/
private theorem ps_sq_lintegral_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ ν univ * ∫⁻ x, f x ^ 2 ∂ν := by
  have hpq : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, ENNReal.rpow_ofNat, one_pow, one_mul] at h
  calc (∫⁻ x, f x ∂ν) ^ 2 ≤
        ((∫⁻ x, f x ^ 2 ∂ν) ^ (1 / 2 : ℝ) * ν univ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num [mul_comm]

private theorem ps_single_mem (i : Fin 3) : (Pi.single i 1 : Fin 3 → ℕ) ∈ multiIndices 3 1 := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun j => ?_, by simp⟩
  rcases eq_or_ne j i with h | h
  · simp [h]
  · simp [h]

private theorem ps_deriv_le (D : (Fin 3 → ℕ) → E 3 → ℝ) (i : Fin 3) :
    eLpNorm (D (Pi.single i 1)) 2 (OM Ω) ≤ witnessSobolevNorm 1 2 Ω D :=
  Finset.single_le_sum (f := fun α => eLpNorm (D α) 2 (volume.restrict Ω))
    (fun _ _ => zero_le) (ps_single_mem i)

/-- The `L²` size of a difference along a segment inside `Ω`. -/
private theorem ps_shift (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {P : Set (E 3)}
    (hP : IsOpen P) (hPΩ : P ⊆ Ω) {h : E 3}
    (hh : ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (hu : IsSobolevWitness 1 2 Ω u D)
    (hD : ∀ α, Measurable (D α)) :
    ∫⁻ x in P, ‖u (x + h) - u x‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 * (9 * witnessSobolevNorm 1 2 Ω D ^ 2) := by
  have hae := translate_sub_le hΩ hb hP hPΩ hh hu
  have hjm : ∀ i : Fin 3, Measurable
      (Function.uncurry fun (x : E 3) (t : ℝ) => ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2) :=
    fun i => (((hD _).comp (by fun_prop)).eNorm).pow_const 2
  have hbound : ∀ i : Fin 3, ∫⁻ x in P, ∫⁻ t in Icc (0 : ℝ) 1,
      ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2 ≤ witnessSobolevNorm 1 2 Ω D ^ 2 := by
    intro i
    rw [lintegral_lintegral_swap (hjm i).aemeasurable]
    calc ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x in P, ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, witnessSobolevNorm 1 2 Ω D ^ 2 := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          calc ∫⁻ x in P, ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2
              ≤ ∫⁻ x, Ω.indicator (fun y => ‖D (Pi.single i 1) y‖ₑ ^ 2) (x + t • h) := by
                rw [← lintegral_indicator hP.measurableSet]
                refine lintegral_mono fun x => ?_
                by_cases hx : x ∈ P
                · simp [hx, hh x hx t ht]
                · simp [hx]
            _ = ∫⁻ x in Ω, ‖D (Pi.single i 1) x‖ₑ ^ 2 := by
                rw [lintegral_add_right_eq_self
                  (Ω.indicator fun y => ‖D (Pi.single i 1) y‖ₑ ^ 2) (t • h),
                  lintegral_indicator hΩ.measurableSet]
            _ ≤ eLpNorm (D (Pi.single i 1)) 2 (OM Ω) ^ 2 := ps_lintegral_sq_le _
            _ ≤ _ := by gcongr; exact ps_deriv_le D i
      _ = _ := by simp
  have hinner : ∀ (x : E 3) (i : Fin 3), Measurable
      fun t : ℝ => ‖D (Pi.single i 1) (x + t • h)‖ₑ :=
    fun x i => ((hD _).comp (by fun_prop)).eNorm
  calc ∫⁻ x in P, ‖u (x + h) - u x‖ₑ ^ 2
      ≤ ∫⁻ x in P, ‖h‖ₑ ^ 2 * (3 * ∑ i : Fin 3, ∫⁻ t in Icc (0 : ℝ) 1,
          ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        calc ‖u (x + h) - u x‖ₑ ^ 2 ≤ (‖h‖ₑ * ∑ i : Fin 3, ∫⁻ t in Icc (0 : ℝ) 1,
              ‖D (Pi.single i 1) (x + t • h)‖ₑ) ^ 2 := by gcongr
          _ = ‖h‖ₑ ^ 2 * (∑ i : Fin 3, ∫⁻ t in Icc (0 : ℝ) 1,
              ‖D (Pi.single i 1) (x + t • h)‖ₑ) ^ 2 := mul_pow _ _ _
          _ ≤ _ := by
            gcongr
            have h1 := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
              (f := fun i : Fin 3 => ∫⁻ t in Icc (0 : ℝ) 1, ‖D (Pi.single i 1) (x + t • h)‖ₑ)
              (p := 2) (by norm_num)
            have h2 : (2 : ℝ) - 1 = 1 := by norm_num
            simp only [ENNReal.rpow_ofNat, h2, ENNReal.rpow_one, Finset.card_univ,
              Fintype.card_fin, Nat.cast_ofNat] at h1
            refine h1.trans ?_
            gcongr with i
            have h3 := ps_sq_lintegral_le (ν := volume.restrict (Icc (0 : ℝ) 1))
              (hinner x i).aemeasurable
            simpa using h3
    _ = ‖h‖ₑ ^ 2 * (3 * ∑ i : Fin 3, ∫⁻ x in P, ∫⁻ t in Icc (0 : ℝ) 1,
          ‖D (Pi.single i 1) (x + t • h)‖ₑ ^ 2) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
          lintegral_finsetSum]
        exact fun i _ => (hjm i).lintegral_prod_right'
    _ ≤ ‖h‖ₑ ^ 2 * (3 * ∑ i : Fin 3, witnessSobolevNorm 1 2 Ω D ^ 2) := by
        gcongr with i
        exact hbound i
    _ = _ := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ← mul_assoc]
        norm_num

/-- The average of `u` over the ball of radius `r` centred at `x + c`. -/
private noncomputable def ps_avg (Ω : Set (E 3)) (c : E 3) (r : ℝ) (u : E 3 → ℝ) (x : E 3) : ℝ :=
  ∫ y in Ω, u y * (Metric.ball (x + c) r).indicator
    (fun _ => (volume (Metric.ball c r)).toReal⁻¹) y

private theorem ps_vol_ne {c : E 3} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) ≠ 0 ∧ volume (Metric.ball c r) ≠ ⊤ :=
  ⟨(Metric.measure_ball_pos volume c hr).ne', measure_ball_lt_top.ne⟩

/-- Jensen's inequality for the deviation from the average. -/
private theorem ps_sub_avg (hΩ : MeasurableSet Ω) {c x : E 3} {r : ℝ} (hr : 0 < r)
    {u : E 3 → ℝ} (hu : IntegrableOn u Ω) (hum : Measurable u)
    (hx : ∀ h ∈ Metric.ball c r, x + h ∈ Ω) :
    ‖u x - ps_avg Ω c r u x‖ₑ ^ 2 ≤ (volume (Metric.ball c r))⁻¹ *
      ∫⁻ h in Metric.ball c r, ‖u (x + h) - u x‖ₑ ^ 2 := by
  obtain ⟨hv0, hvt⟩ := ps_vol_ne (c := c) hr
  set V := volume (Metric.ball c r) with hV
  have hmem : ∀ h, x + h ∈ Metric.ball (x + c) r ↔ h ∈ Metric.ball c r := by
    intro h
    simp [Metric.mem_ball]
  have hsub : Metric.ball (x + c) r ⊆ Ω := by
    intro y hy
    have h1 := hx (y - x) ((hmem _).1 (by simpa using hy))
    simpa using h1
  have hint : IntegrableOn (fun h => u (x + h)) (Metric.ball c r) := by
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    have h1 := (hu.mono_set hsub).integrable_indicator Metric.isOpen_ball.measurableSet
    refine (h1.comp_add_left x).congr (ae_of_all _ fun h => ?_)
    by_cases hh : h ∈ Metric.ball c r
    · simp only [indicator_of_mem hh, indicator_of_mem ((hmem h).2 hh)]
    · simp only [indicator_of_notMem hh, indicator_of_notMem (fun h' => hh ((hmem h).1 h'))]
  have havg : ps_avg Ω c r u x = V.toReal⁻¹ * ∫ h in Metric.ball c r, u (x + h) := by
    rw [ps_avg, ← integral_const_mul, ← integral_indicator hΩ,
      ← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_add_left_eq_self _ x]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    by_cases hh : h ∈ Metric.ball c r
    · simp only [indicator_of_mem hh, indicator_of_mem ((hmem h).2 hh), indicator_of_mem (hx h hh)]
      rw [mul_comm]
    · have h0 : x + h ∉ Metric.ball (x + c) r := fun h' => hh ((hmem h).1 h')
      by_cases h1 : x + h ∈ Ω
      · simp only [indicator_of_notMem hh, indicator_of_mem h1, indicator_of_notMem h0, mul_zero]
      · simp only [indicator_of_notMem hh, indicator_of_notMem h1]
  have hconst : u x = V.toReal⁻¹ * ∫ _ in Metric.ball c r, u x := by
    have hvr : V.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hv0, hvt⟩
    rw [setIntegral_const, measureReal_def, ← hV, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvr,
      one_mul]
  have heq : u x - ps_avg Ω c r u x =
      V.toReal⁻¹ * ∫ h in Metric.ball c r, (u x - u (x + h)) := by
    rw [integral_sub (integrableOn_const hvt) hint, mul_sub, ← hconst, ← havg]
  have hle : ‖u x - ps_avg Ω c r u x‖ₑ ≤
      V⁻¹ * ∫⁻ h in Metric.ball c r, ‖u (x + h) - u x‖ₑ := by
    rw [heq, eNorm_mul]
    have h1 : ‖V.toReal⁻¹‖ₑ = V⁻¹ := by
      rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos hv0 hvt), ENNReal.ofReal_toReal hvt]
    rw [h1]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun h => ?_
    rw [← eNorm_neg, neg_sub]
  calc ‖u x - ps_avg Ω c r u x‖ₑ ^ 2
      ≤ (V⁻¹ * ∫⁻ h in Metric.ball c r, ‖u (x + h) - u x‖ₑ) ^ 2 := by gcongr
    _ = V⁻¹ ^ 2 * (∫⁻ h in Metric.ball c r, ‖u (x + h) - u x‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ V⁻¹ ^ 2 * (V * ∫⁻ h in Metric.ball c r, ‖u (x + h) - u x‖ₑ ^ 2) := by
        gcongr
        have h2 := ps_sq_lintegral_le (ν := volume.restrict (Metric.ball c r))
          (f := fun h => ‖u (x + h) - u x‖ₑ)
          (((hum.comp (measurable_const_add x)).sub_const _).eNorm.aemeasurable)
        simpa using h2
    _ = _ := by
        rw [← mul_assoc, sq, mul_assoc V⁻¹ V⁻¹ V, ENNReal.inv_mul_cancel hv0 hvt, mul_one]

private theorem ps_avg_congr {c x : E 3} {r : ℝ} {u u' : E 3 → ℝ} (h : u =ᵐ[OM Ω] u') :
    ps_avg Ω c r u x = ps_avg Ω c r u' x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- A witness family can be replaced by a measurable one. -/
private theorem ps_measurable_version {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    (hb : Bornology.IsBounded Ω) (hu : IsSobolevWitness 1 2 Ω u D) :
    ∃ (u' : E 3 → ℝ) (D' : (Fin 3 → ℕ) → E 3 → ℝ), Measurable u' ∧ (∀ α, Measurable (D' α)) ∧
      u =ᵐ[OM Ω] u' ∧ IsSobolevWitness 1 2 Ω u' D' ∧
      witnessSobolevNorm 1 2 Ω D' = witnessSobolevNorm 1 2 Ω D := by
  classical
  have : IsFiniteMeasure (OM Ω) := ⟨by simpa using hb.measure_lt_top⟩
  have hum := hu.1.aestronglyMeasurable
  let D' : (Fin 3 → ℕ) → E 3 → ℝ := fun α =>
    if h : AEStronglyMeasurable (D α) (OM Ω) then h.mk (D α) else 0
  have hD'm : ∀ α, Measurable (D' α) := by
    intro α
    by_cases h : AEStronglyMeasurable (D α) (OM Ω)
    · simpa only [D', h, dite_true] using h.stronglyMeasurable_mk.measurable
    · simpa only [D', h, dite_false] using measurable_zero
  have hDD : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 → D α =ᵐ[OM Ω] D' α := by
    intro α hα
    have h := (hu.2 α hα).1.aestronglyMeasurable
    simpa only [D', h, dite_true] using h.ae_eq_mk
  have huu : u =ᵐ[OM Ω] hum.mk u := hum.ae_eq_mk
  refine ⟨hum.mk u, D', hum.stronglyMeasurable_mk.measurable, hD'm, huu,
    ⟨hu.1.ae_eq huu, fun α hα => ?_⟩, ?_⟩
  · obtain ⟨hDα, hw⟩ := hu.2 α hα
    have hDα' := hDα.ae_eq (hDD α hα)
    have hint : ∀ f : E 3 → ℝ, MemLp f 2 (OM Ω) → LocallyIntegrableOn f Ω := fun f hf =>
      IntegrableOn.locallyIntegrableOn (hf.integrable (by norm_num))
    refine ⟨hDα', hint _ (hu.1.ae_eq huu), hint _ hDα', fun ψ hψ => ?_⟩
    have h1 := hw.2.2 ψ hψ
    have h2 : ∫ x in Ω, hum.mk u x * mixedDeriv α ψ x = ∫ x in Ω, u x * mixedDeriv α ψ x :=
      integral_congr_ae (huu.mono fun x hx => by simp only [hx])
    have h3 : ∫ x in Ω, D' α x * ψ x = ∫ x in Ω, D α x * ψ x :=
      integral_congr_ae ((hDD α hα).mono fun x hx => by simp only [hx])
    rw [h2, h3]
    exact h1
  · refine Finset.sum_congr rfl fun α hα => ?_
    simp only [multiIndices, Finset.mem_filter] at hα
    exact (eLpNorm_congr_ae (hDD α hα.2)).symm

/-- The `L²` distance of a Sobolev function to its averages. -/
private theorem ps_avg_estimate (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {P : Set (E 3)}
    (hP : IsOpen P) (hPΩ : P ⊆ Ω) {c : E 3} {r m : ℝ} (hr : 0 < r)
    (hh : ∀ h ∈ Metric.ball c r, ‖h‖ ≤ m ∧ ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω)
    {u : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ} (hu : IsSobolevWitness 1 2 Ω u D) :
    ∫⁻ x in P, ‖u x - ps_avg Ω c r u x‖ₑ ^ 2 ≤
      ENNReal.ofReal m ^ 2 * (9 * witnessSobolevNorm 1 2 Ω D ^ 2) := by
  obtain ⟨u', D', hum, hDm, huu, hu', hN⟩ := ps_measurable_version hb hu
  have : IsFiniteMeasure (OM Ω) := ⟨by simpa using hb.measure_lt_top⟩
  have hui : IntegrableOn u' Ω := hu'.1.integrable (by norm_num)
  obtain ⟨hv0, hvt⟩ := ps_vol_ne (c := c) hr
  set V := volume (Metric.ball c r) with hV
  have hjm : Measurable (Function.uncurry fun (x h : E 3) => ‖u' (x + h) - u' x‖ₑ ^ 2) :=
    (((hum.comp (by fun_prop)).sub (hum.comp (by fun_prop))).eNorm).pow_const 2
  rw [← hN]
  calc ∫⁻ x in P, ‖u x - ps_avg Ω c r u x‖ₑ ^ 2
      = ∫⁻ x in P, ‖u' x - ps_avg Ω c r u' x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono hPΩ le_rfl) huu] with x hx
        rw [hx, ps_avg_congr huu]
    _ ≤ ∫⁻ x in P, V⁻¹ * ∫⁻ h in Metric.ball c r, ‖u' (x + h) - u' x‖ₑ ^ 2 := by
        refine setLIntegral_mono' hP.measurableSet fun x hx => ?_
        exact ps_sub_avg hΩ.measurableSet hr hui hum fun h hhb => by
          simpa using (hh h hhb).2 x hx 1 (by simp)
    _ = V⁻¹ * ∫⁻ h in Metric.ball c r, ∫⁻ x in P, ‖u' (x + h) - u' x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hv0),
          lintegral_lintegral_swap hjm.aemeasurable]
    _ ≤ V⁻¹ * ∫⁻ _ in Metric.ball c r,
          ENNReal.ofReal m ^ 2 * (9 * witnessSobolevNorm 1 2 Ω D' ^ 2) := by
        gcongr 1
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun h hhb => ?_
        refine (ps_shift hΩ hb hP hPΩ (hh h hhb).2 hu' hDm).trans ?_
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hh h hhb).1
    _ = _ := by
        rw [setLIntegral_const, ← hV, mul_comm _ V, ← mul_assoc, ENNReal.inv_mul_cancel hv0 hvt,
          one_mul]

private theorem ps_add_sq (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
  have key : ∀ x y : ℝ≥0∞, x ≤ y → (x + y) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2) := by
    intro x y h
    calc (x + y) ^ 2 ≤ (y + y) ^ 2 := by gcongr
      _ = 4 * y ^ 2 := by rw [← two_mul, mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact le_add_self
  rcases le_total x y with h | h
  · exact key x y h
  · rw [add_comm x y, add_comm (x ^ 2)]
    exact key y x h

private theorem ps_restrict_prod (T : ℝ) (P : Set (E 3)) :
    (volume : Measure (ℝ × E 3)).restrict (Ioo 0 T ×ˢ P) = (TM T).prod (OM P) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem ps_avg_measurable {T : ℝ} {P : Set (E 3)} (c : E 3) (r : ℝ)
    {u : ℝ → E 3 → ℝ} (hu : AEStronglyMeasurable (Function.uncurry u) (QM Ω T)) :
    AEStronglyMeasurable (fun z : ℝ × E 3 => ps_avg Ω c r (u z.1) z.2)
      ((TM T).prod (OM P)) := by
  rw [QM, ps_restrict_prod] at hu
  have hq : QuasiMeasurePreserving (Prod.map Prod.fst id : (ℝ × E 3) × E 3 → ℝ × E 3)
      (((TM T).prod (OM P)).prod (OM Ω)) ((TM T).prod (OM Ω)) :=
    Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id _)
  have h1 := hu.comp_quasiMeasurePreserving hq
  have h2 : Measurable fun w : (ℝ × E 3) × E 3 => (Metric.ball (w.1.2 + c) r).indicator
      (fun _ => (volume (Metric.ball c r)).toReal⁻¹) w.2 := by
    have hs : MeasurableSet {w : (ℝ × E 3) × E 3 | dist w.2 (w.1.2 + c) < r} :=
      measurableSet_lt (by fun_prop) measurable_const
    exact (measurable_const.indicator hs :
      Measurable ({w : (ℝ × E 3) × E 3 | dist w.2 (w.1.2 + c) < r}.indicator
        fun _ => (volume (Metric.ball c r)).toReal⁻¹))
  exact (h1.mul h2.aestronglyMeasurable).integral_prod_right'

private theorem ps_avg_sq_le {c : E 3} {r : ℝ} (hr : 0 < r) {u : E 3 → ℝ} {C : ℝ≥0∞}
    (hu : eLpNorm u 2 (OM Ω) ≤ C) (hum : AEStronglyMeasurable u (OM Ω)) (x : E 3) :
    ‖ps_avg Ω c r u x‖ₑ ^ 2 ≤
      (volume (Metric.ball c r))⁻¹ ^ 2 * (volume Ω * C ^ 2) := by
  obtain ⟨hv0, hvt⟩ := ps_vol_ne (c := c) hr
  have h1 : ‖ps_avg Ω c r u x‖ₑ ≤ (volume (Metric.ball c r))⁻¹ * ∫⁻ y in Ω, ‖u y‖ₑ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hv0)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [eNorm_mul, mul_comm]
    gcongr
    refine (eNorm_indicator_le_eNorm_self _ _).trans (le_of_eq ?_)
    rw [Real.eNorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos hv0 hvt), ENNReal.ofReal_toReal hvt]
  calc ‖ps_avg Ω c r u x‖ₑ ^ 2
      ≤ ((volume (Metric.ball c r))⁻¹ * ∫⁻ y in Ω, ‖u y‖ₑ) ^ 2 := by gcongr
    _ = (volume (Metric.ball c r))⁻¹ ^ 2 * (∫⁻ y in Ω, ‖u y‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ (volume (Metric.ball c r))⁻¹ ^ 2 * (volume Ω * ∫⁻ y in Ω, ‖u y‖ₑ ^ 2) := by
        gcongr
        simpa using ps_sq_lintegral_le (ν := OM Ω) hum.eNorm
    _ ≤ _ := by
        gcongr
        exact (ps_lintegral_sq_le u).trans (by gcongr)

/-- The averages converge strongly. -/
private theorem ps_avg_tendsto (hb : Bornology.IsBounded Ω) {T : ℝ} {P : Set (E 3)}
    (hPb : Bornology.IsBounded P)
    {c : E 3} {r : ℝ} (hr : 0 < r) {us : ℕ → ℝ → E 3 → ℝ} {u : ℝ → E 3 → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hus : ∀ n, AEStronglyMeasurable (Function.uncurry (us n)) (QM Ω T))
    (hslice : ∀ n, ∀ᵐ t ∂(TM T), AEStronglyMeasurable (us n t) (OM Ω))
    (hu : AEStronglyMeasurable (Function.uncurry u) (QM Ω T))
    (hinf : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (us n t) 2 (OM Ω) ≤ C)
    (hw : ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun n => ∫ x in Ω, us n t x * f x) atTop (𝓝 (∫ x in Ω, u t x * f x))) :
    Tendsto (fun n => ∫⁻ z, ‖ps_avg Ω c r (us n z.1) z.2 - ps_avg Ω c r (u z.1) z.2‖ₑ ^ 2
      ∂((TM T).prod (OM P))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (OM Ω) := ⟨by simpa using hb.measure_lt_top⟩
  have : IsFiniteMeasure (OM P) := ⟨by simpa using hPb.measure_lt_top⟩
  have hTt : (TM T) univ < ⊤ := by simp
  have : IsFiniteMeasure (TM T) := ⟨hTt⟩
  obtain ⟨hv0, hvt⟩ := ps_vol_ne (c := c) hr
  set B : ℝ≥0∞ := (volume (Metric.ball c r))⁻¹ ^ 2 * (volume Ω * C ^ 2) with hB
  have hBt : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hv0))
      (ENNReal.mul_ne_top hb.measure_lt_top.ne (ENNReal.pow_ne_top hC))
  have hlim : ∀ᵐ t ∂(TM T), ∀ x, Tendsto (fun n => ps_avg Ω c r (us n t) x) atTop
      (𝓝 (ps_avg Ω c r (u t) x)) := by
    filter_upwards [hw] with t ht x
    refine ht _ ?_
    exact MemLp.indicator (Metric.isOpen_ball.measurableSet.nullMeasurableSet) (memLp_const _)
  have hbdn : ∀ᵐ t ∂(TM T), ∀ n x, ‖ps_avg Ω c r (us n t) x‖ₑ ^ 2 ≤ B := by
    filter_upwards [ae_all_iff.2 hinf, ae_all_iff.2 hslice] with t ht hs n x
    exact ps_avg_sq_le hr (ht n) (hs n) x
  have hbd : ∀ᵐ t ∂(TM T), ∀ n x,
      ‖ps_avg Ω c r (us n t) x - ps_avg Ω c r (u t) x‖ₑ ^ 2 ≤ 4 * (B + B) := by
    filter_upwards [hlim, hbdn] with t h1 h2 n x
    have h3 : ‖ps_avg Ω c r (u t) x‖ₑ ^ 2 ≤ B := by
      have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp (h1 x))
      exact le_of_tendsto' h4 fun n => h2 n x
    calc _ ≤ (‖ps_avg Ω c r (us n t) x‖ₑ + ‖ps_avg Ω c r (u t) x‖ₑ) ^ 2 := by
          gcongr
          exact eNorm_sub_le
      _ ≤ 4 * (‖ps_avg Ω c r (us n t) x‖ₑ ^ 2 + ‖ps_avg Ω c r (u t) x‖ₑ ^ 2) := ps_add_sq _ _
      _ ≤ _ := by gcongr; exact h2 n x
  have hfst := Measure.quasiMeasurePreserving_fst (μ := TM T) (ν := OM P)
  have h := tendsto_lintegral_of_dominated_convergence' (μ := (TM T).prod (OM P))
    (F := fun n z => ‖ps_avg Ω c r (us n z.1) z.2 - ps_avg Ω c r (u z.1) z.2‖ₑ ^ 2)
    (f := fun _ => 0) (fun _ => 4 * (B + B))
    (fun n => ((ps_avg_measurable c r (hus n)).sub (ps_avg_measurable c r hu)).eNorm.pow_const 2)
    (fun n => by
      filter_upwards [hfst.ae hbd] with z hz
      exact hz n z.2)
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _))
    (by
      filter_upwards [hfst.ae hlim] with z hz
      have h1 : Tendsto (fun n => ps_avg Ω c r (us n z.1) z.2 - ps_avg Ω c r (u z.1) z.2)
          atTop (𝓝 0) := by
        simpa using (hz z.2).sub_const (ps_avg Ω c r (u z.1) z.2)
      have h2 := ((ENNReal.continuous_pow 2).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp h1)
      simpa [Function.comp_def] using h2)
  simpa using h

/-- The space-time `L²` distance to the averages. -/
private theorem ps_bochner_estimate (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T : ℝ}
    {P : Set (E 3)} (hP : IsOpen P) (hPΩ : P ⊆ Ω) {c : E 3} {r m : ℝ} (hr : 0 < r)
    (hh : ∀ h ∈ Metric.ball c r, ‖h‖ ≤ m ∧ ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω)
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (hu : IsBochnerSobolev 1 2 2 Ω T u D)
    {C : ℝ≥0∞} (hbd : bochnerSobolevNorm 1 2 2 Ω T D ≤ C) :
    ∫⁻ z, ‖u z.1 z.2 - ps_avg Ω c r (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)) ≤
      ENNReal.ofReal m ^ 2 * (9 * C ^ 2) := by
  have hm1 : AEStronglyMeasurable (fun z : ℝ × E 3 => u z.1 z.2) ((TM T).prod (OM P)) := by
    rw [← ps_restrict_prod]
    exact hu.1.mono_measure (Measure.restrict_mono (prod_mono le_rfl hPΩ) le_rfl)
  have hm2 : AEMeasurable (fun z : ℝ × E 3 => ‖u z.1 z.2 - ps_avg Ω c r (u z.1) z.2‖ₑ ^ 2)
      ((TM T).prod (OM P)) := (hm1.sub (ps_avg_measurable c r hu.1)).eNorm.pow_const 2
  rw [lintegral_prod _ hm2]
  calc ∫⁻ t in Ioo 0 T, ∫⁻ x in P, ‖u t x - ps_avg Ω c r (u t) x‖ₑ ^ 2
      ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal m ^ 2 *
          (9 * witnessSobolevNorm 1 2 Ω (fun α => D α t) ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu.2.2.1] with t ht
        exact ps_avg_estimate hΩ hb hP hPΩ hr hh ht
    _ = ENNReal.ofReal m ^ 2 *
          (9 * ∫⁻ t in Ioo 0 T, witnessSobolevNorm 1 2 Ω (fun α => D α t) ^ 2) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
    _ ≤ _ := by
        gcongr
        refine le_trans ?_ (pow_le_pow_left₀ zero_le hbd 2)
        exact ps_lintegral_sq_le (ν := TM T) fun t => witnessSobolevNorm 1 2 Ω fun α => D α t

/-- Strong convergence on a piece with a common cone of inward displacements. -/
private theorem ps_piece (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {T : ℝ} {P : Set (E 3)}
    (hP : IsOpen P) (hPΩ : P ⊆ Ω) {a : E 3} {δ : ℝ} (hδ : 0 < δ)
    (hcone : ∀ x ∈ P, ∀ w ∈ Metric.ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ Ω)
    {us : ℕ → ℝ → E 3 → ℝ} {Ds : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsBochnerSobolev 1 2 2 Ω T (us n) (Ds n))
    (hbd : ∀ n, bochnerSobolevNorm 1 2 2 Ω T (Ds n) ≤ C)
    (hinf : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (us n t) 2 (OM Ω) ≤ C)
    (hu : IsBochnerSobolev 1 2 2 Ω T u D)
    (hw : ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun n => ∫ x in Ω, us n t x * f x) atTop (𝓝 (∫ x in Ω, u t x * f x))) :
    Tendsto (fun n => ∫⁻ z, ‖us n z.1 z.2 - u z.1 z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set Cu : ℝ≥0∞ := bochnerSobolevNorm 1 2 2 Ω T D with hCu
  have hCut : Cu ≠ ⊤ := hu.2.2.2.ne
  set Q : ℝ≥0∞ := 16 * (9 * C ^ 2 + 9 * Cu ^ 2) with hQ
  have hQt : Q ≠ ⊤ := by finiteness
  set L : ℝ := ‖a‖ + δ with hL
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hcont : Tendsto (fun s : ℝ => Q * ENNReal.ofReal (s * L) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => Q * ENNReal.ofReal (s * L) ^ 2 :=
      (ENNReal.continuous_const_mul hQt).comp ((ENNReal.continuous_pow 2).comp
        (ENNReal.continuous_ofReal.comp (by fun_prop)))
    have h2 := h1.tendsto 0
    simp only [zero_mul, ENNReal.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨hsε, hs1⟩, hs0⟩ := (((ENNReal.tendsto_nhds_zero.1 hcont _ hε2).and
    (nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ)))).and self_mem_nhdsWithin).exists
  replace hs0 : 0 < s := hs0
  replace hs1 : s ≤ 1 := hs1
  have hr : 0 < s * δ := mul_pos hs0 hδ
  have hh : ∀ h ∈ Metric.ball (s • a) (s * δ), ‖h‖ ≤ s * L ∧
      ∀ x ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω := by
    intro h hhb
    have hw' : s⁻¹ • h ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm] at hhb ⊢
      have h1 : s⁻¹ • h - a = s⁻¹ • (h - s • a) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0]
      exact hhb
    have hsw : s • (s⁻¹ • h) = h := by rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
    refine ⟨?_, fun x hx t ht => ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hhb
      calc ‖h‖ = ‖(h - s • a) + s • a‖ := by rw [sub_add_cancel]
        _ ≤ ‖h - s • a‖ + ‖s • a‖ := norm_add_le _ _
        _ ≤ s * δ + s * ‖a‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]
            gcongr
        _ = s * L := by rw [hL]; ring
    · rcases ht.1.eq_or_lt with h0 | h0
      · simpa [← h0] using hPΩ hx
      · rw [← hsw, smul_smul]
        exact hcone x hx _ hw' _ ⟨mul_pos h0 hs0, (mul_le_of_le_one_left hs0.le ht.2).trans hs1⟩
  have hslice : ∀ n, ∀ᵐ t ∂(TM T), AEStronglyMeasurable (us n t) (OM Ω) := fun n =>
    (hus n).2.2.1.mono fun t ht => ht.1.aestronglyMeasurable
  have hG := ps_avg_tendsto (P := P) hb (hb.subset hPΩ) (c := s • a) hr hC (fun n => (hus n).1)
    hslice hu.1 hinf hw
  have hG' : Tendsto (fun n => 16 * ∫⁻ z, ‖ps_avg Ω (s • a) (s * δ) (us n z.1) z.2 -
      ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hG (Or.inr (by finiteness : (16 : ℝ≥0∞) ≠ ⊤))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hG' _ hε2] with n hn
  have hmeas : ∀ (f : ℝ → E 3 → ℝ), AEStronglyMeasurable (Function.uncurry f) (QM Ω T) →
      AEMeasurable (fun z : ℝ × E 3 => ‖f z.1 z.2 - ps_avg Ω (s • a) (s * δ) (f z.1) z.2‖ₑ ^ 2)
        ((TM T).prod (OM P)) := by
    intro f hf
    have hm1 : AEStronglyMeasurable (fun z : ℝ × E 3 => f z.1 z.2) ((TM T).prod (OM P)) := by
      rw [← ps_restrict_prod]
      exact hf.mono_measure (Measure.restrict_mono (prod_mono le_rfl hPΩ) le_rfl)
    exact (hm1.sub (ps_avg_measurable _ _ hf)).eNorm.pow_const 2
  have hpt : ∀ x y z w : ℝ, ‖x - y‖ₑ ^ 2 ≤
      16 * (‖x - z‖ₑ ^ 2 + (‖y - w‖ₑ ^ 2 + ‖z - w‖ₑ ^ 2)) := by
    intro x y z w
    have h1 : ‖x - y‖ₑ ≤ ‖x - z‖ₑ + (‖y - w‖ₑ + ‖z - w‖ₑ) := by
      calc ‖x - y‖ₑ = ‖(x - z) + (-(y - w) + (z - w))‖ₑ := by congr 1; ring
        _ ≤ ‖x - z‖ₑ + ‖-(y - w) + (z - w)‖ₑ := eNorm_add_le _ _
        _ ≤ ‖x - z‖ₑ + (‖-(y - w)‖ₑ + ‖z - w‖ₑ) := by gcongr; exact eNorm_add_le _ _
        _ = _ := by rw [eNorm_neg]
    calc ‖x - y‖ₑ ^ 2 ≤ (‖x - z‖ₑ + (‖y - w‖ₑ + ‖z - w‖ₑ)) ^ 2 := by gcongr
      _ ≤ 4 * (‖x - z‖ₑ ^ 2 + (‖y - w‖ₑ + ‖z - w‖ₑ) ^ 2) := ps_add_sq _ _
      _ ≤ 4 * (4 * ‖x - z‖ₑ ^ 2 + 4 * (‖y - w‖ₑ ^ 2 + ‖z - w‖ₑ ^ 2)) := by
          gcongr
          · exact le_mul_of_one_le_left zero_le (by norm_num)
          · exact ps_add_sq _ _
      _ = _ := by ring
  calc ∫⁻ z, ‖us n z.1 z.2 - u z.1 z.2‖ₑ ^ 2 ∂((TM T).prod (OM P))
      ≤ ∫⁻ z, 16 * (‖us n z.1 z.2 - ps_avg Ω (s • a) (s * δ) (us n z.1) z.2‖ₑ ^ 2 +
          (‖u z.1 z.2 - ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 +
          ‖ps_avg Ω (s • a) (s * δ) (us n z.1) z.2 -
            ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2)) ∂((TM T).prod (OM P)) :=
        lintegral_mono fun z => hpt _ _ _ _
    _ = 16 * (∫⁻ z, ‖us n z.1 z.2 - ps_avg Ω (s • a) (s * δ) (us n z.1) z.2‖ₑ ^ 2
            ∂((TM T).prod (OM P)) +
          (∫⁻ z, ‖u z.1 z.2 - ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)) +
          ∫⁻ z, ‖ps_avg Ω (s • a) (s * δ) (us n z.1) z.2 -
            ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)))) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' (hmeas _ (hus n).1),
          lintegral_add_left' (hmeas _ hu.1)]
    _ ≤ 16 * (ENNReal.ofReal (s * L) ^ 2 * (9 * C ^ 2) +
          (ENNReal.ofReal (s * L) ^ 2 * (9 * Cu ^ 2) +
          ∫⁻ z, ‖ps_avg Ω (s • a) (s * δ) (us n z.1) z.2 -
            ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)))) := by
        gcongr
        · exact ps_bochner_estimate hΩ hb hP hPΩ hr hh (hus n) (hbd n)
        · exact ps_bochner_estimate hΩ hb hP hPΩ hr hh hu le_rfl
    _ = Q * ENNReal.ofReal (s * L) ^ 2 + 16 * ∫⁻ z, ‖ps_avg Ω (s • a) (s * δ) (us n z.1) z.2 -
            ps_avg Ω (s • a) (s * δ) (u z.1) z.2‖ₑ ^ 2 ∂((TM T).prod (OM P)) := by
        rw [hQ]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hsε hn
    _ = ε := ENNReal.add_halves ε

private theorem strong_of_weak (hΩ : IsBoundedLipschitzDomain Ω) {T : ℝ}
    {us : ℕ → ℝ → E 3 → ℝ} {Ds : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsBochnerSobolev 1 2 2 Ω T (us n) (Ds n))
    (hbd : ∀ n, bochnerSobolevNorm 1 2 2 Ω T (Ds n) ≤ C)
    (hinf : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (us n t) 2 (OM Ω) ≤ C)
    (hu : IsBochnerSobolev 1 2 2 Ω T u D)
    (hw : ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun n => ∫ x in Ω, us n t x * f x) atTop (𝓝 (∫ x in Ω, u t x * f x))) :
    Tendsto (fun n => eLpNorm (Function.uncurry (us n) - Function.uncurry u) 2 (QM Ω T))
      atTop (𝓝 0) := by
  obtain ⟨I, ρ, a, δ, hcov, hI⟩ := MathlibExt.Analysis.PDE.WeakMollification.finite_cone_cover hΩ
  have hpiece : ∀ b ∈ I, Tendsto (fun n => ∫⁻ z in Ioo 0 T ×ˢ (Ω ∩ Metric.ball (b : E 3) (ρ b)),
      ‖us n z.1 z.2 - u z.1 z.2‖ₑ ^ 2) atTop (𝓝 0) := by
    intro b hbI
    simp_rw [ps_restrict_prod]
    exact ps_piece hΩ.1 hΩ.2.1 (hΩ.1.inter Metric.isOpen_ball) inter_subset_left (hI b hbI).2.1
      (fun x hx => (hI b hbI).2.2 x ⟨subset_closure hx.1, hx.2⟩) hC hus hbd hinf hu hw
  have hsum : Tendsto (fun n => ∑ b ∈ I,
      ∫⁻ z in Ioo 0 T ×ˢ (Ω ∩ Metric.ball (b : E 3) (ρ b)),
        ‖us n z.1 z.2 - u z.1 z.2‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum I hpiece
  have hsq : Tendsto (fun n => eLpNorm (Function.uncurry (us n) - Function.uncurry u) 2
      (QM Ω T) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    change eLpNorm (Function.uncurry (us n) - Function.uncurry u) 2 (QM Ω T) ^ 2 ≤ _
    rw [ps_eLpNorm_sq ((hus n).1.sub hu.1)]
    have hsub : Ioo 0 T ×ˢ Ω ⊆ ⋃ b : I,
        Ioo 0 T ×ˢ (Ω ∩ Metric.ball ((b : closure Ω) : E 3) (ρ b)) := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
      exact mem_iUnion.2 ⟨⟨b, hb⟩, ht, hx, hxb⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    rw [tsum_fintype, ← Finset.sum_coe_sort I]
    rfl
  have h := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hsq
  have h0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  rw [h0] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
end PartE2

/-! ### Bochner classes of weak limits, weak time derivatives -/
section PartF1
variable {Ω : Set (E 3)} {T : ℝ}

private theorem pf_QM (Ω : Set (E 3)) (T : ℝ) : QM Ω T = (TM T).prod (OM Ω) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem pf_finite (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (OM Ω) :=
  isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne

private theorem pf_integral {f : ℝ × E 3 → ℝ} (hf : Integrable f (QM Ω T)) :
    ∫ z, f z ∂(QM Ω T) = ∫ t, ∫ x, f (t, x) ∂(OM Ω) ∂(TM T) := by
  rw [pf_QM] at hf ⊢
  exact integral_prod f hf

private theorem pf_int_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {f h : X → ℝ}
    (hf : Integrable f ν) (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) :
    Integrable (fun x => f x * h x) ν :=
  hf.mul_bdd (c := B) hh.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hB x)

private theorem pf_int_slice {f h : ℝ × E 3 → ℝ} (hb : Bornology.IsBounded Ω)
    (hf : Integrable f (QM Ω T)) (hh : Measurable h) {B : ℝ} (hB : ∀ z, |h z| ≤ B) :
    Integrable (fun t => ∫ x, f (t, x) * h (t, x) ∂(OM Ω)) (TM T) := by
  have := pf_finite hb
  have h1 := pf_int_mul hf hh hB
  rw [pf_QM] at h1
  exact h1.integral_prod_left

private theorem pf_wTend_slice (hb : Bornology.IsBounded Ω) {f : ℕ → ℝ × E 3 → ℝ}
    {g h : ℝ × E 3 → ℝ} (hf : ∀ n, Integrable (f n) (QM Ω T)) (hg : Integrable g (QM Ω T))
    (hw : WTend (QM Ω T) f g) (hh : Measurable h) {B : ℝ} (hB : ∀ z, |h z| ≤ B) :
    WTend (TM T) (fun n t => ∫ x, f n (t, x) * h (t, x) ∂(OM Ω))
      (fun t => ∫ x, g (t, x) * h (t, x) ∂(OM Ω)) := by
  have := pf_finite hb
  rintro θ hθ ⟨A, hA⟩
  have hm : Measurable fun z : ℝ × E 3 => h z * θ z.1 := hh.mul (hθ.comp measurable_fst)
  have hbd : ∀ z : ℝ × E 3, |h z * θ z.1| ≤ B * A := fun z => by
    rw [abs_mul]
    exact mul_le_mul (hB z) (hA _) (abs_nonneg _) ((abs_nonneg _).trans (hB z))
  have key : ∀ F : ℝ × E 3 → ℝ, Integrable F (QM Ω T) →
      ∫ z, F z * (h z * θ z.1) ∂(QM Ω T) =
        ∫ t, (∫ x, F (t, x) * h (t, x) ∂(OM Ω)) * θ t ∂(TM T) := fun F hF => by
    rw [pf_integral (pf_int_mul hF hm hbd)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [← mul_assoc]
    rw [integral_mul_const]
  have := hw _ hm ⟨_, hbd⟩
  simp only [key _ hg, key _ (hf _)] at this
  exact this

private theorem pf_slice_meas {f : ℝ → E 3 → ℝ} (hb : Bornology.IsBounded Ω)
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    ∀ᵐ t ∂(TM T), AEStronglyMeasurable (f t) (OM Ω) := by
  have := pf_finite hb
  rw [pf_QM] at hf
  exact hf.prodMk_left

private theorem pf_slice_norm {f : ℝ → E 3 → ℝ} (hb : Bornology.IsBounded Ω)
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    AEMeasurable (fun t => eLpNorm (f t) 2 (OM Ω)) (TM T) := by
  have := pf_finite hb
  have hs := pf_slice_meas hb hf
  rw [pf_QM] at hf
  have h1 : AEMeasurable (fun t => (∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(OM Ω)) ^
      (1 / (2 : ℝ≥0∞).toReal)) (TM T) :=
    (AEMeasurable.lintegral_prod_right'
      (f := fun z : ℝ × E 3 => ‖Function.uncurry f z‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (hf.eNorm.pow_const _)).pow_const _
  refine h1.congr ?_
  filter_upwards [hs] with t ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ht]

private theorem pf_L2_slices {f : ℝ → E 3 → ℝ} (hb : Bornology.IsBounded Ω)
    (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) :
    (∀ᵐ t ∂(TM T), MemLp (f t) 2 (OM Ω)) ∧
      eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 1 (TM T) < ⊤ := by
  have := pf_finite hb
  have hm := hf.aestronglyMeasurable
  have hN := pf_slice_norm hb hm
  have h2 : ∫⁻ t, eLpNorm (f t) 2 (OM Ω) ^ (2 : ℝ) ∂(TM T) < ⊤ := by
    have h : eLpNorm (Function.uncurry f) 2 (QM Ω T) < ⊤ := hf
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hm,
      pf_QM, lintegral_prod _ (by
        have := hm
        rw [pf_QM] at this
        exact this.eNorm.pow_const _)] at h
    refine lt_of_le_of_lt (le_of_eq ?_) h
    refine lintegral_congr_ae ?_
    filter_upwards [pf_slice_meas hb hm] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ht,
      ← ENNReal.rpow_mul]
    simp
  have hN2 : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 2 (TM T) < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hN.aestronglyMeasurable]
    simpa using h2
  constructor
  · filter_upwards [ae_lt_top' (hN.pow_const _) h2.ne] with t h
    by_contra h'
    rw [memLp_iff, not_lt_top_iff] at h'
    simp [h'] at h
  · refine lt_of_le_of_lt (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) hN.aestronglyMeasurable) (ENNReal.mul_lt_top hN2 ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)

private theorem pf_L1_of_Ls {s : ℝ≥0∞} (hs : 1 < s) {f : ℝ → ℝ≥0∞}
    (hf : eLpNorm f s (TM T) < ⊤) : ∫⁻ t, f t ∂(TM T) < ⊤ := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hf.ne
  have h1 : eLpNorm f 1 (TM T) < ⊤ := by
    refine lt_of_le_of_lt (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs.le hm)
      (ENNReal.mul_lt_top hf ?_)
    refine ENNReal.rpow_lt_top_of_nonneg ?_ (measure_ne_top _ _)
    rcases eq_or_ne s ⊤ with rfl | hs'
    · simp
    · have : 1 ≤ s.toReal := by
        simpa using ENNReal.toReal_mono hs' hs.le
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      exact div_le_one_of_le₀ this (by positivity)
  rw [eLpNorm_one_eq_lintegral_eNorm hm] at h1
  simpa using h1

open scoped Classical in
/-- A functional of witness families, read as a functional of the test function. -/
private noncomputable def pair (ℓ : ℝ≥0∞) (Ω : Set (E 3))
    (F : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ) (t : ℝ) (ζ : E 3 → ℝ) : ℝ :=
  if h : ∃ D, IsSobolevWitness 1 ℓ Ω ζ D then F t ζ h.choose else 0

/-- `F` depends on the witness only through its almost everywhere class. -/
private theorem pair_eq (hΩ : IsOpen Ω) {ℓ : ℝ≥0∞} (_hℓ : 1 ≤ ℓ)
    {F : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ}
    (hF : ∀ t ζ D D', (∀ i : Fin 3, D (Pi.single i 1) =ᵐ[OM Ω] D' (Pi.single i 1)) →
      F t ζ D = F t ζ D') {ζ : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    (h : IsSobolevWitness 1 ℓ Ω ζ D) (t : ℝ) : pair ℓ Ω F t ζ = F t ζ D := by
  have hex : ∃ D, IsSobolevWitness 1 ℓ Ω ζ D := ⟨D, h⟩
  rw [pair, dite_eq_left hex]
  refine hF _ _ _ _ fun i => ?_
  have hi : ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := by simp
  exact weakDeriv_unique hΩ (hex.choose_spec.2 _ hi).2 (h.2 _ hi).2

private theorem pf_dual_le {ℓ s : ℝ≥0∞} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≠ ⊤) (hs : 1 < s) {uts : ℕ → ℝ → (E 3 → ℝ) → ℝ}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hm : ∀ n ζ D, IsSobolevWitness 1 ℓ Ω ζ D →
      AEStronglyMeasurable (fun t => uts n t ζ) (TM T))
    (hbd : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => uts n t ζ) s (TM T) ≤ C)
    {F : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ}
    (hFi : ∀ ζ D, IsSobolevWitness 1 ℓ Ω ζ D → Integrable (fun t => F t ζ D) (TM T))
    (hFc : ∀ᵐ t ∂(TM T), ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ ζ D ζ' D', IsSobolevWitness 1 ℓ Ω ζ D →
      IsSobolevWitness 1 ℓ Ω ζ' D' → ‖F t ζ D - F t ζ' D'‖ₑ ≤ G * wdist ℓ Ω ζ ζ' D D')
    (hFw : ∀ ζ D, IsSobolevWitness 1 ℓ Ω ζ D →
      WTend (TM T) (fun n t => uts n t ζ) (fun t => F t ζ D)) :
    eLpNorm (fun t => dualNorm ℓ Ω (F t)) s (TM T) < ⊤ := by
  obtain ⟨ζ, D, hζ, hd⟩ := exists_dense_witness hΩ hb hℓ hℓ'
  let N : ℕ → ℝ → ℝ≥0∞ := fun n t => ⨆ k, ‖uts n t (ζ k)‖ₑ
  have hNm : ∀ n, AEMeasurable (N n) (TM T) := fun n =>
    AEMeasurable.iSup fun k => (hm n _ _ (hζ k).1).eNorm
  have hNle : ∀ n t, N n t ≤ dualNorm ℓ Ω fun ζ _ => uts n t ζ := fun n t =>
    iSup_le fun k => le_iSup₂_of_le (ζ k) (D k)
      (le_iSup₂_of_le (f := fun _ _ => ‖uts n t (ζ k)‖ₑ) (hζ k).1 (hζ k).2 le_rfl)
  have hNb : ∀ n, eLpNorm (N n) s (TM T) ≤ C := fun n =>
    (eLpNorm_mono_eNorm (hNm n).aestronglyMeasurable fun t => by
      simpa using hNle n t).trans (hbd n)
  have hNfin : ∀ n, ∀ᵐ t ∂(TM T), N n t < ⊤ := fun n =>
    ae_lt_top' (hNm n) (pf_L1_of_Ls hs ((hNb n).trans_lt hC.lt_top)).ne
  have hNrm : ∀ n, AEStronglyMeasurable (fun t => (N n t).toReal) (TM T) := fun n =>
    (hNm n).ennreal_toReal.aestronglyMeasurable
  have hNrb : ∀ n, eLpNorm (fun t => (N n t).toReal) s (TM T) ≤ C := fun n =>
    (eLpNorm_mono_eNorm (hNrm n) fun t => by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.ofReal_toReal_le).trans (hNb n)
  obtain ⟨ns, hns, g, hgm, hgb, hgw⟩ := exists_subseq_wTend (ν := TM T)
    (fun (_ : Unit) n t => (N n t).toReal) (fun _ => s) (fun _ => hs) (fun _ => hNrm)
    (fun _ => C) (fun _ => hC) (fun _ => hNrb)
  have hNi : ∀ n, Integrable (fun t => (N n t).toReal) (TM T) := fun n =>
    MemLp.integrable hs.le ((hNrb n).trans_lt hC.lt_top)
  have hgi : Integrable (g ()) (TM T) := MemLp.integrable hs.le ((hgb ()).trans_lt hC.lt_top)
  have hle : ∀ n k, ∀ᵐ t ∂(TM T), |uts n t (ζ k)| ≤ (N n t).toReal := fun n k => by
    filter_upwards [hNfin n] with t ht
    rw [← Real.norm_eq_abs, ← toReal_eNorm]
    exact ENNReal.toReal_mono ht.ne (le_iSup (fun k => ‖uts n t (ζ k)‖ₑ) k)
  have hlim : ∀ᵐ t ∂(TM T), ∀ k, |F t (ζ k) (D k)| ≤ g () t := ae_all_iff.mpr fun k =>
    wTend_abs_le (f := fun j t => uts (ns j) t (ζ k)) (N := fun j t => (N (ns j) t).toReal)
      (fun j => (hNi (ns j)).mono' (hm _ _ _ (hζ k).1) (by simpa using hle (ns j) k))
      (fun j => hNi _) (hFi _ _ (hζ k).1) hgi (fun j => hle _ k)
      (fun θ h1 h2 => (hFw _ _ (hζ k).1 θ h1 h2).comp hns.tendsto_atTop) (hgw ())
  have hsup : (fun t => dualNorm ℓ Ω (F t)) =ᵐ[TM T] fun t => ⨆ k, ‖F t (ζ k) (D k)‖ₑ := by
    filter_upwards [hFc] with t ⟨G, hG, h2⟩
    refine le_antisymm ?_ (iSup_le fun k => le_iSup₂_of_le (ζ k) (D k)
      (le_iSup₂_of_le (f := fun _ _ => ‖F t (ζ k) (D k)‖ₑ) (hζ k).1 (hζ k).2 le_rfl))
    refine iSup₂_le fun ζ₀ D₀ => iSup₂_le fun h3 h4 => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hG' : G + 1 ≠ ⊤ := by finiteness
    obtain ⟨k, hk⟩ := hd ζ₀ D₀ h3 h4 (ε / (G + 1)) (ENNReal.div_pos (by simpa using hε.ne') hG')
    have h5 := h2 _ _ _ _ h3 (hζ k).1
    calc ‖F t ζ₀ D₀‖ₑ = ‖F t (ζ k) (D k) + (F t ζ₀ D₀ - F t (ζ k) (D k))‖ₑ := by
          rw [add_sub_cancel]
      _ ≤ ‖F t (ζ k) (D k)‖ₑ + ‖F t ζ₀ D₀ - F t (ζ k) (D k)‖ₑ := eNorm_add_le _ _
      _ ≤ (⨆ k, ‖F t (ζ k) (D k)‖ₑ) + ε := by
          refine add_le_add (le_iSup (fun k => ‖F t (ζ k) (D k)‖ₑ) k) (h5.trans ?_)
          calc G * wdist ℓ Ω ζ₀ (ζ k) D₀ (D k) ≤ (G + 1) * (ε / (G + 1)) := by
                gcongr
                exact le_self_add
            _ = ε := ENNReal.mul_div_cancel (by simp) hG'
  rw [eLpNorm_congr_ae hsup]
  refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae (g := g ())
    (AEMeasurable.iSup fun k => (hFi _ _ (hζ k).1).1.eNorm).aestronglyMeasurable ?_)
    ((hgb ()).trans_lt hC.lt_top)
  filter_upwards [hlim] with t h1
  rw [eNorm_eq_self]
  refine iSup_le fun k => ?_
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
  exact (h1 k).trans (le_abs_self _)

/-- Weak time derivatives pass to the limit. -/
private theorem isWeakTimeDerivDual_of_wTend (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ℓ s : ℝ≥0∞} (hℓ : 2 ≤ ℓ) (hℓ' : ℓ ≠ ⊤) (hs : 1 < s)
    {us : ℕ → ℝ → E 3 → ℝ} {u₀ : E 3 → ℝ} {uts : ℕ → ℝ → (E 3 → ℝ) → ℝ}
    {u : ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (us n) u₀ (uts n))
    (hbd : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => uts n t ζ) s (TM T) ≤ C)
    (hbu : ∀ n, eLpNorm (Function.uncurry (us n)) 2 (QM Ω T) ≤ C)
    (hu : MemLp (Function.uncurry u) 2 (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (us n)) (Function.uncurry u))
    {F : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ}
    (hF : ∀ t ζ D D', (∀ i : Fin 3, D (Pi.single i 1) =ᵐ[OM Ω] D' (Pi.single i 1)) →
      F t ζ D = F t ζ D')
    (hFi : ∀ ζ D, IsSobolevWitness 1 ℓ Ω ζ D → Integrable (fun t => F t ζ D) (TM T))
    (hFc : ∀ᵐ t ∂(TM T), ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ ζ D ζ' D', IsSobolevWitness 1 ℓ Ω ζ D →
      IsSobolevWitness 1 ℓ Ω ζ' D' → ‖F t ζ D - F t ζ' D'‖ₑ ≤ G * wdist ℓ Ω ζ ζ' D D')
    (hFw : ∀ ζ D, IsSobolevWitness 1 ℓ Ω ζ D →
      WTend (TM T) (fun n t => uts n t ζ) (fun t => F t ζ D)) :
    IsWeakTimeDerivDual ℓ s Ω T u u₀ (pair ℓ Ω F) := by
  have hfin := pf_finite hb
  have hfinQ : IsFiniteMeasure (QM Ω T) := by rw [pf_QM]; infer_instance
  have hℓ1 : 1 ≤ ℓ := le_trans (by norm_num) hℓ
  have hpe : ∀ ζ D, IsSobolevWitness 1 ℓ Ω ζ D →
      (fun t => pair ℓ Ω F t ζ) = fun t => F t ζ D := fun ζ D h =>
    funext fun t => pair_eq hΩ hℓ1 hF h t
  refine ⟨(hus 0).1, hu.aestronglyMeasurable, (pf_L2_slices hb hu).1,
    (pf_L2_slices hb hu).2, ?_, ?_, ?_⟩
  · intro ζ D h
    rw [hpe ζ D h]
    exact (hFi ζ D h).1
  · have he : (fun t => dualNorm ℓ Ω fun ζ _ => pair ℓ Ω F t ζ) =
        fun t => dualNorm ℓ Ω (F t) := funext fun t => by
      simp only [dualNorm]
      exact iSup_congr fun ζ => iSup_congr fun D => iSup_congr fun h => iSup_congr fun _ => by
        rw [pair_eq hΩ hℓ1 hF h t]
    rw [he]
    exact pf_dual_le hΩ hb hℓ1 hℓ' hs hC (fun n => (hus n).2.2.2.2.1) hbd hFi hFc hFw
  · intro ζ D h θ hθ hθc hθs
    have hζ2 : MemLp ζ 2 (OM Ω) := h.1.mono_exponent hℓ
    have hdθ : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
    obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hθc
    obtain ⟨B', hB'⟩ := hdθ.bounded_above_of_compact_support hθc.deriv
    have hh : MemLp (fun z : ℝ × E 3 => deriv θ z.1 * ζ z.2) 2 (QM Ω T) := by
      have h1 : MemLp (fun z : ℝ × E 3 => ζ z.2) 2 (QM Ω T) := by
        rw [pf_QM]
        exact hζ2.comp_snd (TM T)
      refine MemLp.of_le_mul (c := B') h1
        ((hdθ.comp continuous_fst).aestronglyMeasurable.mul h1.aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB' _) (norm_nonneg _)
    have hint : ∀ w : ℝ → E 3 → ℝ, MemLp (Function.uncurry w) 2 (QM Ω T) →
        ∫ z, Function.uncurry w z * (deriv θ z.1 * ζ z.2) ∂(QM Ω T) =
          ∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, w t x * ζ x := fun w hw => by
      have hi : Integrable (fun z : ℝ × E 3 => Function.uncurry w z * (deriv θ z.1 * ζ z.2))
          (QM Ω T) := hw.integrable_mul hh
      rw [pf_integral hi]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [Function.uncurry]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have h1 := wTend_integral_mul (fun n => (hus n).2.1) hC hbu hu hw hh
    rw [hint u hu] at h1
    simp only [fun n => hint (us n) ((hbu n).trans_lt hC.lt_top)] at h1
    have h2 := hFw ζ D h θ hθ.continuous.measurable ⟨B, fun x => by simpa using hB x⟩
    have h3 : ∀ n, ∫ t, uts n t ζ * θ t ∂(TM T) =
        -(∫ t in Ioo 0 T, deriv θ t * ∫ x in Ω, us n t x * ζ x) -
          θ 0 * (∫ x in Ω, u₀ x * ζ x) := fun n => by
      rw [(hus n).2.2.2.2.2.2 ζ D h θ hθ hθc hθs]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    simp only [h3] at h2
    have h4 := tendsto_nhds_unique h2 (h1.neg.sub_const _)
    rw [← h4]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [pair_eq hΩ hℓ1 hF h t]
    exact mul_comm _ _

private theorem pf_mixed (α : Fin 3 → ℕ) {ψ : E 3 → ℝ} (h : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (mixedDeriv α ψ) ∧ HasCompactSupport (mixedDeriv α ψ) := by
  have h1 : ∀ (i : Fin 3) (f : E 3 → ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      ContDiff ℝ ∞ (partialDeriv i f) ∧ HasCompactSupport (partialDeriv i f) := fun i f hf =>
    ⟨(hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
      hf.2.fderiv_apply (𝕜 := ℝ) _⟩
  have h2 : ∀ (i : Fin 3) (m : ℕ) (f : E 3 → ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      ContDiff ℝ ∞ ((partialDeriv i)^[m] f) ∧ HasCompactSupport ((partialDeriv i)^[m] f) := by
    intro i m
    induction m with
    | zero => exact fun f hf => hf
    | succ m ih => exact fun f hf => ih _ (h1 i f hf)
  unfold mixedDeriv
  induction (List.finRange 3) with
  | nil => exact ⟨h, hc⟩
  | cons i l ih => exact h2 i (α i) _ ih

private theorem pf_cs {ν : Measure (E 3)} {f h : E 3 → ℝ} (hf : AEStronglyMeasurable f ν)
    (hh : AEStronglyMeasurable h ν) :
    ‖∫ x, f x * h x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm h 2 ν := by
  calc ‖∫ x, f x * h x ∂ν‖ₑ ≤ ∫⁻ x, ‖f x * h x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (f • h) 1 ν := (eLpNorm_one_eq_lintegral_eNorm (hf.mul hh)).symm
    _ ≤ eLpNorm f 2 ν * eLpNorm h 2 ν := eLpNorm_smul_le_mul_eLpNorm hf hh

private theorem pf_sq {ν : Measure (E 3)} {h : E 3 → ℝ} (hh : MemLp h 2 ν) :
    ∫ x, h x * h x ∂ν = (eLpNorm h 2 ν).toReal ^ 2 := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hh.aestronglyMeasurable
  have h2 : (eLpNorm h 2 ν).toReal ^ 2 = (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
    rw [← ENNReal.toReal_pow]
    congr 1
    simpa using h1
  rw [h2, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_self_nonneg _)
    (hh.aestronglyMeasurable.mul hh.aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← abs_mul_abs_self (h x), ENNReal.ofReal_mul (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
    ENNReal.rpow_two, sq]

private theorem pf_integrable_slices (hb : Bornology.IsBounded Ω) {s : ℝ≥0∞} (hs : 1 < s)
    {f : ℝ → E 3 → ℝ} (hm : AEStronglyMeasurable (Function.uncurry f) (QM Ω T))
    (hf : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) < ⊤) :
    Integrable (Function.uncurry f) (QM Ω T) := by
  have := pf_finite hb
  refine ⟨hm, ?_⟩
  have h1 := pf_L1_of_Ls hs hf
  have hm' := hm
  rw [HasFiniteIntegral]
  rw [pf_QM] at hm' ⊢
  rw [lintegral_prod _ hm'.eNorm]
  have h2 : ∀ᵐ t ∂(TM T), ∫⁻ x, ‖Function.uncurry f (t, x)‖ₑ ∂(OM Ω) ≤
      eLpNorm (f t) 2 (OM Ω) * (OM Ω) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
    filter_upwards [pf_slice_meas hb hm] with t ht
    exact (lintegral_eNorm_le_eLpNorm_one).trans
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) ht)
  refine (lintegral_mono_ae h2).trans_lt ?_
  have h3 : (OM Ω) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  rw [lintegral_mul_const' _ _ h3]
  exact ENNReal.mul_lt_top h1 h3.lt_top

private theorem pf_slice_bound (hb : Bornology.IsBounded Ω) {s : ℝ≥0∞} (hs : 1 < s)
    {f : ℕ → ℝ → E 3 → ℝ} {g : ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (Function.uncurry (f n)) (QM Ω T))
    (hbd : ∀ n, eLpNorm (fun t => eLpNorm (f n t) 2 (OM Ω)) s (TM T) ≤ C)
    (hg : Integrable (Function.uncurry g) (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (f n)) (Function.uncurry g)) :
    ∃ N : ℝ → ℝ, eLpNorm N s (TM T) < ⊤ ∧ ∀ᵐ t ∂(TM T), eLpNorm (g t) 2 (OM Ω) ≤ ‖N t‖ₑ := by
  have := pf_finite hb
  have hfin : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (f n t) 2 (OM Ω) < ⊤ := fun n =>
    ae_lt_top' (pf_slice_norm hb (hm n)) (pf_L1_of_Ls hs ((hbd n).trans_lt hC.lt_top)).ne
  have hNrm : ∀ n, AEStronglyMeasurable (fun t => (eLpNorm (f n t) 2 (OM Ω)).toReal) (TM T) :=
    fun n => (pf_slice_norm hb (hm n)).ennreal_toReal.aestronglyMeasurable
  have hNrb : ∀ n, eLpNorm (fun t => (eLpNorm (f n t) 2 (OM Ω)).toReal) s (TM T) ≤ C := fun n =>
    (eLpNorm_mono_eNorm (hNrm n) fun t => by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      simpa using ENNReal.ofReal_toReal_le).trans (hbd n)
  obtain ⟨ns, hns, N', hNm, hNb, hNw⟩ := exists_subseq_wTend (ν := TM T)
    (fun (_ : Unit) n t => (eLpNorm (f n t) 2 (OM Ω)).toReal) (fun _ => s) (fun _ => hs)
    (fun _ => hNrm) (fun _ => C) (fun _ => hC) (fun _ => hNrb)
  have hNi : ∀ n, Integrable (fun t => (eLpNorm (f n t) 2 (OM Ω)).toReal) (TM T) := fun n =>
    MemLp.integrable hs.le ((hNrb n).trans_lt hC.lt_top)
  have hN'i : Integrable (N' ()) (TM T) := MemLp.integrable hs.le ((hNb ()).trans_lt hC.lt_top)
  refine ⟨N' (), (hNb ()).trans_lt hC.lt_top, ?_⟩
  obtain ⟨g', hg's, hg'e⟩ := hg.1
  have hg'm : Measurable g' := hg's.measurable
  have hg' : ∀ᵐ t ∂(TM T), ∀ᵐ x ∂(OM Ω), g t x = g' (t, x) := by
    rw [pf_QM] at hg'e
    exact Measure.ae_ae_of_ae_prod hg'e
  let h : ℕ → ℝ × E 3 → ℝ := fun R => {z | |g' z| ≤ R}.indicator g'
  have hS : ∀ R : ℕ, MeasurableSet {z | |g' z| ≤ R} := fun R =>
    measurableSet_le (continuous_abs.measurable.comp hg'm) measurable_const
  have hhm : ∀ R, Measurable (h R) := fun R => hg'm.indicator (hS R)
  have hhB : ∀ R z, |h R z| ≤ R := fun R z => by
    by_cases hz : z ∈ {z | |g' z| ≤ R}
    · simpa [h, indicator_of_mem hz] using hz
    · simp [h, indicator_of_notMem hz]
  have hhx : ∀ R t, Measurable fun x => h R (t, x) := fun R t =>
    (hhm R).comp measurable_prodMk_left
  have hhL : ∀ R t, MemLp (fun x => h R (t, x)) 2 (OM Ω) := fun R t =>
    MemLp.of_bound (hhx R t).aestronglyMeasurable R (ae_of_all _ fun x => hhB R _)
  let a : ℕ → ℝ → ℝ := fun R t => (eLpNorm (fun x => h R (t, x)) 2 (OM Ω)).toReal
  have ham : ∀ R, Measurable (a R) := fun R => by
    have h1 : Measurable fun t => ((∫⁻ x, ‖h R (t, x)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(OM Ω)) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal :=
      ((Measurable.lintegral_prod_right' (f := fun z : ℝ × E 3 => ‖h R z‖ₑ ^ (2 : ℝ≥0∞).toReal)
        ((hhm R).eNorm.pow_const _)).pow_const _).ennreal_toReal
    convert h1 using 3 with t
    exact eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hhx R t).aestronglyMeasurable
  have haB : ∀ R, ∃ A : ℝ, ∀ t, |a R t| ≤ A := fun R => by
    refine ⟨((OM Ω) univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal R).toReal, fun t => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)) ENNReal.ofReal_ne_top) ?_
    exact eLpNorm_le_of_ae_bound (hhx R t).aestronglyMeasurable (ae_of_all _ fun x => hhB R _)
  have hfi : ∀ n, Integrable (Function.uncurry (f n)) (QM Ω T) := fun n =>
    pf_integrable_slices hb hs (hm n) ((hbd n).trans_lt hC.lt_top)
  have key : ∀ᵐ t ∂(TM T), ∀ R, a R t ≤ |N' () t| := ae_all_iff.mpr fun R => by
    obtain ⟨A, hA⟩ := haB R
    have h1 : ∀ᵐ t ∂(TM T), |∫ x, Function.uncurry g (t, x) * h R (t, x) ∂(OM Ω)| ≤
        N' () t * a R t := by
      refine wTend_abs_le
        (f := fun j t => ∫ x, Function.uncurry (f (ns j)) (t, x) * h R (t, x) ∂(OM Ω))
        (N := fun j t => (eLpNorm (f (ns j) t) 2 (OM Ω)).toReal * a R t)
        (fun j => pf_int_slice hb (hfi _) (hhm R) (hhB R))
        (fun j => pf_int_mul (hNi _) (ham R) hA) (pf_int_slice hb hg (hhm R) (hhB R))
        (pf_int_mul hN'i (ham R) hA) (fun j => ?_)
        (pf_wTend_slice hb (f := fun j => Function.uncurry (f (ns j))) (fun j => hfi _) hg
          (fun θ h1 h2 => (hw θ h1 h2).comp hns.tendsto_atTop) (hhm R) (hhB R)) ?_
      · filter_upwards [hfin (ns j), pf_slice_meas hb (hm (ns j))] with t h1 h2
        rw [← ENNReal.toReal_mul, ← Real.norm_eq_abs, ← toReal_eNorm]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top h1.ne (hhL R t).ne)
          (pf_cs h2 (hhx R t).aestronglyMeasurable)
      · rintro θ hθ ⟨B, hB⟩
        have h3 := hNw () (fun t => a R t * θ t) ((ham R).mul hθ) ⟨A * B, fun t => by
          rw [abs_mul]
          exact mul_le_mul (hA t) (hB t) (abs_nonneg _) ((abs_nonneg _).trans (hA t))⟩
        simpa only [mul_assoc] using h3
    filter_upwards [h1, hg'] with t h1 h2
    have h3 : ∫ x, Function.uncurry g (t, x) * h R (t, x) ∂(OM Ω) = a R t ^ 2 := by
      rw [← pf_sq (hhL R t)]
      refine integral_congr_ae ?_
      filter_upwards [h2] with x hx
      by_cases hz : (t, x) ∈ {z | |g' z| ≤ R}
      · simp only [Function.uncurry, h, indicator_of_mem hz, hx]
      · simp only [h, indicator_of_notMem hz, mul_zero]
    rw [h3, abs_of_nonneg (sq_nonneg _), sq] at h1
    have h4 : 0 ≤ a R t := ENNReal.toReal_nonneg
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5]
      exact abs_nonneg _
    · exact (le_of_mul_le_mul_right h1 h5).trans (le_abs_self _)
  filter_upwards [key, hg'] with t h1 h2
  rw [eLpNorm_congr_ae h2]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun R x => h R (t, x))
    (fun R => (hhx R t).aestronglyMeasurable) _
    (hg'm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun x => ?_)).trans ?_
  · obtain ⟨n, hn⟩ := exists_nat_ge |g' (t, x)|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with R hR
    have : (t, x) ∈ {z | |g' z| ≤ R} := hn.trans (Nat.cast_le.mpr hR)
    simp only [h, indicator_of_mem this, Function.comp_apply]
  · refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun R => ?_))
    rw [← ENNReal.ofReal_toReal (hhL R t).ne, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (h1 R)

private theorem pf_mem_multi {k : ℕ} {α : Fin 3 → ℕ} (h : ∑ i, α i ≤ k) :
    α ∈ multiIndices 3 k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h), h⟩

private theorem pf_deriv0 (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} {s : ℝ≥0∞}
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 s Ω T u D) :
    ∀ᵐ t ∂(TM T), u t =ᵐ[OM Ω] D 0 t := by
  have := pf_finite hb
  filter_upwards [h.2.2.1] with t ht
  have hi : LocallyIntegrableOn (u t) Ω :=
    IntegrableOn.locallyIntegrableOn (ht.1.integrable (by norm_num))
  exact weakDeriv_unique hΩ
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self hi) (ht.2 0 (by simp)).2

/-- `L^s(0, T; W^{k,2}(Ω))` bounds pass to weak limits. -/
private theorem isBochnerSobolev_of_wTend (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {k : ℕ} {s : ℝ≥0∞} (hs : 1 < s)
    {us : ℕ → ℝ → E 3 → ℝ} {Ds : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsBochnerSobolev k 2 s Ω T (us n) (Ds n))
    (hbd : ∀ n, bochnerSobolevNorm k 2 s Ω T (Ds n) ≤ C)
    (hmu : Integrable (Function.uncurry u) (QM Ω T))
    (hmD : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ k → Integrable (Function.uncurry (D α)) (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (us n)) (Function.uncurry u))
    (hwD : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ k →
      WTend (QM Ω T) (fun n => Function.uncurry (Ds n α)) (Function.uncurry (D α))) :
    IsBochnerSobolev k 2 s Ω T u D := by
  have hfin := pf_finite hb
  have hfinQ : IsFiniteMeasure (QM Ω T) := by rw [pf_QM]; infer_instance
  have h0 : ∑ i, (0 : Fin 3 → ℕ) i ≤ k := by simp
  have hDb : ∀ n α, ∑ i, α i ≤ k →
      eLpNorm (fun t => eLpNorm (Ds n α t) 2 (OM Ω)) s (TM T) ≤ C := fun n α hα => by
    refine le_trans (eLpNorm_mono_eNorm
      (pf_slice_norm hb ((hus n).2.1 α hα)).aestronglyMeasurable fun t => ?_) (hbd n)
    simp only [eNorm_eq_self]
    exact Finset.single_le_sum (f := fun α => eLpNorm (Ds n α t) 2 (OM Ω))
      (fun _ _ => zero_le) (pf_mem_multi hα)
  have hDi : ∀ n α, ∑ i, α i ≤ k → Integrable (Function.uncurry (Ds n α)) (QM Ω T) :=
    fun n α hα => pf_integrable_slices hb hs ((hus n).2.1 α hα) ((hDb n α hα).trans_lt hC.lt_top)
  have hui : ∀ n, Integrable (Function.uncurry (us n)) (QM Ω T) := fun n => by
    refine pf_integrable_slices hb hs (hus n).1 (lt_of_le_of_lt (le_of_eq ?_)
      ((hDb n 0 h0).trans_lt hC.lt_top))
    refine eLpNorm_congr_ae ?_
    filter_upwards [pf_deriv0 hΩ hb (hus n)] with t ht
    exact eLpNorm_congr_ae ht
  have hbound : ∀ α : Fin 3 → ℕ, ∃ N : ℝ → ℝ, ∑ i, α i ≤ k → eLpNorm N s (TM T) < ⊤ ∧
      ∀ᵐ t ∂(TM T), eLpNorm (D α t) 2 (OM Ω) ≤ ‖N t‖ₑ := fun α => by
    by_cases hα : ∑ i, α i ≤ k
    · obtain ⟨N, h1, h2⟩ := pf_slice_bound hb hs hC (fun n => (hus n).2.1 α hα)
        (fun n => hDb n α hα) (hmD α hα) (hwD α hα)
      exact ⟨N, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose N hN using hbound
  have hu0 : Function.uncurry u =ᵐ[QM Ω T] Function.uncurry (D 0) := by
    refine ae_eq_of_wTend hmu (hmD 0 h0) hw fun θ hθ ⟨B, hB⟩ => ?_
    have h1 := hwD 0 h0 θ hθ ⟨B, hB⟩
    refine h1.congr fun n => ?_
    rw [pf_integral (pf_int_mul (hDi n 0 h0) hθ hB), pf_integral (pf_int_mul (hui n) hθ hB)]
    refine integral_congr_ae ?_
    filter_upwards [pf_deriv0 hΩ hb (hus n)] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp only [Function.uncurry, hx]
  have hu0' : ∀ᵐ t ∂(TM T), u t =ᵐ[OM Ω] D 0 t := by
    rw [pf_QM] at hu0
    exact Measure.ae_ae_of_ae_prod hu0
  have hDL : ∀ᵐ t ∂(TM T), ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ k → MemLp (D α t) 2 (OM Ω) :=
    ae_all_iff.mpr fun α => by
      by_cases hα : ∑ i, α i ≤ k
      · filter_upwards [(hN α hα).2] with t ht _
        exact ht.trans_lt eNorm_lt_top
      · exact ae_of_all _ fun t h => absurd h hα
  have hweak : ∀ᵐ t ∂(TM T), ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ k → MemLp (u t) 2 (OM Ω) →
      MemLp (D α t) 2 (OM Ω) → ∀ ψ, IsTestFunctionOn Ω ψ →
      ∫ x in Ω, u t x * mixedDeriv α ψ x =
        (-1) ^ (∑ i, α i) * ∫ x in Ω, D α t x * ψ x := by
    refine ae_all_iff.mpr fun α => ?_
    by_cases hα : ∑ i, α i ≤ k
    swap
    · exact ae_of_all _ fun t h => absurd h hα
    obtain ⟨ψ, hψ, hd⟩ := exists_dense_test hΩ hb α
    have h1 : ∀ᵐ t ∂(TM T), ∀ j, ∫ x in Ω, u t x * mixedDeriv α (ψ j) x =
        (-1) ^ (∑ i, α i) * ∫ x in Ω, D α t x * ψ j x := ae_all_iff.mpr fun j => by
      have hm := pf_mixed α (hψ j).1 (hψ j).2.1
      obtain ⟨B, hB⟩ := hm.1.continuous.bounded_above_of_compact_support hm.2
      obtain ⟨B', hB'⟩ := (hψ j).1.continuous.bounded_above_of_compact_support (hψ j).2.1
      have m1 : Measurable fun z : ℝ × E 3 => mixedDeriv α (ψ j) z.2 :=
        hm.1.continuous.measurable.comp measurable_snd
      have m2 : Measurable fun z : ℝ × E 3 => ψ j z.2 :=
        (hψ j).1.continuous.measurable.comp measurable_snd
      have w1 := pf_wTend_slice hb hui hmu hw m1 (fun z => hB z.2)
      have w2 := pf_wTend_slice hb (fun n => hDi n α hα) (hmD α hα) (hwD α hα) m2
        (fun z => hB' z.2)
      refine ae_eq_of_wTend (pf_int_slice hb hmu m1 (fun z => hB z.2))
        ((pf_int_slice hb (hmD α hα) m2 (fun z => hB' z.2)).const_mul ((-1) ^ (∑ i, α i))) w1 ?_
      intro θ hθ hθB
      have h2 := (w2 θ hθ hθB).const_mul ((-1) ^ (∑ i, α i))
      have e : ∀ G : ℝ → ℝ, (-1) ^ (∑ i, α i) * ∫ t, G t * θ t ∂(TM T) =
          ∫ t, ((-1) ^ (∑ i, α i) * G t) * θ t ∂(TM T) := fun G => by
        rw [← integral_const_mul]
        simp only [mul_assoc]
      simp only [e] at h2
      refine h2.congr fun n => integral_congr_ae ?_
      filter_upwards [(hus n).2.2.1] with t ht
      simp only [Function.uncurry]
      rw [(ht.2 α hα).2.2.2 (ψ j) (hψ j)]
    filter_upwards [h1] with t h1 _ hu hD ψ₀ hψ₀
    have hm₀ := pf_mixed α hψ₀.1 hψ₀.2.1
    rw [← sub_eq_zero, ← eNorm_eq_zero, ← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    set A := eLpNorm (u t) 2 (OM Ω) + eLpNorm (D α t) 2 (OM Ω) with hAdef
    have hA : A + 1 ≠ ⊤ := by
      have := hu.ne
      have := hD.ne
      finiteness
    obtain ⟨j, hj1, hj2⟩ := hd ψ₀ hψ₀ (ε / (A + 1)) (ENNReal.div_pos (by simpa using hε.ne') hA)
    have L : ∀ χ : E 3 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → MemLp χ 2 (OM Ω) :=
      fun χ h1 h2 => (h1.continuous.memLp_of_hasCompactSupport h2).restrict _
    have hmj := pf_mixed α (hψ j).1 (hψ j).2.1
    have i1 : Integrable (fun x => u t x * mixedDeriv α ψ₀ x) (OM Ω) :=
      hu.integrable_mul (L _ hm₀.1 hm₀.2)
    have i2 : Integrable (fun x => u t x * mixedDeriv α (ψ j) x) (OM Ω) :=
      hu.integrable_mul (L _ hmj.1 hmj.2)
    have i3 : Integrable (fun x => D α t x * ψ₀ x) (OM Ω) :=
      hD.integrable_mul (L _ hψ₀.1 hψ₀.2.1)
    have i4 : Integrable (fun x => D α t x * ψ j x) (OM Ω) :=
      hD.integrable_mul (L _ (hψ j).1 (hψ j).2.1)
    have e1 : ∫ x in Ω, u t x * (mixedDeriv α ψ₀ - mixedDeriv α (ψ j)) x =
        (∫ x in Ω, u t x * mixedDeriv α ψ₀ x) - ∫ x in Ω, u t x * mixedDeriv α (ψ j) x := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    have e2 : ∫ x in Ω, D α t x * (ψ₀ - ψ j) x =
        (∫ x in Ω, D α t x * ψ₀ x) - ∫ x in Ω, D α t x * ψ j x := by
      rw [← integral_sub i3 i4]
      exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    have e3 : (∫ x in Ω, u t x * mixedDeriv α ψ₀ x) -
        (-1) ^ (∑ i, α i) * ∫ x in Ω, D α t x * ψ₀ x =
        (∫ x in Ω, u t x * (mixedDeriv α ψ₀ - mixedDeriv α (ψ j)) x) -
          (-1) ^ (∑ i, α i) * ∫ x in Ω, D α t x * (ψ₀ - ψ j) x := by
      rw [e1, e2, h1 j]
      ring
    rw [e3]
    have c1 := pf_cs (ν := OM Ω) hu.aestronglyMeasurable
      (L _ hm₀.1 hm₀.2 |>.sub (L _ hmj.1 hmj.2)).aestronglyMeasurable
    have c2 := pf_cs (ν := OM Ω) hD.aestronglyMeasurable
      (L _ hψ₀.1 hψ₀.2.1 |>.sub (L _ (hψ j).1 (hψ j).2.1)).aestronglyMeasurable
    refine eNorm_sub_le.trans ?_
    rw [eNorm_mul, eNorm_pow, eNorm_neg, eNorm_one, one_pow, one_mul]
    calc _ ≤ eLpNorm (u t) 2 (OM Ω) * (ε / (A + 1)) +
          eLpNorm (D α t) 2 (OM Ω) * (ε / (A + 1)) :=
          add_le_add (c1.trans (by gcongr)) (c2.trans (by gcongr))
      _ = A * (ε / (A + 1)) := by rw [hAdef, add_mul]
      _ ≤ (A + 1) * (ε / (A + 1)) := by
          gcongr
          exact le_self_add
      _ = ε := ENNReal.mul_div_cancel (by simp) hA
  refine ⟨hmu.1, fun α hα => (hmD α hα).1, ?_, ?_⟩
  · filter_upwards [hu0', hDL, hweak] with t h1 h2 h3
    have hu : MemLp (u t) 2 (OM Ω) := (memLp_congr_ae h1).mpr (h2 0 h0)
    refine ⟨hu, fun α hα => ⟨h2 α hα, ?_, ?_, h3 α hα hu (h2 α hα)⟩⟩
    · exact IntegrableOn.locallyIntegrableOn (hu.integrable (by norm_num))
    · exact IntegrableOn.locallyIntegrableOn ((h2 α hα).integrable (by norm_num))
  · have hmem : ∀ α ∈ multiIndices 3 k, ∑ i, α i ≤ k := fun α hα => by
      simp only [multiIndices, Finset.mem_filter] at hα
      exact hα.2
    have hS : MemLp (fun t => ∑ α ∈ multiIndices 3 k, |N α t|) s (TM T) :=
      memLp_finsetSum _ fun α hα => MemLp.norm (hN α (hmem α hα)).1
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm_ae ?_ ?_) hS
    · exact (Finset.aemeasurable_fun_sum _ fun α hα =>
        pf_slice_norm hb (hmD α (hmem α hα)).1).aestronglyMeasurable
    · have hall : ∀ᵐ t ∂(TM T), ∀ α ∈ multiIndices 3 k, eLpNorm (D α t) 2 (OM Ω) ≤ ‖N α t‖ₑ :=
        (Finset.eventually_all _).mpr fun α hα => (hN α (hmem α hα)).2
      filter_upwards [hall] with t ht
      rw [eNorm_eq_self, Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      refine Finset.sum_le_sum fun α hα => (ht α hα).trans ?_
      rw [Real.eNorm_eq_ofReal_abs]
end PartF1

/-! ### Weak convergence at almost every time -/
section PartF2
variable {Ω : Set (E 3)} {T : ℝ}

private theorem pq_abs_integral_mul_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    |∫ x, f x * g x ∂ν| ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have h1 : ‖∫ x, f x * g x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (eLpNorm_one_eq_lintegral_eNorm (f := fun x => f x * g x)
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).symm.le.trans ?_
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne hg.ne) h1
  rwa [toReal_eNorm, ENNReal.toReal_mul, Real.norm_eq_abs] at h2

private theorem pq_dense_limit {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {a : ℕ → X → ℝ} {a₀ : X → ℝ} {ψ : ℕ → X → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (ha : ∀ n, MemLp (a n) 2 ν) (hb : ∀ n, eLpNorm (a n) 2 ν ≤ C) (ha₀ : MemLp a₀ 2 ν)
    (hψ : ∀ k, MemLp (ψ k) 2 ν)
    (hd : ∀ f, MemLp f 2 ν → ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, eLpNorm (f - ψ k) 2 ν < ε)
    (hl : ∀ k, Tendsto (fun n => ∫ x, a n x * ψ k x ∂ν) atTop (𝓝 (∫ x, a₀ x * ψ k x ∂ν)))
    {f : X → ℝ} (hf : MemLp f 2 ν) :
    Tendsto (fun n => ∫ x, a n x * f x ∂ν) atTop (𝓝 (∫ x, a₀ x * f x ∂ν)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A : ℝ := C.toReal + (eLpNorm a₀ 2 ν).toReal + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨k, hk⟩ := hd f hf (ENNReal.ofReal (ε / (2 * A)))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hk' : (eLpNorm (f - ψ k) 2 ν).toReal ≤ ε / (2 * A) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hk.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hl k)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have key : ∀ b : X → ℝ, MemLp b 2 ν →
      ∫ x, b x * f x ∂ν = ∫ x, b x * ψ k x ∂ν + ∫ x, b x * (f - ψ k) x ∂ν := by
    intro b hbm
    have h1 : Integrable (fun x => b x * ψ k x) ν := hbm.integrable_mul (hψ k)
    have h2 : Integrable (fun x => b x * (f - ψ k) x) ν := hbm.integrable_mul (hf.sub (hψ k))
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have h1 := hN n hn
  rw [Real.dist_eq] at h1 ⊢
  rw [key _ (ha n), key _ ha₀]
  have h2 := pq_abs_integral_mul_le (ha n) (hf.sub (hψ k))
  have h3 := pq_abs_integral_mul_le ha₀ (hf.sub (hψ k))
  have h4 : (eLpNorm (a n) 2 ν).toReal ≤ C.toReal := ENNReal.toReal_mono hC (hb n)
  set d := (eLpNorm (f - ψ k) 2 ν).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have h5 : (C.toReal + (eLpNorm a₀ 2 ν).toReal) * d < ε / 2 := by
    calc (C.toReal + (eLpNorm a₀ 2 ν).toReal) * d
        ≤ (C.toReal + (eLpNorm a₀ 2 ν).toReal) * (ε / (2 * A)) := by gcongr
      _ < A * (ε / (2 * A)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have h6 : (eLpNorm (a n) 2 ν).toReal * d ≤ C.toReal * d := by gcongr
  have h7 : ∀ p q r w : ℝ, |p + q - (r + w)| ≤ |p - r| + |q| + |w| := by
    intro p q r w
    have := abs_add_le (p - r) (q - w)
    have h8 := abs_sub q w
    rw [show p + q - (r + w) = p - r + (q - w) by ring]
    linarith
  refine (h7 _ _ _ _).trans_lt ?_
  linarith

private theorem pq_qm : QM Ω T = (TM T).prod (OM Ω) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem pq_slice_meas {f : ℝ → E 3 → ℝ} {ζ : E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T))
    (hζ : AEStronglyMeasurable ζ (OM Ω)) :
    AEStronglyMeasurable (fun t => ∫ x in Ω, f t x * ζ x) (TM T) := by
  rw [pq_qm] at hf
  exact (hf.mul hζ.comp_snd).integral_prod_right'

private theorem pq_slice_memLp {u : ℝ → E 3 → ℝ}
    (hu : MemLp (Function.uncurry u) 2 (QM Ω T)) : ∀ᵐ t ∂(TM T), MemLp (u t) 2 (OM Ω) := by
  rw [pq_qm] at hu
  have h1 := hu.aestronglyMeasurable.prodMk_left
  have h2 := hu.integrable_sq.prod_right_ae
  filter_upwards [h1, h2] with t ht ht'
  exact (memLp_two_iff_integrable_sq ht).2 ht'

/-- The primitive used in the one-dimensional argument. -/
private theorem pq_primitive {η : ℝ → ℝ} (hT : 0 < T) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioo 0 T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Iio T ∧
      (∀ t ∈ Ioo 0 T, deriv θ t = η t) ∧ θ 0 = -∫ s in Ioo 0 T, η s ∧
      ∀ t ∈ Ioo 0 T, θ t = -∫ s in Ioo 0 T, (Ioi t).indicator η s := by
  have hz : ∀ t, t ∉ Ioo 0 T → η t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hs h)
  have hηc : Continuous η := hη.continuous
  obtain ⟨b, hbT, hb⟩ : ∃ b < T, ∀ t, b ≤ t → η t = 0 := by
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨m, hm, hmax⟩ := hc.isCompact.exists_isMaxOn hne continuous_id.continuousOn
      refine ⟨(m + T) / 2, by linarith [(hs hm).2], fun t ht => ?_⟩
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have h1 : t ≤ m := hmax h
      linarith [(hs hm).2]
    · refine ⟨T - 1, by linarith, fun t _ => ?_⟩
      exact image_eq_zero_of_notMem_tsupport fun h => hne ⟨t, h⟩
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, η s with hH
  have hHd : ∀ t, HasDerivAt H (η t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hηc.intervalIntegrable _ _)
      (hηc.stronglyMeasurableAtFilter _ _) hηc.continuousAt
  have hHs : ContDiff ℝ ∞ H := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hHd t).differentiableAt, ?_⟩
    rw [show deriv H = η from funext fun t => (hHd t).deriv]
    exact hη
  have hHneg : ∀ t ≤ 0, H t = 0 := by
    intro t ht
    simp only [hH]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    rw [setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    intro s hs'
    exact hz s fun h => absurd h.1 (not_lt.2 hs'.2)
  have hHsub : ∀ t t', t ≤ t' → H t' - H t = ∫ s in Ioc t t', η s := by
    intro t t' h
    simp only [hH]
    rw [intervalIntegral.integral_interval_sub_left (hηc.intervalIntegrable _ _)
      (hηc.intervalIntegrable _ _), intervalIntegral.integral_of_le h]
  have hHpos : ∀ t t', b ≤ t → t ≤ t' → H t' = H t := by
    intro t t' h h'
    have := hHsub t t' h'
    rw [setIntegral_eq_zero_of_forall_eq_zero] at this
    · linarith
    · intro s hs'
      exact hb s (h.trans hs'.1.le)
  have hmain : ∀ t ∈ Ico 0 T, H (t + (T + 1)) - H t = ∫ s in Ioo 0 T, (Ioi t).indicator η s := by
    intro t ht
    rw [hHsub _ _ (by linarith [ht.1]), setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc ?_ ?_
    · rintro s ⟨hs1, hs2⟩
      exact ⟨hs2, by linarith [hs1.2, ht.1]⟩
    · rintro s ⟨hs1, hs2⟩
      exact hz s fun h => hs2 ⟨h, hs1.1⟩
  refine ⟨fun t => H t - H (t + (T + 1)), hHs.sub (hHs.comp (contDiff_id.add contDiff_const)),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := max b 0)) fun t ht => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [hHneg t (by linarith), hHneg _ (by linarith), sub_zero]
    · rw [hHpos t (t + (T + 1)) ((le_max_left _ _).trans ht.le) (by linarith), sub_self]
  · refine (closure_minimal (t := Iic (max b 0)) ?_ isClosed_Iic).trans fun t ht =>
      lt_of_le_of_lt ht (max_lt hbT hT)
    intro t ht
    by_contra h
    rw [mem_Iic, not_le] at h
    refine ht ?_
    change H t - H (t + (T + 1)) = 0
    rw [hHpos t (t + (T + 1)) ((le_max_left _ _).trans h.le) (by linarith), sub_self]
  · intro t ht
    have h1 : HasDerivAt (fun t => H t - H (t + (T + 1))) (η t - η (t + (T + 1))) t :=
      (hHd t).sub ((hHd (t + (T + 1))).comp_add_const t (T + 1))
    rw [h1.deriv, hz (t + (T + 1)) (fun h => by linarith [h.2, ht.1]), sub_zero]
  · have h := hmain 0 ⟨le_rfl, hT⟩
    have h2 : ∫ s in Ioo 0 T, (Ioi 0).indicator η s = ∫ s in Ioo 0 T, η s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs' => indicator_of_mem hs'.1 _
    rw [← h2, ← h]
    ring
  · intro t ht
    rw [← hmain t ⟨ht.1.le, ht.2⟩]
    ring

/-- A function on `(0, T)` with weak derivative `w` and initial value `I` is the primitive of
`w` with value `I` at `0`. -/
private theorem pq_representation (hT : 0 < T) {a w : ℝ → ℝ} {I : ℝ}
    (ha : Integrable a (TM T)) (hw : Integrable w (TM T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Iio T →
      -(∫ t in Ioo 0 T, deriv θ t * a t) - θ 0 * I = ∫ t in Ioo 0 T, θ t * w t) :
    ∀ᵐ s ∂(TM T), a s = I + ∫ t, w t * (Iio s).indicator 1 t ∂(TM T) := by
  have hint : Integrable (fun p : ℝ × ℝ => w p.2 * (Iio p.1).indicator 1 p.2)
      ((TM T).prod (TM T)) := by
    have h1 : Integrable (fun p : ℝ × ℝ => w p.2) ((TM T).prod (TM T)) := hw.comp_snd _
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    refine (h1.indicator hms).congr (ae_of_all _ fun p => ?_)
    by_cases hp : p.2 < p.1 <;> simp [indicator, hp]
  have hFi : Integrable (fun s => ∫ t, w t * (Iio s).indicator 1 t ∂(TM T)) (TM T) :=
    hint.integral_prod_left
  have hdi : Integrable (fun s => a s - (I + ∫ t, w t * (Iio s).indicator 1 t ∂(TM T)))
      (TM T) := ha.sub ((integrable_const I).add hFi)
  have h0 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (U := Ioo (0 : ℝ) T) (f := fun s => a s - (I + ∫ t, w t * (Iio s).indicator 1 t ∂(TM T)))
    (IntegrableOn.locallyIntegrableOn hdi) ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h0] with s hs hsT
    linarith [hs hsT]
  intro η hη hc hs
  obtain ⟨θ, hθ, hθc, hθs, hd, hθ0, hθt⟩ := pq_primitive hT hη hc hs
  have hid : -(∫ t, deriv θ t * a t ∂(TM T)) - θ 0 * I = ∫ t, θ t * w t ∂(TM T) :=
    h θ hθ hθc hθs
  have hθ0' : θ 0 = -∫ s, η s ∂(TM T) := hθ0
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖η x‖ ≤ B := hη.continuous.bounded_above_of_compact_support hc
  have hηi : Integrable η (TM T) := (hη.continuous.integrable_of_hasCompactSupport hc).restrict
  have e1 : ∫ t, deriv θ t * a t ∂(TM T) = ∫ t, η t * a t ∂(TM T) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [hd t ht]
  have e2 : ∫ t, θ t * w t ∂(TM T) =
      -∫ s, η s * ∫ t, w t * (Iio s).indicator 1 t ∂(TM T) ∂(TM T) := by
    have hη2 : Integrable (fun p : ℝ × ℝ => η p.1 * (w p.2 * (Iio p.1).indicator 1 p.2))
        ((TM T).prod (TM T)) :=
      hint.bdd_mul (c := B) (hη.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => hB p.1)
    have hsw := integral_integral_swap (f := fun s t => η s * (w t * (Iio s).indicator 1 t)) hη2
    simp_rw [integral_const_mul] at hsw
    rw [hsw, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [hθt t ht, neg_mul, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hst : t < s <;> simp [indicator, hst]
  have hηa : Integrable (fun t => η t * a t) (TM T) :=
    ha.bdd_mul (c := B) hη.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hηF : Integrable (fun s => η s * ∫ t, w t * (Iio s).indicator 1 t ∂(TM T)) (TM T) :=
    hFi.bdd_mul (c := B) hη.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have e3 : ∫ s, η s • (a s - (I + ∫ t, w t * (Iio s).indicator 1 t ∂(TM T))) ∂(TM T) =
      ∫ t, η t * a t ∂(TM T) - ((∫ s, η s ∂(TM T)) * I +
        ∫ s, η s * ∫ t, w t * (Iio s).indicator 1 t ∂(TM T) ∂(TM T)) := by
    have h1 : Integrable (fun s => η s * I +
        η s * ∫ t, w t * (Iio s).indicator 1 t ∂(TM T)) (TM T) := (hηi.mul_const I).add hηF
    rw [← integral_mul_const, ← integral_add (hηi.mul_const I) hηF, ← integral_sub hηa h1]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [smul_eq_mul]
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T)]
  · refine e3.trans ?_
    rw [e1, e2, hθ0'] at hid
    linarith
  · intro s hs'
    rw [image_eq_zero_of_notMem_tsupport fun h => hs' (hs h), zero_smul]

private theorem pq_mixed_smul (c : ℝ) (α : Fin 3 → ℕ) (ψ : E 3 → ℝ) :
    mixedDeriv α (c • ψ) = c • mixedDeriv α ψ := by
  have h1 : ∀ (i : Fin 3) (f : E 3 → ℝ), partialDeriv i (c • f) = c • partialDeriv i f := by
    intro i f
    funext x
    simp only [partialDeriv, Pi.smul_apply]
    rw [fderiv_const_smul_field]
    rfl
  have h2 : ∀ (i : Fin 3) (m : ℕ) (f : E 3 → ℝ),
      (partialDeriv i)^[m] (c • f) = c • (partialDeriv i)^[m] f := by
    intro i m
    induction m with
    | zero => intro f; rfl
    | succ m ih => intro f; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]
  simp only [mixedDeriv]
  induction List.finRange 3 with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, List.foldr_cons, ih, h2]

private theorem pq_exists_scaled (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ℓ : ℝ≥0∞)
    {ψ : E 3 → ℝ} (hψ : IsTestFunctionOn Ω ψ) :
    ∃ c : ℝ, 0 < c ∧ ∃ D, IsSobolevWitness 1 ℓ Ω (c • ψ) D ∧ witnessSobolevNorm 1 ℓ Ω D ≤ 1 := by
  set N := witnessSobolevNorm 1 ℓ Ω fun α => mixedDeriv α ψ with hN
  have hNt : N ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun α hα => ?_).ne
    have hα' : ∑ i, α i ≤ 1 := by
      simp only [multiIndices, Finset.mem_filter] at hα
      exact hα.2
    exact ((smooth_isSobolevWitness hΩ hb 1 ℓ hψ.1 hψ.2.1).2 α hα').1
  refine ⟨(N.toReal + 1)⁻¹, by positivity, _,
    smooth_isSobolevWitness hΩ hb 1 ℓ (contDiff_const.smul hψ.1)
      (hψ.2.1.smul_left (f := fun _ => _)), ?_⟩
  have h1 : witnessSobolevNorm 1 ℓ Ω (fun α => mixedDeriv α ((N.toReal + 1)⁻¹ • ψ)) =
      ENNReal.ofReal (N.toReal + 1)⁻¹ * N := by
    simp only [witnessSobolevNorm, hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pq_mixed_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)]
  refine h1.le.trans ?_
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal
    ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_one.2 ?_
  rw [inv_mul_le_one₀ (by positivity)]
  linarith

private theorem pq_memLp_Q {f : ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T))
    (h : ∀ᵐ t ∂(TM T), eLpNorm (f t) 2 (OM Ω) ≤ C) :
    MemLp (Function.uncurry f) 2 (QM Ω T) := by
  have hf' := hf
  rw [pq_qm] at hf ⊢
  refine (memLp_two_iff_integrable_sq hf).2 ?_
  refine (integrable_prod_iff (hf.pow 2)).2 ⟨?_, ?_⟩
  · filter_upwards [h] with t ht
    have hm : MemLp (f t) 2 (OM Ω) := lt_of_le_of_lt ht hC.lt_top
    exact hm.integrable_sq
  · refine Integrable.of_bound (hf.pow 2).norm.integral_prod_right' (C.toReal * C.toReal) ?_
    filter_upwards [h] with t ht
    have hm : MemLp (f t) 2 (OM Ω) := lt_of_le_of_lt ht hC.lt_top
    have h1 := pq_abs_integral_mul_le hm hm
    have h2 : (eLpNorm (f t) 2 (OM Ω)).toReal ≤ C.toReal := ENNReal.toReal_mono hC ht
    have h3 : ∫ x, ‖(Function.uncurry f ^ 2) (t, x)‖ ∂(OM Ω) = ∫ x, f t x * f t x ∂(OM Ω) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Function.uncurry, sq]
    change ‖∫ x, ‖(Function.uncurry f ^ 2) (t, x)‖ ∂(OM Ω)‖ ≤ _
    rw [h3, Real.norm_eq_abs]
    exact h1.trans (mul_le_mul h2 h2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Bounded weak time derivatives give weak convergence at almost every time. -/
private theorem exists_subseq_slice_tendsto (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ℓ s : ℝ≥0∞} (_hℓ : 1 ≤ ℓ) (hs : 1 < s)
    {us : ℕ → ℝ → E 3 → ℝ} {u₀ : E 3 → ℝ} {uts : ℕ → ℝ → (E 3 → ℝ) → ℝ}
    {u : ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hus : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (us n) u₀ (uts n))
    (hbd : ∀ n, eLpNorm (fun t => dualNorm ℓ Ω fun ζ _ => uts n t ζ) s (TM T) ≤ C)
    (hinf : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (us n t) 2 (OM Ω) ≤ C)
    (hu : MemLp (Function.uncurry u) 2 (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (us n)) (Function.uncurry u)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun j => ∫ x in Ω, us (ns j) t x * f x) atTop (𝓝 (∫ x in Ω, u t x * f x)) := by
  by_cases hT : 0 < T
  swap
  · refine ⟨id, strictMono_id, ?_⟩
    simp [TM, Ioo_eq_empty hT]
  have : IsFiniteMeasure (OM Ω) := ⟨by simpa using hb.measure_lt_top⟩
  obtain ⟨ψ, hψt, hψd⟩ := exists_dense_test_L2 hΩ hb
  choose c hc0 D hD hDn using fun k => pq_exists_scaled hΩ hb ℓ (hψt k)
  have hψ2 : ∀ k, MemLp (ψ k) 2 (OM Ω) := fun k =>
    (smooth_isSobolevWitness hΩ hb 0 2 (hψt k).1 (hψt k).2.1).1
  have hζ2 : ∀ k, MemLp (c k • ψ k) 2 (OM Ω) := fun k => (hψ2 k).const_smul _
  have hζc : ∀ k, Continuous (c k • ψ k) := fun k => (hψt k).1.continuous.const_smul _
  have hζb : ∀ k, ∃ B, ∀ x, ‖(c k • ψ k) x‖ ≤ B := fun k =>
    (hζc k).bounded_above_of_compact_support ((hψt k).2.1.smul_left (f := fun _ => c k))
  have husm := fun n => (hus n).2.1
  have huts := fun n => (hus n).2.2.2.2.1
  have hid := fun n => (hus n).2.2.2.2.2.2
  have hdual : ∀ k n, eLpNorm (fun t => uts n t (c k • ψ k)) s (TM T) ≤ C := fun k n =>
    (eLpNorm_mono_eNorm (huts n _ _ (hD k)) fun t => by
      refine le_trans ?_ (le_of_eq (eNorm_eq_self _).symm)
      exact le_iSup_of_le (c k • ψ k) (le_iSup_of_le (D k) (le_iSup_of_le (hD k)
        (le_iSup_of_le (hDn k) le_rfl)))).trans (hbd n)
  obtain ⟨ns, hns, g, hgm, hgb, hgw⟩ := exists_subseq_wTend (ν := TM T)
    (fun k n t => uts n t (c k • ψ k)) (fun _ => s) (fun _ => hs)
    (fun k n => huts n _ _ (hD k)) (fun _ => C) (fun _ => hC) hdual
  refine ⟨ns, hns, ?_⟩
  have husQ : ∀ n, MemLp (Function.uncurry (us n)) 2 (QM Ω T) := fun n =>
    pq_memLp_Q hC (husm n) (hinf n)
  -- The scalar products with the test functions.
  have ham : ∀ k n, AEStronglyMeasurable (fun t => ∫ x in Ω, us n t x * (c k • ψ k) x) (TM T) :=
    fun k n => pq_slice_meas (husm n) (hζ2 k).aestronglyMeasurable
  have hab : ∀ k n, ∀ᵐ t ∂(TM T), ‖∫ x in Ω, us n t x * (c k • ψ k) x‖ ≤
      C.toReal * (eLpNorm (c k • ψ k) 2 (OM Ω)).toReal := by
    intro k n
    filter_upwards [hinf n] with t ht
    rw [Real.norm_eq_abs]
    refine (pq_abs_integral_mul_le (lt_of_le_of_lt ht hC.lt_top) (hζ2 k)).trans ?_
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC ht) ENNReal.toReal_nonneg
  have hrep : ∀ k n, ∀ᵐ t ∂(TM T), ∫ x in Ω, us n t x * (c k • ψ k) x =
      (∫ x in Ω, u₀ x * (c k • ψ k) x) +
        ∫ r, uts n r (c k • ψ k) * (Iio t).indicator 1 r ∂(TM T) := fun k n =>
    pq_representation hT (Integrable.of_bound (ham k n) _ (hab k n))
      (MemLp.integrable hs.le ((hdual k n).trans_lt hC.lt_top)) (hid n _ _ (hD k))
  have hlim : ∀ k, ∀ᵐ t ∂(TM T), Tendsto (fun j => ∫ x in Ω, us (ns j) t x * (c k • ψ k) x) atTop
      (𝓝 ((∫ x in Ω, u₀ x * (c k • ψ k) x) +
        ∫ r, g k r * (Iio t).indicator 1 r ∂(TM T))) := by
    intro k
    filter_upwards [ae_all_iff.2 fun n => hrep k n] with t ht
    simp_rw [ht]
    refine tendsto_const_nhds.add (hgw k _ (measurable_one.indicator measurableSet_Iio) ⟨1, ?_⟩)
    intro x
    by_cases hx : x < t <;> simp [indicator, hx]
  have hae : ∀ k, ∀ᵐ t ∂(TM T), (∫ x in Ω, u₀ x * (c k • ψ k) x) +
      ∫ r, g k r * (Iio t).indicator 1 r ∂(TM T) = ∫ x in Ω, u t x * (c k • ψ k) x := by
    intro k
    obtain ⟨h1, h2⟩ := wTend_of_ae_tendsto (ν := TM T) (fun j => ham k (ns j))
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top)
      (fun j => eLpNorm_le_of_ae_bound (ham k (ns j)) (hab k (ns j))) (hlim k)
    have hprod : ∀ {f : ℝ → E 3 → ℝ}, MemLp (Function.uncurry f) 2 (QM Ω T) →
        Integrable (fun z : ℝ × E 3 => f z.1 z.2 * (c k • ψ k) z.2) ((TM T).prod (OM Ω)) := by
      intro f hf
      obtain ⟨B, hB⟩ := hζb k
      rw [pq_qm] at hf
      have h := hf.integrable one_le_two
      refine (h.bdd_mul (c := B) ((hζc k).comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun z => hB z.2)).congr (ae_of_all _ fun z => ?_)
      exact mul_comm _ _
    have hfub : ∀ {f : ℝ → E 3 → ℝ}, MemLp (Function.uncurry f) 2 (QM Ω T) →
        ∀ θ : ℝ → ℝ, Measurable θ → (∃ B : ℝ, ∀ x, |θ x| ≤ B) →
        ∫ z, Function.uncurry f z * (θ z.1 * (c k • ψ k) z.2) ∂(QM Ω T) =
          ∫ t, (∫ x in Ω, f t x * (c k • ψ k) x) * θ t ∂(TM T) := by
      intro f hf θ hθ hθb
      obtain ⟨B, hB⟩ := hθb
      have h := (hprod hf).bdd_mul (c := B) (hθ.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z => hB z.1)
      have h3 := integral_prod _ h
      rw [pq_qm]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (h3.trans ?_)
      · simp only [Function.uncurry, Function.comp]
        ring
      · refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [Function.comp]
        rw [integral_const_mul, mul_comm]
    refine ae_eq_of_wTend (ν := TM T) (h1.integrable one_le_two) (hprod hu).integral_prod_left h2 ?_
    intro θ hθ hθb
    have h3 := (hw (fun z => θ z.1 * (c k • ψ k) z.2) ?_ ?_).comp hns.tendsto_atTop
    · rw [hfub hu θ hθ hθb] at h3
      exact h3.congr fun j => hfub (husQ (ns j)) θ hθ hθb
    · exact (hθ.comp measurable_fst).mul ((hζc k).measurable.comp measurable_snd)
    · obtain ⟨B, hB⟩ := hθb
      obtain ⟨B', hB'⟩ := hζb k
      refine ⟨B * B', fun z => ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hB _) (hB' _) (abs_nonneg _) ((abs_nonneg _).trans (hB z.1))
  filter_upwards [ae_all_iff.2 hlim, ae_all_iff.2 hae, pq_slice_memLp hu,
    ae_all_iff.2 hinf] with t h1 h2 h3 h4
  intro f hf
  refine pq_dense_limit hC (fun j => (h4 (ns j)).trans_lt hC.lt_top) (fun j => h4 (ns j)) h3 hψ2
    hψd (fun k => ?_) hf
  have h5 := (h1 k)
  rw [h2 k] at h5
  have h6 : ∀ b : E 3 → ℝ, ∫ x in Ω, b x * (c k • ψ k) x = c k * ∫ x in Ω, b x * ψ k x := by
    intro b
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h6] at h5
  have h7 := h5.const_mul (c k)⁻¹
  simpa [← mul_assoc, inv_mul_cancel₀ (hc0 k).ne'] using h7
end PartF2

/-! ### Identities satisfied by the approximating solutions -/

/-- The limit of the approximating solutions, with the modes of convergence. -/
private structure Pack {M : Model 3} {K : ℝ} {χs bs : ℕ → ℝ} {Ω : Set (E 3)} {T : ℝ}
    {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
    (S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n))
    (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
    (Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ)
    (Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ) : Prop where
  wφ : WTend (QM Ω T) (fun n => Function.uncurry (φs n)) (Function.uncurry φ)
  wDφ : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 3 →
    WTend (QM Ω T) (fun n => Function.uncurry ((S n).Dφ α)) (Function.uncurry (Dφ α))
  wμ : WTend (QM Ω T) (fun n => Function.uncurry (μs n)) (Function.uncurry μ)
  wDμ : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
    WTend (QM Ω T) (fun n => Function.uncurry ((S n).Dμ α)) (Function.uncurry (Dμ α))
  wσ : WTend (QM Ω T) (fun n => Function.uncurry (σs n)) (Function.uncurry σ)
  wDσ : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
    WTend (QM Ω T) (fun n => Function.uncurry ((S n).Dσ α)) (Function.uncurry (Dσ α))
  wp : WTend (QM Ω T) (fun n => Function.uncurry (ps n)) (Function.uncurry p)
  wDp : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 2 →
    WTend (QM Ω T) (fun n => Function.uncurry ((S n).Dp α)) (Function.uncurry (Dp α))
  wv : ∀ i, WTend (QM Ω T) (fun n => Function.uncurry (vs n i)) (Function.uncurry (v i))
  wDv : ∀ i, ∀ α : Fin 3 → ℕ, ∑ k, α k ≤ 1 →
    WTend (QM Ω T) (fun n => Function.uncurry ((S n).Dv i α)) (Function.uncurry (Dv i α))
  sφ : Tendsto (fun n => eLpNorm (Function.uncurry (φs n) - Function.uncurry φ) 2 (QM Ω T))
    atTop (𝓝 0)
  sDφ : ∀ i : Fin 3, Tendsto (fun n => eLpNorm (Function.uncurry ((S n).Dφ (Pi.single i 1)) -
    Function.uncurry (Dφ (Pi.single i 1))) 2 (QM Ω T)) atTop (𝓝 0)
  sσ : Tendsto (fun n => eLpNorm (Function.uncurry (σs n) - Function.uncurry σ) 2 (QM Ω T))
    atTop (𝓝 0)
  aφ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => φs n z.1 z.2) atTop (𝓝 (φ z.1 z.2))
  aσ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => σs n z.1 z.2) atTop (𝓝 (σ z.1 z.2))
  bφ1 : IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ
  bφ3 : IsBochnerSobolev 3 2 2 Ω T φ Dφ
  bσ0 : IsBochnerSobolev 0 2 ⊤ Ω T σ Dσ
  bσ1 : IsBochnerSobolev 1 2 2 Ω T σ Dσ
  bμ : IsBochnerSobolev 1 2 2 Ω T μ Dμ
  bp1 : IsBochnerSobolev 1 2 (8 / 5) Ω T p Dp
  bp2 : IsBochnerSobolev 2 2 (8 / 7) Ω T p Dp
  mv : ∀ i, MemLp (Function.uncurry (v i)) 2 (QM Ω T)
  bv : ∀ i, IsBochnerSobolev 1 2 (8 / 7) Ω T (v i) (Dv i)

/-- The right-hand side of the equation for `φ`. -/
private noncomputable def rhsφ (M : Model 3) (Ω : Set (E 3)) (φ μ σ : ℝ → E 3 → ℝ)
    (v : Fin 3 → ℝ → E 3 → ℝ) (Dμ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) (t : ℝ) (ζ : E 3 → ℝ)
    (Dζ : (Fin 3 → ℕ) → E 3 → ℝ) : ℝ :=
  ∫ x in Ω, (-(M.m (φ t x) * ∑ i, Dμ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
    M.Γφ (φ t x) (μ t x) (σ t x) * ζ x + φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x)

/-- The volume part of the right-hand side of the equation for `σ`. -/
private noncomputable def rhsσ (M : Model 3) (χ : ℝ) (Ω : Set (E 3)) (φ μ σ : ℝ → E 3 → ℝ)
    (v : Fin 3 → ℝ → E 3 → ℝ) (Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) (t : ℝ) (ζ : E 3 → ℝ)
    (Dζ : (Fin 3 → ℕ) → E 3 → ℝ) : ℝ :=
  ∫ x in Ω, (-(M.n (φ t x) * ∑ i, (M.D * Dσ (Pi.single i 1) t x -
      χ * Dφ (Pi.single i 1) t x) * Dζ (Pi.single i 1) x) -
    M.S (φ t x) (μ t x) (σ t x) * ζ x + σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x)

/-! ### The stationary equations in the limit -/

section PartG
variable {M : Model 3} {K : ℝ} {Ω : Set (E 3)} {T : ℝ}

private theorem pg_fin (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (OM Ω) :=
  ⟨by simpa using hb.measure_lt_top⟩

private theorem pg_prod : (TM T).prod (OM Ω) = QM Ω T := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private theorem pg_finQ (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (QM Ω T) := by
  have := pg_fin hb
  rw [← pg_prod]
  infer_instance

private theorem pg_aesm_slice {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    ∀ᵐ t ∂(TM T), AEStronglyMeasurable (f t) (OM Ω) := by
  rw [← pg_prod] at hf
  exact hf.prodMk_left

private theorem pg_ae_slice {q : ℝ × E 3 → Prop} (h : ∀ᵐ z ∂(QM Ω T), q z) :
    ∀ᵐ t ∂(TM T), ∀ᵐ x ∂(OM Ω), q (t, x) := by
  rw [← pg_prod] at h
  exact Measure.ae_ae_of_ae_prod h

private theorem pg_ae_unslice {f g : ℝ × E 3 → ℝ}
    (hf : AEStronglyMeasurable f (QM Ω T)) (hg : AEStronglyMeasurable g (QM Ω T))
    (h : ∀ᵐ t ∂(TM T), ∀ᵐ x ∂(OM Ω), f (t, x) = g (t, x)) : f =ᵐ[QM Ω T] g := by
  have hm := (hf.sub hg).eNorm
  have h0 : ∫⁻ z, ‖(f - g) z‖ₑ ∂(QM Ω T) = 0 := by
    rw [← pg_prod] at hm ⊢
    rw [lintegral_prod _ hm]
    have : ∀ᵐ t ∂(TM T), ∫⁻ x, ‖(f - g) (t, x)‖ₑ ∂(OM Ω) = 0 := by
      filter_upwards [h] with t ht
      rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
      filter_upwards [ht] with x hx
      simp [hx]
    rw [lintegral_congr_ae this, lintegral_zero]
  rw [lintegral_eq_zero_iff' hm] at h0
  filter_upwards [h0] with z hz
  have : (f - g) z = 0 := by simpa using hz
  exact sub_eq_zero.mp this

private theorem pg_eLpNorm_prod {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    eLpNorm (Function.uncurry f) 2 (QM Ω T) =
      eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 2 (TM T) := by
  have hm := hf.eNorm.pow_const (2 : ℝ)
  have h1 : ∫⁻ z, ‖Function.uncurry f z‖ₑ ^ (2 : ℝ) ∂(QM Ω T) =
      ∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω) ∂(TM T) := by
    rw [← pg_prod] at hm ⊢
    rw [lintegral_prod _ hm]
    rfl
  have h2 : AEMeasurable (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) (TM T) := by
    rw [← pg_prod] at hm
    exact hm.lintegral_prod_right'
  have h3 : (fun t => eLpNorm (f t) 2 (OM Ω)) =ᵐ[TM T]
      fun t => (∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) ^ (1 / 2 : ℝ) := by
    filter_upwards [pg_aesm_slice hf] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) ht]
    simp
  have h4 : AEStronglyMeasurable (fun t => eLpNorm (f t) 2 (OM Ω)) (TM T) :=
    ((h2.pow_const _).aestronglyMeasurable).congr h3.symm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) h4]
  simp only [ENNReal.toReal_ofNat]
  rw [h1]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h3] with t ht
  rw [ht, eNorm_eq_self, ← ENNReal.rpow_mul]
  norm_num

private theorem pg_wsn_le {k : ℕ} {D : (Fin 3 → ℕ) → E 3 → ℝ} {α : Fin 3 → ℕ}
    (hα : ∑ i, α i ≤ k) : eLpNorm (D α) 2 (OM Ω) ≤ witnessSobolevNorm k 2 Ω D := by
  refine Finset.single_le_sum (f := fun α => eLpNorm (D α) 2 (volume.restrict Ω))
    (fun _ _ => zero_le) ?_
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα), hα⟩

private theorem pg_aesm_norm {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    AEStronglyMeasurable (fun t => eLpNorm (f t) 2 (OM Ω)) (TM T) := by
  have hm : AEMeasurable (fun z => ‖Function.uncurry f z‖ₑ ^ (2 : ℝ)) ((TM T).prod (OM Ω)) := by
    rw [pg_prod]
    exact hf.eNorm.pow_const (2 : ℝ)
  refine ((hm.lintegral_prod_right'.pow_const (1 / 2 : ℝ)).aestronglyMeasurable).congr ?_
  filter_upwards [pg_aesm_slice hf] with t ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) ht]
  simp

private theorem pg_lint {g : ℝ → ℝ≥0∞} {s : ℝ≥0∞} (hs : 1 ≤ s) (h : eLpNorm g s (TM T) < ⊤) :
    ∫⁻ t, g t ∂(TM T) < ⊤ := by
  have h' : MemLp g s (TM T) := h
  have h1 := (h'.mono_exponent hs).eLpNorm_lt_top
  rw [eLpNorm_one_eq_lintegral_eNorm h'.aestronglyMeasurable] at h1
  simpa using h1

private theorem pg_bound {k : ℕ} {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (h : IsBochnerSobolev k 2 2 Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    eLpNorm (Function.uncurry (D α)) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  rw [pg_eLpNorm_prod (h.2.1 α hα)]
  refine eLpNorm_mono_eNorm_ae (pg_aesm_norm (h.2.1 α hα)) ?_
  filter_upwards with t
  simp only [eNorm_eq_self]
  exact pg_wsn_le (D := fun α => D α t) hα

private theorem pg_integrable_D (hb : Bornology.IsBounded Ω) {k : ℕ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (h : IsBochnerSobolev k 2 s Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    Integrable (Function.uncurry (D α)) (QM Ω T) := by
  have := pg_fin hb
  refine ⟨h.2.1 α hα, ?_⟩
  have hm : AEMeasurable (fun z => ‖Function.uncurry (D α) z‖ₑ) ((TM T).prod (OM Ω)) := by
    rw [pg_prod]
    exact (h.2.1 α hα).eNorm
  have hN := pg_lint hs h.2.2.2
  unfold HasFiniteIntegral
  rw [← pg_prod, lintegral_prod _ hm]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun t =>
    witnessSobolevNorm k 2 Ω (fun α => D α t) * (OM Ω) univ ^ (1 / 2 : ℝ)) ?_) ?_
  · filter_upwards [pg_aesm_slice (h.2.1 α hα)] with t ht
    change ∫⁻ x, ‖D α t x‖ₑ ∂(OM Ω) ≤ _
    rw [← eLpNorm_one_eq_lintegral_eNorm ht]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num) ht).trans ?_
    norm_num
    gcongr
    exact pg_wsn_le (D := fun α => D α t) hα
  · rw [lintegral_mul_const' _ _ (by finiteness)]
    exact ENNReal.mul_lt_top hN (by finiteness)

private theorem pg_memLp_D {k : ℕ} {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (h : IsBochnerSobolev k 2 2 Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    MemLp (Function.uncurry (D α)) 2 (QM Ω T) := (pg_bound h hα).trans_lt h.2.2.2

private theorem pg_eq_zero (hΩ : IsOpen Ω) {k : ℕ} {s : ℝ≥0∞} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 s Ω T u D) :
    Function.uncurry u =ᵐ[QM Ω T] Function.uncurry (D 0) := by
  apply pg_ae_unslice h.1 (h.2.1 0 (by simp))
  filter_upwards [h.2.2.1] with t ht
  exact weakDeriv_unique hΩ
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self (ht.2 0 (by simp)).2.1)
    (ht.2 0 (by simp)).2

private theorem pg_bound_u (hΩ : IsOpen Ω) {k : ℕ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 2 Ω T u D) :
    eLpNorm (Function.uncurry u) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  rw [eLpNorm_congr_ae (pg_eq_zero hΩ h)]
  exact pg_bound h (by simp)

private theorem pg_memLp_u (hΩ : IsOpen Ω) {k : ℕ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 2 Ω T u D) :
    MemLp (Function.uncurry u) 2 (QM Ω T) := (pg_bound_u hΩ h).trans_lt h.2.2.2

private theorem pg_memLp_slice {f : ℝ → E 3 → ℝ} (h : MemLp (Function.uncurry f) 2 (QM Ω T)) :
    ∀ᵐ t ∂(TM T), MemLp (f t) 2 (OM Ω) := by
  have h' := h.eLpNorm_lt_top
  rw [pg_eLpNorm_prod h.aestronglyMeasurable] at h'
  exact ae_lt_top' (pg_aesm_norm h.aestronglyMeasurable).aemeasurable
    (pg_lint (by norm_num) h').ne

private theorem pg_memLp_of_slices {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) {s : ℝ≥0∞} (hs : 2 ≤ s)
    (h : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) < ⊤) :
    MemLp (Function.uncurry f) 2 (QM Ω T) := by
  unfold MemLp
  rw [pg_eLpNorm_prod hf]
  have h' : MemLp (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) := h
  exact (h'.mono_exponent hs).eLpNorm_lt_top

/-! Algebra of weak convergence. -/

private theorem pg_wTend_congr {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f f' : ℕ → X → ℝ} {g g' : X → ℝ} (h : WTend ν f g) (hf : ∀ n, f n =ᵐ[ν] f' n)
    (hg : g =ᵐ[ν] g') : WTend ν f' g' := by
  intro θ hθ hB
  have e : ∫ x, g' x * θ x ∂ν = ∫ x, g x * θ x ∂ν :=
    integral_congr_ae (hg.symm.mul (ae_eq_refl θ))
  rw [e]
  refine (h θ hθ hB).congr fun n => ?_
  exact integral_congr_ae ((hf n).mul (ae_eq_refl θ))

private theorem pg_int_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {f θ : X → ℝ}
    (hf : Integrable f ν) (hθ : Measurable θ) (hB : ∃ B : ℝ, ∀ x, |θ x| ≤ B) :
    Integrable (fun x => f x * θ x) ν := by
  obtain ⟨B, hB⟩ := hB
  exact hf.mul_bdd (c := B) hθ.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hB x)

private theorem pg_wTend_add {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f f' : ℕ → X → ℝ} {g g' : X → ℝ} (h : WTend ν f g) (h' : WTend ν f' g')
    (hf : ∀ n, Integrable (f n) ν) (hf' : ∀ n, Integrable (f' n) ν) (hg : Integrable g ν)
    (hg' : Integrable g' ν) :
    WTend ν (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  intro θ hθ hB
  simp only [add_mul]
  rw [integral_add (pg_int_mul hg hθ hB) (pg_int_mul hg' hθ hB)]
  simp_rw [fun n => integral_add (pg_int_mul (hf n) hθ hB) (pg_int_mul (hf' n) hθ hB)]
  exact (h θ hθ hB).add (h' θ hθ hB)

private theorem pg_wTend_cmul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (h : WTend ν f g) {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) : WTend ν (fun n x => c n * f n x) (fun x => c₀ * g x) := by
  intro θ hθ hB
  simp only [mul_assoc, integral_const_mul]
  exact hc.mul (h θ hθ hB)

private theorem pg_wTend_const {X : Type*} [MeasurableSpace X] {ν : Measure X} (g : X → ℝ) :
    WTend ν (fun _ => g) g := fun _ _ _ => tendsto_const_nhds

private theorem pg_sum_single (i : Fin 3) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ k := by
  simpa using hk

/-- A function whose pairings with `L²` functions are those of an `L²` function agrees with it. -/
private theorem pg_ae_eq_of_pair {ν : Measure (E 3)} [IsFiniteMeasure ν] {f F : E 3 → ℝ}
    (hf : MemLp f 2 ν) (hF : AEStronglyMeasurable F ν)
    (h : ∀ w, MemLp w 2 ν → ∫ x, f x * w x ∂ν = ∫ x, F x * w x ∂ν) : f =ᵐ[ν] F := by
  set G := hF.mk F with hG
  have hGm : Measurable G := hF.stronglyMeasurable_mk.measurable
  have hFG : F =ᵐ[ν] G := hF.ae_eq_mk
  have key : ∀ R : ℕ, ∀ᵐ x ∂ν, |G x| ≤ R → f x = G x := by
    intro R
    let A : Set (E 3) := {x | |G x| ≤ R}
    have hA : MeasurableSet A :=
      measurableSet_le (continuous_abs.measurable.comp hGm) measurable_const
    have hGA : MemLp (A.indicator G) 2 ν := by
      refine MemLp.of_bound (hGm.indicator hA).aestronglyMeasurable R (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact hx
      · simp [hx]
    let w : E 3 → ℝ := fun x => A.indicator f x - A.indicator G x
    have hw : MemLp w 2 ν := (hf.indicator hA.nullMeasurableSet).sub hGA
    have h1 := h w hw
    have h2 : ∫ x, F x * w x ∂ν = ∫ x, A.indicator G x * w x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hFG] with x hx
      by_cases hxA : x ∈ A <;> simp [w, hxA, hx]
    have h3 : ∫ x, f x * w x ∂ν = ∫ x, A.indicator f x * w x ∂ν := by
      congr 1
      ext x
      by_cases hxA : x ∈ A <;> simp [w, hxA]
    rw [h2, h3] at h1
    have h4 : ∫ x, w x * w x ∂ν = 0 := by
      have e : ∀ x, w x * w x = A.indicator f x * w x - A.indicator G x * w x := by
        intro x
        simp only [w]
        ring
      have i1 : Integrable (fun x => A.indicator f x * w x) ν :=
        (hf.indicator hA.nullMeasurableSet).integrable_mul hw
      have i2 : Integrable (fun x => A.indicator G x * w x) ν := hGA.integrable_mul hw
      simp_rw [e]
      rw [integral_sub i1 i2, h1, sub_self]
    rw [integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hw.integrable_mul hw)] at h4
    filter_upwards [h4] with x hx hxA
    have : w x = 0 := by simpa using hx
    have hxA' : x ∈ A := hxA
    simp only [w, hxA', indicator_of_mem] at this
    linarith
  filter_upwards [ae_all_iff.mpr key, hFG] with x hx hx'
  obtain ⟨R, hR⟩ := exists_nat_ge |G x|
  rw [hx R hR, hx']

private theorem velocity_ae {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (hΩ : IsBoundedC3Domain Ω) (S : RS M K χ b Ω T φ μ σ p v) :
    ∀ᵐ t ∂(TM T), ∀ i, ∀ᵐ x ∂(OM Ω), v i t x =
      -(K * (S.Dp (Pi.single i 1) t x -
        (μ t x + χ * σ t x) * S.Dφ (Pi.single i 1) t x)) := by
  have := pg_fin hΩ.2.1
  have hv : ∀ᵐ t ∂(TM T), ∀ i, MemLp (v i t) 2 (OM Ω) := by
    rw [ae_all_iff]
    exact fun i => pg_memLp_slice (pg_memLp_of_slices (S.v_l2 i).1 le_rfl (S.v_l2 i).2)
  filter_upwards [hv, S.eq_v, S.p_h1.2.2.1, S.φ_l2_h3.2.2.1, S.μ_l2_h1.2.2.1, S.σ_l2_h1.2.2.1]
    with t hvt he hp hφ hμ hσ i
  refine pg_ae_eq_of_pair (hvt i) ?_ ?_
  · exact ((((hp.2 _ (pg_sum_single i 1 le_rfl)).1.aestronglyMeasurable).sub
      (((hμ.1.aestronglyMeasurable).add (hσ.1.aestronglyMeasurable.const_mul χ)).mul
        (hφ.2 _ (pg_sum_single i 3 (by norm_num))).1.aestronglyMeasurable)).const_mul K).neg
  · intro w hw
    have h1 := he (fun j => if j = i then w else 0) (fun j => by
      by_cases hj : j = i
      · simpa [hj] using hw
      · simp [hj])
    have e : ∀ (a : Fin 3 → ℝ) (x : E 3),
        ∑ j, a j * (if j = i then w else (0 : E 3 → ℝ)) x = a i * w x := by
      intro a x
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [integral_congr_ae (ae_of_all _ fun x => e (fun j => v j t x) x),
      integral_congr_ae (ae_of_all _ fun x => e (fun j => -(K * (S.Dp (Pi.single j 1) t x -
        (μ t x + χ * σ t x) * S.Dφ (Pi.single j 1) t x))) x)] at h1
    exact h1

private theorem pg_mono_witness {k l : ℕ} (hkl : k ≤ l) {ℓ : ℝ≥0∞} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness l ℓ Ω u D) :
    IsSobolevWitness k ℓ Ω u D := ⟨h.1, fun α hα => h.2 α (hα.trans hkl)⟩

private theorem pg_ae_bdd {u : E 3 → ℝ} (h : eLpNorm u ⊤ (OM Ω) < ⊤) :
    ∃ R : ℝ, ∀ᵐ x ∂(OM Ω), |u x| ≤ R := by
  have hm : AEStronglyMeasurable u (OM Ω) := MemLp.aestronglyMeasurable (p := ⊤) h
  rw [eLpNorm_exponent_top hm] at h
  refine ⟨(eLpNormEssSup u (OM Ω)).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := OM Ω)] with x hx
  have := ENNReal.toReal_mono h.ne hx
  simpa using this

private theorem potential_ae {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (hΩ : IsBoundedC3Domain Ω) (hχ : CoefficientAssumptions M χ)
    (S : RS M K χ b Ω T φ μ σ p v) :
    ∀ᵐ t ∂(TM T), ∀ᵐ x ∂(OM Ω), M.A * deriv M.Ψ (φ t x) =
      μ t x + M.B * (∑ i : Fin 3, S.Dφ (Pi.single i 1 + Pi.single i 1) t x) + χ * σ t x := by
  have := pg_fin hΩ.2.1
  have hO : IsOpen Ω := hΩ.2.2.1
  have hΨ : Continuous (deriv M.Ψ) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hχ
    exact h.continuous_deriv (by norm_num)
  obtain ⟨C, hC, hLinf⟩ := exists_linfty_bound (isBoundedLipschitzDomain_of_c3 hΩ) hΩ.1.nonempty
  filter_upwards [S.eq_μ, S.φ_l2_h3.2.2.1, S.μ_l2_h1.2.2.1, S.σ_l2_h1.2.2.1] with t he hφ hμ hσ
  have hφ2 := pg_mono_witness (by norm_num : 2 ≤ 3) hφ
  have hN : witnessSobolevNorm 2 2 Ω (fun α => S.Dφ α t) < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun α hα => ?_
    simp only [multiIndices, Finset.mem_filter] at hα
    exact (hφ2.2 α hα.2).1.eLpNorm_lt_top
  obtain ⟨R, hR⟩ := pg_ae_bdd ((hLinf _ _ hφ2).trans_lt (ENNReal.mul_lt_top hC.lt_top hN))
  have hΨ2 : MemLp (fun x => deriv M.Ψ (φ t x)) 2 (OM Ω) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hΨ.continuousOn
    refine MemLp.of_bound (hΨ.comp_aestronglyMeasurable hφ.1.aestronglyMeasurable) B ?_
    filter_upwards [hR] with x hx
    exact hB _ (abs_le.mp hx)
  have hDi : ∀ i : Fin 3, IsSobolevWitness 2 2 Ω (S.Dφ (Pi.single i 1) t)
      (fun α => S.Dφ (α + Pi.single i 1) t) := fun i =>
    isSobolevWitness_deriv hO (by norm_num) (D := fun α => S.Dφ α t) hφ i
  have hD2 : ∀ i : Fin 3, MemLp (S.Dφ (Pi.single i 1 + Pi.single i 1) t) 2 (OM Ω) := fun i =>
    ((hDi i).2 _ (pg_sum_single i 2 (by norm_num))).1
  have hsum : MemLp (fun x => ∑ i : Fin 3, S.Dφ (Pi.single i 1 + Pi.single i 1) t x) 2 (OM Ω) :=
    memLp_finsetSum _ fun i _ => hD2 i
  set g : E 3 → ℝ := fun x => M.A * deriv M.Ψ (φ t x) -
    (μ t x + M.B * (∑ i : Fin 3, S.Dφ (Pi.single i 1 + Pi.single i 1) t x) + χ * σ t x) with hg
  have hgm : MemLp g 2 (OM Ω) :=
    (hΨ2.const_mul _).sub ((hμ.1.add (hsum.const_mul _)).add (hσ.1.const_mul _))
  have key : ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ x in Ω, ψ x • g x = 0 := by
    intro ψ hψ hc hs
    have hw := smooth_isSobolevWitness hO hΩ.2.1 1 2 hψ hc
    have h1 := he ψ _ hw
    have hψ2 : MemLp ψ 2 (OM Ω) := hw.1
    have hdψ : ∀ i : Fin 3, MemLp (mixedDeriv (Pi.single i 1) ψ) 2 (OM Ω) := fun i =>
      (hw.2 _ (pg_sum_single i 1 le_rfl)).1
    have hparts : ∀ i : Fin 3, ∫ x in Ω, S.Dφ (Pi.single i 1) t x *
        mixedDeriv (Pi.single i 1) ψ x =
        -∫ x in Ω, S.Dφ (Pi.single i 1 + Pi.single i 1) t x * ψ x := by
      intro i
      have := ((hDi i).2 _ (pg_sum_single i 2 (by norm_num))).2.2.2 ψ ⟨hψ, hc, hs⟩
      simpa using this
    have hI1 : Integrable (fun x => M.A * deriv M.Ψ (φ t x) * ψ x) (OM Ω) :=
      (hΨ2.const_mul M.A).integrable_mul hψ2
    have hI2 : ∀ i : Fin 3, Integrable (fun x => S.Dφ (Pi.single i 1) t x *
        mixedDeriv (Pi.single i 1) ψ x) (OM Ω) := fun i =>
      ((hφ.2 _ (pg_sum_single i 3 (by norm_num))).1).integrable_mul (hdψ i)
    have hI3 : Integrable (fun x => χ * σ t x * ψ x) (OM Ω) :=
      (hσ.1.const_mul χ).integrable_mul hψ2
    have hI4 : ∀ i : Fin 3, Integrable (fun x => S.Dφ (Pi.single i 1 + Pi.single i 1) t x *
        ψ x) (OM Ω) := fun i => (hD2 i).integrable_mul hψ2
    have hI5 : Integrable (fun x => μ t x * ψ x) (OM Ω) := hμ.1.integrable_mul hψ2
    have hI2s : Integrable (fun x => M.B * ∑ i : Fin 3, S.Dφ (Pi.single i 1) t x *
        mixedDeriv (Pi.single i 1) ψ x) (OM Ω) :=
      (integrable_finsetSum _ fun i _ => hI2 i).const_mul M.B
    have hI12 : Integrable (fun x => M.A * deriv M.Ψ (φ t x) * ψ x + M.B * ∑ i : Fin 3,
        S.Dφ (Pi.single i 1) t x * mixedDeriv (Pi.single i 1) ψ x) (OM Ω) := hI1.add hI2s
    have hI4s : Integrable (fun x => M.B * ∑ i : Fin 3,
        S.Dφ (Pi.single i 1 + Pi.single i 1) t x * ψ x) (OM Ω) :=
      (integrable_finsetSum _ fun i _ => hI4 i).const_mul M.B
    have hI54 : Integrable (fun x => μ t x * ψ x + M.B * ∑ i : Fin 3,
        S.Dφ (Pi.single i 1 + Pi.single i 1) t x * ψ x) (OM Ω) := hI5.add hI4s
    have hI543 : Integrable (fun x => μ t x * ψ x + M.B * (∑ i : Fin 3,
        S.Dφ (Pi.single i 1 + Pi.single i 1) t x * ψ x) + χ * σ t x * ψ x) (OM Ω) :=
      hI54.add hI3
    rw [integral_sub hI12 hI3, integral_add hI1 hI2s, integral_const_mul,
      integral_finsetSum _ fun i _ => hI2 i] at h1
    simp_rw [hparts] at h1
    have e : ∀ x, ψ x • g x = M.A * deriv M.Ψ (φ t x) * ψ x - (μ t x * ψ x +
        M.B * (∑ i : Fin 3, S.Dφ (Pi.single i 1 + Pi.single i 1) t x * ψ x) +
        χ * σ t x * ψ x) := by
      intro x
      simp only [hg, smul_eq_mul, ← Finset.sum_mul]
      ring
    simp_rw [e]
    rw [integral_sub hI1 hI543, integral_add hI54 hI3, integral_add hI5 hI4s,
      integral_const_mul, integral_finsetSum _ fun i _ => hI4 i, h1, Finset.sum_neg_distrib]
    ring
  have hz := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
    (hgm.integrable (by norm_num)).integrableOn.locallyIntegrableOn key
  filter_upwards [hz, ae_restrict_mem hO.measurableSet] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

private theorem divergence_ae {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T) (hK : 0 < K)
    (S : RS M K χ b Ω T φ μ σ p v) :
    ∀ᵐ t ∂(TM T), ∀ ζ Dζ, IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, (M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x) = 0 := by
  have := pg_fin hΩ.2.1
  have hv : ∀ᵐ t ∂(TM T), ∀ i, MemLp (v i t) 2 (OM Ω) := by
    rw [ae_all_iff]
    exact fun i => pg_memLp_slice (pg_memLp_of_slices (S.v_l2 i).1 le_rfl (S.v_l2 i).2)
  filter_upwards [hv, S.eq_p, velocity_ae hΩ S, S.p_h1.2.2.1, hM.2.1]
    with t hvt he hve hp hΓ ζ Dζ hζ
  have h1 := he ζ Dζ hζ
  have hζ' : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 2 (OM Ω) := fun i =>
    (hζ.2 _ (pg_sum_single i 1 le_rfl)).1
  have hP : ∀ i : Fin 3, MemLp (S.Dp (Pi.single i 1) t) 2 (OM Ω) := fun i =>
    (hp.2 _ (pg_sum_single i 1 le_rfl)).1
  have hI1 : Integrable (fun x => ∑ i, S.Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x)
      (OM Ω) := integrable_finsetSum _ fun i _ => (hP i).integrable_mul (hζ' i)
  have hI2 : Integrable (fun x => M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x)
      (OM Ω) := (hΓ.1.integrable_mul hζ.1).add
        (integrable_finsetSum _ fun i _ => (hvt i).integrable_mul (hζ' i))
  have h2 : ∫ x in Ω, (1 / K * M.Γv t x * ζ x + (μ t x + χ * σ t x) *
      ∑ i, S.Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) =
      ∫ x in Ω, ((∑ i, S.Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
        1 / K * (M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x)) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hve] with x hx
    have hx' : ∀ i : Fin 3, (μ t x + χ * σ t x) * S.Dφ (Pi.single i 1) t x =
        S.Dp (Pi.single i 1) t x + 1 / K * v i t x := by
      intro i
      rw [hx i]
      field_simp
      ring
    have e : (μ t x + χ * σ t x) * ∑ i, S.Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
        ∑ i, (S.Dp (Pi.single i 1) t x + 1 / K * v i t x) * Dζ (Pi.single i 1) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx' i]
      ring
    rw [e]
    simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [h2, integral_add hI1 (hI2.const_mul _), integral_const_mul] at h1
  have h3 : 1 / K * ∫ x in Ω, (M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x) = 0 := by
    linarith
  exact (mul_eq_zero.mp h3).resolve_left (by positivity)

private theorem pg_holder {ν : Measure (E 3)} {f h : E 3 → ℝ} (hf : MemLp f 2 ν)
    (hh : MemLp h 2 ν) : ‖∫ x, f x * h x ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm h 2 ν := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hm : AEStronglyMeasurable (fun x => f x * h x) ν :=
    hf.aestronglyMeasurable.mul hh.aestronglyMeasurable
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hh.aestronglyMeasurable
    hf.aestronglyMeasurable
  have e : (h • f) = fun x => f x * h x := by
    ext x
    simp [mul_comm]
  rw [e, eLpNorm_one_eq_lintegral_eNorm hm, mul_comm] at h1
  exact h1

/-- A linear relation that holds for a dense sequence of witnesses holds for every witness. -/
private theorem pg_extend [IsFiniteMeasure (OM Ω)] {ζs : ℕ → E 3 → ℝ}
    {Ds : ℕ → (Fin 3 → ℕ) → E 3 → ℝ}
    (hs : ∀ k, IsSobolevWitness 1 2 Ω (ζs k) (Ds k) ∧ witnessSobolevNorm 1 2 Ω (Ds k) ≤ 1)
    (hd : ∀ ζ₀ D₀, IsSobolevWitness 1 2 Ω ζ₀ D₀ → witnessSobolevNorm 1 2 Ω D₀ ≤ 1 →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ k, wdist 2 Ω ζ₀ (ζs k) D₀ (Ds k) < ε)
    {g : E 3 → ℝ} {G : Fin 3 → E 3 → ℝ} (hg : MemLp g 2 (OM Ω))
    (hG : ∀ i, MemLp (G i) 2 (OM Ω))
    (h : ∀ k, ∫ x in Ω, (g x * ζs k x + ∑ i, G i x * Ds k (Pi.single i 1) x) = 0)
    {ζ : E 3 → ℝ} {D : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ D) :
    ∫ x in Ω, (g x * ζ x + ∑ i, G i x * D (Pi.single i 1) x) = 0 := by
  -- the integral splits into four pairings
  have split : ∀ (η : E 3 → ℝ) (Y : Fin 3 → E 3 → ℝ), MemLp η 2 (OM Ω) →
      (∀ i, MemLp (Y i) 2 (OM Ω)) → ∫ x in Ω, (g x * η x + ∑ i, G i x * Y i x) =
        (∫ x in Ω, g x * η x) + ∑ i, ∫ x in Ω, G i x * Y i x := by
    intro η Y hη hY
    have i1 : Integrable (fun x => g x * η x) (OM Ω) := hg.integrable_mul hη
    have i2 : ∀ i, Integrable (fun x => G i x * Y i x) (OM Ω) := fun i =>
      (hG i).integrable_mul (hY i)
    rw [integral_add i1 (integrable_finsetSum _ fun i _ => i2 i),
      integral_finsetSum _ fun i _ => i2 i]
  -- the case of norm at most one
  have small : ∀ ζ₀ D₀, IsSobolevWitness 1 2 Ω ζ₀ D₀ → witnessSobolevNorm 1 2 Ω D₀ ≤ 1 →
      ∫ x in Ω, (g x * ζ₀ x + ∑ i, G i x * D₀ (Pi.single i 1) x) = 0 := by
    intro ζ₀ D₀ h₀ hn
    have hD₀ : ∀ i : Fin 3, MemLp (D₀ (Pi.single i 1)) 2 (OM Ω) := fun i =>
      (h₀.2 _ (pg_sum_single i 1 le_rfl)).1
    set B : ℝ≥0∞ := eLpNorm g 2 (OM Ω) + ∑ i, eLpNorm (G i) 2 (OM Ω) with hB
    have hBt : B ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_lt_top.ne, ENNReal.sum_ne_top.mpr fun i _ =>
        (hG i).eLpNorm_lt_top.ne⟩
    have est : ∀ k, ‖∫ x in Ω, (g x * ζ₀ x + ∑ i, G i x * D₀ (Pi.single i 1) x)‖ₑ ≤
        B * wdist 2 Ω ζ₀ (ζs k) D₀ (Ds k) := by
      intro k
      have hDk : ∀ i : Fin 3, MemLp (Ds k (Pi.single i 1)) 2 (OM Ω) := fun i =>
        ((hs k).1.2 _ (pg_sum_single i 1 le_rfl)).1
      have hd0 : MemLp (ζ₀ - ζs k) 2 (OM Ω) := h₀.1.sub (hs k).1.1
      have hdi : ∀ i : Fin 3, MemLp (D₀ (Pi.single i 1) - Ds k (Pi.single i 1)) 2 (OM Ω) :=
        fun i => (hD₀ i).sub (hDk i)
      have e : ∫ x in Ω, (g x * ζ₀ x + ∑ i, G i x * D₀ (Pi.single i 1) x) =
          (∫ x in Ω, g x * (ζ₀ - ζs k) x) +
            ∑ i : Fin 3, ∫ x in Ω, G i x * (D₀ (Pi.single i 1) - Ds k (Pi.single i 1)) x := by
        have hk := h k
        rw [split _ _ (hs k).1.1 hDk] at hk
        rw [split _ _ h₀.1 hD₀]
        have i1 : Integrable (fun x => g x * ζ₀ x) (OM Ω) := hg.integrable_mul h₀.1
        have i1' : Integrable (fun x => g x * ζs k x) (OM Ω) := hg.integrable_mul (hs k).1.1
        have i2 : ∀ i, Integrable (fun x => G i x * D₀ (Pi.single i 1) x) (OM Ω) := fun i =>
          (hG i).integrable_mul (hD₀ i)
        have i2' : ∀ i, Integrable (fun x => G i x * Ds k (Pi.single i 1) x) (OM Ω) := fun i =>
          (hG i).integrable_mul (hDk i)
        simp only [Pi.sub_apply, mul_sub]
        rw [integral_sub i1 i1']
        simp_rw [fun i => integral_sub (i2 i) (i2' i)]
        rw [Finset.sum_sub_distrib]
        linarith
      rw [e]
      refine (eNorm_add_le _ _).trans ?_
      rw [wdist, mul_add, Finset.mul_sum]
      refine add_le_add ?_ ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      · refine (pg_holder hg hd0).trans ?_
        gcongr
        exact le_self_add
      · refine (pg_holder (hG i) (hdi i)).trans ?_
        gcongr
        exact (Finset.single_le_sum (f := fun i => eLpNorm (G i) 2 (OM Ω))
          (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self
    have hz : ‖∫ x in Ω, (g x * ζ₀ x + ∑ i, G i x * D₀ (Pi.single i 1) x)‖ₑ ≤ 0 := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨k, hk⟩ := hd ζ₀ D₀ h₀ hn (ε / (B + 1)) (ENNReal.div_pos (by simpa using hε.ne')
        (by finiteness))
      refine (est k).trans ?_
      rw [zero_add]
      calc B * wdist 2 Ω ζ₀ (ζs k) D₀ (Ds k) ≤ (B + 1) * (ε / (B + 1)) := by
            gcongr
            exact le_self_add
        _ ≤ ε := ENNReal.mul_div_le
    simpa using hz
  -- scaling
  have hN : witnessSobolevNorm 1 2 Ω D < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun α hα => ?_
    simp only [multiIndices, Finset.mem_filter] at hα
    exact (hζ.2 α hα.2).1.eLpNorm_lt_top
  set c : ℝ := ((witnessSobolevNorm 1 2 Ω D).toReal + 1)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hw : IsSobolevWitness 1 2 Ω (fun x => c * ζ x) (fun α x => c * D α x) := by
    refine ⟨hζ.1.const_mul c, fun α hα => ⟨(hζ.2 α hα).1.const_mul c, ?_, ?_, ?_⟩⟩
    · exact (hζ.2 α hα).2.1.smul c
    · exact (hζ.2 α hα).2.2.1.smul c
    · intro ψ hψ
      simp only [mul_assoc, integral_const_mul]
      rw [(hζ.2 α hα).2.2.2 ψ hψ]
      ring
  have hwn : witnessSobolevNorm 1 2 Ω (fun α x => c * D α x) ≤ 1 := by
    have e : witnessSobolevNorm 1 2 Ω (fun α x => c * D α x) =
        ‖c‖ₑ * witnessSobolevNorm 1 2 Ω D := by
      simp only [witnessSobolevNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => eLpNorm_const_smul c (D α) 2 _
    rw [e, ← ENNReal.ofReal_toReal hN.ne, Real.eNorm_eq_ofReal hc0.le,
      ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hc, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h1 := small _ _ hw hwn
  have e : ∀ x, g x * (c * ζ x) + ∑ i, G i x * (c * D (Pi.single i 1) x) =
      c * (g x * ζ x + ∑ i, G i x * D (Pi.single i 1) x) := by
    intro x
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e] at h1
  rw [integral_const_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hc0.ne'

private theorem pg_memLp_tensor [IsFiniteMeasure (OM Ω)] {θ : ℝ → ℝ} {η : E 3 → ℝ}
    (hθ : Measurable θ) (hB : ∃ B : ℝ, ∀ t, |θ t| ≤ B) (hη : MemLp η 2 (OM Ω)) :
    MemLp (fun z : ℝ × E 3 => θ z.1 * η z.2) 2 (QM Ω T) := by
  have h1 : MemLp (Function.uncurry fun _ : ℝ => η) 2 (QM Ω T) := by
    refine pg_memLp_of_slices (s := 2) ?_ le_rfl ?_
    · rw [← pg_prod]
      exact hη.aestronglyMeasurable.comp_snd
    · exact MemLp.eLpNorm_lt_top (memLp_const_eNorm hη.eLpNorm_lt_top.ne)
  obtain ⟨B, hB⟩ := hB
  refine h1.of_le_mul (c := B)
    ((hθ.comp measurable_fst).aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_
  refine ae_of_all _ fun z => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB z.1) (norm_nonneg _)

/-- Passage to the limit in a stationary linear relation. -/
private theorem pg_limit_form (hO : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {gs : ℕ → ℝ → E 3 → ℝ} {Gs : ℕ → Fin 3 → ℝ → E 3 → ℝ} {g : ℝ → E 3 → ℝ}
    {G : Fin 3 → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hgs : ∀ n, AEStronglyMeasurable (Function.uncurry (gs n)) (QM Ω T))
    (hGs : ∀ n i, AEStronglyMeasurable (Function.uncurry (Gs n i)) (QM Ω T))
    (hgb : ∀ n, eLpNorm (Function.uncurry (gs n)) 2 (QM Ω T) ≤ C)
    (hGb : ∀ n i, eLpNorm (Function.uncurry (Gs n i)) 2 (QM Ω T) ≤ C)
    (hg : MemLp (Function.uncurry g) 2 (QM Ω T))
    (hG : ∀ i, MemLp (Function.uncurry (G i)) 2 (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (gs n)) (Function.uncurry g))
    (hW : ∀ i, WTend (QM Ω T) (fun n => Function.uncurry (Gs n i)) (Function.uncurry (G i)))
    (h : ∀ n, ∀ᵐ t ∂(TM T), ∀ ζ Dζ, IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, (gs n t x * ζ x + ∑ i, Gs n i t x * Dζ (Pi.single i 1) x) = 0) :
    ∀ᵐ t ∂(TM T), ∀ ζ Dζ, IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, (g t x * ζ x + ∑ i, G i t x * Dζ (Pi.single i 1) x) = 0 := by
  have := pg_fin hb
  have := pg_finQ (T := T) hb
  obtain ⟨ζs, Ds, hs, hd⟩ := exists_dense_witness hO hb (ℓ := 2) (by norm_num) (by norm_num)
  -- Fubini for the pairing with a time weight
  have fub : ∀ (a : ℝ → E 3 → ℝ) (A : Fin 3 → ℝ → E 3 → ℝ),
      MemLp (Function.uncurry a) 2 (QM Ω T) → (∀ i, MemLp (Function.uncurry (A i)) 2 (QM Ω T)) →
      ∀ ζ Dζ, IsSobolevWitness 1 2 Ω ζ Dζ →
      ∀ θ : ℝ → ℝ, Measurable θ → (∃ B : ℝ, ∀ t, |θ t| ≤ B) →
      Integrable (fun t => (∫ x in Ω, (a t x * ζ x + ∑ i, A i t x * Dζ (Pi.single i 1) x)) *
        θ t) (TM T) ∧
      ∫ t, (∫ x in Ω, (a t x * ζ x + ∑ i, A i t x * Dζ (Pi.single i 1) x)) * θ t ∂(TM T) =
        (∫ z, Function.uncurry a z * (θ z.1 * ζ z.2) ∂(QM Ω T)) +
          ∑ i, ∫ z, Function.uncurry (A i) z * (θ z.1 * Dζ (Pi.single i 1) z.2) ∂(QM Ω T) := by
    intro a A ha hA ζ Dζ hζ θ hθ hB
    have i1 : Integrable (fun z => Function.uncurry a z * (θ z.1 * ζ z.2)) (QM Ω T) :=
      ha.integrable_mul (pg_memLp_tensor hθ hB hζ.1)
    have i2 : ∀ i : Fin 3, Integrable (fun z => Function.uncurry (A i) z *
        (θ z.1 * Dζ (Pi.single i 1) z.2)) (QM Ω T) := fun i =>
      (hA i).integrable_mul (pg_memLp_tensor hθ hB (hζ.2 _ (pg_sum_single i 1 le_rfl)).1)
    have i3 : Integrable (fun z => Function.uncurry a z * (θ z.1 * ζ z.2) +
        ∑ i : Fin 3, Function.uncurry (A i) z * (θ z.1 * Dζ (Pi.single i 1) z.2)) (QM Ω T) :=
      i1.add (integrable_finsetSum _ fun i _ => i2 i)
    have e : ∀ t, ∫ x in Ω, (a t x * (θ t * ζ x) + ∑ i, A i t x * (θ t * Dζ (Pi.single i 1) x)) =
        (∫ x in Ω, (a t x * ζ x + ∑ i, A i t x * Dζ (Pi.single i 1) x)) * θ t := by
      intro t
      rw [← integral_mul_const]
      congr 1
      ext x
      rw [add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have i4 := i3
    rw [← pg_prod] at i4
    constructor
    · exact i4.integral_prod_left.congr (ae_of_all _ fun t => e t)
    · rw [← integral_finsetSum _ fun i _ => i2 i, ← integral_add i1
        (integrable_finsetSum _ fun i _ => i2 i), ← pg_prod, integral_prod _ i4]
      exact integral_congr_ae (ae_of_all _ fun t => (e t).symm)
  have hk : ∀ k, ∀ᵐ t ∂(TM T),
      ∫ x in Ω, (g t x * ζs k x + ∑ i, G i t x * Ds k (Pi.single i 1) x) = 0 := by
    intro k
    have hint : Integrable (fun t => ∫ x in Ω, (g t x * ζs k x +
        ∑ i, G i t x * Ds k (Pi.single i 1) x)) (TM T) := by
      simpa using (fub g G hg hG _ _ (hs k).1 (fun _ => 1) measurable_const
        ⟨1, fun _ => by simp⟩).1
    refine ae_eq_of_wTend (f := fun _ _ => 0) hint (integrable_zero _ _ _) ?_
      (fun _ _ _ => tendsto_const_nhds)
    intro θ hθ hB
    rw [(fub g G hg hG _ _ (hs k).1 θ hθ hB).2]
    refine (Tendsto.add (wTend_integral_mul hgs hC hgb hg hw
      (pg_memLp_tensor hθ hB (hs k).1.1)) (tendsto_finsetSum _ fun i _ =>
      wTend_integral_mul (fun n => hGs n i) hC (fun n => hGb n i) (hG i) (hW i)
        (pg_memLp_tensor hθ hB ((hs k).1.2 _ (pg_sum_single i 1 le_rfl)).1))).congr fun n => ?_
    rw [← (fub (gs n) (Gs n) ((hgb n).trans_lt hC.lt_top) (fun i => (hGb n i).trans_lt hC.lt_top)
      _ _ (hs k).1 θ hθ hB).2]
    apply integral_congr_ae
    filter_upwards [h n] with t ht
    rw [ht _ _ (hs k).1]
  filter_upwards [ae_all_iff.mpr hk, pg_memLp_slice hg, ae_all_iff.mpr fun i =>
    pg_memLp_slice (hG i)] with t ht hgt hGt ζ Dζ hζ
  exact pg_extend hs hd hgt hGt ht hζ

private theorem pg_ns_φ {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (S : RS M K χ b Ω T φ μ σ p v) : bochnerSobolevNorm 3 2 2 Ω T S.Dφ ≤ S.normSum := by
  unfold RegularWeakSolution.normSum
  repeat (first | exact le_add_left le_rfl | apply le_add_right)

private theorem pg_ns_σ {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (S : RS M K χ b Ω T φ μ σ p v) : bochnerSobolevNorm 1 2 2 Ω T S.Dσ ≤ S.normSum := by
  unfold RegularWeakSolution.normSum
  repeat (first | exact le_add_left le_rfl | apply le_add_right)

private theorem pg_ns_μ {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (S : RS M K χ b Ω T φ μ σ p v) : bochnerSobolevNorm 1 2 2 Ω T S.Dμ ≤ S.normSum := by
  unfold RegularWeakSolution.normSum
  repeat (first | exact le_add_left le_rfl | apply le_add_right)

private theorem pg_ns_v {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (hK : 0 < K) (S : RS M K χ b Ω T φ μ σ p v) (i : Fin 3) :
    eLpNorm (Function.uncurry (v i)) 2 (QM Ω T) ≤
      S.normSum / ENNReal.ofReal (1 / Real.sqrt K) := by
  have hc : ENNReal.ofReal (1 / Real.sqrt K) ≠ 0 := by
    have := Real.sqrt_pos.mpr hK
    simpa using this
  rw [ENNReal.le_div_iff_mul_le (.inl hc) (.inl ENNReal.ofReal_ne_top), mul_comm,
    pg_eLpNorm_prod (S.v_l2 i).1]
  unfold RegularWeakSolution.normSum
  refine le_add_left ?_
  gcongr
  refine le_add_right (le_add_right (le_add_right ?_))
  exact Finset.single_le_sum (f := fun i => eLpNorm (fun t => eLpNorm (v i t) 2 (OM Ω)) 2 (TM T))
    (fun _ _ => zero_le) (Finset.mem_univ i)

variable {χs bs : ℕ → ℝ} {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
  {S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n)}
  {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
  {Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}

private theorem limit_velocity (hΩ : IsBoundedC3Domain Ω)
    (hχ0 : Tendsto χs atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C)
    (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∀ᵐ t ∂(TM T), ∀ i, ∀ᵐ x ∂(OM Ω), v i t x =
      -(K * (Dp (Pi.single i 1) t x - μ t x * Dφ (Pi.single i 1) t x)) := by
  have := pg_fin hΩ.2.1
  have := pg_finQ (T := T) hΩ.2.1
  have hO : IsOpen Ω := hΩ.2.2.1
  rw [ae_all_iff]
  intro i
  have h1 := pg_sum_single i 1 le_rfl
  have h3 := pg_sum_single i 3 (by norm_num)
  have mφ : ∀ n, MemLp (Function.uncurry ((S n).Dφ (Pi.single i 1))) 2 (QM Ω T) := fun n =>
    pg_memLp_D (S n).φ_l2_h3 h3
  have mφ0 : MemLp (Function.uncurry (Dφ (Pi.single i 1))) 2 (QM Ω T) := pg_memLp_D P.bφ3 h3
  have mμ : ∀ n, MemLp (Function.uncurry (μs n)) 2 (QM Ω T) := fun n =>
    pg_memLp_u hO (S n).μ_l2_h1
  have mσ : ∀ n, MemLp (Function.uncurry (σs n)) 2 (QM Ω T) := fun n =>
    pg_memLp_u hO (S n).σ_l2_h1
  have mμ0 := pg_memLp_u hO P.bμ
  have mσ0 := pg_memLp_u hO P.bσ1
  have ip : ∀ n, Integrable (Function.uncurry ((S n).Dp (Pi.single i 1))) (QM Ω T) := fun n =>
    pg_integrable_D hΩ.2.1 (s := 8 / 5)
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) (S n).p_h1 h1
  have ip0 : Integrable (Function.uncurry (Dp (Pi.single i 1))) (QM Ω T) :=
    pg_integrable_D hΩ.2.1 (s := 8 / 5)
      (by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num) P.bp1 h1
  have w1 : WTend (QM Ω T) (fun n z => Function.uncurry ((S n).Dφ (Pi.single i 1)) z *
      Function.uncurry (μs n) z) (fun z => Function.uncurry (Dφ (Pi.single i 1)) z *
      Function.uncurry μ z) :=
    wTend_strong_mul mφ mφ0 (P.sDφ i) (fun n => (mμ n).aestronglyMeasurable) hC
      (fun n => (pg_bound_u hO (S n).μ_l2_h1).trans ((pg_ns_μ (S n)).trans (hbound n))) mμ0 P.wμ
  have w2 : WTend (QM Ω T) (fun n z => Function.uncurry ((S n).Dφ (Pi.single i 1)) z *
      Function.uncurry (σs n) z) (fun z => Function.uncurry (Dφ (Pi.single i 1)) z *
      Function.uncurry σ z) :=
    wTend_strong_mul mφ mφ0 (P.sDφ i) (fun n => (mσ n).aestronglyMeasurable) hC
      (fun n => (pg_bound_u hO (S n).σ_l2_h1).trans ((pg_ns_σ (S n)).trans (hbound n))) mσ0 P.wσ
  have i1 : ∀ n, Integrable (fun z => Function.uncurry ((S n).Dφ (Pi.single i 1)) z *
      Function.uncurry (μs n) z) (QM Ω T) := fun n => (mφ n).integrable_mul (mμ n)
  have i2 : ∀ n, Integrable (fun z => Function.uncurry ((S n).Dφ (Pi.single i 1)) z *
      Function.uncurry (σs n) z) (QM Ω T) := fun n => (mφ n).integrable_mul (mσ n)
  have i1' : Integrable (fun z => Function.uncurry (Dφ (Pi.single i 1)) z *
      Function.uncurry μ z) (QM Ω T) := mφ0.integrable_mul mμ0
  have i2' : Integrable (fun z => Function.uncurry (Dφ (Pi.single i 1)) z *
      Function.uncurry σ z) (QM Ω T) := mφ0.integrable_mul mσ0
  have w3 := pg_wTend_add (pg_wTend_cmul (P.wDp _ (pg_sum_single i 2 (by norm_num)))
      (tendsto_const_nhds (x := -K)))
    (pg_wTend_add (pg_wTend_cmul w1 (tendsto_const_nhds (x := K)))
      (pg_wTend_cmul w2 (hχ0.const_mul K)) (fun n => (i1 n).const_mul _)
      (fun n => (i2 n).const_mul _) (i1'.const_mul _) (i2'.const_mul _))
    (fun n => (ip n).const_mul _)
    (fun n => ((i1 n).const_mul _).add ((i2 n).const_mul _)) (ip0.const_mul _)
    ((i1'.const_mul _).add (i2'.const_mul _))
  have hn : ∀ n, Function.uncurry (vs n i) =ᵐ[QM Ω T] fun z =>
      -K * Function.uncurry ((S n).Dp (Pi.single i 1)) z +
        (K * (Function.uncurry ((S n).Dφ (Pi.single i 1)) z * Function.uncurry (μs n) z) +
          K * χs n * (Function.uncurry ((S n).Dφ (Pi.single i 1)) z *
            Function.uncurry (σs n) z)) := by
    intro n
    refine pg_ae_unslice ((S n).v_l2 i).1 (((ip n).const_mul _).add
      (((i1 n).const_mul _).add ((i2 n).const_mul _))).aestronglyMeasurable ?_
    filter_upwards [velocity_ae hΩ (S n)] with t ht
    filter_upwards [ht i] with x hx
    simp only [Function.uncurry_apply_pair]
    rw [hx]
    ring
  have hfin := ae_eq_of_wTend ((P.mv i).integrable (by norm_num))
    ((ip0.const_mul _).add ((i1'.const_mul _).add (i2'.const_mul _)))
    (pg_wTend_congr (P.wv i) hn (ae_eq_refl _)) w3
  filter_upwards [pg_ae_slice hfin] with t ht
  filter_upwards [ht] with x hx
  simp only [Function.uncurry_apply_pair, mul_zero, zero_mul, add_zero, Pi.add_apply] at hx
  rw [hx]
  ring

private theorem limit_eq_p (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T) (hK : 0 < K)
    (hχ0 : Tendsto χs atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C)
    (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, ∑ i, Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
        ∫ x in Ω, (1 / K * M.Γv t x * ζ x +
          (μ t x + 0 * σ t x) * ∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) := by
  have := pg_fin hΩ.2.1
  have := pg_finQ (T := T) hΩ.2.1
  have hΓ : MemLp (Function.uncurry M.Γv) 2 (QM Ω T) :=
    pg_memLp_of_slices hM.1 (s := 4) (by norm_num) hM.2.2.1
  have hc : ENNReal.ofReal (1 / Real.sqrt K) ≠ 0 := by
    have := Real.sqrt_pos.mpr hK
    simpa using this
  have hdiv := pg_limit_form hΩ.2.2.1 hΩ.2.1
    (C := eLpNorm (Function.uncurry M.Γv) 2 (QM Ω T) + C / ENNReal.ofReal (1 / Real.sqrt K))
    (gs := fun _ => M.Γv) (Gs := vs) (g := M.Γv) (G := v)
    (ENNReal.add_ne_top.mpr ⟨hΓ.eLpNorm_lt_top.ne, ENNReal.div_ne_top hC hc⟩)
    (fun _ => hM.1) (fun n i => ((S n).v_l2 i).1) (fun _ => le_self_add)
    (fun n i => (pg_ns_v hK (S n) i).trans ((ENNReal.div_le_div_right (hbound n) _).trans
      le_add_self)) hΓ P.mv (pg_wTend_const _) P.wv (fun n => divergence_ae hΩ hM hK (S n))
  filter_upwards [hdiv, limit_velocity hΩ hχ0 hC hbound P, P.bp1.2.2.1, hM.2.1,
    ae_all_iff.mpr fun i => pg_memLp_slice (P.mv i)] with t hd hve hp hΓt hvt ζ Dζ hζ
  have h1 := hd ζ Dζ hζ
  have hζ' : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 2 (OM Ω) := fun i =>
    (hζ.2 _ (pg_sum_single i 1 le_rfl)).1
  have hP : ∀ i : Fin 3, MemLp (Dp (Pi.single i 1) t) 2 (OM Ω) := fun i =>
    (hp.2 _ (pg_sum_single i 1 le_rfl)).1
  have hI1 : Integrable (fun x => ∑ i, Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x)
      (OM Ω) := integrable_finsetSum _ fun i _ => (hP i).integrable_mul (hζ' i)
  have hI2 : Integrable (fun x => M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x)
      (OM Ω) := (hΓt.1.integrable_mul hζ.1).add
        (integrable_finsetSum _ fun i _ => (hvt i).integrable_mul (hζ' i))
  have h2 : ∫ x in Ω, (1 / K * M.Γv t x * ζ x + (μ t x + 0 * σ t x) *
      ∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) =
      ∫ x in Ω, ((∑ i, Dp (Pi.single i 1) t x * Dζ (Pi.single i 1) x) +
        1 / K * (M.Γv t x * ζ x + ∑ i, v i t x * Dζ (Pi.single i 1) x)) := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hve] with x hx
    have hx' : ∀ i : Fin 3, μ t x * Dφ (Pi.single i 1) t x =
        Dp (Pi.single i 1) t x + 1 / K * v i t x := by
      intro i
      rw [hx i]
      field_simp
      ring
    have e : (μ t x + 0 * σ t x) * ∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x =
        ∑ i, (Dp (Pi.single i 1) t x + 1 / K * v i t x) * Dζ (Pi.single i 1) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx' i]
      ring
    rw [e]
    simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [h2, integral_add hI1 (hI2.const_mul _), integral_const_mul, h1, mul_zero, add_zero]

private theorem limit_eq_μ (hΩ : IsBoundedC3Domain Ω)
    (hχ : ∀ n, CoefficientAssumptions M (χs n)) (hχ0 : Tendsto χs atTop (𝓝 0))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C)
    (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ),
    IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, μ t x * ζ x = ∫ x in Ω, (M.A * deriv M.Ψ (φ t x) * ζ x +
        M.B * (∑ i, Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) - 0 * σ t x * ζ x) := by
  have := pg_fin hΩ.2.1
  have := pg_finQ (T := T) hΩ.2.1
  have hO : IsOpen Ω := hΩ.2.2.1
  have hΨ : Continuous (deriv M.Ψ) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hχ 0
    exact h.continuous_deriv (by norm_num)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, ∀ n, ‖χs n‖ ≤ X := by
    obtain ⟨X, hX⟩ := (Metric.isBounded_range_of_tendsto _ hχ0).exists_norm_le
    exact ⟨X, fun n => hX _ ⟨n, rfl⟩⟩
  have hXe : ∀ n, ‖χs n‖ₑ ≤ ENNReal.ofReal X := fun n => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hX n)
  -- bounds
  have mμ : ∀ n, MemLp (Function.uncurry (μs n)) 2 (QM Ω T) := fun n =>
    pg_memLp_u hO (S n).μ_l2_h1
  have mσ : ∀ n, MemLp (Function.uncurry (σs n)) 2 (QM Ω T) := fun n =>
    pg_memLp_u hO (S n).σ_l2_h1
  have mμ0 := pg_memLp_u hO P.bμ
  have mσ0 := pg_memLp_u hO P.bσ1
  have bμ : ∀ n, eLpNorm (Function.uncurry (μs n)) 2 (QM Ω T) ≤ C := fun n =>
    (pg_bound_u hO (S n).μ_l2_h1).trans ((pg_ns_μ (S n)).trans (hbound n))
  have bσ : ∀ n, eLpNorm (Function.uncurry (σs n)) 2 (QM Ω T) ≤ C := fun n =>
    (pg_bound_u hO (S n).σ_l2_h1).trans ((pg_ns_σ (S n)).trans (hbound n))
  have h22 : ∀ i : Fin 3, ∑ j, (Pi.single i 1 + Pi.single i 1 : Fin 3 → ℕ) j ≤ 3 := by
    intro i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have := pg_sum_single i 1 le_rfl
    omega
  have mD : ∀ n i, MemLp (Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1))) 2
      (QM Ω T) := fun n i => pg_memLp_D (S n).φ_l2_h3 (h22 i)
  have bD : ∀ n i, eLpNorm (Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1))) 2
      (QM Ω T) ≤ C := fun n i =>
    (pg_bound (S n).φ_l2_h3 (h22 i)).trans ((pg_ns_φ (S n)).trans (hbound n))
  -- the potential term
  let W : ℕ → ℝ → E 3 → ℝ := fun n t x => M.A * deriv M.Ψ (φs n t x)
  let W₀ : ℝ → E 3 → ℝ := fun t x => M.A * deriv M.Ψ (φ t x)
  have aW : ∀ n, AEStronglyMeasurable (Function.uncurry (W n)) (QM Ω T) := fun n =>
    (hΨ.comp_aestronglyMeasurable (S n).φ_l2_h3.1).const_mul M.A
  let V : ℕ → ℝ × E 3 → ℝ := fun n z => Function.uncurry (μs n) z +
    M.B * (∑ i : Fin 3, Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1)) z) +
      χs n * Function.uncurry (σs n) z
  have mS : ∀ n, MemLp (fun z => ∑ i : Fin 3,
      Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1)) z) 2 (QM Ω T) := fun n =>
    memLp_finsetSum _ fun i _ => mD n i
  have mV : ∀ n, MemLp (V n) 2 (QM Ω T) := fun n =>
    ((mμ n).add ((mS n).const_mul _)).add ((mσ n).const_mul _)
  have eWV : ∀ n, Function.uncurry (W n) =ᵐ[QM Ω T] V n := fun n => by
    refine pg_ae_unslice (aW n) (mV n).aestronglyMeasurable ?_
    filter_upwards [potential_ae hΩ (hχ n) (S n)] with t ht
    filter_upwards [ht] with x hx
    exact hx
  set C₁ : ℝ≥0∞ := C + ‖M.B‖ₑ * (3 * C) + ENNReal.ofReal X * C with hC₁
  have hC₁t : C₁ ≠ ⊤ := by finiteness
  have bW : ∀ n, eLpNorm (Function.uncurry (W n)) 2 (QM Ω T) ≤ C₁ := fun n => by
    rw [eLpNorm_congr_ae (eWV n)]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add
      ((eLpNorm_add_le (by norm_num)).trans (add_le_add (bμ n) ?_)) ?_)
    · refine (eLpNorm_const_smul M.B _ 2 _).le.trans ?_
      gcongr
      have e : (fun z => ∑ i : Fin 3,
          Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1)) z) =
          ∑ i : Fin 3, Function.uncurry ((S n).Dφ (Pi.single i 1 + Pi.single i 1)) := by
        ext z
        simp
      rw [e]
      refine (eLpNorm_sum_le (by norm_num)).trans ?_
      refine (Finset.sum_le_sum fun i _ => bD n i).trans ?_
      simp
    · refine (eLpNorm_const_smul (χs n) _ 2 _).le.trans ?_
      gcongr
      · exact hXe n
      · exact bσ n
  obtain ⟨mW₀, wW⟩ := wTend_of_ae_tendsto (g := Function.uncurry W₀) aW hC₁t bW (by
    filter_upwards [P.aφ] with z hz
    exact ((hΨ.tendsto _).comp hz).const_mul M.A)
  -- the coefficients of the linear relation
  let gs : ℕ → ℝ → E 3 → ℝ := fun n t x => μs n t x + (-1 * W n t x + χs n * σs n t x)
  let g : ℝ → E 3 → ℝ := fun t x => μ t x + (-1 * W₀ t x + 0 * σ t x)
  let Gs : ℕ → Fin 3 → ℝ → E 3 → ℝ := fun n i t x => -M.B * (S n).Dφ (Pi.single i 1) t x
  let G : Fin 3 → ℝ → E 3 → ℝ := fun i t x => -M.B * Dφ (Pi.single i 1) t x
  have mW : ∀ n, MemLp (Function.uncurry (W n)) 2 (QM Ω T) := fun n =>
    (bW n).trans_lt hC₁t.lt_top
  have mD1 : ∀ n i, MemLp (Function.uncurry ((S n).Dφ (Pi.single i 1))) 2 (QM Ω T) := fun n i =>
    pg_memLp_D (S n).φ_l2_h3 (pg_sum_single i 3 (by norm_num))
  have mG : ∀ i, MemLp (Function.uncurry (G i)) 2 (QM Ω T) := fun i =>
    (pg_memLp_D P.bφ3 (pg_sum_single i 3 (by norm_num))).const_mul (-M.B)
  have mgs : ∀ n, MemLp (Function.uncurry (gs n)) 2 (QM Ω T) := fun n =>
    (mμ n).add (((mW n).const_mul (-1)).add ((mσ n).const_mul (χs n)))
  have mg : MemLp (Function.uncurry g) 2 (QM Ω T) :=
    mμ0.add ((mW₀.const_mul (-1)).add (mσ0.const_mul 0))
  have l12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have wg : WTend (QM Ω T) (fun n => Function.uncurry (gs n)) (Function.uncurry g) :=
    pg_wTend_add P.wμ (pg_wTend_add (pg_wTend_cmul wW (tendsto_const_nhds (x := (-1 : ℝ))))
      (pg_wTend_cmul P.wσ hχ0) (fun n => ((mW n).const_mul (-1)).integrable l12)
      (fun n => ((mσ n).const_mul (χs n)).integrable l12) ((mW₀.const_mul (-1)).integrable l12)
      ((mσ0.const_mul 0).integrable l12)) (fun n => (mμ n).integrable l12)
      (fun n => (((mW n).const_mul (-1)).add ((mσ n).const_mul (χs n))).integrable l12)
      (mμ0.integrable l12) (((mW₀.const_mul (-1)).add (mσ0.const_mul 0)).integrable l12)
  have wG : ∀ i, WTend (QM Ω T) (fun n => Function.uncurry (Gs n i)) (Function.uncurry (G i)) :=
    fun i => pg_wTend_cmul (P.wDφ _ (pg_sum_single i 3 (by norm_num)))
      (tendsto_const_nhds (x := -M.B))
  set C₂ : ℝ≥0∞ := (C + (C₁ + ENNReal.ofReal X * C)) + ‖-M.B‖ₑ * C with hC₂
  have hC₂t : C₂ ≠ ⊤ := by finiteness
  have bgs : ∀ n, eLpNorm (Function.uncurry (gs n)) 2 (QM Ω T) ≤ C₂ := fun n => by
    refine le_trans ?_ (le_self_add : C + (C₁ + ENNReal.ofReal X * C) ≤ C₂)
    refine (eLpNorm_add_le l12).trans (add_le_add (bμ n)
      ((eLpNorm_add_le l12).trans (add_le_add ?_ ?_)))
    · refine (eLpNorm_const_smul (-1 : ℝ) _ 2 _).le.trans ?_
      rw [eNorm_neg, eNorm_one, one_mul]
      exact bW n
    · refine (eLpNorm_const_smul (χs n) _ 2 _).le.trans ?_
      gcongr
      · exact hXe n
      · exact bσ n
  have bGs : ∀ n i, eLpNorm (Function.uncurry (Gs n i)) 2 (QM Ω T) ≤ C₂ := fun n i => by
    refine le_trans ?_ (le_add_self : ‖-M.B‖ₑ * C ≤ C₂)
    refine (eLpNorm_const_smul (-M.B) _ 2 _).le.trans ?_
    gcongr
    exact (pg_bound (S n).φ_l2_h3 (pg_sum_single i 3 (by norm_num))).trans
      ((pg_ns_φ (S n)).trans (hbound n))
  -- the weak form of the relation, for slices in `L²`
  have form : ∀ (m w s : E 3 → ℝ) (D : Fin 3 → E 3 → ℝ) (c : ℝ), MemLp m 2 (OM Ω) →
      MemLp w 2 (OM Ω) → MemLp s 2 (OM Ω) → (∀ i, MemLp (D i) 2 (OM Ω)) → ∀ ζ Dζ,
      IsSobolevWitness 1 2 Ω ζ Dζ →
      ∫ x in Ω, ((m x + (-1 * w x + c * s x)) * ζ x +
        ∑ i, -M.B * D i x * Dζ (Pi.single i 1) x) = (∫ x in Ω, m x * ζ x) -
          ∫ x in Ω, (w x * ζ x + M.B * (∑ i, D i x * Dζ (Pi.single i 1) x) - c * s x * ζ x) := by
    intro m w s D c hm hw hs hD ζ Dζ hζ
    have hζ' : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 2 (OM Ω) := fun i =>
      (hζ.2 _ (pg_sum_single i 1 le_rfl)).1
    have i1 : Integrable (fun x => m x * ζ x) (OM Ω) := hm.integrable_mul hζ.1
    have i2 : Integrable (fun x => w x * ζ x) (OM Ω) := hw.integrable_mul hζ.1
    have i3 : Integrable (fun x => c * s x * ζ x) (OM Ω) := (hs.const_mul c).integrable_mul hζ.1
    have i4 : Integrable (fun x => M.B * ∑ i, D i x * Dζ (Pi.single i 1) x) (OM Ω) :=
      (integrable_finsetSum _ fun i _ => (hD i).integrable_mul (hζ' i)).const_mul _
    have i5 : Integrable (fun x => w x * ζ x + M.B * (∑ i, D i x * Dζ (Pi.single i 1) x) -
      c * s x * ζ x) (OM Ω) := (i2.add i4).sub i3
    rw [← integral_sub i1 i5]
    congr 1
    ext x
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hlim := pg_limit_form hO hΩ.2.1 hC₂t (gs := gs) (Gs := Gs) (g := g) (G := G)
    (fun n => (mgs n).aestronglyMeasurable)
    (fun n i => ((mD1 n i).const_mul (-M.B)).aestronglyMeasurable) bgs bGs mg mG wg wG
    (fun n => by
      filter_upwards [(S n).eq_μ, pg_memLp_slice (mμ n), pg_memLp_slice (mσ n),
        pg_memLp_slice (mW n), ae_all_iff.mpr fun i => pg_memLp_slice (mD1 n i)]
        with t he h1 h2 h3 h4 ζ Dζ hζ
      refine (form (μs n t) (W n t) (σs n t) (fun i => (S n).Dφ (Pi.single i 1) t) (χs n) h1 h3 h2
        h4 ζ Dζ hζ).trans ?_
      rw [he ζ Dζ hζ]
      exact sub_self _)
  filter_upwards [hlim, pg_memLp_slice mμ0, pg_memLp_slice mσ0, pg_memLp_slice mW₀,
    ae_all_iff.mpr fun i : Fin 3 =>
      pg_memLp_slice (pg_memLp_D P.bφ3 (pg_sum_single i 3 (by norm_num)))]
    with t he h1 h2 h3 h4 ζ Dζ hζ
  exact sub_eq_zero.mp ((form (μ t) (W₀ t) (σ t) (fun i => Dφ (Pi.single i 1) t) 0 h1 h3 h2
    h4 ζ Dζ hζ).symm.trans (he ζ Dζ hζ))

end PartG

/-! ### Slice lemmas for functions on the cylinder -/
section PartH0
variable {Ω : Set (E 3)} {T : ℝ}

private theorem ph_QM_eq : QM Ω T = (TM T).prod (OM Ω) := by
  rw [QM, TM, OM, Measure.prod_restrict, Measure.volume_eq_prod]

private theorem ph_finite_OM (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (OM Ω) :=
  ⟨by simpa [OM] using hb.measure_lt_top⟩

private theorem ph_finite_QM (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (QM Ω T) := by
  have := ph_finite_OM hb
  rw [ph_QM_eq]
  infer_instance

/-- The `L²` norm on the cylinder is the iterated `L²` norm. -/
private theorem ph_eLpNorm_uncurry {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    eLpNorm (Function.uncurry f) 2 (QM Ω T) =
      eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 2 (TM T) := by
  rw [ph_QM_eq] at hf ⊢
  have hs := hf.prodMk_left
  have hae : (fun t => eLpNorm (f t) 2 (OM Ω)) =ᵐ[TM T]
      fun t => (∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) ^ (1 / 2 : ℝ) := by
    filter_upwards [hs] with t ht
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := OM Ω) (f := f t) (p := 2) (by simp)
      (by simp) ht
    simpa using h
  have hmeas : AEMeasurable (fun z : ℝ × E 3 => ‖Function.uncurry f z‖ₑ ^ (2 : ℝ))
      ((TM T).prod (OM Ω)) := hf.eNorm.pow_const _
  have hint : AEMeasurable (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) (TM T) :=
    hmeas.lintegral_prod_right'
  rw [eLpNorm_congr_ae hae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      (hint.pow_const _).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_prod _ hmeas]
  congr 1
  refine lintegral_congr fun t => ?_
  simp only [eNorm_eq_self, Function.uncurry_apply_pair]
  rw [← ENNReal.rpow_mul]
  norm_num

private theorem ph_slice_memLp {f : ℝ → E 3 → ℝ} (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) :
    ∀ᵐ t ∂(TM T), MemLp (f t) 2 (OM Ω) := by
  have h : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 2 (TM T) < ⊤ := by
    rw [← ph_eLpNorm_uncurry hf.aestronglyMeasurable]
    exact hf
  have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h
  have h2 := ae_lt_top' ((MemLp.aestronglyMeasurable h).eNorm.pow_const _) h1.ne
  filter_upwards [h2] with t ht
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at ht
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp ht

/-- Fubini for a function on the cylinder and a bounded function of time. -/
private theorem ph_fubini {H : ℝ → E 3 → ℝ} (hH : Integrable (Function.uncurry H) (QM Ω T))
    {θ : ℝ → ℝ} (hθ : Measurable θ) (hB : ∃ B : ℝ, ∀ t, |θ t| ≤ B) :
    ∫ t, (∫ x in Ω, H t x) * θ t ∂(TM T) = ∫ z, H z.1 z.2 * θ z.1 ∂(QM Ω T) := by
  obtain ⟨B, hB⟩ := hB
  have hi : Integrable (fun z : ℝ × E 3 => H z.1 z.2 * θ z.1) (QM Ω T) :=
    hH.mul_bdd (c := B) (hθ.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hB z.1)
  rw [ph_QM_eq] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [integral_mul_const]

/-- Weak convergence on the cylinder against bounded functions of time. -/
private structure PhWS (Ω : Set (E 3)) (T : ℝ) (H : ℕ → ℝ → E 3 → ℝ) (H₀ : ℝ → E 3 → ℝ) :
    Prop where
  int : ∀ n, Integrable (Function.uncurry (H n)) (QM Ω T)
  int₀ : Integrable (Function.uncurry H₀) (QM Ω T)
  lim : ∀ θ : ℝ → ℝ, Measurable θ → (∃ B : ℝ, ∀ t, |θ t| ≤ B) →
    Tendsto (fun n => ∫ z, H n z.1 z.2 * θ z.1 ∂(QM Ω T)) atTop
      (𝓝 (∫ z, H₀ z.1 z.2 * θ z.1 ∂(QM Ω T)))

private theorem PhWS.wTend {H : ℕ → ℝ → E 3 → ℝ} {H₀ : ℝ → E 3 → ℝ} (h : PhWS Ω T H H₀) :
    WTend (TM T) (fun n t => ∫ x in Ω, H n t x) (fun t => ∫ x in Ω, H₀ t x) := by
  intro θ hθ hB
  simp only [ph_fubini (h.int _) hθ hB, ph_fubini h.int₀ hθ hB]
  exact h.lim θ hθ hB

private theorem ph_integrable_time {H : ℝ → E 3 → ℝ}
    (hH : Integrable (Function.uncurry H) (QM Ω T)) :
    Integrable (fun t => ∫ x in Ω, H t x) (TM T) := by
  rw [ph_QM_eq] at hH
  exact hH.integral_prod_left

private theorem PhWS.add {H H' : ℕ → ℝ → E 3 → ℝ} {H₀ H₀' : ℝ → E 3 → ℝ} (h : PhWS Ω T H H₀)
    (h' : PhWS Ω T H' H₀') :
    PhWS Ω T (fun n t x => H n t x + H' n t x) (fun t x => H₀ t x + H₀' t x) where
  int n := (h.int n).add (h'.int n)
  int₀ := h.int₀.add h'.int₀
  lim θ hθ hB := by
    have key : ∀ F G : ℝ → E 3 → ℝ, Integrable (Function.uncurry F) (QM Ω T) →
        Integrable (Function.uncurry G) (QM Ω T) →
        ∫ z, (F z.1 z.2 + G z.1 z.2) * θ z.1 ∂(QM Ω T) =
          ∫ z, F z.1 z.2 * θ z.1 ∂(QM Ω T) + ∫ z, G z.1 z.2 * θ z.1 ∂(QM Ω T) := by
      intro F G hF hG
      obtain ⟨B, hB⟩ := hB
      rw [← integral_add]
      · simp only [add_mul]
      · exact hF.mul_bdd (c := B) (hθ.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun z => hB z.1)
      · exact hG.mul_bdd (c := B) (hθ.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun z => hB z.1)
    simp only [key _ _ (h.int _) (h'.int _), key _ _ h.int₀ h'.int₀]
    exact (h.lim θ hθ hB).add (h'.lim θ hθ hB)

private theorem PhWS.const_mul {H : ℕ → ℝ → E 3 → ℝ} {H₀ : ℝ → E 3 → ℝ} (h : PhWS Ω T H H₀)
    (c : ℝ) : PhWS Ω T (fun n t x => c * H n t x) (fun t x => c * H₀ t x) where
  int n := (h.int n).const_mul c
  int₀ := h.int₀.const_mul c
  lim θ hθ hB := by
    simp only [mul_assoc, integral_const_mul]
    exact (h.lim θ hθ hB).const_mul c

private theorem PhWS.sum {H : Fin 3 → ℕ → ℝ → E 3 → ℝ} {H₀ : Fin 3 → ℝ → E 3 → ℝ}
    (h : ∀ i, PhWS Ω T (H i) (H₀ i)) :
    PhWS Ω T (fun n t x => ∑ i, H i n t x) (fun t x => ∑ i, H₀ i t x) := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

/-- Products of a square integrable function on the cylinder with one of `L²(Ω)`. -/
private theorem ph_integrable_mul {f : ℝ → E 3 → ℝ} {g : E 3 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) (hg : MemLp g 2 (OM Ω)) :
    Integrable (Function.uncurry fun t x => f t x * g x) (QM Ω T) := by
  have hg' : MemLp (fun z : ℝ × E 3 => g z.2) 2 (QM Ω T) := by
    rw [ph_QM_eq]
    exact hg.comp_snd _
  exact hf.integrable_mul hg'

/-- **Slice pairing**: weak convergence on the cylinder of a sequence bounded in `L²` gives
convergence of the pairings with a function of `L²(Ω)`. -/
private theorem ph_ws_mul (hb : Bornology.IsBounded Ω) {f : ℕ → ℝ → E 3 → ℝ} {f₀ : ℝ → E 3 → ℝ}
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hfb : ∀ n, eLpNorm (Function.uncurry (f n)) 2 (QM Ω T) ≤ C)
    (hf₀ : MemLp (Function.uncurry f₀) 2 (QM Ω T))
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (f n)) (Function.uncurry f₀))
    {g : E 3 → ℝ} (hg : MemLp g 2 (OM Ω)) :
    PhWS Ω T (fun n t x => f n t x * g x) (fun t x => f₀ t x * g x) where
  int n := ph_integrable_mul ((hfb n).trans_lt hC.lt_top) hg
  int₀ := ph_integrable_mul hf₀ hg
  lim θ hθ hB := by
    have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hb
    obtain ⟨B, hB⟩ := hB
    have hg' : MemLp (fun z : ℝ × E 3 => g z.2) 2 (QM Ω T) := by
      rw [ph_QM_eq]
      exact hg.comp_snd _
    have hh : MemLp (fun z : ℝ × E 3 => g z.2 * θ z.1) 2 (QM Ω T) := by
      have hθ' : MemLp (fun z : ℝ × E 3 => θ z.1) ⊤ (QM Ω T) :=
        memLp_top_of_bound (hθ.comp measurable_fst).aestronglyMeasurable B
          (Eventually.of_forall fun z => hB z.1)
      exact hg'.mul (r := 2) hθ'
    have := wTend_integral_mul (fun n => MemLp.aestronglyMeasurable ((hfb n).trans_lt hC.lt_top))
      hC hfb hf₀ hw hh
    simpa only [Function.uncurry_def, mul_assoc] using this

/-- Hölder's inequality for a triple product on the cylinder. -/
private theorem ph_conv_bound {q r : ℝ≥0∞} [ENNReal.HolderTriple q r 2]
    {a b : ℝ → E 3 → ℝ} (ha : AEStronglyMeasurable (Function.uncurry a) (QM Ω T))
    (hb : AEStronglyMeasurable (Function.uncurry b) (QM Ω T)) {g : E 3 → ℝ}
    (hg : MemLp g r (OM Ω)) :
    ∫⁻ z, ‖a z.1 z.2 * b z.1 z.2 * g z.2‖ₑ ∂(QM Ω T) ≤
      (∫⁻ t, eLpNorm (a t) q (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T)) *
        eLpNorm g r (OM Ω) := by
  rw [ph_QM_eq] at ha hb ⊢
  have hm : AEMeasurable (fun z : ℝ × E 3 => ‖a z.1 z.2 * b z.1 z.2 * g z.2‖ₑ)
      ((TM T).prod (OM Ω)) := ((ha.mul hb).mul hg.aestronglyMeasurable.comp_snd).eNorm
  rw [lintegral_prod _ hm,
    ← lintegral_mul_const' _ _ (MemLp.eLpNorm_ne_top hg)]
  refine lintegral_mono_ae ?_
  filter_upwards [ha.prodMk_left, hb.prodMk_left] with t hat hbt
  have hat' : AEStronglyMeasurable (a t) (OM Ω) := hat
  have hbt' : AEStronglyMeasurable (b t) (OM Ω) := hbt
  have h1 : eLpNorm (a t • g) 2 (OM Ω) ≤ eLpNorm (a t) q (OM Ω) * eLpNorm g r (OM Ω) :=
    eLpNorm_smul_le_mul_eLpNorm hat' hg.aestronglyMeasurable
  have h2 : eLpNorm ((a t • g) • b t) 1 (OM Ω) ≤
      eLpNorm (a t • g) 2 (OM Ω) * eLpNorm (b t) 2 (OM Ω) :=
    eLpNorm_smul_le_mul_eLpNorm (hat'.mul hg.aestronglyMeasurable) hbt'
  calc ∫⁻ x, ‖a t x * b t x * g x‖ₑ ∂(OM Ω)
      = ∫⁻ x, ‖((a t • g) • b t) x‖ₑ ∂(OM Ω) := by
        refine lintegral_congr fun x => ?_
        change _ = ‖a t x * g x * b t x‖ₑ
        rw [mul_right_comm]
    _ ≤ eLpNorm (a t) q (OM Ω) * eLpNorm g r (OM Ω) * eLpNorm (b t) 2 (OM Ω) :=
        lintegral_eNorm_le_eLpNorm_one.trans (h2.trans (by gcongr))
    _ = _ := by ring

private theorem ph_conv_integrable {q r : ℝ≥0∞} [ENNReal.HolderTriple q r 2]
    {a b : ℝ → E 3 → ℝ} (ha : AEStronglyMeasurable (Function.uncurry a) (QM Ω T))
    (hb : AEStronglyMeasurable (Function.uncurry b) (QM Ω T))
    (hJ : ∫⁻ t, eLpNorm (a t) q (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) ≠ ⊤) {g : E 3 → ℝ}
    (hg : MemLp g r (OM Ω)) :
    Integrable (Function.uncurry fun t x => a t x * b t x * g x) (QM Ω T) := by
  have hg' : AEStronglyMeasurable (fun z : ℝ × E 3 => g z.2) (QM Ω T) := by
    rw [ph_QM_eq]
    exact hg.aestronglyMeasurable.comp_snd
  exact ⟨(ha.mul hb).mul hg', (ph_conv_bound ha hb hg).trans_lt
    (ENNReal.mul_lt_top hJ.lt_top hg)⟩

private theorem ph_conv_diff {q r : ℝ≥0∞} [ENNReal.HolderTriple q r 2]
    {a b : ℝ → E 3 → ℝ} (ha : AEStronglyMeasurable (Function.uncurry a) (QM Ω T))
    (hb : AEStronglyMeasurable (Function.uncurry b) (QM Ω T)) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hJb : ∫⁻ t, eLpNorm (a t) q (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) ≤ J)
    {g g' : E 3 → ℝ} (hg : MemLp g r (OM Ω)) (hg' : MemLp g' r (OM Ω)) {θ : ℝ → ℝ}
    (hθ : Measurable θ) {B : ℝ} (hB : ∀ t, |θ t| ≤ B) :
    edist (∫ z, a z.1 z.2 * b z.1 z.2 * g z.2 * θ z.1 ∂(QM Ω T))
        (∫ z, a z.1 z.2 * b z.1 z.2 * g' z.2 * θ z.1 ∂(QM Ω T)) ≤
      (ENNReal.ofReal B * J + 1) * eLpNorm (g - g') r (OM Ω) := by
  have hJ' := (hJb.trans_lt hJ.lt_top).ne
  have hi : ∀ h : E 3 → ℝ, MemLp h r (OM Ω) →
      Integrable (fun z : ℝ × E 3 => a z.1 z.2 * b z.1 z.2 * h z.2 * θ z.1) (QM Ω T) :=
    fun h hh => (ph_conv_integrable ha hb hJ' hh).mul_bdd (c := B)
      (hθ.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun z => hB z.1)
  have hr1 : MemLp (g - g') r (OM Ω) := hg.sub hg'
  rw [eDist_eq_eNorm_sub, ← integral_sub (hi g hg) (hi g' hg')]
  calc _ ≤ ∫⁻ z, ‖a z.1 z.2 * b z.1 z.2 * g z.2 * θ z.1 -
          a z.1 z.2 * b z.1 z.2 * g' z.2 * θ z.1‖ₑ ∂(QM Ω T) := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, ENNReal.ofReal B * ‖a z.1 z.2 * b z.1 z.2 * (g - g') z.2‖ₑ ∂(QM Ω T) := by
        refine lintegral_mono fun z => ?_
        have h1 : a z.1 z.2 * b z.1 z.2 * g z.2 * θ z.1 - a z.1 z.2 * b z.1 z.2 * g' z.2 * θ z.1 =
            θ z.1 * (a z.1 z.2 * b z.1 z.2 * (g - g') z.2) := by
          simp only [Pi.sub_apply]
          ring
        rw [h1, eNorm_mul]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hB z.1)
    _ = ENNReal.ofReal B * ∫⁻ z, ‖a z.1 z.2 * b z.1 z.2 * (g - g') z.2‖ₑ ∂(QM Ω T) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * (J * eLpNorm (g - g') r (OM Ω)) := by
        gcongr
        exact (ph_conv_bound ha hb hr1).trans (by gcongr)
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact le_self_add

/-- **Truncation lemma**: products bounded in `L¹(0, T; L^q)·L²` that converge weakly against
bounded functions converge weakly against functions of `L^r(Ω)`. -/
private theorem ph_ws_conv (hΩb : Bornology.IsBounded Ω) {q r : ℝ≥0∞}
    [ENNReal.HolderTriple q r 2] (hr : r ≠ ⊤) {a b : ℕ → ℝ → E 3 → ℝ} {a₀ b₀ : ℝ → E 3 → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (Function.uncurry (a n)) (QM Ω T))
    (hb : ∀ n, AEStronglyMeasurable (Function.uncurry (b n)) (QM Ω T))
    (ha₀ : AEStronglyMeasurable (Function.uncurry a₀) (QM Ω T))
    (hb₀ : AEStronglyMeasurable (Function.uncurry b₀) (QM Ω T)) {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hJb : ∀ n, ∫⁻ t, eLpNorm (a n t) q (OM Ω) * eLpNorm (b n t) 2 (OM Ω) ∂(TM T) ≤ J)
    (hJb₀ : ∫⁻ t, eLpNorm (a₀ t) q (OM Ω) * eLpNorm (b₀ t) 2 (OM Ω) ∂(TM T) ≤ J)
    (hw : WTend (QM Ω T) (fun n z => Function.uncurry (a n) z * Function.uncurry (b n) z)
      (fun z => Function.uncurry a₀ z * Function.uncurry b₀ z))
    {g : E 3 → ℝ} (hg : MemLp g r (OM Ω)) :
    PhWS Ω T (fun n t x => a n t x * b n t x * g x) (fun t x => a₀ t x * b₀ t x * g x) where
  int n := ph_conv_integrable (ha n) (hb n) ((hJb n).trans_lt hJ.lt_top).ne hg
  int₀ := ph_conv_integrable ha₀ hb₀ (hJb₀.trans_lt hJ.lt_top).ne hg
  lim θ hθ hB := by
    have := ph_finite_OM hΩb
    obtain ⟨B, hB⟩ := hB
    refine EMetric.tendsto_atTop.2 fun ε hε => ?_
    have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
    set c : ℝ≥0∞ := ENNReal.ofReal B * J + 1 with hc
    have hc0 : c ≠ 0 := by simp [hc]
    have hct : c ≠ ⊤ := by
      rw [hc]
      finiteness
    obtain ⟨g', hg', hgm⟩ := hg.exists_simpleFunc_eLpNorm_sub_lt hr
      (ENNReal.div_pos hε3.ne' hct).ne'
    have hcl : c * eLpNorm (g - ⇑g') r (OM Ω) < ε / 3 := ENNReal.mul_lt_of_lt_div' hg'
    obtain ⟨Bg, hBg⟩ := g'.exists_forall_norm_le
    have hlim := hw (fun z => g' z.2 * θ z.1)
      ((g'.measurable.comp measurable_snd).mul (hθ.comp measurable_fst))
      ⟨Bg * B, fun z => by
        rw [abs_mul]
        exact mul_le_mul (hBg z.2) (hB z.1) (abs_nonneg _) ((norm_nonneg _).trans (hBg z.2))⟩
    obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.1 hlim (ε / 3) hε3
    refine ⟨N, fun n hn => ?_⟩
    have hN' := hN n hn
    simp only [Function.uncurry_def, ← mul_assoc] at hN'
    calc _ ≤ edist (∫ z, a n z.1 z.2 * b n z.1 z.2 * g z.2 * θ z.1 ∂(QM Ω T))
            (∫ z, a n z.1 z.2 * b n z.1 z.2 * g' z.2 * θ z.1 ∂(QM Ω T)) +
          edist (∫ z, a n z.1 z.2 * b n z.1 z.2 * g' z.2 * θ z.1 ∂(QM Ω T))
            (∫ z, a₀ z.1 z.2 * b₀ z.1 z.2 * g' z.2 * θ z.1 ∂(QM Ω T)) +
          edist (∫ z, a₀ z.1 z.2 * b₀ z.1 z.2 * g' z.2 * θ z.1 ∂(QM Ω T))
            (∫ z, a₀ z.1 z.2 * b₀ z.1 z.2 * g z.2 * θ z.1 ∂(QM Ω T)) := edist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
        refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ hN') ?_
        · exact (ph_conv_diff (ha n) (hb n) hJ (hJb n) hg hgm hθ hB).trans_lt hcl
        · rw [edist_comm]
          exact (ph_conv_diff ha₀ hb₀ hJ hJb₀ hg hgm hθ hB).trans_lt hcl
      _ = ε := ENNReal.add_thirds ε

/-- Slices of a function on the cylinder have measurable `L²` norms. -/
private theorem ph_aesm_norm {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    AEStronglyMeasurable (fun t => eLpNorm (f t) 2 (OM Ω)) (TM T) := by
  rw [ph_QM_eq] at hf
  have hae : (fun t => eLpNorm (f t) 2 (OM Ω)) =ᵐ[TM T]
      fun t => (∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) ^ (1 / 2 : ℝ) := by
    filter_upwards [hf.prodMk_left] with t ht
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := OM Ω) (f := f t) (p := 2) (by simp)
      (by simp) ht
    simpa using h
  have hmeas : AEMeasurable (fun z : ℝ × E 3 => ‖Function.uncurry f z‖ₑ ^ (2 : ℝ))
      ((TM T).prod (OM Ω)) := hf.eNorm.pow_const _
  have hint : AEMeasurable (fun t => ∫⁻ x, ‖f t x‖ₑ ^ (2 : ℝ) ∂(OM Ω)) (TM T) :=
    hmeas.lintegral_prod_right'
  exact (hint.pow_const _).aestronglyMeasurable.congr hae.symm

private theorem ph_mem_multiIndices {k : ℕ} {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    α ∈ multiIndices 3 k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans hα), hα⟩

private theorem ph_norm_le_witness {k : ℕ} {p : ℝ≥0∞} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    eLpNorm (D α) p (OM Ω) ≤ witnessSobolevNorm k p Ω D :=
  Finset.single_le_sum (f := fun α => eLpNorm (D α) p (OM Ω)) (fun _ _ => zero_le)
    (ph_mem_multiIndices hα)

private theorem ph_self_le_witness (hΩ : IsOpen Ω) {k : ℕ} {p : ℝ≥0∞} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness k p Ω u D) :
    eLpNorm u p (OM Ω) ≤ witnessSobolevNorm k p Ω D := by
  have h0 := (h.2 0 (by simp)).2
  have h1 : D 0 =ᵐ[OM Ω] u := weakDeriv_unique hΩ h0
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self h0.1)
  rw [← eLpNorm_congr_ae h1]
  exact ph_norm_le_witness (by simp)

private theorem ph_deriv_le {k : ℕ} {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (h : IsBochnerSobolev k 2 2 Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    eLpNorm (Function.uncurry (D α)) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  rw [ph_eLpNorm_uncurry (h.2.1 α hα)]
  refine eLpNorm_mono_eNorm (ph_aesm_norm (h.2.1 α hα)) fun t => ?_
  simp only [eNorm_eq_self]
  exact ph_norm_le_witness (D := fun α => D α t) hα

private theorem ph_self_le (hΩ : IsOpen Ω) {k : ℕ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 2 Ω T u D) :
    eLpNorm (Function.uncurry u) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  rw [ph_eLpNorm_uncurry h.1]
  refine eLpNorm_mono_eNorm_ae (ph_aesm_norm h.1) ?_
  filter_upwards [h.2.2.1] with t ht
  simp only [eNorm_eq_self]
  exact ph_self_le_witness hΩ ht

private theorem ph_single_sum (i : Fin 3) : ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j = 1 := by
  simp

/-- The parts of the energy bound used for the evolution equations. -/
private theorem ph_bounds {M : Model 3} {K : ℝ} (hK : 0 < K) {χs bs : ℕ → ℝ}
    {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
    {S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n)} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ n, bochnerSobolevNorm 3 2 2 Ω T (S n).Dφ ≤ C' ∧
      bochnerSobolevNorm 1 2 2 Ω T (S n).Dσ ≤ C' ∧ bochnerSobolevNorm 1 2 2 Ω T (S n).Dμ ≤ C' ∧
      eLpNorm (fun t => dualNorm 5 Ω fun ζ _ => (S n).σt t ζ) (5 / 4) (TM T) ≤ C' ∧
      ENNReal.ofReal (Real.sqrt (bs n)) *
        eLpNorm (fun t => eLpNorm ((S n).trσ t) 2 (surfaceMeasure Ω)) 2 (TM T) ≤ C' ∧
      ∀ i, eLpNorm (Function.uncurry (vs n i)) 2 (QM Ω T) ≤ C' := by
  have hκ : ENNReal.ofReal (1 / Real.sqrt K) ≠ 0 := by
    simpa using Real.sqrt_pos.2 hK
  refine ⟨C + C / ENNReal.ofReal (1 / Real.sqrt K),
    ENNReal.add_ne_top.2 ⟨hC, ENNReal.div_ne_top hC hκ⟩, fun n => ?_⟩
  have h := hbound n
  rw [RegularWeakSolution.normSum] at h
  refine ⟨le_trans ?_ (h.trans le_self_add), le_trans ?_ (h.trans le_self_add),
    le_trans ?_ (h.trans le_self_add), le_trans ?_ (h.trans le_self_add),
    le_trans ?_ (h.trans le_self_add), fun i => ?_⟩
  · refine le_trans ?_ (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
        (le_add_right le_rfl)))))))))))
    exact le_add_self
  · refine le_trans ?_ (le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_right le_rfl)))))
    exact le_add_self
  · refine le_trans ?_ (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
    exact le_add_self
  · refine le_trans ?_ (le_add_right (le_add_right (le_add_right (le_add_right (le_add_right
      (le_add_right le_rfl))))))
    exact le_add_self
  · refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
    exact le_add_self
  · refine le_add_left ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hκ) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ph_eLpNorm_uncurry ((S n).v_l2 i).1]
    refine le_trans ?_ (le_add_self.trans h)
    gcongr
    refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
    exact Finset.single_le_sum
      (f := fun i => eLpNorm (fun t => eLpNorm (vs n i t) 2 (OM Ω)) 2 (TM T))
      (fun _ _ => zero_le) (Finset.mem_univ i)

private theorem ph_norm_bdd_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {m w : X → ℝ}
    (hm : AEStronglyMeasurable m ν) (hw : AEStronglyMeasurable w ν) {B : ℝ}
    (hB : ∀ x, |m x| ≤ B) (p : ℝ≥0∞) :
    eLpNorm (fun x => m x * w x) p ν ≤ ENNReal.ofReal B * eLpNorm w p ν := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.mul hw) (Eventually.of_forall fun x => ?_) p
  change ‖m x * w x‖ ≤ B * ‖w x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- Weak convergence of the source terms. -/
private theorem ph_ws_source (hb : Bornology.IsBounded Ω) {Λ Θ : ℝ → ℝ → ℝ}
    (hΛ : Continuous (Function.uncurry Λ)) (hΘ : Continuous (Function.uncurry Θ)) {R : ℝ}
    (hR : 0 < R) (hΘR : ∀ a b, |Θ a b| ≤ R) (hΛR : ∀ a b, |Λ a b| ≤ R * (1 + |a| + |b|))
    {f h m : ℕ → ℝ → E 3 → ℝ} {f₀ h₀ m₀ : ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : ∀ n, eLpNorm (Function.uncurry (f n)) 2 (QM Ω T) ≤ C)
    (hh : ∀ n, eLpNorm (Function.uncurry (h n)) 2 (QM Ω T) ≤ C)
    (hm : ∀ n, eLpNorm (Function.uncurry (m n)) 2 (QM Ω T) ≤ C)
    (haf : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => f n z.1 z.2) atTop (𝓝 (f₀ z.1 z.2)))
    (hah : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => h n z.1 z.2) atTop (𝓝 (h₀ z.1 z.2)))
    (hm₀ : MemLp (Function.uncurry m₀) 2 (QM Ω T))
    (hwm : WTend (QM Ω T) (fun n => Function.uncurry (m n)) (Function.uncurry m₀))
    {g : E 3 → ℝ} (hg : MemLp g 2 (OM Ω)) :
    PhWS Ω T (fun n t x => (Λ (f n t x) (h n t x) - Θ (f n t x) (h n t x) * m n t x) * g x)
      (fun t x => (Λ (f₀ t x) (h₀ t x) - Θ (f₀ t x) (h₀ t x) * m₀ t x) * g x) := by
  have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hb
  have mf : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => f n z.1 z.2) (QM Ω T) :=
    fun n => MemLp.aestronglyMeasurable ((hf n).trans_lt hC.lt_top)
  have mh : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => h n z.1 z.2) (QM Ω T) :=
    fun n => MemLp.aestronglyMeasurable ((hh n).trans_lt hC.lt_top)
  have mm : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => m n z.1 z.2) (QM Ω T) :=
    fun n => MemLp.aestronglyMeasurable ((hm n).trans_lt hC.lt_top)
  have mΛ : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => Λ (f n z.1 z.2) (h n z.1 z.2))
      (QM Ω T) := fun n => hΛ.comp_aestronglyMeasurable ((mf n).prodMk (mh n))
  have mΘ : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => Θ (f n z.1 z.2) (h n z.1 z.2))
      (QM Ω T) := fun n => hΘ.comp_aestronglyMeasurable ((mf n).prodMk (mh n))
  set A : ℝ≥0∞ := ENNReal.ofReal R * (eLpNorm (fun _ : ℝ × E 3 => (1 : ℝ)) 2 (QM Ω T) + C + C)
    with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨MemLp.eLpNorm_ne_top (memLp_const 1), hC⟩, hC⟩)
  have bΛ : ∀ n, eLpNorm (fun z : ℝ × E 3 => Λ (f n z.1 z.2) (h n z.1 z.2)) 2 (QM Ω T) ≤ A := by
    intro n
    have m1 : AEStronglyMeasurable (fun z : ℝ × E 3 => |f n z.1 z.2|) (QM Ω T) := (mf n).norm
    have m2 : AEStronglyMeasurable (fun z : ℝ × E 3 => |h n z.1 z.2|) (QM Ω T) := (mh n).norm
    have m0 : AEStronglyMeasurable (fun _ : ℝ × E 3 => (1 : ℝ)) (QM Ω T) :=
      aestronglyMeasurable_const
    calc _ ≤ eLpNorm (fun z : ℝ × E 3 => R * (1 + |f n z.1 z.2| + |h n z.1 z.2|)) 2 (QM Ω T) :=
          eLpNorm_mono_real (mΛ n) fun z => hΛR _ _
      _ = ENNReal.ofReal R *
          eLpNorm (fun z : ℝ × E 3 => 1 + |f n z.1 z.2| + |h n z.1 z.2|) 2 (QM Ω T) := by
          have := eLpNorm_const_smul R (fun z : ℝ × E 3 => 1 + |f n z.1 z.2| + |h n z.1 z.2|) 2
            (QM Ω T)
          rw [Real.eNorm_eq_ofReal hR.le] at this
          exact this
      _ ≤ A := by
          rw [hA]
          gcongr
          refine (eLpNorm_add_le (by norm_num)).trans ?_
          gcongr
          · refine (eLpNorm_add_le (by norm_num)).trans ?_
            gcongr
            exact (eLpNorm_norm (fun z : ℝ × E 3 => f n z.1 z.2) (mf n)).le.trans (hf n)
          · exact (eLpNorm_norm (fun z : ℝ × E 3 => h n z.1 z.2) (mh n)).le.trans (hh n)
  have aΛ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => Λ (f n z.1 z.2) (h n z.1 z.2)) atTop
      (𝓝 (Λ (f₀ z.1 z.2) (h₀ z.1 z.2))) := by
    filter_upwards [haf, hah] with z h1 h2
    exact (hΛ.tendsto (f₀ z.1 z.2, h₀ z.1 z.2)).comp (h1.prodMk_nhds h2)
  have aΘ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => Θ (f n z.1 z.2) (h n z.1 z.2)) atTop
      (𝓝 (Θ (f₀ z.1 z.2) (h₀ z.1 z.2))) := by
    filter_upwards [haf, hah] with z h1 h2
    exact (hΘ.tendsto (f₀ z.1 z.2, h₀ z.1 z.2)).comp (h1.prodMk_nhds h2)
  obtain ⟨hΛ₀, hwΛ⟩ := wTend_of_ae_tendsto mΛ hAt bΛ aΛ
  have hwΘ := wTend_bdd_mul mΘ (fun n z => hΘR _ _) aΘ mm hC hm hm₀ hwm
  have bΘ : ∀ n, eLpNorm (fun z : ℝ × E 3 => Θ (f n z.1 z.2) (h n z.1 z.2) * m n z.1 z.2) 2
      (QM Ω T) ≤ ENNReal.ofReal R * C := fun n =>
    (ph_norm_bdd_mul (mΘ n) (mm n) (fun z => hΘR _ _) 2).trans (by gcongr; exact hm n)
  have mΘ₀ : MemLp (fun z : ℝ × E 3 => Θ (f₀ z.1 z.2) (h₀ z.1 z.2) * m₀ z.1 z.2) 2 (QM Ω T) := by
    have m1 : AEStronglyMeasurable (fun z : ℝ × E 3 => Θ (f₀ z.1 z.2) (h₀ z.1 z.2)) (QM Ω T) :=
      aestronglyMeasurable_of_tendsto_ae atTop mΘ aΘ
    exact (ph_norm_bdd_mul m1 hm₀.aestronglyMeasurable (fun z => hΘR _ _) 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₀)
  have w1 := ph_ws_mul (T := T) (Ω := Ω) hb hAt (f := fun n t x => Λ (f n t x) (h n t x))
    (f₀ := fun t x => Λ (f₀ t x) (h₀ t x)) bΛ hΛ₀ hwΛ hg
  have w2 := ph_ws_mul (T := T) (Ω := Ω) hb (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    (f := fun n t x => Θ (f n t x) (h n t x) * m n t x)
    (f₀ := fun t x => Θ (f₀ t x) (h₀ t x) * m₀ t x) bΘ mΘ₀ hwΘ hg
  have w := w1.add (w2.const_mul (-1))
  convert w using 4 <;> ring

/-- Weak convergence of the diffusion terms. -/
private theorem ph_ws_mobility (hb : Bornology.IsBounded Ω) {m : ℝ → ℝ} (hm : Continuous m)
    {B : ℝ} (hB : ∀ t, |m t| ≤ B) {f w : ℕ → ℝ → E 3 → ℝ} {f₀ w₀ : ℝ → E 3 → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hf : ∀ n, AEStronglyMeasurable (Function.uncurry (f n)) (QM Ω T))
    (haf : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => f n z.1 z.2) atTop (𝓝 (f₀ z.1 z.2)))
    (hw : ∀ n, eLpNorm (Function.uncurry (w n)) 2 (QM Ω T) ≤ C)
    (hw₀ : MemLp (Function.uncurry w₀) 2 (QM Ω T))
    (hww : WTend (QM Ω T) (fun n => Function.uncurry (w n)) (Function.uncurry w₀))
    {g : E 3 → ℝ} (hg : MemLp g 2 (OM Ω)) :
    PhWS Ω T (fun n t x => m (f n t x) * w n t x * g x)
      (fun t x => m (f₀ t x) * w₀ t x * g x) := by
  have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hb
  have mm : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => m (f n z.1 z.2)) (QM Ω T) :=
    fun n => hm.comp_aestronglyMeasurable (hf n)
  have am : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => m (f n z.1 z.2)) atTop (𝓝 (m (f₀ z.1 z.2))) := by
    filter_upwards [haf] with z hz
    exact (hm.tendsto _).comp hz
  have mw : ∀ n, AEStronglyMeasurable (Function.uncurry (w n)) (QM Ω T) :=
    fun n => MemLp.aestronglyMeasurable ((hw n).trans_lt hC.lt_top)
  have hwm := wTend_bdd_mul mm (fun n z => hB _) am mw hC hw hw₀ hww
  exact ph_ws_mul (T := T) (Ω := Ω) hb (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
    (f := fun n t x => m (f n t x) * w n t x) (f₀ := fun t x => m (f₀ t x) * w₀ t x)
    (fun n => (ph_norm_bdd_mul (mm n) (mw n) (fun z => hB _) 2).trans (by gcongr; exact hw n))
    ((ph_norm_bdd_mul (aestronglyMeasurable_of_tendsto_ae atTop mm am) hw₀.aestronglyMeasurable
      (fun z => hB _) 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₀)) hwm hg

/-- `∫₀ᵀ ‖u‖_{L^q} ‖b‖_{L²}` is bounded when `‖u‖_{L^q} ≤ c ‖u‖_{H^k}`. -/
private theorem ph_time_holder {k : ℕ} {q c : ℝ≥0∞} (hc : c ≠ ⊤) {u b : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (hu : IsBochnerSobolev k 2 2 Ω T u D)
    (he : ∀ᵐ t ∂(TM T), eLpNorm (u t) q (OM Ω) ≤ c * witnessSobolevNorm k 2 Ω fun α => D α t)
    (hb : AEStronglyMeasurable (Function.uncurry b) (QM Ω T)) :
    ∫⁻ t, eLpNorm (u t) q (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) ≤
      c * (bochnerSobolevNorm k 2 2 Ω T D * eLpNorm (Function.uncurry b) 2 (QM Ω T)) := by
  have mW : AEStronglyMeasurable (fun t => witnessSobolevNorm k 2 Ω fun α => D α t) (TM T) :=
    MemLp.aestronglyMeasurable hu.2.2.2
  have mb := ph_aesm_norm hb
  calc _ ≤ ∫⁻ t, c * ((witnessSobolevNorm k 2 Ω fun α => D α t) * eLpNorm (b t) 2 (OM Ω))
          ∂(TM T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [he] with t ht
        rw [← mul_assoc]
        gcongr
    _ = c * ∫⁻ t, (witnessSobolevNorm k 2 Ω fun α => D α t) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) :=
        lintegral_const_mul' _ _ hc
    _ ≤ _ := by
        gcongr
        rw [ph_eLpNorm_uncurry hb, bochnerSobolevNorm,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) mW,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) mb]
        simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
          mW.aemeasurable mb.aemeasurable

/-- Continuity of `(ζ, ∇ζ) ↦ ∫ c ζ + a · ∇ζ` in the norm of `W^{1,ℓ}(Ω)`. -/
private theorem ph_lin_bound {ℓ' ℓ : ℝ≥0∞} [ENNReal.HolderTriple ℓ' ℓ 1] {c : E 3 → ℝ}
    {a : Fin 3 → E 3 → ℝ} (hc : MemLp c ℓ' (OM Ω)) (ha : ∀ i, MemLp (a i) ℓ' (OM Ω))
    {ζ ζ' : E 3 → ℝ} {D D' : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness 1 ℓ Ω ζ D)
    (h' : IsSobolevWitness 1 ℓ Ω ζ' D') :
    ‖(∫ x in Ω, (c x * ζ x + ∑ i, a i x * D (Pi.single i 1) x)) -
        ∫ x in Ω, (c x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x)‖ₑ ≤
      (eLpNorm c ℓ' (OM Ω) + ∑ i, eLpNorm (a i) ℓ' (OM Ω)) * wdist ℓ Ω ζ ζ' D D' := by
  have hs : ∀ i : Fin 3, ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => (ph_single_sum i).le
  have hint : ∀ (f g : E 3 → ℝ), MemLp f ℓ' (OM Ω) → MemLp g ℓ (OM Ω) →
      Integrable (fun x => f x * g x) (OM Ω) := fun f g hf hg =>
    memLp_one_iff_integrable.1 (hf.mul (r := 1) hg)
  have hbd : ∀ (f g : E 3 → ℝ), MemLp f ℓ' (OM Ω) → MemLp g ℓ (OM Ω) →
      ∫⁻ x, ‖f x * g x‖ₑ ∂(OM Ω) ≤ eLpNorm f ℓ' (OM Ω) * eLpNorm g ℓ (OM Ω) := fun f g hf hg =>
    lintegral_eNorm_le_eLpNorm_one.trans
      (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)
  have hz : MemLp (ζ - ζ') ℓ (OM Ω) := h.1.sub h'.1
  have hD : ∀ i : Fin 3, MemLp (D (Pi.single i 1) - D' (Pi.single i 1)) ℓ (OM Ω) :=
    fun i => (h.2 _ (hs i)).1.sub (h'.2 _ (hs i)).1
  have i1 : Integrable (fun x => c x * ζ x + ∑ i, a i x * D (Pi.single i 1) x) (OM Ω) :=
    (hint _ _ hc h.1).add (integrable_finsetSum _ fun i _ => hint _ _ (ha i) (h.2 _ (hs i)).1)
  have i2 : Integrable (fun x => c x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x) (OM Ω) :=
    (hint _ _ hc h'.1).add (integrable_finsetSum _ fun i _ => hint _ _ (ha i) (h'.2 _ (hs i)).1)
  rw [← integral_sub i1 i2]
  calc _ ≤ ∫⁻ x, ‖c x * ζ x + ∑ i, a i x * D (Pi.single i 1) x -
          (c x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x)‖ₑ ∂(OM Ω) :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (‖c x * (ζ - ζ') x‖ₑ + ∑ i, ‖a i x *
          (D (Pi.single i 1) - D' (Pi.single i 1)) x‖ₑ) ∂(OM Ω) := by
        refine lintegral_mono fun x => ?_
        have h1 : c x * ζ x + ∑ i, a i x * D (Pi.single i 1) x -
            (c x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x) =
            c x * (ζ - ζ') x + ∑ i, a i x * (D (Pi.single i 1) - D' (Pi.single i 1)) x := by
          simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          ring
        rw [h1]
        exact (eNorm_add_le _ _).trans (by gcongr; exact eNorm_sum_le _ _)
    _ = ∫⁻ x, ‖c x * (ζ - ζ') x‖ₑ ∂(OM Ω) + ∑ i, ∫⁻ x, ‖a i x *
          (D (Pi.single i 1) - D' (Pi.single i 1)) x‖ₑ ∂(OM Ω) := by
        rw [lintegral_add_left' (hint _ _ hc hz).aestronglyMeasurable.eNorm,
          lintegral_finsetSum' _ fun i _ => (hint _ _ (ha i) (hD i)).aestronglyMeasurable.eNorm]
    _ ≤ eLpNorm c ℓ' (OM Ω) * eLpNorm (ζ - ζ') ℓ (OM Ω) + ∑ i, eLpNorm (a i) ℓ' (OM Ω) *
          eLpNorm (D (Pi.single i 1) - D' (Pi.single i 1)) ℓ (OM Ω) := by
        gcongr with i
        · exact hbd _ _ hc hz
        · exact hbd _ _ (ha i) (hD i)
    _ ≤ _ := by
        rw [wdist, add_mul, Finset.sum_mul]
        gcongr with i
        · exact le_self_add
        · exact (Finset.single_le_sum (f := fun i : Fin 3 =>
            eLpNorm (D (Pi.single i 1) - D' (Pi.single i 1)) ℓ (OM Ω)) (fun _ _ => zero_le)
            (Finset.mem_univ i)).trans le_add_self

end PartH0

/-! ### Convection and the equation for `φ` in the limit -/
section PartH1
variable {M : Model 3} {K : ℝ} {Ω : Set (E 3)} {T : ℝ}
  {χs bs : ℕ → ℝ} {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
  {S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n)}
  {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
  {Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}

private theorem ph_witness_mono {k l : ℕ} (hkl : l ≤ k) {q : ℝ≥0∞} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness k q Ω u D) : IsSobolevWitness l q Ω u D :=
  ⟨h.1, fun α hα => h.2 α (hα.trans hkl)⟩

private theorem ph_witness_norm_mono {k l : ℕ} (hkl : l ≤ k) {q : ℝ≥0∞}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} : witnessSobolevNorm l q Ω D ≤ witnessSobolevNorm k q Ω D := by
  refine Finset.sum_le_sum_of_subset fun α hα => ?_
  simp only [multiIndices, Finset.mem_filter] at hα
  exact ph_mem_multiIndices (hα.2.trans hkl)

/-- `L²(0, T; H³)` functions times `L²` functions are integrable in time with values in `L²`. -/
private theorem ph_time_φ (hΩ : IsBoundedC3Domain Ω) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (u b : ℝ → E 3 → ℝ) (D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ),
      IsBochnerSobolev 3 2 2 Ω T u D → AEStronglyMeasurable (Function.uncurry b) (QM Ω T) →
      ∫⁻ t, eLpNorm (u t) ⊤ (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) ≤
        c * (bochnerSobolevNorm 3 2 2 Ω T D * eLpNorm (Function.uncurry b) 2 (QM Ω T)) := by
  obtain ⟨c, hc, h⟩ := exists_linfty_bound (isBoundedLipschitzDomain_of_c3 hΩ) hΩ.1.nonempty
  refine ⟨c, hc, fun u b D hu hb => ph_time_holder hc hu ?_ hb⟩
  filter_upwards [hu.2.2.1] with t ht
  exact (h _ _ (ph_witness_mono (by norm_num) ht)).trans
    (by gcongr; exact ph_witness_norm_mono (by norm_num))

private theorem ph_time_σ (hΩ : IsBoundedC3Domain Ω) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (u b : ℝ → E 3 → ℝ) (D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ),
      IsBochnerSobolev 1 2 2 Ω T u D → AEStronglyMeasurable (Function.uncurry b) (QM Ω T) →
      ∫⁻ t, eLpNorm (u t) (10 / 3) (OM Ω) * eLpNorm (b t) 2 (OM Ω) ∂(TM T) ≤
        c * (bochnerSobolevNorm 1 2 2 Ω T D * eLpNorm (Function.uncurry b) 2 (QM Ω T)) := by
  obtain ⟨c, hc, h⟩ := exists_l103_bound (isBoundedLipschitzDomain_of_c3 hΩ)
  refine ⟨c, hc, fun u b D hu hb => ph_time_holder hc hu ?_ hb⟩
  filter_upwards [hu.2.2.1] with t ht
  exact h _ _ ht

private theorem ph_holder_103 : ENNReal.HolderTriple (10 / 3) 5 2 := by
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

/-- Weak convergence of the convection terms on the cylinder. -/
private theorem ph_ws_convection (hΩ : IsBoundedC3Domain Ω) {q r : ℝ≥0∞}
    [ENNReal.HolderTriple q r 2] (hr : r ≠ ⊤) {a : ℕ → ℝ → E 3 → ℝ} {a₀ : ℝ → E 3 → ℝ}
    {w : ℕ → Fin 3 → ℝ → E 3 → ℝ} {w₀ : Fin 3 → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (ha : ∀ n, MemLp (Function.uncurry (a n)) 2 (QM Ω T))
    (ha₀ : MemLp (Function.uncurry a₀) 2 (QM Ω T))
    (hs : Tendsto (fun n => eLpNorm (Function.uncurry (a n) - Function.uncurry a₀) 2 (QM Ω T))
      atTop (𝓝 0))
    (hw : ∀ n i, eLpNorm (Function.uncurry (w n i)) 2 (QM Ω T) ≤ C)
    (hw₀ : ∀ i, MemLp (Function.uncurry (w₀ i)) 2 (QM Ω T))
    (hww : ∀ i, WTend (QM Ω T) (fun n => Function.uncurry (w n i)) (Function.uncurry (w₀ i)))
    {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hJb : ∀ n i, ∫⁻ t, eLpNorm (a n t) q (OM Ω) * eLpNorm (w n i t) 2 (OM Ω) ∂(TM T) ≤ J)
    (hJb₀ : ∀ i, ∫⁻ t, eLpNorm (a₀ t) q (OM Ω) * eLpNorm (w₀ i t) 2 (OM Ω) ∂(TM T) ≤ J)
    {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hD : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) r (OM Ω)) :
    PhWS Ω T (fun n t x => a n t x * ∑ i, w n i t x * Dζ (Pi.single i 1) x)
      (fun t x => a₀ t x * ∑ i, w₀ i t x * Dζ (Pi.single i 1) x) := by
  have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hΩ.2.1
  have hwm : ∀ n i, AEStronglyMeasurable (Function.uncurry (w n i)) (QM Ω T) :=
    fun n i => MemLp.aestronglyMeasurable ((hw n i).trans_lt hC.lt_top)
  have h := PhWS.sum fun i => ph_ws_conv hΩ.2.1 hr (q := q)
    (fun n => (ha n).aestronglyMeasurable) (fun n => hwm n i) ha₀.aestronglyMeasurable
    (hw₀ i).aestronglyMeasurable hJ (fun n => hJb n i) (hJb₀ i)
    (wTend_strong_mul ha ha₀ hs (fun n => hwm n i) hC (fun n => hw n i) (hw₀ i) (hww i)) (hD i)
  simpa only [Finset.mul_sum, mul_assoc] using h

private theorem ph_memLp_self (hΩ : IsBoundedC3Domain Ω) {k : ℕ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 2 Ω T u D) :
    MemLp (Function.uncurry u) 2 (QM Ω T) :=
  (ph_self_le hΩ.2.2.1 h).trans_lt h.2.2.2

private theorem ph_ws_conv_φ (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ Dζ) :
    PhWS Ω T (fun n t x => φs n t x * ∑ i, vs n i t x * Dζ (Pi.single i 1) x)
      (fun t x => φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) := by
  obtain ⟨C', hC', hb⟩ := ph_bounds hK hC hbound
  obtain ⟨c, hc, h⟩ := ph_time_φ (T := T) hΩ
  have hJ₀ : ∑ i, c * (bochnerSobolevNorm 3 2 2 Ω T Dφ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top hc.lt_top
      (ENNReal.mul_lt_top P.bφ3.2.2.2 (P.mv i))).ne
  refine ph_ws_convection hΩ (q := ⊤) (by simp) hC'
    (fun n => ph_memLp_self hΩ (S n).φ_l2_h3) (ph_memLp_self hΩ P.bφ3) P.sφ
    (fun n i => (hb n).2.2.2.2.2 i) P.mv P.wv
    (J := c * (C' * C') + ∑ i, c * (bochnerSobolevNorm 3 2 2 Ω T Dφ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T)))
    (ENNReal.add_ne_top.2 ⟨by finiteness, hJ₀⟩) (fun n i => ?_) (fun i => ?_)
    fun i => (hζ.2 _ (ph_single_sum i).le).1
  · refine le_add_right ((h _ _ _ (S n).φ_l2_h3 ((S n).v_l2 i).1).trans ?_)
    gcongr
    · exact (hb n).1
    · exact (hb n).2.2.2.2.2 i
  · refine le_add_left ((h _ _ _ P.bφ3 (P.mv i).aestronglyMeasurable).trans ?_)
    exact Finset.single_le_sum (f := fun i => c * (bochnerSobolevNorm 3 2 2 Ω T Dφ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T))) (fun _ _ => zero_le) (Finset.mem_univ i)

private theorem ph_ws_conv_σ (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    PhWS Ω T (fun n t x => σs n t x * ∑ i, vs n i t x * Dζ (Pi.single i 1) x)
      (fun t x => σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) := by
  obtain ⟨C', hC', hb⟩ := ph_bounds hK hC hbound
  obtain ⟨c, hc, h⟩ := ph_time_σ (T := T) hΩ
  have := ph_holder_103
  have hJ₀ : ∑ i, c * (bochnerSobolevNorm 1 2 2 Ω T Dσ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top hc.lt_top
      (ENNReal.mul_lt_top P.bσ1.2.2.2 (P.mv i))).ne
  refine ph_ws_convection hΩ (q := 10 / 3) (by simp) hC'
    (fun n => ph_memLp_self hΩ (S n).σ_l2_h1) (ph_memLp_self hΩ P.bσ1) P.sσ
    (fun n i => (hb n).2.2.2.2.2 i) P.mv P.wv
    (J := c * (C' * C') + ∑ i, c * (bochnerSobolevNorm 1 2 2 Ω T Dσ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T)))
    (ENNReal.add_ne_top.2 ⟨by finiteness, hJ₀⟩) (fun n i => ?_) (fun i => ?_)
    fun i => (hζ.2 _ (ph_single_sum i).le).1
  · refine le_add_right ((h _ _ _ (S n).σ_l2_h1 ((S n).v_l2 i).1).trans ?_)
    gcongr
    · exact (hb n).2.1
    · exact (hb n).2.2.2.2.2 i
  · refine le_add_left ((h _ _ _ P.bσ1 (P.mv i).aestronglyMeasurable).trans ?_)
    exact Finset.single_le_sum (f := fun i => c * (bochnerSobolevNorm 1 2 2 Ω T Dσ *
      eLpNorm (Function.uncurry (v i)) 2 (QM Ω T))) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- Convergence of the convection terms. -/
private theorem limit_convection_φ (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ Dζ) :
    WTend (TM T) (fun n t => ∫ x in Ω, φs n t x * ∑ i, vs n i t x * Dζ (Pi.single i 1) x)
      (fun t => ∫ x in Ω, φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) :=
  (ph_ws_conv_φ hΩ hK hC hbound P hζ).wTend

private theorem limit_convection_σ (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    WTend (TM T) (fun n t => ∫ x in Ω, σs n t x * ∑ i, vs n i t x * Dζ (Pi.single i 1) x)
      (fun t => ∫ x in Ω, σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) :=
  (ph_ws_conv_σ hΩ hK hC hbound P hζ).wTend

/-- Weak convergence of the diffusion and source terms of the equation for `φ`. -/
private theorem ph_ws_local (hΩ : IsBoundedC3Domain Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) {f h m : ℕ → ℝ → E 3 → ℝ} {f₀ h₀ m₀ : ℝ → E 3 → ℝ}
    {w : ℕ → Fin 3 → ℝ → E 3 → ℝ} {w₀ : Fin 3 → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hf : ∀ n, eLpNorm (Function.uncurry (f n)) 2 (QM Ω T) ≤ C)
    (hh : ∀ n, eLpNorm (Function.uncurry (h n)) 2 (QM Ω T) ≤ C)
    (hm : ∀ n, eLpNorm (Function.uncurry (m n)) 2 (QM Ω T) ≤ C)
    (hw : ∀ n i, eLpNorm (Function.uncurry (w n i)) 2 (QM Ω T) ≤ C)
    (haf : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => f n z.1 z.2) atTop (𝓝 (f₀ z.1 z.2)))
    (hah : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => h n z.1 z.2) atTop (𝓝 (h₀ z.1 z.2)))
    (hm₀ : MemLp (Function.uncurry m₀) 2 (QM Ω T))
    (hw₀ : ∀ i, MemLp (Function.uncurry (w₀ i)) 2 (QM Ω T))
    (hwm : WTend (QM Ω T) (fun n => Function.uncurry (m n)) (Function.uncurry m₀))
    (hww : ∀ i, WTend (QM Ω T) (fun n => Function.uncurry (w n i)) (Function.uncurry (w₀ i)))
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ Dζ) :
    PhWS Ω T (fun n t x => -(M.m (f n t x) * ∑ i, w n i t x * Dζ (Pi.single i 1) x) +
        M.Γφ (f n t x) (m n t x) (h n t x) * ζ x)
      (fun t x => -(M.m (f₀ t x) * ∑ i, w₀ i t x * Dζ (Pi.single i 1) x) +
        M.Γφ (f₀ t x) (m₀ t x) (h₀ t x) * ζ x) := by
  obtain ⟨-, -, -, -, hmc, -, ⟨m₀', m₁, n₀, n₁, hm0, hm1, -, -, hmb⟩, hΛ, hΘ, -, -, -, -, R₀, -,
    -, hR₀, -, -, hG, -⟩ := hχ
  have h1 := (PhWS.sum fun i => ph_ws_mobility hΩ.2.1 hmc (B := m₁)
    (fun t => abs_le.2 ⟨by linarith [(hmb t).1], (hmb t).2.1⟩) hC
    (fun n => MemLp.aestronglyMeasurable ((hf n).trans_lt hC.lt_top)) haf (fun n => hw n i)
    (hw₀ i) (hww i) (hζ.2 _ (ph_single_sum i).le).1).const_mul (-1)
  have h2 := ph_ws_source hΩ.2.1 hΛ hΘ hR₀ (fun a b => (hG a b).2.1)
    (fun a b => (hG a b).2.2.2.1) hC hf hh hm haf hah hm₀ hwm hζ.1
  have h3 := h1.add h2
  simpa only [Finset.mul_sum, mul_assoc, neg_one_mul, Finset.sum_neg_distrib, Model.Γφ] using h3

private theorem limit_φt (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K)
    (hχ : ∀ n, CoefficientAssumptions M (χs n)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ Dζ) :
    WTend (TM T) (fun n t => (S n).φt t ζ) (fun t => rhsφ M Ω φ μ σ v Dμ t ζ Dζ) := by
  obtain ⟨C', hC', hb⟩ := ph_bounds hK hC hbound
  have hs : ∀ i : Fin 3, ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => (ph_single_sum i).le
  have h1 := (ph_ws_local (T := T) hΩ (hχ 0) hC'
    (fun n => (ph_self_le hΩ.2.2.1 (S n).φ_l2_h3).trans (hb n).1)
    (fun n => (ph_self_le hΩ.2.2.1 (S n).σ_l2_h1).trans (hb n).2.1)
    (fun n => (ph_self_le hΩ.2.2.1 (S n).μ_l2_h1).trans (hb n).2.2.1)
    (w := fun n i => (S n).Dμ (Pi.single i 1))
    (fun n i => (ph_deriv_le (S n).μ_l2_h1 (hs i)).trans (hb n).2.2.1) P.aφ P.aσ
    (ph_memLp_self hΩ P.bμ) (w₀ := fun i => Dμ (Pi.single i 1))
    (fun i => (ph_deriv_le P.bμ (hs i)).trans_lt P.bμ.2.2.2) P.wμ (fun i => P.wDμ _ (hs i))
    hζ).add (ph_ws_conv_φ hΩ hK hC hbound P hζ)
  intro θ hθ hB
  refine (h1.wTend θ hθ hB).congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [(S n).eq_φ] with t ht
  rw [ht ζ Dζ hζ]

private theorem ph_tendsto_const_wTend {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} : WTend ν (fun _ : ℕ => f) f := fun _ _ _ => tendsto_const_nhds

private theorem rhsφ_integrable (hΩ : IsBoundedC3Domain Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 2 Ω ζ Dζ) :
    Integrable (fun t => rhsφ M Ω φ μ σ v Dμ t ζ Dζ) (TM T) := by
  have hs : ∀ i : Fin 3, ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => (ph_single_sum i).le
  have mφ := ph_memLp_self hΩ P.bφ3
  have mσ := ph_memLp_self hΩ P.bσ1
  have mμ := ph_memLp_self hΩ P.bμ
  have mDμ : ∀ i : Fin 3, MemLp (Function.uncurry (Dμ (Pi.single i 1))) 2 (QM Ω T) :=
    fun i => (ph_deriv_le P.bμ (hs i)).trans_lt P.bμ.2.2.2
  have h1 := ph_ws_local (T := T) hΩ hχ (f := fun _ => φ) (h := fun _ => σ) (m := fun _ => μ)
    (f₀ := φ) (h₀ := σ) (w := fun _ i => Dμ (Pi.single i 1)) (w₀ := fun i => Dμ (Pi.single i 1))
    (C := eLpNorm (Function.uncurry φ) 2 (QM Ω T) + eLpNorm (Function.uncurry σ) 2 (QM Ω T) +
      eLpNorm (Function.uncurry μ) 2 (QM Ω T) +
      ∑ i : Fin 3, eLpNorm (Function.uncurry (Dμ (Pi.single i 1))) 2 (QM Ω T))
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨mφ.ne, mσ.ne⟩, mμ.ne⟩,
      (ENNReal.sum_lt_top.2 fun i _ => mDμ i).ne⟩)
    (fun _ => le_add_right (le_add_right (le_add_right le_rfl)))
    (fun _ => le_add_right (le_add_right (le_add_left le_rfl)))
    (fun _ => le_add_right (le_add_left le_rfl))
    (fun _ i => le_add_left (Finset.single_le_sum
      (f := fun i : Fin 3 => eLpNorm (Function.uncurry (Dμ (Pi.single i 1))) 2 (QM Ω T))
      (fun _ _ => zero_le) (Finset.mem_univ i)))
    (Eventually.of_forall fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => tendsto_const_nhds) mμ mDμ ph_tendsto_const_wTend
    (fun _ => ph_tendsto_const_wTend) hζ
  obtain ⟨c, hc, h⟩ := ph_time_φ (T := T) hΩ
  have h2 : Integrable (Function.uncurry fun t x =>
      φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) (QM Ω T) := by
    have := integrable_finsetSum Finset.univ fun i _ =>
      ph_conv_integrable (q := ⊤) (r := 2) mφ.aestronglyMeasurable (P.mv i).aestronglyMeasurable
        ((h _ _ _ P.bφ3 (P.mv i).aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hc.lt_top
          (ENNReal.mul_lt_top P.bφ3.2.2.2 (P.mv i)))).ne (hζ.2 _ (hs i)).1
    simpa only [Function.uncurry_def, Finset.mul_sum, mul_assoc] using this
  exact ph_integrable_time (H := fun t x => -(M.m (φ t x) *
    ∑ i, Dμ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) + M.Γφ (φ t x) (μ t x) (σ t x) * ζ x +
      φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x) (h1.int₀.add h2)

private theorem rhsφ_continuous (hΩ : IsBoundedC3Domain Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∀ᵐ t ∂(TM T), ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ ζ D ζ' D', IsSobolevWitness 1 2 Ω ζ D →
      IsSobolevWitness 1 2 Ω ζ' D' →
      ‖rhsφ M Ω φ μ σ v Dμ t ζ D - rhsφ M Ω φ μ σ v Dμ t ζ' D'‖ₑ ≤ G * wdist 2 Ω ζ ζ' D D' := by
  have := ph_finite_OM hΩ.2.1
  have hs : ∀ i : Fin 3, ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := fun i => (ph_single_sum i).le
  obtain ⟨-, -, -, -, hmc, -, ⟨m₀', m₁, n₀, n₁, hm0, hm1, -, -, hmb⟩, hΛ, hΘ, -, -, -, -, R₀, -,
    -, hR₀, -, -, hG, -⟩ := hχ
  obtain ⟨c, hc, h⟩ := exists_linfty_bound (isBoundedLipschitzDomain_of_c3 hΩ) hΩ.1.nonempty
  have hv : ∀ᵐ t ∂(TM T), ∀ i, MemLp (v i t) 2 (OM Ω) :=
    ae_all_iff.2 fun i => ph_slice_memLp (P.mv i)
  filter_upwards [P.bφ3.2.2.1, P.bσ1.2.2.1, P.bμ.2.2.1, hv] with t tφ tσ tμ tv
  have mφ : MemLp (φ t) ⊤ (OM Ω) :=
    (h _ _ (ph_witness_mono (by norm_num) tφ)).trans_lt (ENNReal.mul_lt_top hc.lt_top
      (ENNReal.sum_lt_top.2 fun α hα => (tφ.2 α (by
        simp only [multiIndices, Finset.mem_filter] at hα
        exact hα.2.trans (by norm_num))).1))
  have m1 : AEStronglyMeasurable (fun x => M.Λφ (φ t x) (σ t x)) (OM Ω) :=
    hΛ.comp_aestronglyMeasurable (mφ.aestronglyMeasurable.prodMk tσ.1.aestronglyMeasurable)
  have m2 : AEStronglyMeasurable (fun x => M.Θφ (φ t x) (σ t x)) (OM Ω) :=
    hΘ.comp_aestronglyMeasurable (mφ.aestronglyMeasurable.prodMk tσ.1.aestronglyMeasurable)
  have m3 : MemLp (fun x => M.Λφ (φ t x) (σ t x)) 2 (OM Ω) := by
    have : MemLp (fun x => R₀ * (1 + |φ t x| + |σ t x|)) 2 (OM Ω) :=
      (((memLp_const (1 : ℝ)).add tφ.1.norm).add tσ.1.norm).const_mul R₀
    exact this.mono' m1 (Eventually.of_forall fun x => (hG _ _).2.2.2.1)
  have m4 : MemLp (fun x => M.Θφ (φ t x) (σ t x) * μ t x) 2 (OM Ω) :=
    (ph_norm_bdd_mul m2 tμ.1.aestronglyMeasurable (fun x => (hG _ _).2.1) 2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top tμ.1)
  have hc' : MemLp (fun x => M.Γφ (φ t x) (μ t x) (σ t x)) 2 (OM Ω) := m3.sub m4
  have ha : ∀ i : Fin 3, MemLp (fun x => -(M.m (φ t x) * Dμ (Pi.single i 1) t x) +
      φ t x * v i t x) 2 (OM Ω) := fun i => by
    have a1 : MemLp (fun x => M.m (φ t x) * Dμ (Pi.single i 1) t x) 2 (OM Ω) :=
      (ph_norm_bdd_mul (hmc.comp_aestronglyMeasurable mφ.aestronglyMeasurable)
        (tμ.2 _ (hs i)).1.aestronglyMeasurable (B := m₁)
        (fun x => abs_le.2 ⟨by linarith [(hmb (φ t x)).1], (hmb _).2.1⟩) 2).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tμ.2 _ (hs i)).1)
    have a2 : MemLp (φ t * v i t) 2 (OM Ω) := mφ.mul (r := 2) (tv i)
    exact a1.neg.add a2
  refine ⟨eLpNorm (fun x => M.Γφ (φ t x) (μ t x) (σ t x)) 2 (OM Ω) + ∑ i : Fin 3,
      eLpNorm (fun x => -(M.m (φ t x) * Dμ (Pi.single i 1) t x) + φ t x * v i t x) 2 (OM Ω),
    ENNReal.add_ne_top.2 ⟨hc'.ne, (ENNReal.sum_lt_top.2 fun i _ => ha i).ne⟩,
    fun ζ D ζ' D' hζ hζ' => ?_⟩
  have key := ph_lin_bound (ℓ' := 2) (ℓ := 2) hc' ha hζ hζ'
  have hr : ∀ (z : E 3 → ℝ) (Dz : (Fin 3 → ℕ) → E 3 → ℝ), rhsφ M Ω φ μ σ v Dμ t z Dz =
      ∫ x in Ω, (M.Γφ (φ t x) (μ t x) (σ t x) * z x +
        ∑ i, (-(M.m (φ t x) * Dμ (Pi.single i 1) t x) + φ t x * v i t x) *
          Dz (Pi.single i 1) x) := fun z Dz => by
    rw [rhsφ]
    congr 1 with x
    simp only [Fin.sum_univ_three]
    ring
  rw [hr, hr]
  exact key
end PartH1

section PartH2
variable {M : Model 3} {K : ℝ} {Ω : Set (E 3)} {T : ℝ}

private theorem pr_slice_aesm {f : ℝ × E 3 → ℝ} (hf : AEStronglyMeasurable f (QM Ω T)) :
    ∀ᵐ t ∂(TM T), AEStronglyMeasurable (fun x => f (t, x)) (OM Ω) := by
  rw [ph_QM_eq] at hf
  exact hf.prodMk_left

/-- The square norm on the cylinder is an iterated norm. -/
private theorem pr_lintegral_sq {f : ℝ × E 3 → ℝ} (hf : AEStronglyMeasurable f (QM Ω T)) :
    ∫⁻ t, eLpNorm (fun x => f (t, x)) 2 (OM Ω) ^ (2 : ℝ) ∂(TM T) =
      eLpNorm f 2 (QM Ω T) ^ (2 : ℝ) := by
  have h2 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  rw [h2] at h
  norm_num at h
  have h0 := hf
  rw [ph_QM_eq] at h0
  norm_num
  rw [h, ph_QM_eq, lintegral_prod _ (h0.eNorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [pr_slice_aesm hf] with t ht
  have h' := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero ht
  rw [h2] at h'
  norm_num at h'
  exact h'

private theorem pr_witness_zero (hΩ : IsOpen Ω) {k : ℕ} {q : ℝ≥0∞} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness k q Ω u D) : u =ᵐ[OM Ω] D 0 := by
  have h0 := (h.2 0 (by simp)).2
  exact weakDeriv_unique hΩ
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self h0.1) h0

private theorem pr_mem_multi {k : ℕ} {α : Fin 3 → ℕ} (h : ∑ i, α i ≤ k) :
    α ∈ multiIndices 3 k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h), h⟩

private theorem pr_le_witness {k : ℕ} {q : ℝ≥0∞} {D : (Fin 3 → ℕ) → E 3 → ℝ}
    {α : Fin 3 → ℕ} (h : ∑ i, α i ≤ k) :
    eLpNorm (D α) q (OM Ω) ≤ witnessSobolevNorm k q Ω D :=
  Finset.single_le_sum (f := fun α => eLpNorm (D α) q (OM Ω)) (fun _ _ => zero_le)
    (pr_mem_multi h)

private theorem pr_bochner_D_le {k : ℕ} {u : ℝ → E 3 → ℝ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (h : IsBochnerSobolev k 2 2 Ω T u D) {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k) :
    eLpNorm (Function.uncurry (D α)) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top h.2.2.2.ne
  have h2 : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
  have h' := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hm
  rw [h2] at h'
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num), ← pr_lintegral_sq (h.2.1 α hα)]
  unfold bochnerSobolevNorm
  refine le_trans ?_ h'.ge
  refine lintegral_mono fun t => ?_
  exact ENNReal.rpow_le_rpow (pr_le_witness (D := fun α => D α t) hα) (by norm_num)

private theorem pr_bochner_u_le (hΩ : IsOpen Ω) {k : ℕ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 2 Ω T u D) :
    eLpNorm (Function.uncurry u) 2 (QM Ω T) ≤ bochnerSobolevNorm k 2 2 Ω T D := by
  refine le_trans (le_of_eq ?_) (pr_bochner_D_le h (α := 0) (by simp))
  rw [ph_eLpNorm_uncurry h.1, ph_eLpNorm_uncurry (h.2.1 0 (by simp))]
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.2.2.1] with t ht
  exact eLpNorm_congr_ae (pr_witness_zero hΩ ht)

/-! The convection term is integrable. -/

private theorem pr_holder1 : ENNReal.HolderTriple (5 / 4) 5 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp [ENNReal.div_eq_zero_iff]) (by simp)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

private theorem pr_holder2 : ENNReal.HolderTriple (10 / 3) 2 (5 / 4) := by
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_zero_iff])
    (by simp [ENNReal.div_eq_zero_iff]),
    ENNReal.toReal_add (by simp [ENNReal.div_eq_zero_iff]) (by simp)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

private theorem pr_lintegral_mul_le {f g : E 3 → ℝ} (hf : AEStronglyMeasurable f (OM Ω))
    (hg : AEStronglyMeasurable g (OM Ω)) :
    ∫⁻ x, ‖f x * g x‖ₑ ∂(OM Ω) ≤ eLpNorm f (5 / 4) (OM Ω) * eLpNorm g 5 (OM Ω) := by
  have := pr_holder1
  have h := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := 5 / 4) (q := 5) hf hg
  rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hg)] at h
  simpa using h

/-- A function whose slices are integrable in `L^{5/4}` pairs with `L⁵(Ω)`. -/
private theorem pr_integrable_of_slices {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T))
    (h : ∫⁻ t, eLpNorm (f t) (5 / 4) (OM Ω) ∂(TM T) < ⊤) {g : E 3 → ℝ}
    (hg : MemLp g 5 (OM Ω)) :
    Integrable (Function.uncurry fun t x => f t x * g x) (QM Ω T) := by
  have hg' : AEStronglyMeasurable (fun z : ℝ × E 3 => g z.2) (QM Ω T) := by
    rw [ph_QM_eq]
    exact hg.aestronglyMeasurable.comp_snd
  have hm : AEStronglyMeasurable (Function.uncurry fun t x => f t x * g x) (QM Ω T) :=
    hf.mul hg'
  refine ⟨hm, ?_⟩
  rw [ph_QM_eq] at hm hf ⊢
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
  calc ∫⁻ t, ∫⁻ x, ‖f t x * g x‖ₑ ∂(OM Ω) ∂(TM T)
      ≤ ∫⁻ t, eLpNorm (f t) (5 / 4) (OM Ω) * eLpNorm g 5 (OM Ω) ∂(TM T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf.prodMk_left] with t ht
        exact pr_lintegral_mul_le ht hg.aestronglyMeasurable
    _ = (∫⁻ t, eLpNorm (f t) (5 / 4) (OM Ω) ∂(TM T)) * eLpNorm g 5 (OM Ω) :=
        lintegral_mul_const' _ _ hg.ne
    _ < ⊤ := ENNReal.mul_lt_top h hg

private theorem pr_mul_le_sq (a b : ℝ≥0∞) : a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

private theorem pr_lintegral_sq_lt {f : ℝ → E 3 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) :
    ∫⁻ t, eLpNorm (f t) 2 (OM Ω) ^ (2 : ℝ) ∂(TM T) < ⊤ := by
  have h := pr_lintegral_sq hf.aestronglyMeasurable
  simp only [Function.uncurry_apply_pair] at h
  rw [h]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne

private theorem pr_conv_slices {f g : ℝ → E 3 → ℝ}
    (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) (hg : MemLp (Function.uncurry g) 2 (QM Ω T))
    (h : ∫⁻ t, eLpNorm (f t) (10 / 3) (OM Ω) ^ (2 : ℝ) ∂(TM T) < ⊤) :
    ∫⁻ t, eLpNorm (fun x => f t x * g t x) (5 / 4) (OM Ω) ∂(TM T) < ⊤ := by
  have := pr_holder2
  have hm := pr_lintegral_sq_lt hg
  have hma : AEMeasurable (fun t => eLpNorm (g t) 2 (OM Ω) ^ (2 : ℝ)) (TM T) := by
    have h0 : eLpNorm (fun t => eLpNorm (g t) 2 (OM Ω)) 2 (TM T) < ⊤ := by
      rw [← ph_eLpNorm_uncurry hg.aestronglyMeasurable]
      exact hg
    exact (MemLp.aestronglyMeasurable h0).aemeasurable.pow_const _
  refine lt_of_le_of_lt (b := ∫⁻ t, (eLpNorm (f t) (10 / 3) (OM Ω) ^ (2 : ℝ) +
    eLpNorm (g t) 2 (OM Ω) ^ (2 : ℝ)) ∂(TM T)) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ph_slice_memLp hf, ph_slice_memLp hg] with t h1 h2
    refine le_trans ?_ (pr_mul_le_sq _ _)
    exact eLpNorm_smul_le_mul_eLpNorm (r := 5 / 4) (p := 10 / 3) (q := 2)
      h1.aestronglyMeasurable h2.aestronglyMeasurable
  · rw [lintegral_add_right' _ hma]
    exact ENNReal.add_lt_top.mpr ⟨h, hm⟩

private theorem pr_l103_time (hΩ : IsBoundedLipschitzDomain Ω) {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev 1 2 2 Ω T u D) :
    ∫⁻ t, eLpNorm (u t) (10 / 3) (OM Ω) ^ (2 : ℝ) ∂(TM T) < ⊤ := by
  obtain ⟨C, hC, hb⟩ := exists_l103_bound hΩ
  have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h.2.2.2
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat] at h2
  calc ∫⁻ t, eLpNorm (u t) (10 / 3) (OM Ω) ^ (2 : ℝ) ∂(TM T)
      ≤ ∫⁻ t, C ^ (2 : ℝ) * witnessSobolevNorm 1 2 Ω (fun α => D α t) ^ (2 : ℝ) ∂(TM T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [h.2.2.1] with t ht
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow (hb _ _ ht) (by norm_num)
    _ = C ^ (2 : ℝ) * ∫⁻ t, witnessSobolevNorm 1 2 Ω (fun α => D α t) ^ (2 : ℝ) ∂(TM T) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC) h2
/-! Bounds from the energy estimate. -/

private theorem pr_bounds {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (S : RS M K χ b Ω T φ μ σ p v) {C : ℝ≥0∞} (h : S.normSum ≤ C) :
    bochnerSobolevNorm 3 2 2 Ω T S.Dφ ≤ C ∧ bochnerSobolevNorm 1 2 2 Ω T S.Dσ ≤ C ∧
      bochnerSobolevNorm 1 2 2 Ω T S.Dμ ≤ C ∧
      ENNReal.ofReal (Real.sqrt b) *
        eLpNorm (fun t => eLpNorm (S.trσ t) 2 (surfaceMeasure Ω)) 2 (TM T) ≤ C := by
  unfold RegularWeakSolution.normSum at h
  refine ⟨le_trans ?_ h, le_trans ?_ h, le_trans ?_ h, le_trans ?_ h⟩ <;>
  repeat first
    | exact le_add_left le_rfl
    | refine le_add_right ?_

private theorem pr_coef {χ : ℝ} (h : CoefficientAssumptions M χ) :
    ∃ N R : ℝ, 0 ≤ N ∧ 0 ≤ R ∧ Continuous M.n ∧ Continuous (Function.uncurry M.ΛS) ∧
      Continuous (Function.uncurry M.ΘS) ∧ (∀ t, |M.n t| ≤ N) ∧
      (∀ φ σ, |M.ΘS φ σ| ≤ R) ∧ ∀ φ σ, |M.ΛS φ σ| ≤ R * (1 + |φ| + |σ|) := by
  obtain ⟨-, -, -, -, -, hn, ⟨m₀, m₁, n₀, n₁, -, -, hn₀, hn₁, hmn⟩, -, -, h3, h4, -, -,
    R₀, -, -, hR₀, -, -, hΘ, -⟩ := h
  refine ⟨n₁, R₀, hn₁.le, hR₀.le, hn, h3, h4, fun t => ?_, fun φ σ => (hΘ φ σ).2.2.1,
    fun φ σ => (hΘ φ σ).2.2.2.2⟩
  rw [abs_of_nonneg (hn₀.le.trans (hmn t).2.2.1)]
  exact (hmn t).2.2.2

section Coefficients
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

private theorem pr_bdd_mul_le {m b : X → ℝ} {B : ℝ} {C : ℝ≥0∞} (hm : AEStronglyMeasurable m ν)
    (hB : ∀ x, |m x| ≤ B) (hb : eLpNorm b 2 ν ≤ C) (hb' : AEStronglyMeasurable b ν) :
    eLpNorm (fun x => m x * b x) 2 ν ≤ ENNReal.ofReal B * C := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := b) (c := B) (hm.mul hb')
    (Eventually.of_forall fun x => ?_) 2).trans (by gcongr)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

private theorem pr_growth_le [IsFiniteMeasure ν] {L : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hL : Continuous (Function.uncurry L)) (hg : ∀ a b, |L a b| ≤ R * (1 + |a| + |b|))
    {a b : X → ℝ} {C : ℝ≥0∞} (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (haC : eLpNorm a 2 ν ≤ C) (hbC : eLpNorm b 2 ν ≤ C) :
    AEStronglyMeasurable (fun x => L (a x) (b x)) ν ∧
      eLpNorm (fun x => L (a x) (b x)) 2 ν ≤
        ENNReal.ofReal R * (eLpNorm (fun _ : X => (1 : ℝ)) 2 ν + C + C) := by
  have hm : AEStronglyMeasurable (fun x => L (a x) (b x)) ν :=
    hL.comp_aestronglyMeasurable (ha.prodMk hb)
  refine ⟨hm, ?_⟩
  have h1 : AEStronglyMeasurable (fun _ : X => (1 : ℝ)) ν := aestronglyMeasurable_const
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (g := (fun _ : X => (1 : ℝ)) + (fun x => ‖a x‖) + fun x => ‖b x‖) (c := R) hm
    (Eventually.of_forall fun x => ?_) 2).trans ?_
  · refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ hR)
    exact le_abs_self _
  · gcongr
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)) ?_
    · rwa [eLpNorm_norm _ ha]
    · rwa [eLpNorm_norm _ hb]
end Coefficients

/-! Weak convergence of the terms. -/

private theorem pr_ws_seq_mul {H : ℕ → ℝ → E 3 → ℝ} {H₀ : ℝ → E 3 → ℝ} (h : PhWS Ω T H H₀)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    PhWS Ω T (fun n t x => c n * H n t x) (fun t x => c₀ * H₀ t x) where
  int n := (h.int n).const_mul (c n)
  int₀ := h.int₀.const_mul c₀
  lim θ hθ hB := by
    simp only [mul_assoc, integral_const_mul]
    exact hc.mul (h.lim θ hθ hB)

private theorem pr_ws_of_wTend {H : ℕ → ℝ → E 3 → ℝ} {H₀ : ℝ → E 3 → ℝ}
    (hi : ∀ n, Integrable (Function.uncurry (H n)) (QM Ω T))
    (hi₀ : Integrable (Function.uncurry H₀) (QM Ω T))
    (h : WTend (TM T) (fun n t => ∫ x in Ω, H n t x) (fun t => ∫ x in Ω, H₀ t x)) :
    PhWS Ω T H H₀ where
  int := hi
  int₀ := hi₀
  lim θ hθ hB := by
    have := h θ hθ hB
    simpa only [ph_fubini (hi _) hθ hB, ph_fubini hi₀ hθ hB] using this

/-- The integrand of `rhsσ`, split into its parts. -/
private noncomputable def prInt (M : Model 3) (χ : ℝ) (φ μ σ : ℝ → E 3 → ℝ)
    (v : Fin 3 → ℝ → E 3 → ℝ) (Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) (ζ : E 3 → ℝ)
    (Dζ : (Fin 3 → ℕ) → E 3 → ℝ) (t : ℝ) (x : E 3) : ℝ :=
  (((∑ i : Fin 3, (-M.D) * (M.n (φ t x) * Dσ (Pi.single i 1) t x * Dζ (Pi.single i 1) x)) +
    ∑ i : Fin 3, χ * (M.n (φ t x) * Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x)) +
    ((-1) * (M.ΛS (φ t x) (σ t x) * ζ x) + M.ΘS (φ t x) (σ t x) * μ t x * ζ x)) +
    ∑ i : Fin 3, σ t x * v i t x * Dζ (Pi.single i 1) x

private theorem pr_rhsσ_eq (M : Model 3) (χ : ℝ) (Ω : Set (E 3)) (φ μ σ : ℝ → E 3 → ℝ)
    (v : Fin 3 → ℝ → E 3 → ℝ) (Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) (t : ℝ) (ζ : E 3 → ℝ)
    (Dζ : (Fin 3 → ℕ) → E 3 → ℝ) :
    rhsσ M χ Ω φ μ σ v Dφ Dσ t ζ Dζ = ∫ x in Ω, prInt M χ φ μ σ v Dφ Dσ ζ Dζ t x := by
  unfold rhsσ prInt
  congr 1
  funext x
  simp only [Fin.sum_univ_three, Model.S]
  ring

/-- Square integrability of the components of a solution. -/
private structure PrLev (Ω : Set (E 3)) (T : ℝ) (φ μ σ : ℝ → E 3 → ℝ)
    (v : Fin 3 → ℝ → E 3 → ℝ) (Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) : Prop where
  mφ : MemLp (Function.uncurry φ) 2 (QM Ω T)
  mμ : MemLp (Function.uncurry μ) 2 (QM Ω T)
  mσ : MemLp (Function.uncurry σ) 2 (QM Ω T)
  mv : ∀ i, MemLp (Function.uncurry (v i)) 2 (QM Ω T)
  mDφ : ∀ i : Fin 3, MemLp (Function.uncurry (Dφ (Pi.single i 1))) 2 (QM Ω T)
  mDσ : ∀ i : Fin 3, MemLp (Function.uncurry (Dσ (Pi.single i 1))) 2 (QM Ω T)
  l103 : ∫⁻ t, eLpNorm (σ t) (10 / 3) (OM Ω) ^ (2 : ℝ) ∂(TM T) < ⊤

private theorem pr_sum_single (i : Fin 3) : ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j = 1 := by
  simp [Finset.sum_pi_single']

private theorem pr_lev_sol (hΩ : IsBoundedC3Domain Ω) {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ}
    {v : Fin 3 → ℝ → E 3 → ℝ} (S : RS M K χ b Ω T φ μ σ p v) :
    PrLev Ω T φ μ σ v S.Dφ S.Dσ where
  mφ := (pr_bochner_u_le hΩ.2.2.1 S.φ_l2_h3).trans_lt S.φ_l2_h3.2.2.2
  mμ := (pr_bochner_u_le hΩ.2.2.1 S.μ_l2_h1).trans_lt S.μ_l2_h1.2.2.2
  mσ := (pr_bochner_u_le hΩ.2.2.1 S.σ_l2_h1).trans_lt S.σ_l2_h1.2.2.2
  mv i := by
    unfold MemLp
    rw [ph_eLpNorm_uncurry (S.v_l2 i).1]
    exact (S.v_l2 i).2
  mDφ i := (pr_bochner_D_le S.φ_l2_h3 (by rw [pr_sum_single]; norm_num)).trans_lt
    S.φ_l2_h3.2.2.2
  mDσ i := (pr_bochner_D_le S.σ_l2_h1 (pr_sum_single i).le).trans_lt S.σ_l2_h1.2.2.2
  l103 := pr_l103_time (isBoundedLipschitzDomain_of_c3 hΩ) S.σ_l2_h1

variable {χs bs : ℕ → ℝ} {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
  {S : ∀ n : ℕ, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n)}
  {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
  {Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}

private theorem pr_lev_limit (hΩ : IsBoundedC3Domain Ω) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    PrLev Ω T φ μ σ v Dφ Dσ where
  mφ := (pr_bochner_u_le hΩ.2.2.1 P.bφ3).trans_lt P.bφ3.2.2.2
  mμ := (pr_bochner_u_le hΩ.2.2.1 P.bμ).trans_lt P.bμ.2.2.2
  mσ := (pr_bochner_u_le hΩ.2.2.1 P.bσ1).trans_lt P.bσ1.2.2.2
  mv := P.mv
  mDφ i := (pr_bochner_D_le P.bφ3 (by rw [pr_sum_single]; norm_num)).trans_lt P.bφ3.2.2.2
  mDσ i := (pr_bochner_D_le P.bσ1 (pr_sum_single i).le).trans_lt P.bσ1.2.2.2
  l103 := pr_l103_time (isBoundedLipschitzDomain_of_c3 hΩ) P.bσ1

private theorem pr_conv_integrable {φ μ σ : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    {Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (L : PrLev Ω T φ μ σ v Dφ Dσ) (i : Fin 3)
    {g : E 3 → ℝ} (hg : MemLp g 5 (OM Ω)) :
    Integrable (Function.uncurry fun t x => σ t x * v i t x * g x) (QM Ω T) :=
  pr_integrable_of_slices (f := fun t x => σ t x * v i t x)
    (L.mσ.aestronglyMeasurable.mul (L.mv i).aestronglyMeasurable)
    (pr_conv_slices L.mσ (L.mv i) L.l103) hg

private theorem pr_conv_ws (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    PhWS Ω T (fun n t x => ∑ i, σs n t x * vs n i t x * Dζ (Pi.single i 1) x)
      (fun t x => ∑ i, σ t x * v i t x * Dζ (Pi.single i 1) x) := by
  have hg : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 5 (OM Ω) := fun i =>
    (hζ.2 _ (pr_sum_single i).le).1
  have key : ∀ (φ' μ' σ' : ℝ → E 3 → ℝ) (v' : Fin 3 → ℝ → E 3 → ℝ)
      (Dφ' Dσ' : (Fin 3 → ℕ) → ℝ → E 3 → ℝ), PrLev Ω T φ' μ' σ' v' Dφ' Dσ' →
      Integrable (Function.uncurry fun t x =>
        ∑ i, σ' t x * v' i t x * Dζ (Pi.single i 1) x) (QM Ω T) := by
    intro φ' μ' σ' v' Dφ' Dσ' L
    exact integrable_finsetSum _ fun i _ => pr_conv_integrable L i (hg i)
  refine pr_ws_of_wTend (fun n => key _ _ _ _ _ _ (pr_lev_sol hΩ (S n)))
    (key _ _ _ _ _ _ (pr_lev_limit hΩ P)) ?_
  have h := limit_convection_σ hΩ hK hC hbound P hζ
  simpa only [Finset.mul_sum, mul_assoc] using h
private theorem pr_memLp_two (hb : Bornology.IsBounded Ω) {g : E 3 → ℝ}
    (hg : MemLp g 5 (OM Ω)) : MemLp g 2 (OM Ω) := by
  have := ph_finite_OM hb
  exact hg.mono_exponent (by norm_num)

private theorem pr_int_mem (hb : Bornology.IsBounded Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) {φ μ σ : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    {Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (L : PrLev Ω T φ μ σ v Dφ Dσ) :
    (∀ i : Fin 3, MemLp (Function.uncurry fun t x =>
      M.n (φ t x) * Dσ (Pi.single i 1) t x) 2 (QM Ω T)) ∧
    (∀ i : Fin 3, MemLp (Function.uncurry fun t x =>
      M.n (φ t x) * Dφ (Pi.single i 1) t x) 2 (QM Ω T)) ∧
    MemLp (Function.uncurry fun t x => M.ΛS (φ t x) (σ t x)) 2 (QM Ω T) ∧
    MemLp (Function.uncurry fun t x => M.ΘS (φ t x) (σ t x) * μ t x) 2 (QM Ω T) := by
  have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hb
  obtain ⟨N, R, hN, hR, hn, hΛ, hΘ, hnN, hΘR, hΛR⟩ := pr_coef hχ
  have hmn : AEStronglyMeasurable (fun z : ℝ × E 3 => M.n (φ z.1 z.2)) (QM Ω T) :=
    hn.comp_aestronglyMeasurable L.mφ.aestronglyMeasurable
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (pr_bdd_mul_le hmn (fun z => hnN _) le_rfl (L.mDσ i).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (L.mDσ i))
  · exact (pr_bdd_mul_le hmn (fun z => hnN _) le_rfl (L.mDφ i).aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (L.mDφ i))
  · refine (pr_growth_le (C := eLpNorm (Function.uncurry φ) 2 (QM Ω T) +
      eLpNorm (Function.uncurry σ) 2 (QM Ω T)) hR hΛ hΛR L.mφ.aestronglyMeasurable
      L.mσ.aestronglyMeasurable le_self_add le_add_self).2.trans_lt ?_
    have h1 : eLpNorm (fun _ : ℝ × E 3 => (1 : ℝ)) 2 (QM Ω T) < ⊤ := memLp_const 1
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨h1, ENNReal.add_lt_top.mpr ⟨L.mφ, L.mσ⟩⟩,
        ENNReal.add_lt_top.mpr ⟨L.mφ, L.mσ⟩⟩)
  · exact (pr_bdd_mul_le (hΘ.comp_aestronglyMeasurable
      (L.mφ.aestronglyMeasurable.prodMk L.mσ.aestronglyMeasurable))
      (fun z => hΘR _ _) le_rfl L.mμ.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top L.mμ)

private theorem pr_prInt_integrable (hb : Bornology.IsBounded Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) (χ' : ℝ) {φ μ σ : ℝ → E 3 → ℝ}
    {v : Fin 3 → ℝ → E 3 → ℝ} {Dφ Dσ : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (L : PrLev Ω T φ μ σ v Dφ Dσ) {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ}
    (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    Integrable (Function.uncurry (prInt M χ' φ μ σ v Dφ Dσ ζ Dζ)) (QM Ω T) := by
  obtain ⟨h1, h2, h3, h4⟩ := pr_int_mem hb hχ L
  have hg : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 5 (OM Ω) := fun i =>
    (hζ.2 _ (pr_sum_single i).le).1
  have hg2 := fun i => pr_memLp_two hb (hg i)
  have hζ2 := pr_memLp_two hb hζ.1
  exact (((integrable_finsetSum _ fun i _ =>
    (ph_integrable_mul (h1 i) (hg2 i)).const_mul (-M.D)).add
    (integrable_finsetSum _ fun i _ =>
      (ph_integrable_mul (h2 i) (hg2 i)).const_mul χ')).add
    (((ph_integrable_mul h3 hζ2).const_mul (-1)).add (ph_integrable_mul h4 hζ2))).add
    (integrable_finsetSum _ fun i _ => pr_conv_integrable L i (hg i))

private theorem rhsσ_integrable (hΩ : IsBoundedC3Domain Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    Integrable (fun t => rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ Dζ) (TM T) := by
  simp only [pr_rhsσ_eq]
  exact ph_integrable_time (pr_prInt_integrable hΩ.2.1 hχ 0 (pr_lev_limit hΩ P) hζ)

/-- The volume terms of the equation for `σ` converge. -/
private theorem pr_rhs_ws (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K)
    (hχ : ∀ n, CoefficientAssumptions M (χs n)) (hχ0 : Tendsto χs atTop (𝓝 0)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    PhWS Ω T (fun n => prInt M (χs n) (φs n) (μs n) (σs n) (vs n) (S n).Dφ (S n).Dσ ζ Dζ)
      (prInt M 0 φ μ σ v Dφ Dσ ζ Dζ) := by
  have hb := hΩ.2.1
  have hO := hΩ.2.2.1
  have : IsFiniteMeasure (QM Ω T) := ph_finite_QM hb
  obtain ⟨N, R, hN, hR, hn, hΛ, hΘ, hnN, hΘR, hΛR⟩ := pr_coef (hχ 0)
  have hg2 : ∀ i : Fin 3, MemLp (Dζ (Pi.single i 1)) 2 (OM Ω) := fun i =>
    pr_memLp_two hb (hζ.2 _ (pr_sum_single i).le).1
  have hζ2 := pr_memLp_two hb hζ.1
  have Ln := fun n => pr_lev_sol hΩ (S n)
  have L := pr_lev_limit hΩ P
  obtain ⟨m1, m2, m3, m4⟩ := pr_int_mem hb (hχ 0) L
  have hmn : ∀ n, AEStronglyMeasurable (fun z : ℝ × E 3 => M.n (φs n z.1 z.2)) (QM Ω T) :=
    fun n => hn.comp_aestronglyMeasurable (Ln n).mφ.aestronglyMeasurable
  have hmΘ : ∀ n, AEStronglyMeasurable
      (fun z : ℝ × E 3 => M.ΘS (φs n z.1 z.2) (σs n z.1 z.2)) (QM Ω T) := fun n =>
    hΘ.comp_aestronglyMeasurable
      ((Ln n).mφ.aestronglyMeasurable.prodMk (Ln n).mσ.aestronglyMeasurable)
  have b1 : ∀ n (i : Fin 3), eLpNorm (Function.uncurry ((S n).Dσ (Pi.single i 1))) 2 (QM Ω T) ≤
      C := fun n i => (pr_bochner_D_le (S n).σ_l2_h1 (pr_sum_single i).le).trans
    (pr_bounds (S n) (hbound n)).2.1
  have b2 : ∀ n (i : Fin 3), eLpNorm (Function.uncurry ((S n).Dφ (Pi.single i 1))) 2 (QM Ω T) ≤
      C := fun n i => (pr_bochner_D_le (S n).φ_l2_h3 (by rw [pr_sum_single]; norm_num)).trans
    (pr_bounds (S n) (hbound n)).1
  have bφ : ∀ n, eLpNorm (Function.uncurry (φs n)) 2 (QM Ω T) ≤ C := fun n =>
    (pr_bochner_u_le hO (S n).φ_l2_h3).trans (pr_bounds (S n) (hbound n)).1
  have bσ : ∀ n, eLpNorm (Function.uncurry (σs n)) 2 (QM Ω T) ≤ C := fun n =>
    (pr_bochner_u_le hO (S n).σ_l2_h1).trans (pr_bounds (S n) (hbound n)).2.1
  have bμ : ∀ n, eLpNorm (Function.uncurry (μs n)) 2 (QM Ω T) ≤ C := fun n =>
    (pr_bochner_u_le hO (S n).μ_l2_h1).trans (pr_bounds (S n) (hbound n)).2.2.1
  have hNC : ENNReal.ofReal N * C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  have hRC : ENNReal.ofReal R * C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  have an : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => M.n (φs n z.1 z.2)) atTop
      (𝓝 (M.n (φ z.1 z.2))) := by
    filter_upwards [P.aφ] with z hz
    exact (hn.tendsto _).comp hz
  have aΘ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => M.ΘS (φs n z.1 z.2) (σs n z.1 z.2)) atTop
      (𝓝 (M.ΘS (φ z.1 z.2) (σ z.1 z.2))) := by
    filter_upwards [P.aφ, P.aσ] with z hz hz'
    exact (hΘ.tendsto (φ z.1 z.2, σ z.1 z.2)).comp (hz.prodMk_nhds hz')
  have aΛ : ∀ᵐ z ∂(QM Ω T), Tendsto (fun n => M.ΛS (φs n z.1 z.2) (σs n z.1 z.2)) atTop
      (𝓝 (M.ΛS (φ z.1 z.2) (σ z.1 z.2))) := by
    filter_upwards [P.aφ, P.aσ] with z hz hz'
    exact (hΛ.tendsto (φ z.1 z.2, σ z.1 z.2)).comp (hz.prodMk_nhds hz')
  have w1 : ∀ i : Fin 3, PhWS Ω T
      (fun n t x => M.n (φs n t x) * (S n).Dσ (Pi.single i 1) t x * Dζ (Pi.single i 1) x)
      (fun t x => M.n (φ t x) * Dσ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) := fun i =>
    ph_ws_mul
      (f := fun n t x => M.n (φs n t x) * (S n).Dσ (Pi.single i 1) t x)
      (f₀ := fun t x => M.n (φ t x) * Dσ (Pi.single i 1) t x) hb hNC
      (fun n => pr_bdd_mul_le (hmn n) (fun z => hnN _) (b1 n i)
        ((Ln n).mDσ i).aestronglyMeasurable) (m1 i)
      (wTend_bdd_mul hmn (fun n z => hnN _) an (fun n => ((Ln n).mDσ i).aestronglyMeasurable)
        hC (fun n => b1 n i) (L.mDσ i) (P.wDσ _ (pr_sum_single i).le)) (hg2 i)
  have w2 : ∀ i : Fin 3, PhWS Ω T
      (fun n t x => M.n (φs n t x) * (S n).Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x)
      (fun t x => M.n (φ t x) * Dφ (Pi.single i 1) t x * Dζ (Pi.single i 1) x) := fun i =>
    ph_ws_mul
      (f := fun n t x => M.n (φs n t x) * (S n).Dφ (Pi.single i 1) t x)
      (f₀ := fun t x => M.n (φ t x) * Dφ (Pi.single i 1) t x) hb hNC
      (fun n => pr_bdd_mul_le (hmn n) (fun z => hnN _) (b2 n i)
        ((Ln n).mDφ i).aestronglyMeasurable) (m2 i)
      (wTend_bdd_mul hmn (fun n z => hnN _) an (fun n => ((Ln n).mDφ i).aestronglyMeasurable)
        hC (fun n => b2 n i) (L.mDφ i) (P.wDφ _ (by rw [pr_sum_single]; norm_num))) (hg2 i)
  have h1 : eLpNorm (fun _ : ℝ × E 3 => (1 : ℝ)) 2 (QM Ω T) < ⊤ := memLp_const 1
  have hC3 : ENNReal.ofReal R * (eLpNorm (fun _ : ℝ × E 3 => (1 : ℝ)) 2 (QM Ω T) + C + C) ≠
      ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1.ne, hC⟩, hC⟩)
  have g3 := fun n => pr_growth_le hR hΛ hΛR (Ln n).mφ.aestronglyMeasurable
    (Ln n).mσ.aestronglyMeasurable (bφ n) (bσ n)
  have w3 : PhWS Ω T (fun n t x => M.ΛS (φs n t x) (σs n t x) * ζ x)
      (fun t x => M.ΛS (φ t x) (σ t x) * ζ x) :=
    ph_ws_mul (f := fun n t x => M.ΛS (φs n t x) (σs n t x))
      (f₀ := fun t x => M.ΛS (φ t x) (σ t x)) hb hC3 (fun n => (g3 n).2) m3
      (wTend_of_ae_tendsto (fun n => (g3 n).1) hC3 (fun n => (g3 n).2) aΛ).2 hζ2
  have w4 : PhWS Ω T (fun n t x => M.ΘS (φs n t x) (σs n t x) * μs n t x * ζ x)
      (fun t x => M.ΘS (φ t x) (σ t x) * μ t x * ζ x) :=
    ph_ws_mul (f := fun n t x => M.ΘS (φs n t x) (σs n t x) * μs n t x)
      (f₀ := fun t x => M.ΘS (φ t x) (σ t x) * μ t x) hb hRC
      (fun n => pr_bdd_mul_le (hmΘ n) (fun z => hΘR _ _) (bμ n)
        (Ln n).mμ.aestronglyMeasurable) m4
      (wTend_bdd_mul hmΘ (fun n z => hΘR _ _) aΘ (fun n => (Ln n).mμ.aestronglyMeasurable)
        hC bμ L.mμ P.wμ) hζ2
  exact (((PhWS.sum fun i => (w1 i).const_mul (-M.D)).add
    (PhWS.sum fun i => pr_ws_seq_mul (w2 i) hχ0)).add ((w3.const_mul (-1)).add w4)).add
    (pr_conv_ws hΩ hK hC hbound P hζ)

/-! Continuity in the test function. -/

private theorem rhsσ_continuous (hΩ : IsBoundedC3Domain Ω) {χ : ℝ}
    (hχ : CoefficientAssumptions M χ) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∀ᵐ t ∂(TM T), ∃ G : ℝ≥0∞, G ≠ ⊤ ∧ ∀ ζ D ζ' D', IsSobolevWitness 1 5 Ω ζ D →
      IsSobolevWitness 1 5 Ω ζ' D' →
      ‖rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ D - rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ' D'‖ₑ ≤
        G * wdist 5 Ω ζ ζ' D D' := by
  have hb := hΩ.2.1
  have hfin := ph_finite_OM hb
  have L := pr_lev_limit hΩ P
  obtain ⟨m1, m2, m3, m4⟩ := pr_int_mem hb hχ L
  have hc : ∀ᵐ t ∂(TM T), ∀ i, MemLp (fun x => σ t x * v i t x) (5 / 4) (OM Ω) := by
    refine ae_all_iff.mpr fun i => ?_
    have h54 := pr_conv_slices L.mσ (L.mv i) L.l103
    have hae : ∀ᵐ t ∂(TM T), eLpNorm (σ t) (10 / 3) (OM Ω) ^ (2 : ℝ) < ⊤ := by
      obtain ⟨C, hC, hb'⟩ := exists_l103_bound (isBoundedLipschitzDomain_of_c3 hΩ)
      filter_upwards [P.bσ1.2.2.1] with t ht
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      refine ((hb' _ _ ht).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_)).ne
      exact ENNReal.sum_lt_top.mpr fun α hα => (ht.2 α (Finset.mem_filter.mp hα).2).1
    filter_upwards [hae, ph_slice_memLp (L.mv i)] with t ht hv
    have := pr_holder2
    have hσ : MemLp (σ t) (10 / 3) (OM Ω) :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp ht
    exact hσ.mul hv
  filter_upwards [hc, ae_all_iff.mpr fun i => ph_slice_memLp (m1 i), ph_slice_memLp m3,
    ph_slice_memLp m4] with t h0 h1 h3 h4
  have e54 : ∀ {f : E 3 → ℝ}, MemLp f 2 (OM Ω) → MemLp f (5 / 4) (OM Ω) := fun hf =>
    hf.mono_exponent (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num)
  let a : Fin 3 → E 3 → ℝ := fun i x =>
    (-M.D) * (M.n (φ t x) * Dσ (Pi.single i 1) t x) + σ t x * v i t x
  let b : E 3 → ℝ := fun x => (-1) * M.ΛS (φ t x) (σ t x) + M.ΘS (φ t x) (σ t x) * μ t x
  have ha : ∀ i, MemLp (a i) (5 / 4) (OM Ω) := fun i =>
    ((e54 (h1 i)).const_mul (-M.D)).add (h0 i)
  have hb1 : MemLp b (5 / 4) (OM Ω) := ((e54 h3).const_mul (-1)).add (e54 h4)
  refine ⟨eLpNorm b (5 / 4) (OM Ω) + ∑ i, eLpNorm (a i) (5 / 4) (OM Ω),
    ENNReal.add_ne_top.mpr ⟨hb1.ne, (ENNReal.sum_lt_top.mpr fun i _ => ha i).ne⟩,
    fun ζ D ζ' D' hζ hζ' => ?_⟩
  have := pr_holder1
  have hI : ∀ (ζ : E 3 → ℝ) (D : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 5 Ω ζ D →
      Integrable (fun x => b x * ζ x + ∑ i, a i x * D (Pi.single i 1) x) (OM Ω) := by
    intro ζ D h
    exact (memLp_one_iff_integrable.mp (hb1.mul h.1)).add (integrable_finsetSum _ fun i _ =>
      memLp_one_iff_integrable.mp ((ha i).mul (h.2 _ (pr_sum_single i).le).1))
  have hr : ∀ (ζ : E 3 → ℝ) (D : (Fin 3 → ℕ) → E 3 → ℝ),
      rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ D =
        ∫ x in Ω, (b x * ζ x + ∑ i, a i x * D (Pi.single i 1) x) := by
    intro ζ D
    rw [pr_rhsσ_eq]
    refine congrArg _ (funext fun x => ?_)
    simp only [prInt, a, b, Fin.sum_univ_three]
    ring
  rw [hr, hr, ← integral_sub (hI ζ D hζ) (hI ζ' D' hζ')]
  have hmζ : AEStronglyMeasurable (ζ - ζ') (OM Ω) :=
    hζ.1.aestronglyMeasurable.sub hζ'.1.aestronglyMeasurable
  have hmD : ∀ i : Fin 3, AEStronglyMeasurable (D (Pi.single i 1) - D' (Pi.single i 1)) (OM Ω) :=
    fun i => (hζ.2 _ (pr_sum_single i).le).1.aestronglyMeasurable.sub
      (hζ'.2 _ (pr_sum_single i).le).1.aestronglyMeasurable
  calc ‖∫ x in Ω, (b x * ζ x + ∑ i, a i x * D (Pi.single i 1) x -
        (b x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x))‖ₑ
      ≤ ∫⁻ x, ‖b x * ζ x + ∑ i, a i x * D (Pi.single i 1) x -
        (b x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x)‖ₑ ∂(OM Ω) :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, (‖b x * (ζ - ζ') x‖ₑ +
        ∑ i, ‖a i x * (D (Pi.single i 1) - D' (Pi.single i 1)) x‖ₑ) ∂(OM Ω) := by
        refine lintegral_mono fun x => ?_
        have : b x * ζ x + ∑ i, a i x * D (Pi.single i 1) x -
            (b x * ζ' x + ∑ i, a i x * D' (Pi.single i 1) x) = b x * (ζ - ζ') x +
            ∑ i, a i x * (D (Pi.single i 1) - D' (Pi.single i 1)) x := by
          simp only [Fin.sum_univ_three, Pi.sub_apply]
          ring
        rw [this]
        exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ = ∫⁻ x, ‖b x * (ζ - ζ') x‖ₑ ∂(OM Ω) +
        ∑ i, ∫⁻ x, ‖a i x * (D (Pi.single i 1) - D' (Pi.single i 1)) x‖ₑ ∂(OM Ω) := by
        have q1 : AEMeasurable (fun x => ‖b x * (ζ - ζ') x‖ₑ) (OM Ω) :=
          (hb1.aestronglyMeasurable.mul hmζ).eNorm
        have q2 : ∀ i : Fin 3, AEMeasurable
            (fun x => ‖a i x * (D (Pi.single i 1) - D' (Pi.single i 1)) x‖ₑ) (OM Ω) :=
          fun i => ((ha i).aestronglyMeasurable.mul (hmD i)).eNorm
        rw [lintegral_add_left' q1, lintegral_finsetSum' _ fun i _ => q2 i]
    _ ≤ eLpNorm b (5 / 4) (OM Ω) * eLpNorm (ζ - ζ') 5 (OM Ω) +
        ∑ i, eLpNorm (a i) (5 / 4) (OM Ω) *
          eLpNorm (D (Pi.single i 1) - D' (Pi.single i 1)) 5 (OM Ω) := by
        refine add_le_add (pr_lintegral_mul_le hb1.aestronglyMeasurable hmζ)
          (Finset.sum_le_sum fun i _ => pr_lintegral_mul_le (ha i).aestronglyMeasurable (hmD i))
    _ ≤ (eLpNorm b (5 / 4) (OM Ω) + ∑ i, eLpNorm (a i) (5 / 4) (OM Ω)) *
        wdist 5 Ω ζ ζ' D D' := by
        rw [wdist, add_mul]
        refine add_le_add (by gcongr; exact le_self_add) ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        exact (Finset.single_le_sum (f := fun i : Fin 3 =>
          eLpNorm (D (Pi.single i 1) - D' (Pi.single i 1)) 5 (OM Ω)) (fun _ _ => zero_le)
          (Finset.mem_univ i)).trans le_add_self

/-! Traces of `W^{1,5}(Ω)` functions. -/

private theorem pr_multi_one : multiIndices 3 1 =
    insert 0 (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℕ)) := by
  decide

private theorem pr_witness_one_le (q : ℝ≥0∞) (Ω : Set (E 3)) (D : (Fin 3 → ℕ) → E 3 → ℝ) :
    witnessSobolevNorm 1 q Ω D ≤
      eLpNorm (D 0) q (OM Ω) + ∑ i : Fin 3, eLpNorm (D (Pi.single i 1)) q (OM Ω) := by
  unfold witnessSobolevNorm
  rw [pr_multi_one, Finset.sum_insert (by decide), Finset.sum_image (by decide)]

private theorem pr_mixedDeriv_zero (ψ : E 3 → ℝ) : mixedDeriv (0 : Fin 3 → ℕ) ψ = ψ := by
  simp [mixedDeriv, List.finRange_succ]

private theorem pr_partialDeriv_sub {ψ η : E 3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hη : ContDiff ℝ ∞ η) (i : Fin 3) :
    partialDeriv i (ψ - η) = partialDeriv i ψ - partialDeriv i η := by
  funext x
  simp only [partialDeriv, Pi.sub_apply]
  rw [fderiv_sub (hψ.differentiable (by simp) x) (hη.differentiable (by simp) x)]
  rfl

private theorem pr_sup_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ψ : E 3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ x ∈ closure Ω, ‖ψ x‖ₑ ≤
        C * (eLpNorm ψ 5 (OM Ω) + ∑ i : Fin 3, eLpNorm (partialDeriv i ψ) 5 (OM Ω)) := by
  have hL := isBoundedLipschitzDomain_of_c3 hΩ
  have hO := hΩ.2.2.1
  obtain ⟨-, C, -, hC, -, hb⟩ :=
    WantedExt.Analysis.SobolevEmbeddingContinuousWanted.sobolev_embedding_continuous 3
      (by norm_num) Ω hL hΩ.1.nonempty 5 (by norm_num) 1 le_rfl (Or.inr ⟨by norm_num, by
        rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num⟩)
  refine ⟨C, hC.ne, fun ψ hψ hc x hx => ?_⟩
  have hw := smooth_isSobolevWitness hO hΩ.2.1 1 5 hψ hc
  have hn : MathlibExt.Analysis.PDE.CylinderSobolev.sobolevNorm 1 5 Ω ψ =
      witnessSobolevNorm 1 5 Ω fun α => mixedDeriv α ψ := by
    refine Finset.sum_congr rfl fun α hα => ?_
    have h := hw.2 α (Finset.mem_filter.mp hα).2
    exact MathlibExt.Analysis.PDE.WeakMollification.norm_of_weak_deriv hO h.2
      h.1.aestronglyMeasurable
  have hle := pr_witness_one_le 5 Ω fun α => mixedDeriv α ψ
  simp only [pr_mixedDeriv_zero, mixedDeriv_single] at hle
  have hfin : witnessSobolevNorm 1 5 Ω (fun α => mixedDeriv α ψ) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun α hα => (hw.2 α (Finset.mem_filter.mp hα).2).1
  have h1 := hb ψ ⟨hw.1, by rwa [hn]⟩
  rw [hn] at h1
  have h2 := h1.trans (mul_le_mul_right hle C)
  set B := C * (eLpNorm ψ 5 (OM Ω) + ∑ i : Fin 3, eLpNorm (partialDeriv i ψ) 5 (OM Ω))
  have h3 : ∀ᵐ y ∂(OM Ω), ‖ψ y‖ₑ ≤ B := by
    have h4 := eNorm_ae_le_eLpNormEssSup ψ (OM Ω)
    filter_upwards [h4] with y hy
    exact hy.trans (eLpNormEssSup_le_eLpNorm_top.trans h2)
  have hcl : IsClosed {y | ‖ψ y‖ₑ ≤ B} :=
    isClosed_le hψ.continuous.eNorm continuous_const
  have hsub : Ω ⊆ {y | ‖ψ y‖ₑ ≤ B} := by
    intro y hy
    by_contra hny
    have hop : IsOpen (Ω ∩ {y | ‖ψ y‖ₑ ≤ B}ᶜ) := hO.inter hcl.isOpen_compl
    have hpos : 0 < volume (Ω ∩ {y | ‖ψ y‖ₑ ≤ B}ᶜ) := hop.measure_pos _ ⟨y, hy, hny⟩
    have hz : (OM Ω) {y | ‖ψ y‖ₑ ≤ B}ᶜ = 0 := h3
    rw [OM, Measure.restrict_apply hcl.isOpen_compl.measurableSet, inter_comm] at hz
    exact hpos.ne' hz
  exact (hcl.closure_subset_iff.mpr hsub) hx

private theorem pr_exists_trace (hΩ : IsBoundedC3Domain Ω) {ζ : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ D) :
    ∃ g, IsTraceOn 5 Ω ζ D g := by
  obtain ⟨C, hC, hb⟩ := pr_sup_bound hΩ
  obtain ⟨ψ, hψ, h0, hi⟩ := exists_smooth_tendsto (isBoundedLipschitzDomain_of_c3 hΩ)
    (ℓ := 5) (by norm_num) (by norm_num) hζ
  let d : ℕ → ℝ≥0∞ := fun j => eLpNorm (ψ j - ζ) 5 (OM Ω) +
    ∑ i : Fin 3, eLpNorm (partialDeriv i (ψ j) - D (Pi.single i 1)) 5 (OM Ω)
  have hd : Tendsto d atTop (𝓝 0) := by
    have := h0.add (tendsto_finsetSum Finset.univ fun i _ => hi i)
    simpa using this
  have hdiff : ∀ j k, ∀ x ∈ closure Ω, ‖ψ j x - ψ k x‖ₑ ≤ C * (d j + d k) := by
    intro j k x hx
    have h := hb (ψ j - ψ k) ((hψ j).1.sub (hψ k).1) ((hψ j).2.sub (hψ k).2) x hx
    refine h.trans (mul_le_mul_right ?_ C)
    have tri : ∀ (f g h : E 3 → ℝ), eLpNorm (f - g) 5 (OM Ω) ≤
        eLpNorm (f - h) 5 (OM Ω) + eLpNorm (g - h) 5 (OM Ω) := by
      intro f g h
      have := eLpNorm_sub_le (f := f - h) (g := g - h) (μ := OM Ω) (p := 5) (by norm_num)
      simpa using this
    simp only [pr_partialDeriv_sub (hψ j).1 (hψ k).1]
    calc _ ≤ (eLpNorm (ψ j - ζ) 5 (OM Ω) + eLpNorm (ψ k - ζ) 5 (OM Ω)) +
          ∑ i : Fin 3, (eLpNorm (partialDeriv i (ψ j) - D (Pi.single i 1)) 5 (OM Ω) +
            eLpNorm (partialDeriv i (ψ k) - D (Pi.single i 1)) 5 (OM Ω)) :=
          add_le_add (tri _ _ _) (Finset.sum_le_sum fun i _ => tri _ _ _)
      _ = d j + d k := by
          simp only [d, Finset.sum_add_distrib]
          exact add_add_add_comm ..
  have hcau : ∀ x ∈ closure Ω, CauchySeq fun j => ψ j x := by
    intro x hx
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hl : Tendsto (fun j => C * (d j + d j)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (hd.add hd) (Or.inr hC)
      simpa using this
    have hl' : Tendsto (fun q : ℕ × ℕ => C * (d q.1 + d q.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ((hd.comp tendsto_fst).add (hd.comp tendsto_snd))
        (Or.inr hC)
      simpa using this
    rw [prod_atTop_atTop_eq] at hl'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl'.eventually (gt_mem_nhds hε))
    refine ⟨max N.1 N.2, fun m hm n hn => ?_⟩
    rw [eDist_eq_eNorm_sub]
    exact (hdiff m n x hx).trans_lt
      (hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩)
  let g : E 3 → ℝ := fun x => limUnder atTop fun j => ψ j x
  have hg : ∀ x ∈ closure Ω, Tendsto (fun j => ψ j x) atTop (𝓝 (g x)) := fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcau x hx))
  have hdg : ∀ j, ∀ x ∈ closure Ω, ‖ψ j x - g x‖ₑ ≤ C * d j := by
    intro j x hx
    have h1 : Tendsto (fun k => ‖ψ j x - ψ k x‖ₑ) atTop (𝓝 ‖ψ j x - g x‖ₑ) :=
      ((tendsto_const_nhds.sub (hg x hx))).eNorm
    have h2 : Tendsto (fun k => C * (d j + d k)) atTop (𝓝 (C * (d j + 0))) :=
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hd) (Or.inr hC)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => hdiff j k x hx
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) := ⟨surfaceMeasure_univ_lt_top hΩ⟩
  have hae : ∀ᵐ x ∂(surfaceMeasure Ω), x ∈ closure Ω := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact frontier_subset_closure hx
  have hgm : AEStronglyMeasurable g (surfaceMeasure Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hψ j).1.continuous.aestronglyMeasurable)
      (hae.mono fun x hx => hg x hx)
  have hψ5 : ∀ j, MemLp (ψ j) 5 (surfaceMeasure Ω) := fun j =>
    (hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2
  have hbd : ∀ j, eLpNorm (ψ j - g) 5 (surfaceMeasure Ω) ≤
      C * d j * surfaceMeasure Ω univ ^ (1 / (5 : ℝ≥0∞).toReal) := by
    intro j
    have h := eLpNorm_mono_eNorm_ae (p := 5) (μ := surfaceMeasure Ω) (f := ψ j - g)
      (g := fun _ => C * d j) ((hψ5 j).aestronglyMeasurable.sub hgm)
      (hae.mono fun x hx => by simpa using hdg j x hx)
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)] at h
    simpa using h
  have hS : surfaceMeasure Ω univ ^ (1 / (5 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (surfaceMeasure_univ_lt_top hΩ).ne
  have hlim : Tendsto (fun j => eLpNorm (ψ j - g) 5 (surfaceMeasure Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) hbd
    have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hd (Or.inr hC)) (Or.inr hS)
    simpa using this
  refine ⟨g, ?_, ψ, hψ, h0, hi, hlim⟩
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h := (hψ5 j).sub (show MemLp (ψ j - g) 5 (surfaceMeasure Ω) from hj)
  simpa using h

/-! The boundary term vanishes in the limit. -/

private theorem pr_eLpNorm_one_le {f : ℝ → ℝ≥0∞} (hf : AEStronglyMeasurable f (TM T)) :
    ∫⁻ t, f t ∂(TM T) ≤ eLpNorm f 2 (TM T) * TM T univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := TM T) (p := 1) (q := 2)
    one_le_two hf
  rw [eLpNorm_one_eq_lintegral_eNorm hf] at h
  simpa using h

private theorem pr_boundary_le {b : ℝ} {s r g : E 3 → ℝ} {ρ : Measure (E 3)}
    (hs : AEStronglyMeasurable s ρ) (hr : AEStronglyMeasurable r ρ)
    (hg : AEStronglyMeasurable g ρ) :
    ‖∫ x, b * (s x - r x) * g x ∂ρ‖ₑ ≤
      ‖b‖ₑ * ((eLpNorm s 2 ρ + eLpNorm r 2 ρ) * eLpNorm g 2 ρ) := by
  have h1 : ∀ x, b * (s x - r x) * g x = b * ((s - r) x * g x) := fun x => by
    simp only [Pi.sub_apply]
    ring
  simp only [h1]
  rw [integral_const_mul, eNorm_mul]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := 2) (q := 2) (hs.sub hr) hg
  rw [eLpNorm_one_eq_lintegral_eNorm ((hs.sub hr).smul hg)] at h
  refine le_trans (by simpa using h) ?_
  gcongr
  exact eLpNorm_sub_le one_le_two

private theorem limit_σt (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K) (hM : DataAssumptions M Ω T)
    (hχ : ∀ n, CoefficientAssumptions M (χs n)) (hχ0 : Tendsto χs atTop (𝓝 0))
    (hb : ∀ n, 0 < bs n) (hb0 : Tendsto bs atTop (𝓝 0)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv)
    {ζ : E 3 → ℝ} {Dζ : (Fin 3 → ℕ) → E 3 → ℝ} (hζ : IsSobolevWitness 1 5 Ω ζ Dζ) :
    WTend (TM T) (fun n t => (S n).σt t ζ) (fun t => rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ Dζ) := by
  have hfin : IsFiniteMeasure (surfaceMeasure Ω) := ⟨surfaceMeasure_univ_lt_top hΩ⟩
  obtain ⟨g, hg⟩ := pr_exists_trace hΩ hζ
  have W := pr_rhs_ws hΩ hK hχ hχ0 hC hbound P hζ
  have hRi : ∀ n, Integrable (fun t => ∫ x in Ω, prInt M (χs n) (φs n) (μs n) (σs n) (vs n)
      (S n).Dφ (S n).Dσ ζ Dζ t x) (TM T) := fun n => ph_integrable_time (W.int n)
  let r : ℕ → ℝ → ℝ := fun n t => (S n).σt t ζ - ∫ x in Ω, prInt M (χs n) (φs n) (μs n)
    (σs n) (vs n) (S n).Dφ (S n).Dσ ζ Dζ t x
  have hrm : ∀ n, AEStronglyMeasurable (r n) (TM T) := fun n =>
    ((S n).σ_time.2.2.2.2.1 ζ Dζ hζ).sub (hRi n).aestronglyMeasurable
  have hg2 : MemLp g 2 (surfaceMeasure Ω) := hg.1.mono_exponent (by norm_num)
  let s2 : ℝ → ℝ≥0∞ := fun t => eLpNorm (M.σInfty t) 2 (surfaceMeasure Ω)
  let q2 : ℕ → ℝ → ℝ≥0∞ := fun n t => eLpNorm ((S n).trσ t) 2 (surfaceMeasure Ω)
  have hs2 : eLpNorm s2 2 (TM T) < ⊤ := hM.2.2.2.2.1
  have hq2 : ∀ n, ENNReal.ofReal (Real.sqrt (bs n)) * eLpNorm (q2 n) 2 (TM T) ≤ C := fun n =>
    (pr_bounds (S n) (hbound n)).2.2.2
  have hq2' : ∀ n, eLpNorm (q2 n) 2 (TM T) < ⊤ := by
    intro n
    have hpos : ENNReal.ofReal (Real.sqrt (bs n)) ≠ 0 := by
      simpa using hb n
    exact lt_of_le_of_ne le_top fun h => hC (top_le_iff.mp (by
      simpa [h, ENNReal.mul_top hpos] using hq2 n))
  set c := TM T univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) with hc
  have hcfin : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp)
  let G := eLpNorm g 2 (surfaceMeasure Ω)
  have hr : ∀ n, ∫⁻ t, ‖r n t‖ₑ ∂(TM T) ≤
      (‖bs n‖ₑ * eLpNorm s2 2 (TM T) + ENNReal.ofReal (Real.sqrt (bs n)) * C) * c * G := by
    intro n
    have hbn : ‖bs n‖ₑ = ENNReal.ofReal (Real.sqrt (bs n)) * ENNReal.ofReal (Real.sqrt (bs n)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hb n).le,
        Real.eNorm_eq_ofReal (hb n).le]
    have hsm := MemLp.aestronglyMeasurable hs2
    have hqm := MemLp.aestronglyMeasurable (hq2' n)
    calc ∫⁻ t, ‖r n t‖ₑ ∂(TM T)
        ≤ ∫⁻ t, ‖bs n‖ₑ * ((s2 t + q2 n t) * G) ∂(TM T) := by
          refine lintegral_mono_ae ?_
          filter_upwards [(S n).eq_σ] with t ht
          have h := ht ζ Dζ g hζ hg
          have h' : r n t = ∫ x, bs n * (M.σInfty t x - (S n).trσ t x) * g x
              ∂(surfaceMeasure Ω) := by
            simp only [r]
            rw [h, ← pr_rhsσ_eq]
            exact add_sub_cancel_left _ _
          rw [h']
          exact pr_boundary_le (hM.2.2.2.1.of_uncurry_left).aestronglyMeasurable
            ((S n).trσ_measurable.of_uncurry_left).aestronglyMeasurable hg2.aestronglyMeasurable
      _ = ‖bs n‖ₑ * ((∫⁻ t, s2 t ∂(TM T) + ∫⁻ t, q2 n t ∂(TM T)) * G) := by
          rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_mul_const' _ _ hg2.ne,
            lintegral_add_left' hsm.aemeasurable]
      _ ≤ ‖bs n‖ₑ * ((eLpNorm s2 2 (TM T) * c + eLpNorm (q2 n) 2 (TM T) * c) * G) := by
          gcongr
          · exact pr_eLpNorm_one_le hsm
          · exact pr_eLpNorm_one_le hqm
      _ = (‖bs n‖ₑ * eLpNorm s2 2 (TM T) + ENNReal.ofReal (Real.sqrt (bs n)) *
            (ENNReal.ofReal (Real.sqrt (bs n)) * eLpNorm (q2 n) 2 (TM T))) * c * G := by
          rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) (eLpNorm _ _ _), ← hbn]
          ring
      _ ≤ _ := by
          gcongr
          exact hq2 n
  have hlim : Tendsto (fun n => (‖bs n‖ₑ * eLpNorm s2 2 (TM T) +
      ENNReal.ofReal (Real.sqrt (bs n)) * C) * c * G) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖bs n‖ₑ) atTop (𝓝 0) := by simpa using hb0.eNorm
    have h2 : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (bs n))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hb0)
      simpa using this
    have h3 := (ENNReal.Tendsto.mul_const h1 (Or.inr hs2.ne)).add
      (ENNReal.Tendsto.mul_const h2 (Or.inr hC))
    have h4 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const h3 (Or.inr hcfin))
      (Or.inr (hg2.ne : G ≠ ⊤))
    simpa using h4
  have hrlim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hr
  have hri : ∀ n, Integrable (r n) (TM T) := fun n => ⟨hrm n, (hr n).trans_lt (by
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top eNorm_lt_top hs2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hC.lt_top⟩) hcfin.lt_top) hg2)⟩
  intro θ hθ hB
  obtain ⟨B, hB⟩ := hB
  have hw := W.wTend θ hθ ⟨B, hB⟩
  have hzero : Tendsto (fun n => ∫ t, r n t * θ t ∂(TM T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have hl : Tendsto (fun n => ENNReal.ofReal B * ∫⁻ t, ‖r n t‖ₑ ∂(TM T)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hrlim (Or.inr (ENNReal.ofReal_ne_top (r := B)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) fun n => ?_
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [eNorm_mul, mul_comm]
    gcongr
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hB t)
  have hsum := hw.add hzero
  rw [add_zero] at hsum
  simp only [← pr_rhsσ_eq] at hsum
  refine hsum.congr fun n => ?_
  have hθm : AEStronglyMeasurable θ (TM T) := hθ.aestronglyMeasurable
  have hi1 := (hRi n).mul_bdd (c := B) hθm (Eventually.of_forall hB)
  have hi2 := (hri n).mul_bdd (c := B) hθm (Eventually.of_forall hB)
  simp only [← pr_rhsσ_eq] at hi1
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [r, ← pr_rhsσ_eq]
  ring
end PartH2

/-! ### Assembly: extraction of the limit -/
section PartZ
variable {Ω : Set (E 3)} {T : ℝ}

private theorem WTend.comp {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : ℕ → X → ℝ}
    {g : X → ℝ} (h : WTend ν f g) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    WTend ν (fun j => f (ns j)) g :=
  fun θ hθ hB => (h θ hθ hB).comp hns.tendsto_atTop

private theorem qm_eq_prod (Ω : Set (E 3)) (T : ℝ) : QM Ω T = (TM T).prod (OM Ω) :=
  (Measure.prod_restrict _ _).symm

private theorem isFiniteMeasure_om (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (OM Ω) :=
  ⟨by simpa using hb.measure_lt_top⟩

private theorem isFiniteMeasure_qm (hb : Bornology.IsBounded Ω) : IsFiniteMeasure (QM Ω T) := by
  have := isFiniteMeasure_om hb
  rw [qm_eq_prod]
  infer_instance

private theorem ae_slice_aesm {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) :
    ∀ᵐ t ∂(TM T), AEStronglyMeasurable (f t) (OM Ω) := by
  rw [qm_eq_prod] at hf
  exact hf.prodMk_left

private theorem aemeasurable_slice_eLpNorm {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) {p : ℝ≥0∞} (h0 : p ≠ 0)
    (ht : p ≠ ⊤) : AEMeasurable (fun t => eLpNorm (f t) p (OM Ω)) (TM T) := by
  have hs := ae_slice_aesm hf
  rw [qm_eq_prod] at hf
  have h : AEMeasurable (fun t => ∫⁻ x, ‖f t x‖ₑ ^ p.toReal ∂(OM Ω)) (TM T) :=
    (hf.eNorm.pow_const p.toReal).lintegral_prod_right'
  refine (h.pow_const (1 / p.toReal)).congr ?_
  filter_upwards [hs] with t hst
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hst).symm

private theorem eLpNorm_qm_eq {f : ℝ → E 3 → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (QM Ω T)) {p : ℝ≥0∞} (h0 : p ≠ 0)
    (ht : p ≠ ⊤) : eLpNorm (Function.uncurry f) p (QM Ω T) =
      eLpNorm (fun t => eLpNorm (f t) p (OM Ω)) p (TM T) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos h0 ht
  have hs := ae_slice_aesm hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hf, eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht
    (aemeasurable_slice_eLpNorm hf h0 ht).aestronglyMeasurable]
  rw [qm_eq_prod] at hf ⊢
  rw [lintegral_prod _ (hf.eNorm.pow_const p.toReal)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with t hst
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hst, eNorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl

/-- The `L^{8/7}` norm on the cylinder is controlled by the norm of `L^s(0, T; L²(Ω))`. -/
private theorem exists_low_bound (hb : Bornology.IsBounded Ω) (T : ℝ) {s : ℝ≥0∞}
    (hs : 8 / 7 ≤ s) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : ℝ → E 3 → ℝ,
      AEStronglyMeasurable (Function.uncurry f) (QM Ω T) →
      eLpNorm (Function.uncurry f) (8 / 7) (QM Ω T) ≤
        A * eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) := by
  have := isFiniteMeasure_om hb
  have h0 : (8 / 7 : ℝ≥0∞) ≠ 0 := by simp
  have ht : (8 / 7 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have h2 : (8 / 7 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
  let a : ℝ≥0∞ := (OM Ω) univ ^ (1 / (8 / 7 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  let c : ℝ≥0∞ := (TM T) univ ^ (1 / (8 / 7 : ℝ≥0∞).toReal - 1 / s.toReal)
  have he : (8 / 7 : ℝ≥0∞).toReal = 8 / 7 := by simp
  have hea : 0 ≤ 1 / (8 / 7 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by
    rw [he]; norm_num
  have hec : 0 ≤ 1 / (8 / 7 : ℝ≥0∞).toReal - 1 / s.toReal := by
    rcases eq_or_ne s ⊤ with rfl | hst
    · rw [he]; norm_num
    · have h1 : (8 / 7 : ℝ) ≤ s.toReal := by
        rw [← he]; exact ENNReal.toReal_mono hst hs
      rw [he, sub_nonneg]
      exact one_div_le_one_div_of_le (by norm_num) h1
  refine ⟨a * c, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hea (measure_ne_top _ _))
    (ENNReal.rpow_ne_top_of_nonneg hec (measure_ne_top _ _)), fun f hf => ?_⟩
  rw [eLpNorm_qm_eq hf h0 ht]
  calc eLpNorm (fun t => eLpNorm (f t) (8 / 7) (OM Ω)) (8 / 7) (TM T)
      ≤ eLpNorm (fun t => a * eLpNorm (f t) 2 (OM Ω)) (8 / 7) (TM T) := by
        refine eLpNorm_mono_eNorm_ae
          (aemeasurable_slice_eLpNorm hf h0 ht).aestronglyMeasurable ?_
        filter_upwards [ae_slice_aesm hf] with t htt
        rw [eNorm_eq_self, eNorm_eq_self, mul_comm]
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2 htt
    _ ≤ a * eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) (8 / 7) (TM T) := by
        have hm2 := aemeasurable_slice_eLpNorm hf (p := 2) (by norm_num) (by norm_num)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht (hm2.const_mul a).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht hm2.aestronglyMeasurable]
        simp only [eNorm_eq_self, he]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8 / 7)]
        rw [lintegral_const_mul'' _ (hm2.pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    _ ≤ a * (eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) * c) := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hs
          (aemeasurable_slice_eLpNorm hf (by norm_num) (by norm_num)).aestronglyMeasurable
    _ = a * c * eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) s (TM T) := by ring

private theorem single_le_bochner {k : ℕ} {s : ℝ≥0∞} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {α : Fin 3 → ℕ} (hα : ∑ i, α i ≤ k)
    (hm : AEStronglyMeasurable (Function.uncurry (D α)) (QM Ω T)) :
    eLpNorm (fun t => eLpNorm (D α t) 2 (OM Ω)) s (TM T) ≤ bochnerSobolevNorm k 2 s Ω T D := by
  refine eLpNorm_mono_eNorm_ae
    (aemeasurable_slice_eLpNorm hm (by norm_num) (by norm_num)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [eNorm_eq_self, eNorm_eq_self]
  have hmem : α ∈ multiIndices 3 k := by
    simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun i => Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hα), hα⟩
  exact Finset.single_le_sum (f := fun α => eLpNorm (D α t) 2 (volume.restrict Ω))
    (fun _ _ => zero_le) hmem

private theorem witness_zero_ae (hΩ : IsOpen Ω) {k : ℕ} {u : E 3 → ℝ}
    {D : (Fin 3 → ℕ) → E 3 → ℝ} (h : IsSobolevWitness k 2 Ω u D) : D 0 =ᵐ[OM Ω] u :=
  weakDeriv_unique hΩ (h.2 0 (by simp)).2
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero_self (h.2 0 (by simp)).2.1)

private theorem fun_le_bochner (hΩ : IsOpen Ω) {k : ℕ} {s s' : ℝ≥0∞} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (h : IsBochnerSobolev k 2 s' Ω T u D) :
    eLpNorm (fun t => eLpNorm (u t) 2 (OM Ω)) s (TM T) ≤ bochnerSobolevNorm k 2 s Ω T D := by
  refine le_trans (le_of_eq ?_) (single_le_bochner (α := 0) (by simp)
    (h.2.1 0 (by simp)))
  refine eLpNorm_congr_ae ?_
  filter_upwards [h.2.2.1] with t ht
  exact (eLpNorm_congr_ae (witness_zero_ae hΩ ht)).symm

private theorem multiIndices_mono {j k : ℕ} (h : j ≤ k) : multiIndices 3 j ⊆ multiIndices 3 k := by
  intro α hα
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
  exact ⟨fun i => (hα.1 i).trans_le (by omega), hα.2.trans h⟩

private theorem aesm_witnessNorm {k : ℕ} {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    (hm : ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ k →
      AEStronglyMeasurable (Function.uncurry (D α)) (QM Ω T)) :
    AEStronglyMeasurable (fun t => witnessSobolevNorm k 2 Ω fun α => D α t) (TM T) := by
  refine AEMeasurable.aestronglyMeasurable ?_
  unfold witnessSobolevNorm
  refine Finset.aemeasurable_fun_sum _ fun α hα => ?_
  exact aemeasurable_slice_eLpNorm (hm α (Finset.mem_filter.mp hα).2) (by norm_num) (by norm_num)

private theorem bochner_mono_order {j k : ℕ} (h : j ≤ k) {s : ℝ≥0∞} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} (hu : IsBochnerSobolev k 2 s Ω T u D) :
    IsBochnerSobolev j 2 s Ω T u D ∧
      bochnerSobolevNorm j 2 s Ω T D ≤ bochnerSobolevNorm k 2 s Ω T D := by
  have hle : bochnerSobolevNorm j 2 s Ω T D ≤ bochnerSobolevNorm k 2 s Ω T D := by
    refine eLpNorm_mono_eNorm_ae (aesm_witnessNorm fun α hα => hu.2.1 α (hα.trans h))
      (ae_of_all _ fun t => ?_)
    rw [eNorm_eq_self, eNorm_eq_self]
    exact Finset.sum_le_sum_of_subset (multiIndices_mono h)
  refine ⟨⟨hu.1, fun α hα => hu.2.1 α (hα.trans h), ?_, hle.trans_lt hu.2.2.2⟩, hle⟩
  filter_upwards [hu.2.2.1] with t ht
  exact ⟨ht.1, fun α hα => ht.2 α (hα.trans h)⟩

private theorem sum_add_single (α : Fin 3 → ℕ) (i : Fin 3) :
    ∑ j, (α + Pi.single i 1 : Fin 3 → ℕ) j = ∑ j, α j + 1 := by
  simp [Finset.sum_add_distrib]

/-- The first derivatives of a bounded sequence in `L²(0, T; H³(Ω))`. -/
private theorem bochner_deriv (hΩ : IsOpen Ω) (i : Fin 3) {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ}
    {u : ℝ → E 3 → ℝ} (hu : IsBochnerSobolev 3 2 2 Ω T u D) :
    IsBochnerSobolev 1 2 2 Ω T (D (Pi.single i 1)) (fun α => D (α + Pi.single i 1)) ∧
      bochnerSobolevNorm 1 2 2 Ω T (fun α => D (α + Pi.single i 1)) ≤
        bochnerSobolevNorm 3 2 2 Ω T D := by
  classical
  have hm : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 →
      AEStronglyMeasurable (Function.uncurry (D (α + Pi.single i 1))) (QM Ω T) := by
    intro α hα
    refine hu.2.1 _ ?_
    rw [sum_add_single]
    omega
  have hle : bochnerSobolevNorm 1 2 2 Ω T (fun α => D (α + Pi.single i 1)) ≤
      bochnerSobolevNorm 3 2 2 Ω T D := by
    refine eLpNorm_mono_eNorm_ae (aesm_witnessNorm hm) (ae_of_all _ fun t => ?_)
    rw [eNorm_eq_self, eNorm_eq_self]
    unfold witnessSobolevNorm
    have hinj : Function.Injective fun α : Fin 3 → ℕ => α + Pi.single i 1 :=
      fun a b hab => add_right_cancel hab
    rw [← Finset.sum_image (s := multiIndices 3 1)
      (f := fun β => eLpNorm (D β t) 2 (volume.restrict Ω)) (g := fun α => α + Pi.single i 1)
      (fun a _ b _ hab => hinj hab)]
    refine Finset.sum_le_sum_of_subset fun β hβ => ?_
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    have hα1 : ∑ j, α j ≤ 1 := (Finset.mem_filter.mp hα).2
    have hs : ∑ j, (α + Pi.single i 1 : Fin 3 → ℕ) j ≤ 3 := by
      rw [sum_add_single]
      omega
    simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun j => Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hs), hs⟩
  refine ⟨⟨hu.2.1 _ (by simp), hm, ?_, hle.trans_lt hu.2.2.2⟩, hle⟩
  filter_upwards [(bochner_mono_order (by norm_num : 2 ≤ 3) hu).1.2.2.1] with t ht
  exact isSobolevWitness_deriv hΩ (by norm_num) (k := 1) ht i

/-- One subsequence for countably many bounded sequences in `L^s(0, T; W^{k,2}(Ω))`. -/
private theorem exists_subseq_bochner (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ι : Type} [Countable ι] (k : ι → ℕ) (s : ι → ℝ≥0∞) (hs : ∀ i, 8 / 7 ≤ s i)
    (us : ι → ℕ → ℝ → E 3 → ℝ) (Ds : ι → ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hus : ∀ i n, IsBochnerSobolev (k i) 2 (s i) Ω T (us i n) (Ds i n))
    (hbd : ∀ i n, bochnerSobolevNorm (k i) 2 (s i) Ω T (Ds i n) ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (u : ι → ℝ → E 3 → ℝ)
      (D : ι → (Fin 3 → ℕ) → ℝ → E 3 → ℝ), ∀ i,
      Integrable (Function.uncurry (u i)) (QM Ω T) ∧
      (∀ α : Fin 3 → ℕ, ∑ j, α j ≤ k i → Integrable (Function.uncurry (D i α)) (QM Ω T)) ∧
      WTend (QM Ω T) (fun n => Function.uncurry (us i (ns n))) (Function.uncurry (u i)) ∧
      ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ k i →
        WTend (QM Ω T) (fun n => Function.uncurry (Ds i (ns n) α)) (Function.uncurry (D i α)) := by
  classical
  have := isFiniteMeasure_qm (T := T) hb
  choose A hA hAb using fun i => exists_low_bound hb T (hs i)
  let f : ι × Option (Fin 3 → ℕ) → ℕ → ℝ × E 3 → ℝ := fun j n =>
    match j.2 with
    | none => Function.uncurry (us j.1 n)
    | some α => if ∑ i, α i ≤ k j.1 then Function.uncurry (Ds j.1 n α) else 0
  have hm : ∀ j n, AEStronglyMeasurable (f j n) (QM Ω T) := by
    rintro ⟨i, _ | α⟩ n
    · exact (hus i n).1
    · by_cases h : ∑ j, α j ≤ k i
      · simpa only [f, ite_eq_left h] using (hus i n).2.1 α h
      · simpa only [f, ite_eq_right h] using aestronglyMeasurable_zero
  have hbf : ∀ j n, eLpNorm (f j n) (8 / 7) (QM Ω T) ≤ A j.1 * C := by
    rintro ⟨i, _ | α⟩ n
    · refine (hAb i _ (hus i n).1).trans ?_
      gcongr
      exact (fun_le_bochner hΩ (hus i n)).trans (hbd i n)
    · by_cases h : ∑ j, α j ≤ k i
      · simp only [f, ite_eq_left h]
        refine (hAb i _ ((hus i n).2.1 α h)).trans ?_
        gcongr
        exact (single_le_bochner h ((hus i n).2.1 α h)).trans (hbd i n)
      · simp [f, ite_eq_right h]
  have h87 : (1 : ℝ≥0∞) < 8 / 7 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨ns, hns, g, hgm, hgb, hg⟩ := exists_subseq_wTend f (fun _ => 8 / 7) (fun _ => h87) hm
    (fun j => A j.1 * C) (fun j => ENNReal.mul_ne_top (hA _) hC) hbf
  have hgi : ∀ j, Integrable (g j) (QM Ω T) := fun j =>
    MemLp.integrable h87.le ((hgb j).trans_lt (ENNReal.mul_ne_top (hA _) hC).lt_top)
  refine ⟨ns, hns, fun i t x => g (i, none) (t, x), fun i α t x => g (i, some α) (t, x),
    fun i => ⟨hgi (i, none), fun α _ => hgi (i, some α), hg (i, none), fun α hα => ?_⟩⟩
  have h := hg (i, some α)
  simp only [f, ite_eq_left hα] at h
  exact h

/-- Weak convergence of the slices of the first derivatives. -/
private theorem slice_deriv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {us : ℕ → ℝ → E 3 → ℝ} {Ds : ℕ → (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {u : ℝ → E 3 → ℝ}
    {D : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (i : Fin 3)
    (hus : ∀ n, ∀ᵐ t ∂(TM T), IsSobolevWitness 1 2 Ω (us n t) fun α => Ds n α t)
    (hu : ∀ᵐ t ∂(TM T), IsSobolevWitness 1 2 Ω (u t) fun α => D α t)
    (hbd : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (Ds n (Pi.single i 1) t) 2 (OM Ω) ≤ C)
    (hw : ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun n => ∫ x in Ω, us n t x * f x) atTop (𝓝 (∫ x in Ω, u t x * f x))) :
    ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun n => ∫ x in Ω, Ds n (Pi.single i 1) t x * f x) atTop
        (𝓝 (∫ x in Ω, D (Pi.single i 1) t x * f x)) := by
  have := isFiniteMeasure_om hb
  obtain ⟨ψ, hψ, hdense⟩ := exists_dense_test_L2 hΩ hb
  have hsum : ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := by simp
  filter_upwards [ae_all_iff.mpr hus, hu, ae_all_iff.mpr hbd, hw] with t h1 h2 h3 h4 f hf
  have key : ∀ (w : E 3 → ℝ) (W : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 2 Ω w W → ∀ m,
      ∫ x in Ω, W (Pi.single i 1) x * ψ m x = -∫ x in Ω, w x * partialDeriv i (ψ m) x := by
    intro w W hW m
    have h := (hW.2 _ hsum).2.2.2 (ψ m) (hψ m)
    rw [mixedDeriv_single] at h
    rw [h]
    simp
  have hψ2 : ∀ m, MemLp (partialDeriv i (ψ m)) 2 (OM Ω) := by
    intro m
    have h := (smooth_isSobolevWitness hΩ hb 1 2 (hψ m).1 (hψ m).2.1).2 _ hsum
    simpa only [mixedDeriv_single] using h.1
  have hψ0 : ∀ m, MemLp (ψ m) 2 (OM Ω) := fun m =>
    (smooth_isSobolevWitness hΩ hb 1 2 (hψ m).1 (hψ m).2.1).1
  have hD : MemLp (D (Pi.single i 1) t) 2 (OM Ω) := (h2.2 _ hsum).1
  have hDs : ∀ n, MemLp (Ds n (Pi.single i 1) t) 2 (OM Ω) := fun n => ((h1 n).2 _ hsum).1
  have hψlim : ∀ m, Tendsto (fun n => ∫ x in Ω, Ds n (Pi.single i 1) t x * ψ m x) atTop
      (𝓝 (∫ x in Ω, D (Pi.single i 1) t x * ψ m x)) := by
    intro m
    rw [key _ _ h2 m]
    simp_rw [fun n => key _ _ (h1 n) m]
    exact (h4 _ (hψ2 m)).neg
  have hcs : ∀ g h : E 3 → ℝ, MemLp g 2 (OM Ω) → MemLp h 2 (OM Ω) →
      |∫ x in Ω, g x * h x| ≤ (eLpNorm g 2 (OM Ω)).toReal * (eLpNorm h 2 (OM Ω)).toReal := by
    intro g h hg hh
    rw [← ENNReal.toReal_mul, ← Real.norm_eq_abs, ← toReal_eNorm]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hg.ne hh.ne) ?_
    calc ‖∫ x in Ω, g x * h x‖ₑ ≤ eLpNorm (fun x => g x * h x) 1 (OM Ω) := by
          rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x => g x * h x)
            (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.aestronglyMeasurable
          hh.aestronglyMeasurable
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B := C.toReal + (eLpNorm (D (Pi.single i 1) t) 2 (OM Ω)).toReal + 1 with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨m, hm⟩ := hdense f hf (ENNReal.ofReal (ε / (3 * B))) (by positivity)
  have hfm : MemLp (f - ψ m) 2 (OM Ω) := hf.sub (hψ0 m)
  have hm' : (eLpNorm (f - ψ m) 2 (OM Ω)).toReal ≤ ε / (3 * B) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hm.le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hψlim m) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hsplit : ∀ g : E 3 → ℝ, MemLp g 2 (OM Ω) → ∫ x in Ω, g x * f x =
      (∫ x in Ω, g x * ψ m x) + ∫ x in Ω, g x * (f - ψ m) x := by
    intro g hg
    rw [← integral_add (f := fun x => g x * ψ m x) (g := fun x => g x * (f - ψ m) x)
      (hg.integrable_mul (hψ0 m)) (hg.integrable_mul hfm)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [Real.dist_eq, hsplit _ (hDs n), hsplit _ hD]
  have e1 := hN n hn
  rw [Real.dist_eq] at e1
  have hx : ε / (3 * B) * B = ε / 3 := by field_simp
  have e2 : |∫ x in Ω, Ds n (Pi.single i 1) t x * (f - ψ m) x| ≤ C.toReal * (ε / (3 * B)) :=
    (hcs _ _ (hDs n) hfm).trans (mul_le_mul (ENNReal.toReal_mono hC (h3 n)) hm'
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have e3 := (hcs _ _ hD hfm).trans (mul_le_mul_of_nonneg_left hm' ENNReal.toReal_nonneg)
  have e4 : C.toReal * (ε / (3 * B)) + (eLpNorm (D (Pi.single i 1) t) 2 (OM Ω)).toReal *
      (ε / (3 * B)) < ε / 3 := by
    have : 0 < ε / (3 * B) := by positivity
    nlinarith
  rw [abs_lt] at e1 ⊢
  rw [abs_le] at e2 e3
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

end PartZ

/-! ### Assembly: the pack and the limit solution -/
section PartY
variable {Ω : Set (E 3)} {T : ℝ} {M : Model 3} {K : ℝ}

/-- The components of the estimate quantity. -/
private theorem normSum_bounds {χ b : ℝ} {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
    (hK : 0 < K) (S : RS M K χ b Ω T φ μ σ p v) {C : ℝ≥0∞} (h : S.normSum ≤ C) :
    (bochnerSobolevNorm 1 2 ⊤ Ω T S.Dφ ≤ C ∧ bochnerSobolevNorm 3 2 2 Ω T S.Dφ ≤ C ∧
      eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => S.φt t ζ) (8 / 5) (TM T) ≤ C ∧
      bochnerSobolevNorm 0 2 ⊤ Ω T S.Dσ ≤ C ∧
      eLpNorm (fun t => dualNorm 5 Ω fun ζ _ => S.σt t ζ) (5 / 4) (TM T) ≤ C ∧
      bochnerSobolevNorm 1 2 2 Ω T S.Dσ ≤ C ∧ bochnerSobolevNorm 1 2 2 Ω T S.Dμ ≤ C ∧
      bochnerSobolevNorm 1 2 (8 / 5) Ω T S.Dp ≤ C ∧
      bochnerSobolevNorm 2 2 (8 / 7) Ω T S.Dp ≤ C) ∧
    (∀ i, eLpNorm (fun t => eLpNorm (v i t) 2 (OM Ω)) 2 (TM T) ≤
      ENNReal.ofReal (Real.sqrt K) * C) ∧
    ∀ i, bochnerSobolevNorm 1 2 (8 / 7) Ω T (S.Dv i) ≤ ENNReal.ofReal (Real.sqrt K) * C := by
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hinv : ∀ x : ℝ≥0∞, ENNReal.ofReal (1 / Real.sqrt K) * x ≤ C →
      x ≤ ENNReal.ofReal (Real.sqrt K) * C := by
    intro x hx
    calc x = ENNReal.ofReal (Real.sqrt K) * (ENNReal.ofReal (1 / Real.sqrt K) * x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hsq.le, mul_one_div_cancel hsq.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  unfold RegularWeakSolution.normSum at h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i => hinv _ ?_, fun i => hinv _ ?_⟩
  all_goals refine le_trans ?_ h
  · iterate 11 refine le_trans ?_ le_self_add
    exact le_self_add
  · iterate 11 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 9 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 8 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 6 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 5 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 4 refine le_trans ?_ le_self_add
    exact le_add_self
  · iterate 2 refine le_trans ?_ le_self_add
    exact le_add_self
  · refine le_trans ?_ le_self_add
    exact le_add_self
  · refine le_trans ?_ le_add_self
    gcongr
    iterate 3 refine le_trans ?_ le_self_add
    exact Finset.single_le_sum (f := fun i => eLpNorm (fun t => eLpNorm (v i t) 2 (OM Ω)) 2 (TM T))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  · refine le_trans ?_ le_add_self
    gcongr
    iterate 2 refine le_trans ?_ le_self_add
    refine le_trans ?_ le_add_self
    exact Finset.single_le_sum (f := fun i => bochnerSobolevNorm 1 2 (8 / 7) Ω T (S.Dv i))
      (fun _ _ => zero_le) (Finset.mem_univ i)

private theorem ae_slice_le_of_top {f : ℝ → E 3 → ℝ} {C : ℝ≥0∞}
    (h : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) ⊤ (TM T) ≤ C) :
    ∀ᵐ t ∂(TM T), eLpNorm (f t) 2 (OM Ω) ≤ C := by
  by_cases hm : AEStronglyMeasurable (fun t => eLpNorm (f t) 2 (OM Ω)) (TM T)
  · rw [eLpNorm_exponent_top hm] at h
    filter_upwards [ae_le_eLpNormEssSup (f := fun t => eLpNorm (f t) 2 (OM Ω)) (μ := TM T)]
      with t ht
    exact ht.trans h
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, top_le_iff] at h
    simp [h]

private theorem memLp_qm_of_slices {f : ℝ → E 3 → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry f) (QM Ω T))
    (h : eLpNorm (fun t => eLpNorm (f t) 2 (OM Ω)) 2 (TM T) < ⊤) :
    MemLp (Function.uncurry f) 2 (QM Ω T) := by
  rw [memLp_iff, eLpNorm_qm_eq hm (by norm_num) (by norm_num)]
  exact h

variable {χs bs : ℕ → ℝ} {φs μs σs ps : ℕ → ℝ → E 3 → ℝ} {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}

private theorem exists_pack (hΩ : IsBoundedC3Domain Ω) (hK : 0 < K)
    (S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
      (Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ) (Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ),
      Pack (fun j => S (ns j)) φ μ σ p v Dφ Dμ Dσ Dp Dv := by
  classical
  have hO : IsOpen Ω := hΩ.2.2.1
  have hb : Bornology.IsBounded Ω := hΩ.2.1
  have hL := isBoundedLipschitzDomain_of_c3 hΩ
  have := isFiniteMeasure_om hb
  have := isFiniteMeasure_qm (T := T) hb
  have hB := fun n => normSum_bounds hK (S n) (hbound n)
  set C' : ℝ≥0∞ := max C (ENNReal.ofReal (Real.sqrt K) * C) with hC'
  have hCC' : C ≤ C' := le_max_left _ _
  have hKC' : ENNReal.ofReal (Real.sqrt K) * C ≤ C' := le_max_right _ _
  have hC'top : C' ≠ ⊤ := by
    rw [hC', ne_eq, max_eq_top, not_or]
    exact ⟨hC, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC⟩
  have h2 : (8 / 7 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h85 : (1 : ℝ≥0∞) < 8 / 5 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have h54 : (1 : ℝ≥0∞) < 5 / 4 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have h87 : (1 : ℝ≥0∞) < 8 / 7 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  -- the first extraction, for all fields and derivatives at once
  obtain ⟨n₁, hn₁, u₄, D₄, h₄⟩ := exists_subseq_bochner (T := T) hO hb (ι := Fin 4)
    ![3, 1, 1, 2] ![2, 2, 2, 8 / 7] (by
      intro i
      fin_cases i
      exacts [h2, h2, h2, le_rfl])
    ![φs, μs, σs, ps] ![fun n => (S n).Dφ, fun n => (S n).Dμ, fun n => (S n).Dσ,
      fun n => (S n).Dp] hC'top
    (by
      intro i n
      fin_cases i
      exacts [(S n).φ_l2_h3, (S n).μ_l2_h1, (S n).σ_l2_h1, (S n).p_h2])
    (by
      intro i n
      fin_cases i
      exacts [(hB n).1.2.1.trans hCC', (hB n).1.2.2.2.2.2.2.1.trans hCC',
        (hB n).1.2.2.2.2.2.1.trans hCC', (hB n).1.2.2.2.2.2.2.2.2.trans hCC'])
  obtain ⟨n₂, hn₂, v, Dv, h₅⟩ := exists_subseq_bochner (T := T) hO hb (ι := Fin 3)
    (fun _ => 1) (fun _ => 8 / 7) (fun _ => le_rfl)
    (fun i n => vs (n₁ n) i) (fun i n => (S (n₁ n)).Dv i) hC'top
    (fun i n => (S (n₁ n)).v_h1 i) (fun i n => ((hB (n₁ n)).2.2 i).trans hKC')
  obtain ⟨iφ, iDφ, wφ, wDφ⟩ := h₄ 0
  obtain ⟨iμ, iDμ, wμ, wDμ⟩ := h₄ 1
  obtain ⟨iσ, iDσ, wσ, wDσ⟩ := h₄ 2
  obtain ⟨ip, iDp, wp, wDp⟩ := h₄ 3
  generalize u₄ 0 = φ, D₄ 0 = Dφ at iφ iDφ wφ wDφ
  generalize u₄ 1 = μ, D₄ 1 = Dμ at iμ iDμ wμ wDμ
  generalize u₄ 2 = σ, D₄ 2 = Dσ at iσ iDσ wσ wDσ
  generalize u₄ 3 = p, D₄ 3 = Dp at ip iDp wp wDp
  replace iDφ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 3 → Integrable (Function.uncurry (Dφ α)) (QM Ω T) :=
    iDφ
  replace wφ : WTend (QM Ω T) (fun n => Function.uncurry (φs (n₁ n))) (Function.uncurry φ) := wφ
  replace wDφ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 3 → WTend (QM Ω T)
      (fun n => Function.uncurry ((S (n₁ n)).Dφ α)) (Function.uncurry (Dφ α)) := wDφ
  replace iDμ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 → Integrable (Function.uncurry (Dμ α)) (QM Ω T) :=
    iDμ
  replace wμ : WTend (QM Ω T) (fun n => Function.uncurry (μs (n₁ n))) (Function.uncurry μ) := wμ
  replace wDμ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 → WTend (QM Ω T)
      (fun n => Function.uncurry ((S (n₁ n)).Dμ α)) (Function.uncurry (Dμ α)) := wDμ
  replace iDσ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 → Integrable (Function.uncurry (Dσ α)) (QM Ω T) :=
    iDσ
  replace wσ : WTend (QM Ω T) (fun n => Function.uncurry (σs (n₁ n))) (Function.uncurry σ) := wσ
  replace wDσ : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 1 → WTend (QM Ω T)
      (fun n => Function.uncurry ((S (n₁ n)).Dσ α)) (Function.uncurry (Dσ α)) := wDσ
  replace iDp : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 2 → Integrable (Function.uncurry (Dp α)) (QM Ω T) :=
    iDp
  replace wp : WTend (QM Ω T) (fun n => Function.uncurry (ps (n₁ n))) (Function.uncurry p) := wp
  replace wDp : ∀ α : Fin 3 → ℕ, ∑ j, α j ≤ 2 → WTend (QM Ω T)
      (fun n => Function.uncurry ((S (n₁ n)).Dp α)) (Function.uncurry (Dp α)) := wDp
  -- the classes of the limits
  have bφ3 : IsBochnerSobolev 3 2 2 Ω T φ Dφ := isBochnerSobolev_of_wTend hO hb h12 hC
    (fun n => (S (n₁ n)).φ_l2_h3) (fun n => (hB (n₁ n)).1.2.1) iφ iDφ wφ wDφ
  have bφ1 : IsBochnerSobolev 1 2 ⊤ Ω T φ Dφ := isBochnerSobolev_of_wTend hO hb (by simp) hC
    (fun n => (S (n₁ n)).φ_linfty_h1) (fun n => (hB (n₁ n)).1.1) iφ
    (fun α hα => iDφ α (hα.trans (by norm_num))) wφ (fun α hα => wDφ α (hα.trans (by norm_num)))
  have bσ1 : IsBochnerSobolev 1 2 2 Ω T σ Dσ := isBochnerSobolev_of_wTend hO hb h12 hC
    (fun n => (S (n₁ n)).σ_l2_h1) (fun n => (hB (n₁ n)).1.2.2.2.2.2.1) iσ iDσ wσ wDσ
  have bσ0 : IsBochnerSobolev 0 2 ⊤ Ω T σ Dσ := isBochnerSobolev_of_wTend hO hb (by simp) hC
    (fun n => (S (n₁ n)).σ_linfty_l2) (fun n => (hB (n₁ n)).1.2.2.2.1) iσ
    (fun α hα => iDσ α (hα.trans (by norm_num))) wσ (fun α hα => wDσ α (hα.trans (by norm_num)))
  have bμ : IsBochnerSobolev 1 2 2 Ω T μ Dμ := isBochnerSobolev_of_wTend hO hb h12 hC
    (fun n => (S (n₁ n)).μ_l2_h1) (fun n => (hB (n₁ n)).1.2.2.2.2.2.2.1) iμ iDμ wμ wDμ
  have bp2 : IsBochnerSobolev 2 2 (8 / 7) Ω T p Dp := isBochnerSobolev_of_wTend hO hb h87 hC
    (fun n => (S (n₁ n)).p_h2) (fun n => (hB (n₁ n)).1.2.2.2.2.2.2.2.2) ip iDp wp wDp
  have bp1 : IsBochnerSobolev 1 2 (8 / 5) Ω T p Dp := isBochnerSobolev_of_wTend hO hb h85 hC
    (fun n => (S (n₁ n)).p_h1) (fun n => (hB (n₁ n)).1.2.2.2.2.2.2.2.1) ip
    (fun α hα => iDp α (hα.trans (by norm_num))) wp (fun α hα => wDp α (hα.trans (by norm_num)))
  have bv : ∀ i, IsBochnerSobolev 1 2 (8 / 7) Ω T (v i) (Dv i) := fun i =>
    isBochnerSobolev_of_wTend hO hb h87 hC'top (fun n => (S (n₁ (n₂ n))).v_h1 i)
      (fun n => ((hB (n₁ (n₂ n))).2.2 i).trans hKC') (h₅ i).1 (h₅ i).2.1 (h₅ i).2.2.1 (h₅ i).2.2.2
  have mv : ∀ i, MemLp (Function.uncurry (v i)) 2 (QM Ω T) := by
    intro i
    refine (wTend_eLpNorm_le (C := C') (by norm_num) (fun n => ((S (n₁ (n₂ n))).v_l2 i).1)
      (h₅ i).1 hC'top (fun n => ?_) (h₅ i).2.2.1).trans_lt hC'top.lt_top
    rw [eLpNorm_qm_eq ((S (n₁ (n₂ n))).v_l2 i).1 (by norm_num) (by norm_num)]
    exact ((hB _).2.1 i).trans hKC'
  have hone : ∀ i : Fin 3, ∑ j, (Pi.single i 1 : Fin 3 → ℕ) j ≤ 1 := by simp
  have mφ : MemLp (Function.uncurry φ) 2 (QM Ω T) :=
    memLp_qm_of_slices bφ3.1 ((fun_le_bochner hO bφ3).trans_lt bφ3.2.2.2)
  have mσ : MemLp (Function.uncurry σ) 2 (QM Ω T) :=
    memLp_qm_of_slices bσ1.1 ((fun_le_bochner hO bσ1).trans_lt bσ1.2.2.2)
  -- uniform bounds at almost every time
  have cφ : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (φs n t) 2 (OM Ω) ≤ C := fun n =>
    ae_slice_le_of_top ((fun_le_bochner hO (S n).φ_linfty_h1).trans (hB n).1.1)
  have cDφ : ∀ (i : Fin 3) n, ∀ᵐ t ∂(TM T),
      eLpNorm ((S n).Dφ (Pi.single i 1) t) 2 (OM Ω) ≤ C := fun i n =>
    ae_slice_le_of_top ((single_le_bochner (hone i) ((S n).φ_linfty_h1.2.1 _ (hone i))).trans
      (hB n).1.1)
  have cσ : ∀ n, ∀ᵐ t ∂(TM T), eLpNorm (σs n t) 2 (OM Ω) ≤ C := fun n =>
    ae_slice_le_of_top ((fun_le_bochner hO (S n).σ_linfty_l2).trans (hB n).1.2.2.2.1)
  -- weak convergence at almost every time
  have hn₁₂ := hn₁.comp hn₂
  obtain ⟨n₃, hn₃, tφ⟩ := exists_subseq_slice_tendsto (us := fun n => φs (n₁ (n₂ n))) hO hb
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h85 hC (fun n => (S (n₁ (n₂ n))).φ_time)
    (fun n => (hB _).1.2.2.1) (fun n => cφ _) mφ (wφ.comp hn₂)
  obtain ⟨n₄, hn₄, tσ⟩ := exists_subseq_slice_tendsto (us := fun n => σs (n₁ (n₂ (n₃ n)))) hO hb
    (by norm_num : (1 : ℝ≥0∞) ≤ 5) h54 hC (fun n => (S (n₁ (n₂ (n₃ n)))).σ_time)
    (fun n => (hB _).1.2.2.2.2.1) (fun n => cσ _) mσ (wσ.comp (hn₂.comp hn₃))
  have tφ' : ∀ᵐ t ∂(TM T), ∀ f, MemLp f 2 (OM Ω) →
      Tendsto (fun j => ∫ x in Ω, φs (n₁ (n₂ (n₃ (n₄ j)))) t x * f x) atTop
        (𝓝 (∫ x in Ω, φ t x * f x)) := by
    filter_upwards [tφ] with t ht f hf
    exact (ht f hf).comp hn₄.tendsto_atTop
  let N : ℕ → ℕ := fun j => n₁ (n₂ (n₃ (n₄ j)))
  have hφ13 : ∀ n, IsBochnerSobolev 1 2 2 Ω T (φs n) (S n).Dφ ∧
      bochnerSobolevNorm 1 2 2 Ω T (S n).Dφ ≤ C := fun n =>
    have h := bochner_mono_order (by norm_num : 1 ≤ 3) (S n).φ_l2_h3
    ⟨h.1, h.2.trans (hB n).1.2.1⟩
  have bφ12 : IsBochnerSobolev 1 2 2 Ω T φ Dφ := (bochner_mono_order (by norm_num) bφ3).1
  have sφ : Tendsto (fun j => eLpNorm (Function.uncurry (φs (N j)) - Function.uncurry φ) 2
      (QM Ω T)) atTop (𝓝 0) :=
    strong_of_weak hL hC (fun j => (hφ13 (N j)).1) (fun j => (hφ13 (N j)).2) (fun j => cφ _)
      bφ12 tφ'
  have sσ : Tendsto (fun j => eLpNorm (Function.uncurry (σs (N j)) - Function.uncurry σ) 2
      (QM Ω T)) atTop (𝓝 0) :=
    strong_of_weak hL hC (fun j => (S (N j)).σ_l2_h1) (fun j => (hB (N j)).1.2.2.2.2.2.1)
      (fun j => cσ _) bσ1 tσ
  have sDφ : ∀ i : Fin 3, Tendsto (fun j => eLpNorm (Function.uncurry ((S (N j)).Dφ
      (Pi.single i 1)) - Function.uncurry (Dφ (Pi.single i 1))) 2 (QM Ω T)) atTop (𝓝 0) := by
    intro i
    refine strong_of_weak hL hC (fun j => (bochner_deriv hO i (S (N j)).φ_l2_h3).1)
      (fun j => (bochner_deriv hO i (S (N j)).φ_l2_h3).2.trans (hB (N j)).1.2.1) (fun j => cDφ i _)
      (bochner_deriv hO i bφ3).1 ?_
    exact slice_deriv hO hb hC i (fun j => (S (N j)).φ_linfty_h1.2.2.1) bφ1.2.2.1
      (fun j => cDφ i _) tφ'
  -- almost everywhere convergence
  obtain ⟨n₅, hn₅, aφ⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) sφ).exists_seq_tendsto_ae
  obtain ⟨n₆, hn₆, aσ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (sσ.comp hn₅.tendsto_atTop)).exists_seq_tendsto_ae
  have m₂ : StrictMono (fun j => n₂ (n₃ (n₄ (n₅ (n₆ j))))) :=
    hn₂.comp (hn₃.comp (hn₄.comp (hn₅.comp hn₆)))
  have m₃ : StrictMono (fun j => n₃ (n₄ (n₅ (n₆ j)))) := hn₃.comp (hn₄.comp (hn₅.comp hn₆))
  have m₅ : StrictMono (fun j => n₅ (n₆ j)) := hn₅.comp hn₆
  refine ⟨fun j => n₁ (n₂ (n₃ (n₄ (n₅ (n₆ j))))), hn₁.comp m₂, φ, μ, σ, p, v, Dφ, Dμ, Dσ, Dp, Dv,
    ?_⟩
  exact
    { wφ := wφ.comp m₂
      wDφ := fun α hα => (wDφ α hα).comp m₂
      wμ := wμ.comp m₂
      wDμ := fun α hα => (wDμ α hα).comp m₂
      wσ := wσ.comp m₂
      wDσ := fun α hα => (wDσ α hα).comp m₂
      wp := wp.comp m₂
      wDp := fun α hα => (wDp α hα).comp m₂
      wv := fun i => (h₅ i).2.2.1.comp m₃
      wDv := fun i α hα => ((h₅ i).2.2.2 α hα).comp m₃
      sφ := sφ.comp m₅.tendsto_atTop
      sDφ := fun i => (sDφ i).comp m₅.tendsto_atTop
      sσ := sσ.comp m₅.tendsto_atTop
      aφ := by
        filter_upwards [aφ] with z hz
        exact hz.comp hn₆.tendsto_atTop
      aσ := aσ
      bφ1 := bφ1
      bφ3 := bφ3
      bσ0 := bσ0
      bσ1 := bσ1
      bμ := bμ
      bp1 := bp1
      bp2 := bp2
      mv := mv
      bv := bv }

end PartY

/-! ### The limit solution -/
section PartX
variable {Ω : Set (E 3)} {T : ℝ}

private theorem tendstoAgainstTest_of_wTend {u : ℕ → ℝ → E 3 → ℝ} {w : ℝ → E 3 → ℝ}
    (h : WTend (QM Ω T) (fun n => Function.uncurry (u n)) (Function.uncurry w)) :
    TendstoAgainstTest Ω T u w := by
  intro ψ hψ
  obtain ⟨B, hB⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  exact h (Function.uncurry ψ) hψ.1.continuous.measurable ⟨B, fun z => hB z⟩

private theorem tendsto_pairing_of_wTend {f : ℕ → ℝ → ℝ} {g θ : ℝ → ℝ} (h : WTend (TM T) f g)
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    Tendsto (fun j => ∫ t in Ioo 0 T, θ t * f j t) atTop (𝓝 (∫ t in Ioo 0 T, θ t * g t)) := by
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hc
  simpa only [mul_comm] using h θ hθ.continuous.measurable ⟨B, fun z => hB z⟩

private theorem limit_mean (hb : Bornology.IsBounded Ω) {ps : ℕ → ℝ → E 3 → ℝ}
    {p : ℝ → E 3 → ℝ} (hi : ∀ n, Integrable (Function.uncurry (ps n)) (QM Ω T))
    (hp : Integrable (Function.uncurry p) (QM Ω T))
    (h0 : ∀ n, ∀ᵐ t ∂(TM T), ∫ x in Ω, ps n t x = 0)
    (hw : WTend (QM Ω T) (fun n => Function.uncurry (ps n)) (Function.uncurry p)) :
    ∀ᵐ t ∂(TM T), ∫ x in Ω, p t x = 0 := by
  have := isFiniteMeasure_om hb
  have hfub : ∀ (f : ℝ → E 3 → ℝ) (θ : ℝ → ℝ), Integrable (Function.uncurry f) (QM Ω T) →
      Measurable θ → (∃ B : ℝ, ∀ x, |θ x| ≤ B) →
      ∫ z, Function.uncurry f z * θ z.1 ∂(QM Ω T) = ∫ t in Ioo 0 T, (∫ x in Ω, f t x) * θ t := by
    intro f θ hf hθ hB
    obtain ⟨B, hB⟩ := hB
    have hint : Integrable (fun z : ℝ × E 3 => Function.uncurry f z * θ z.1) (QM Ω T) :=
      hf.mul_bdd (c := B) (hθ.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun z => hB z.1)
    rw [qm_eq_prod] at hint ⊢
    rw [integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [integral_mul_const]
  have hint : Integrable (fun t => ∫ x in Ω, p t x) (TM T) := by
    rw [qm_eq_prod] at hp
    exact hp.integral_prod_left
  refine ae_eq_of_wTend (ν := TM T) (f := fun _ _ => 0) hint (integrable_zero _ _ _) ?_ ?_
  · intro θ hθ hB
    have h := hw (fun z => θ z.1) (hθ.comp measurable_fst) (hB.imp fun B hB z => hB z.1)
    rw [hfub p θ hp hθ hB] at h
    refine h.congr fun n => ?_
    rw [hfub (ps n) θ (hi n) hθ hB]
    refine integral_congr_ae ?_
    filter_upwards [h0 n] with t ht
    rw [ht]
  · intro θ _ _
    exact tendsto_const_nhds

private theorem l2_slices {f : ℝ → E 3 → ℝ} (hf : MemLp (Function.uncurry f) 2 (QM Ω T)) :
    AEStronglyMeasurable (Function.uncurry f) (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
      eLpNorm (fun t => eLpNorm (f t) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo 0 T)) <
        ⊤ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have h := hf
  rw [memLp_iff, eLpNorm_qm_eq hf.aestronglyMeasurable (by norm_num) (by norm_num)] at h
  exact h

variable {M : Model 3} {K : ℝ} {χs bs : ℕ → ℝ} {φs μs σs ps : ℕ → ℝ → E 3 → ℝ}
  {vs : ℕ → Fin 3 → ℝ → E 3 → ℝ}
  {S : ∀ n, RS M K (χs n) (bs n) Ω T (φs n) (μs n) (σs n) (ps n) (vs n)}
  {φ μ σ p : ℝ → E 3 → ℝ} {v : Fin 3 → ℝ → E 3 → ℝ}
  {Dφ Dμ Dσ Dp : (Fin 3 → ℕ) → ℝ → E 3 → ℝ} {Dv : Fin 3 → (Fin 3 → ℕ) → ℝ → E 3 → ℝ}

/-- The limit is a weak solution of the system without chemotaxis and boundary exchange. -/
private theorem exists_limit_solution (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T)
    (hK : 0 < K) (hχ : ∀ n, CoefficientAssumptions M (χs n)) (hb : ∀ n, 0 < bs n)
    (hχ0 : Tendsto χs atTop (𝓝 0)) (hb0 : Tendsto bs atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbound : ∀ n, (S n).normSum ≤ C) (P : Pack S φ μ σ p v Dφ Dμ Dσ Dp Dv) :
    ∃ L : RS M K 0 0 Ω T φ μ σ p v, L.Dφ = Dφ ∧ L.Dμ = Dμ ∧ L.Dσ = Dσ ∧ L.Dp = Dp ∧ L.Dv = Dv ∧
      (∀ ζ Dζ, IsSobolevWitness 1 2 Ω ζ Dζ →
        WTend (TM T) (fun n t => (S n).φt t ζ) (fun t => L.φt t ζ)) ∧
      ∀ ζ Dζ, IsSobolevWitness 1 5 Ω ζ Dζ →
        WTend (TM T) (fun n t => (S n).σt t ζ) (fun t => L.σt t ζ) := by
  have hO : IsOpen Ω := hΩ.2.2.1
  have hbd : Bornology.IsBounded Ω := hΩ.2.1
  have := isFiniteMeasure_om hbd
  have := isFiniteMeasure_qm (T := T) hbd
  have hB := fun n => normSum_bounds hK (S n) (hbound n)
  have h85 : (1 : ℝ≥0∞) < 8 / 5 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have h54 : (1 : ℝ≥0∞) < 5 / 4 := by
    rw [ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]; norm_num
  have h87 : (8 / 7 : ℝ≥0∞) ≤ 8 / 7 := le_rfl
  have h87' : (1 : ℝ≥0∞) ≤ 8 / 7 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have mφ : MemLp (Function.uncurry φ) 2 (QM Ω T) :=
    memLp_qm_of_slices P.bφ3.1 ((fun_le_bochner hO P.bφ3).trans_lt P.bφ3.2.2.2)
  have mσ : MemLp (Function.uncurry σ) 2 (QM Ω T) :=
    memLp_qm_of_slices P.bσ1.1 ((fun_le_bochner hO P.bσ1).trans_lt P.bσ1.2.2.2)
  have nφ : ∀ n, eLpNorm (Function.uncurry (φs n)) 2 (QM Ω T) ≤ C := fun n => by
    rw [eLpNorm_qm_eq (S n).φ_l2_h3.1 (by norm_num) (by norm_num)]
    exact (fun_le_bochner hO (S n).φ_l2_h3).trans (hB n).1.2.1
  have nσ : ∀ n, eLpNorm (Function.uncurry (σs n)) 2 (QM Ω T) ≤ C := fun n => by
    rw [eLpNorm_qm_eq (S n).σ_l2_h1.1 (by norm_num) (by norm_num)]
    exact (fun_le_bochner hO (S n).σ_l2_h1).trans (hB n).1.2.2.2.2.2.1
  -- the functionals on the right-hand sides
  let F : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ := fun t ζ D => rhsφ M Ω φ μ σ v Dμ t ζ D
  let G : ℝ → (E 3 → ℝ) → ((Fin 3 → ℕ) → E 3 → ℝ) → ℝ := fun t ζ D =>
    rhsσ M 0 Ω φ μ σ v Dφ Dσ t ζ D
  have hF : ∀ t ζ D D', (∀ i : Fin 3, D (Pi.single i 1) =ᵐ[OM Ω] D' (Pi.single i 1)) →
      F t ζ D = F t ζ D' := by
    intro t ζ D D' h
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr h] with x hx
    simp only [hx]
  have hG : ∀ t ζ D D', (∀ i : Fin 3, D (Pi.single i 1) =ᵐ[OM Ω] D' (Pi.single i 1)) →
      G t ζ D = G t ζ D' := by
    intro t ζ D D' h
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr h] with x hx
    simp only [hx]
  have hFw : ∀ ζ D, IsSobolevWitness 1 2 Ω ζ D →
      WTend (TM T) (fun n t => (S n).φt t ζ) (fun t => F t ζ D) := fun ζ D h =>
    limit_φt hΩ hK hχ hC hbound P h
  have hGw : ∀ ζ D, IsSobolevWitness 1 5 Ω ζ D →
      WTend (TM T) (fun n t => (S n).σt t ζ) (fun t => G t ζ D) := fun ζ D h =>
    limit_σt hΩ hK hM hχ hχ0 hb hb0 hC hbound P h
  obtain ⟨tr, htrm, htr⟩ := exists_trace_of_wTend hΩ hC (fun n => (S n).σ_l2_h1)
    (fun n => (hB n).1.2.2.2.2.2.1) (fun n => (S n).trσ_measurable) (fun n => (S n).σ_trace)
    P.bσ1 P.wσ (fun i => P.wDσ _ (by simp))
  have hip : ∀ {q : ℝ → E 3 → ℝ} {Dq : (Fin 3 → ℕ) → ℝ → E 3 → ℝ},
      IsBochnerSobolev 2 2 (8 / 7) Ω T q Dq → Integrable (Function.uncurry q) (QM Ω T) := by
    intro q Dq h
    obtain ⟨A, hA, hAb⟩ := exists_low_bound hbd T h87
    refine MemLp.integrable h87' ((hAb q h.1).trans_lt (ENNReal.mul_lt_top hA.lt_top ?_))
    exact (fun_le_bochner hO h).trans_lt h.2.2.2
  have hvel := limit_velocity hΩ hχ0 hC hbound P
  let L : RS M K 0 0 Ω T φ μ σ p v :=
    { Dφ := Dφ
      Dμ := Dμ
      Dσ := Dσ
      Dp := Dp
      trσ := tr
      φt := pair 2 Ω F
      σt := pair 5 Ω G
      φ_linfty_h1 := P.bφ1
      φ_l2_h3 := P.bφ3
      φ_time := isWeakTimeDerivDual_of_wTend hO hbd le_rfl (by norm_num) h85 hC
        (fun n => (S n).φ_time) (fun n => (hB n).1.2.2.1) nφ mφ P.wφ hF
        (fun ζ D h => rhsφ_integrable hΩ (hχ 0) P h) (rhsφ_continuous hΩ (hχ 0) P) hFw
      σ_linfty_l2 := P.bσ0
      σ_l2_h1 := P.bσ1
      σ_time := isWeakTimeDerivDual_of_wTend hO hbd (by norm_num) (by norm_num) h54 hC
        (fun n => (S n).σ_time) (fun n => (hB n).1.2.2.2.2.1) nσ mσ P.wσ hG
        (fun ζ D h => rhsσ_integrable hΩ (hχ 0) P h) (rhsσ_continuous hΩ (hχ 0) P) hGw
      trσ_measurable := htrm
      σ_trace := htr
      μ_l2_h1 := P.bμ
      p_h1 := P.bp1
      p_mean := limit_mean hbd (fun n => hip (S n).p_h2) (hip P.bp2) (fun n => (S n).p_mean) P.wp
      v_l2 := fun i => l2_slices (P.mv i)
      eq_φ := ae_of_all _ fun t ζ Dζ h => pair_eq hO (by norm_num) hF h t
      eq_μ := limit_eq_μ hΩ hχ hχ0 hC hbound P
      eq_σ := ae_of_all _ fun t ζ Dζ g h _ => by
        rw [pair_eq hO (by norm_num) hG h t]
        simp [G, rhsσ]
      eq_p := limit_eq_p hΩ hM hK hχ0 hC hbound P
      eq_v := by
        filter_upwards [hvel] with t ht w _
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr ht] with x hx
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx i]
        ring
      Dv := Dv
      p_h2 := P.bp2
      v_h1 := P.bv }
  refine ⟨L, rfl, rfl, rfl, rfl, rfl, fun ζ Dζ h => ?_, fun ζ Dζ h => ?_⟩
  · have he : (fun t => L.φt t ζ) = fun t => F t ζ Dζ :=
      funext fun t => pair_eq hO (by norm_num) hF h t
    rw [he]
    exact hFw ζ Dζ h
  · have he : (fun t => L.σt t ζ) = fun t => G t ζ Dζ :=
      funext fun t => pair_eq hO (by norm_num) hG h t
    rw [he]
    exact hGw ζ Dζ h
end PartX

/-- **Vanishing-chemotaxis limit of the Cahn–Hilliard–Darcy tumour model** (Garcke and Lam,
Theorem 2.4). Let `Ω ⊆ ℝ³` be a bounded domain with `C³` boundary (`IsBoundedC3Domain Ω`), let
`T > 0`, let the data `M` satisfy Assumption 2.1 (A4) and (A6) (`DataAssumptions M Ω T`), and let
`K > 0`. Let `χₙ ≤ 1` with `CoefficientAssumptions M χₙ` and `bₙ ∈ (0, 1]` tend to `0`, and let
`Sₙ` be weak solutions with the regularity (2.13) (`RegularWeakSolution` with exponents
`8/5, 5, 5/4, 8/5, 8/7`) for the parameters `K`, `χₙ`, `bₙ`, with components
`φₙ, μₙ, σₙ, pₙ` and velocity `vₙ`, whose estimate quantities (2.14) (`normSum`) are bounded by
one finite constant `C`. Then along a subsequence `nⱼ` there is a limit `(φ, μ, σ, v, p)` that
is a weak solution with the regularity (2.13) of the Cahn–Hilliard–Darcy system without
chemotaxis and active transport (`χ = 0`) and without the boundary exchange (`b = 0`), with the
same exponents and the initial conditions attained as in Definition 2.1, such that
`φₙⱼ, μₙⱼ, σₙⱼ, pₙⱼ`, the velocity components `vₙⱼ,ᵢ` and their weak derivatives of orders up
to `3`, `1`, `1`, `2` and `1` converge to those of the limit against test functions on
`(0, T) × Ω`, and the pairings `∫₀ᵀ θ ⟨∂ₜφₙⱼ, ζ⟩`, `∫₀ᵀ θ ∫_Ω φₙⱼ vₙⱼ · ∇ζ` (`ζ ∈ H¹`) and
`∫₀ᵀ θ ⟨∂ₜσₙⱼ, ζ⟩`, `∫₀ᵀ θ ∫_Ω σₙⱼ vₙⱼ · ∇ζ` (`ζ ∈ W^{1,5}`) converge to those of the limit for
`θ ∈ C_c^∞((0, T))`: the weak convergence of `div (φₙⱼ vₙⱼ)` and `div (σₙⱼ vₙⱼ)`.

Source: H. Garcke and K. F. Lam, arXiv:1608.08758v2, Theorem 2.4 and Section 6.2. -/
public theorem tendsto_vanishingChemotaxis (Ω : Set (E 3)) (hΩ : IsBoundedC3Domain Ω)
    (T : ℝ) (hT : 0 < T) (M : Model 3) (hM : DataAssumptions M Ω T) (K : ℝ) (hK : 0 < K)
    (χs bs : ℕ → ℝ) (hχ : ∀ n, CoefficientAssumptions M (χs n) ∧ χs n ≤ 1)
    (hb : ∀ n, 0 < bs n ∧ bs n ≤ 1) (hχ0 : Tendsto χs atTop (𝓝 0))
    (hb0 : Tendsto bs atTop (𝓝 0))
    (φs μs σs ps : ℕ → ℝ → E 3 → ℝ) (vs : ℕ → Fin 3 → ℝ → E 3 → ℝ)
    (S : ∀ n, RegularWeakSolution M K (χs n) (bs n) Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
      (φs n) (μs n) (σs n) (ps n) (vs n))
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hbound : ∀ n, (S n).normSum ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (φ μ σ p : ℝ → E 3 → ℝ) (v : Fin 3 → ℝ → E 3 → ℝ)
      (L : RegularWeakSolution M K 0 0 Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7) φ μ σ p v),
      TendstoAgainstTest Ω T (fun j => φs (ns j)) φ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 3 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dφ α) (L.Dφ α)) ∧
      TendstoAgainstTest Ω T (fun j => μs (ns j)) μ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dμ α) (L.Dμ α)) ∧
      TendstoAgainstTest Ω T (fun j => σs (ns j)) σ ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dσ α) (L.Dσ α)) ∧
      TendstoAgainstTest Ω T (fun j => ps (ns j)) p ∧
      (∀ α : Fin 3 → ℕ, ∑ i, α i ≤ 2 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dp α) (L.Dp α)) ∧
      (∀ i, TendstoAgainstTest Ω T (fun j => vs (ns j) i) (v i)) ∧
      (∀ i, ∀ α : Fin 3 → ℕ, ∑ k, α k ≤ 1 →
        TendstoAgainstTest Ω T (fun j => (S (ns j)).Dv i α) (L.Dv i α)) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 2 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).φt t ζ) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * L.φt t ζ)) ∧
            Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                φs (ns j) t x * ∑ i, vs (ns j) i t x * Dζ (Pi.single i 1) x) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                φ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x))) ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
        ∀ (ζ : E 3 → ℝ) (Dζ : (Fin 3 → ℕ) → E 3 → ℝ), IsSobolevWitness 1 5 Ω ζ Dζ →
          Tendsto (fun j => ∫ t in Ioo 0 T, θ t * (S (ns j)).σt t ζ) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * L.σt t ζ)) ∧
            Tendsto (fun j => ∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                σs (ns j) t x * ∑ i, vs (ns j) i t x * Dζ (Pi.single i 1) x) atTop
              (𝓝 (∫ t in Ioo 0 T, θ t * ∫ x in Ω,
                σ t x * ∑ i, v i t x * Dζ (Pi.single i 1) x))) := by
  have _ := hT
  obtain ⟨ns, hns, φ, μ, σ, p, v, Dφ, Dμ, Dσ, Dp, Dv, P⟩ := exists_pack hΩ hK S hC hbound
  have hbound' : ∀ j, (S (ns j)).normSum ≤ C := fun j => hbound (ns j)
  obtain ⟨L, rfl, rfl, rfl, rfl, rfl, hφt, hσt⟩ := exists_limit_solution hΩ hM hK
    (fun j => (hχ (ns j)).1) (fun j => (hb (ns j)).1) (hχ0.comp hns.tendsto_atTop)
    (hb0.comp hns.tendsto_atTop) hC hbound' P
  exact ⟨ns, hns, φ, μ, σ, p, v, L, tendstoAgainstTest_of_wTend P.wφ,
    fun α hα => tendstoAgainstTest_of_wTend (P.wDφ α hα), tendstoAgainstTest_of_wTend P.wμ,
    fun α hα => tendstoAgainstTest_of_wTend (P.wDμ α hα), tendstoAgainstTest_of_wTend P.wσ,
    fun α hα => tendstoAgainstTest_of_wTend (P.wDσ α hα), tendstoAgainstTest_of_wTend P.wp,
    fun α hα => tendstoAgainstTest_of_wTend (P.wDp α hα),
    fun i => tendstoAgainstTest_of_wTend (P.wv i),
    fun i α hα => tendstoAgainstTest_of_wTend (P.wDv i α hα),
    fun θ hθ hc _ ζ Dζ hζ => ⟨tendsto_pairing_of_wTend (hφt ζ Dζ hζ) hθ hc,
      tendsto_pairing_of_wTend (limit_convection_φ hΩ hK hC hbound' P hζ) hθ hc⟩,
    fun θ hθ hc _ ζ Dζ hζ => ⟨tendsto_pairing_of_wTend (hσt ζ Dζ hζ) hθ hc,
      tendsto_pairing_of_wTend (limit_convection_σ hΩ hK hC hbound' P hζ) hθ hc⟩⟩

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyChemotaxisWanted
