/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Domains.Biology.CancerGenomics.LactateDamageControl
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Boundedness and Hölder continuity of weak solutions of a non-local Cahn–Hilliard tumour model

For the non-local Cahn–Hilliard tumour model of
`Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy` without chemotaxis, weak solutions
with bounded controls and bounded initial data are essentially bounded on `Q_T`, and admit
representatives `φ', σ'` agreeing with them almost everywhere that are Hölder continuous up to
the boundary away from the initial time, with constants depending only on the data (Fornoni,
Propositions 4.1, 4.4 and 4.5). All other declarations of this module are private.

## Main results

* `WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.weak_solution_bounded_holder`:
  a common almost-everywhere bound for `φ` and `σ` on `Q_T`, and a common Hölder estimate on
  `[δ, T] × Ω̄` for representatives `φ', σ'` agreeing almost everywhere with `φ, σ`, for every
  `δ ∈ (0, T)`.

## Outline of the proof

* A weak solution satisfies two parabolic equations with no-flux conditions,
  `∂ₜφ = div ∇μ + P(φ)(σ - μ) - h(φ) u` and `∂ₜσ = Δσ - P(φ)(σ - μ) + v`, where
  `∇μ = (A F''(φ) + B a) ∇φ + b` and each component of `b` is bounded almost everywhere by a
  constant multiple of `|φ|` plus an integral operator applied to `|φ|`.
  All estimates use one chain rule for `∫_Ω η Ψ(w)`.
* A bound of `σ` in `L^∞(0, T; L²(Ω))` gives a bound of `φ` in `L^∞(0, T; L⁴(Ω))` and then, by
  De Giorgi's iteration, in `L^∞(Q_T)`. Hence the energy estimate can be derived for bounded `φ`;
  it bounds `σ` in `L^∞(0, T; L²(Ω))` by the data alone. This makes the bound of `φ` uniform, and a
  second iteration bounds `σ`.
* Hölder continuity follows from the decay of the oscillation on parabolic cylinders. Logarithms of
  the solution satisfy Caccioppoli's inequality; with a local Poincaré inequality and a local bound
  by De Giorgi's iteration they show that the oscillation decreases by a fixed factor.
* The inequalities on `Ω` up to the boundary come from segments that stay in `Ω`: segments in the
  directions of a finite family of cones for the Faber–Krahn inequality, and segments in directions
  close to `-∇ρΩ` for the local Poincaré inequality.

## References

* M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour
  growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Propositions
  4.1, 4.4 and 4.5.
-/

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted

/-! ### Square integrable functions and Sobolev functions -/

section

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute (isTestFunctionOn_partialDeriv)

namespace Sob

/-! #### Square integrable functions

The real `L²` seminorm `n2` and convergence `L2Lim` in `L²`. -/

section L2

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff

section L2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The real `L²` seminorm. -/
private noncomputable def n2 (μ : Measure α) (f : α → ℝ) : ℝ := (eLpNorm f 2 μ).toReal

private lemma n2_nonneg (f : α → ℝ) : 0 ≤ n2 μ f := ENNReal.toReal_nonneg

private lemma eLpNorm_eq_n2 {f : α → ℝ} (hf : MemLp f 2 μ) : eLpNorm f 2 μ = ENNReal.ofReal
    (n2 μ f) :=
  (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm

private lemma n2_congr {f g : α → ℝ} (h : f =ᵐ[μ] g) : n2 μ f = n2 μ g := by
  rw [n2, n2, eLpNorm_congr_ae h]

private lemma imul {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

private lemma isub2 [IsFiniteMeasure μ] {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x - g x) μ := (hf.sub hg).integrable (by norm_num)

private lemma integral_mul_eq_inner {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp [h1, h2, mul_comm]

private lemma n2_eq_norm {f : α → ℝ} (hf : MemLp f 2 μ) : n2 μ f = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, n2]

private lemma n2_sq {f : α → ℝ} (hf : MemLp f 2 μ) : n2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [n2_eq_norm hf, ← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner hf hf]
  simp only [pow_two]

private lemma abs_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ n2 μ f * n2 μ g := by
  rw [integral_mul_eq_inner hf hg, n2_eq_norm hf, n2_eq_norm hg]
  exact abs_real_inner_le_norm _ _

private lemma n2_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    n2 μ (fun x => f x + g x) ≤ n2 μ f + n2 μ g := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add, ← n2_eq_norm, ← n2_eq_norm, ← n2_eq_norm] at h
  exact h

private lemma n2_neg (f : α → ℝ) : n2 μ (fun x => -f x) = n2 μ f := by
  rw [n2, n2]; congr 1; exact eLpNorm_neg f 2 μ

private lemma n2_sub_comm (f g : α → ℝ) : n2 μ (fun x => f x - g x) = n2 μ (fun x => g x - f x) :=
    by
  rw [← n2_neg]; congr 1; ext x; ring

private lemma n2_zero : n2 μ (fun _ => 0) = 0 := by simp [n2]

private lemma n2_const_mul (c : ℝ) (f : α → ℝ) : n2 μ (fun x => c * f x) = |c| * n2 μ f := by
  have := eLpNorm_const_smul c f 2 μ
  rw [n2, n2]
  change (eLpNorm (c • f) 2 μ).toReal = _
  rw [this, ENNReal.toReal_mul]
  simp

private lemma n2_sum_le {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    n2 μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, n2 μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n2_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (n2_add_le (hf a (by simp)) (memLp_finsetSum s fun i hi => hf i (by simp [hi]))).trans ?_
    gcongr
    exact ih fun i hi => hf i (by simp [hi])

private lemma n2_le_of_ae {f g : α → ℝ} (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, |f x| ≤ |g x|) :
    n2 μ f ≤ n2 μ g := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hf h)
  · rw [n2, eLpNorm_of_not_aestronglyMeasurable hf]
    exact n2_nonneg g

private lemma memLp_mul_bdd {a f : α → ℝ} {C : ℝ} (ha : AEStronglyMeasurable a μ)
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => a x * f x) 2 μ := by
  refine (hf.const_mul C).mono (ha.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)

private lemma n2_mul_le {a f : α → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) (hf : MemLp f 2 μ) : n2 μ (fun x => a x * f x) ≤ C * n2 μ f := by
  have := n2_le_of_ae (f := fun x => a x * f x) (hf.const_mul C) (by
    filter_upwards [hC] with x hx
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _))
  exact this.trans (by rw [n2_const_mul, abs_of_nonneg hC0])

private lemma n2_le_of_sq_le {f : α → ℝ} {C : ℝ} (hf : MemLp f 2 μ) (hC : 0 ≤ C)
    (h : ∫ x, f x ^ 2 ∂μ ≤ C ^ 2) : n2 μ f ≤ C := by
  rw [← n2_sq hf] at h
  exact le_of_sq_le_sq h hC |> fun h => h

private lemma n2_const [IsFiniteMeasure μ] (c : ℝ) : n2 μ (fun _ => c) = |c| * √(μ.real univ) := by
  have h : MemLp (fun _ : α => c) 2 μ := memLp_const c
  have h2 := n2_sq h
  rw [← sq_eq_sq₀ (n2_nonneg _) (by positivity), h2, mul_pow, Real.sq_sqrt (by positivity)]
  simp [mul_comm]

private lemma n2_le_of_abs_le [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, |f x| ≤ C) : n2 μ f ≤ C * √(μ.real univ) := by
  have := n2_le_of_ae (f := f) (memLp_const (μ := μ) (p := 2) C)
    (by simpa [abs_of_nonneg hC] using h)
  rwa [n2_const, abs_of_nonneg hC] at this

private lemma ae_eq_zero_of_n2 {f : α → ℝ} (hf : MemLp f 2 μ) (h : n2 μ f = 0) : f =ᵐ[μ] 0 := by
  have : eLpNorm f 2 μ = 0 := by rw [eLpNorm_eq_n2 hf, h, ENNReal.ofReal_zero]
  exact (eLpNorm_eq_zero_iff (by norm_num)).mp this

/-- Convergence in `L²`, with membership. -/
private structure L2Lim (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop where
  mem : ∀ k, MemLp (f k) 2 μ
  mem_lim : MemLp g 2 μ
  lim : Tendsto (fun k => n2 μ (fun x => f k x - g x)) atTop (𝓝 0)

private lemma L2Lim.of_eLpNorm {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ)
    (hg : MemLp g 2 μ) (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    L2Lim μ f g :=
  ⟨hf, hg, (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h⟩

private lemma L2Lim.eLpNorm {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0) := by
  have := ENNReal.tendsto_ofReal h.lim
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun k => ?_
  exact (eLpNorm_eq_n2 ((h.mem k).sub h.mem_lim)).symm

private lemma L2Lim.toLp {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => (h.mem k).toLp (f k)) atTop (𝓝 (h.mem_lim.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h.lim.congr fun k => ?_
  rw [← MemLp.toLp_sub, ← n2_eq_norm]; rfl

private lemma L2Lim.const {g : α → ℝ} (hg : MemLp g 2 μ) : L2Lim μ (fun _ => g) g :=
  ⟨fun _ => hg, hg, by simp [n2_zero]⟩

private lemma L2Lim.integral_mul {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g)
    (h' : L2Lim μ f' g') :
    Tendsto (fun k => ∫ x, f k x * f' k x ∂μ) atTop (𝓝 (∫ x, g x * g' x ∂μ)) := by
  rw [integral_mul_eq_inner h.mem_lim h'.mem_lim]
  refine (h.toLp.inner h'.toLp).congr fun k => ?_
  exact (integral_mul_eq_inner (h.mem k) (h'.mem k)).symm

private lemma L2Lim.n2 {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    Tendsto (fun k => n2 μ (f k)) atTop (𝓝 (n2 μ g)) := by
  rw [n2_eq_norm h.mem_lim]
  exact h.toLp.norm.congr fun k => (n2_eq_norm _).symm

private lemma L2Lim.add {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g) (h' : L2Lim μ f' g') :
    L2Lim μ (fun k x => f k x + f' k x) (fun x => g x + g' x) := by
  refine ⟨fun k => (h.mem k).add (h'.mem k), h.mem_lim.add h'.mem_lim, ?_⟩
  have := h.lim.add h'.lim
  rw [add_zero] at this
  refine squeeze_zero (fun k => n2_nonneg _) (fun k => ?_) this
  refine le_trans (le_of_eq ?_) (n2_add_le ((h.mem k).sub h.mem_lim) ((h'.mem k).sub h'.mem_lim))
  congr 1; ext x; ring

private lemma L2Lim.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → α → ℝ} {g : ι → α → ℝ}
    (h : ∀ i ∈ s, L2Lim μ (f i) (g i)) :
    L2Lim μ (fun k x => ∑ i ∈ s, f i k x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L2Lim.const (MemLp.zero' (p := 2) (μ := μ) (ε := ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma L2Lim.congr {f f' : ℕ → α → ℝ} {g g' : α → ℝ} (h : L2Lim μ f g)
    (hf : ∀ k, f k =ᵐ[μ] f' k) (hg : g =ᵐ[μ] g') : L2Lim μ f' g' := by
  refine ⟨fun k => (h.mem k).ae_eq (hf k), h.mem_lim.ae_eq hg, h.lim.congr fun k => n2_congr ?_⟩
  filter_upwards [hf k, hg] with x h1 h2
  rw [h1, h2]

private lemma L2Lim.comp {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : L2Lim μ (fun k => f (φ k)) g :=
  ⟨fun _ => h.mem _, h.mem_lim, h.lim.comp hφ⟩

private lemma L2Lim.exists_ae {f : ℕ → α → ℝ} {g : α → ℝ} (h : L2Lim μ f g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h.eLpNorm).exists_seq_tendsto_ae

/-- simultaneous a.e. convergent subsequence for finitely many sequences -/
private lemma L2Lim.exists_ae_fin {ι : Type*} [Finite ι] {f : ι → ℕ → α → ℝ} {g : ι → α → ℝ}
    (h : ∀ i, L2Lim μ (f i) (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun k => f i (φ k) x) atTop (𝓝 (g i x)) := by
  classical
  have key : ∀ s : Set ι, s.Finite → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s, Tendsto (fun k => f i (φ k) x) atTop (𝓝 (g i x)) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨φ, hφ, h1⟩ := ih
      obtain ⟨ψ, hψ, h2⟩ := ((h a).comp hφ.tendsto_atTop).exists_ae
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      filter_upwards [h1, h2] with x h1 h2
      intro i hi
      rcases hi with rfl | hi
      · exact h2
      · exact (h1 i hi).comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, h⟩ := key univ finite_univ
  exact ⟨φ, hφ, by simpa using h⟩

/-- dominated convergence in `L²` -/
private lemma L2Lim.of_dominated {f : ℕ → α → ℝ} {g B : α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hB : MemLp B 2 μ) (hb : ∀ k, ∀ᵐ x ∂μ, |f k x| ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x))) : L2Lim μ f g := by
  have hg : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop hf hl
  have hgB : ∀ᵐ x ∂μ, |g x| ≤ B x := by
    filter_upwards [ae_all_iff.mpr hb, hl] with x h1 h2
    exact le_of_tendsto h2.abs (Eventually.of_forall h1)
  have hfm : ∀ k, MemLp (f k) 2 μ := fun k => hB.mono (hf k) (by
    filter_upwards [hb k] with x hx
    simpa using hx.trans (le_abs_self _))
  have hgm : MemLp g 2 μ := hB.mono hg (by
    filter_upwards [hgB] with x hx
    simpa using hx.trans (le_abs_self _))
  refine ⟨hfm, hgm, ?_⟩
  have hsq : Tendsto (fun k => ∫ x, (f k x - g x) ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B x) ^ 2)
      (fun k => ((hf k).sub hg).pow 2) (hB.const_mul 2).integrable_sq ?_ ?_
    · intro k
      filter_upwards [hb k, hgB] with x h1 h2
      rw [Real.norm_eq_abs, abs_pow]
      have := abs_sub (f k x) (g x)
      gcongr
      linarith
    · filter_upwards [hl] with x hx
      simpa using (hx.sub_const (g x)).pow 2
  rw [integral_zero] at hsq
  have := hsq.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun k => ?_
  have := n2_sq ((hfm k).sub hgm)
  simp only [Pi.sub_apply] at this
  rw [← this, Real.sqrt_sq (n2_nonneg _)]
  rfl

/-- product of a boundedly a.e. convergent sequence with an `L²`-convergent one -/
private lemma L2Lim.mul_bdd {a f : ℕ → α → ℝ} {b g : α → ℝ} {C : ℝ}
    (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hC : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ C) (hl : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 (b x)))
    (h : L2Lim μ f g) :
    L2Lim μ (fun k x => a k x * f k x) (fun x => b x * g x) := by
  have h1 : L2Lim μ (fun k x => a k x * g x) (fun x => b x * g x) := by
    refine L2Lim.of_dominated (B := fun x => C * |g x|)
      (fun k => (ha k).mul h.mem_lim.aestronglyMeasurable)
      (h.mem_lim.abs.const_mul C) (fun k => ?_) ?_
    · filter_upwards [hC k] with x hx
      rw [abs_mul]; gcongr
    · filter_upwards [hl] with x hx
      exact hx.mul_const _
  have hC' : ∀ k, ∀ᵐ x ∂μ, |a k x| ≤ |C| := fun k =>
    (hC k).mono fun x hx => hx.trans (le_abs_self C)
  have h2 : L2Lim μ (fun k x => a k x * (f k x - g x)) (fun _ => 0) := by
    refine ⟨fun k => memLp_mul_bdd (ha k) (hC k) ((h.mem k).sub h.mem_lim), MemLp.zero', ?_⟩
    have := h.lim.const_mul |C|
    rw [mul_zero] at this
    refine squeeze_zero (fun k => n2_nonneg _) (fun k => ?_) this
    simp only [sub_zero]
    exact n2_mul_le (abs_nonneg C) (hC' k) ((h.mem k).sub h.mem_lim)
  refine (h1.add h2).congr (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp; ring
  · simp

end L2

end L2

/-! #### Test functions and weak derivatives

`C¹` functions with compact support, the class `H1` of `H¹(Ω)` functions with a chosen weak
gradient, and the class `Approx` of `H¹(Ω)`-limits of test functions. -/

section Smooth

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open ContinuousLinearMap (lsmul)
variable {d : ℕ}

/-- Lebesgue measure on the domain. -/
private noncomputable abbrev om (D : C2Domain d) : Measure (E d) := volume.restrict D.carrier

private instance om_finite (D : C2Domain d) : IsFiniteMeasure (volume.restrict D.carrier) :=
  ⟨by simpa using D.isBounded.measure_lt_top (μ := volume)⟩

/-- `C¹` functions with compact support contained in `W`. -/
private structure C1c (W : Set (E d)) (η : E d → ℝ) : Prop where
  smooth : ContDiff ℝ 1 η
  compact : HasCompactSupport η
  supp : tsupport η ⊆ W

private lemma C1c.of_test {W : Set (E d)} {η : E d → ℝ} (h : IsTestFunctionOn W η) : C1c W η :=
  ⟨h.1.of_le (by simp), h.2.1, h.2.2⟩

private lemma pd_cont {η : E d → ℝ} (h : ContDiff ℝ 1 η) (i : Fin d) : Continuous
    (partialDeriv i η) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma pd_mul {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin d)
    (x : E d) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.mul
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x _ = _
  rw [h]
  simp [partialDeriv]; ring

private lemma pd_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} (hf : ∀ j ∈ s, ContDiff ℝ 1 (f j))
    (i : Fin d) (x : E d) :
    partialDeriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv i (f j) x := by
  have h := (HasFDerivAt.fun_sum (u := s) fun j hj =>
    ((hf j hj).differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [partialDeriv, h]
  simp [partialDeriv]

private lemma C1c.mul_left {W : Set (E d)} {a η : E d → ℝ} (ha : ContDiff ℝ 1 a) (h : C1c W η) :
    C1c W (fun x => a x * η x) :=
  ⟨ha.mul h.smooth, h.compact.mul_left, (tsupport_mul_subset_right).trans h.supp⟩

private lemma C1c.pd_compact {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) :
    HasCompactSupport (partialDeriv i η) :=
  h.compact.fderiv_apply (𝕜 := ℝ) _

private lemma pd_support {η : E d → ℝ} (i : Fin d) : tsupport (partialDeriv i η) ⊆ tsupport η :=
  tsupport_fderiv_apply_subset ℝ _

private lemma pd_eq_zero {η : E d → ℝ} (i : Fin d) {x : E d} (hx : x ∉ tsupport η) :
    partialDeriv i η x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (pd_support i h)

private lemma C1c.memLp {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp η 2 μ :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

private lemma C1c.memLp_pd {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d)
    (μ : Measure (E d))
    [IsFiniteMeasureOnCompacts μ] : MemLp (partialDeriv i η) 2 μ :=
  (pd_cont h.smooth i).memLp_of_hasCompactSupport (h.pd_compact i)

/-- A continuous function is in `L²` of the bounded domain. -/
private lemma cont_memLp (D : C2Domain d) {f : E d → ℝ} (hf : Continuous f) : MemLp f 2 (om D) := by
  obtain ⟨C, hC⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      hC x (subset_closure hx))).mono_exponent le_top

private lemma cont_bdd (D : C2Domain d) {f : E d → ℝ} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂om D, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := D.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|, abs_nonneg _, (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (hC x (subset_closure hx)).trans (le_abs_self C)⟩

/-- convolution with a normed smooth bump -/
private noncomputable def mol (B : ContDiffBump (0 : E d)) (f : E d → ℝ) : E d → ℝ :=
  B.normed volume ⋆[lsmul ℝ ℝ] f

/-- Smooth approximation of `C¹_c` functions in `C¹` norm, with controlled support. -/
private lemma C1c.exists_smooth {W : Set (E d)} (hW : IsOpen W) {ψ : E d → ℝ} (h : C1c W ψ) :
    ∃ η : ℕ → E d → ℝ, (∀ k, IsTestFunctionOn W (η k)) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, |η k x - ψ x| ≤ ε ∧
        ∀ i, |partialDeriv i (η k) x - partialDeriv i ψ x| ≤ ε := by
  obtain ⟨δ, hδ, hδW⟩ := h.compact.isCompact.exists_cthickening_subset_open hW h.supp
  let B (k : ℕ) : ContDiffBump (0 : E d) :=
    ⟨δ / (2 * (k + 2)), δ / (k + 2), by positivity, by
      apply div_lt_div_of_pos_left hδ (by positivity)
      have : (0 : ℝ) < k + 2 := by positivity
      linarith⟩
  have hBδ (k : ℕ) : (B k).rOut ≤ δ := by
    change δ / (k + 2) ≤ δ
    apply div_le_self hδ.le
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hB0 : Tendsto (fun k => (B k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hloc : LocallyIntegrable ψ volume := h.smooth.continuous.locallyIntegrable
  have hpd (k : ℕ) (i : Fin d) (x : E d) :
      partialDeriv i (mol (B k) ψ) x = mol (B k) (partialDeriv i ψ) x := by
    have hl : LocallyIntegrable ((B k).normed volume) volume :=
      (B k).continuous_normed.locallyIntegrable
    have := (h.compact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl h.smooth x).fderiv
    rw [partialDeriv, mol, this,
      convolution_precompR_apply _ hl (h.compact.fderiv ℝ) (h.smooth.continuous_fderiv one_ne_zero)]
    rfl
  have key : ∀ g : E d → ℝ, Continuous g → HasCompactSupport g → ∀ ε > 0,
      ∀ᶠ k in atTop, ∀ x, |mol (B k) g x - g x| ≤ ε := by
    intro g hg hgc ε hε
    obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.mp
      (hgc.uniformContinuous_of_continuous hg) ε hε
    filter_upwards [hB0.eventually (Iio_mem_nhds hr)] with k hk x
    have := dist_convolution_le (μ := volume) (g := g) (x₀ := x) (z₀ := g x)
      hε.le (by rw [(B k).support_normed_eq]) (B k).nonneg_normed (B k).integral_normed
      hg.aestronglyMeasurable
      (fun y hy => (hr' ((Metric.mem_ball.mp hy).trans hk)).le)
    simpa [mol, Real.dist_eq] using this
  refine ⟨fun k => mol (B k) ψ, fun k => ⟨?_, ?_, ?_⟩, fun ε hε => ?_⟩
  · exact (B k).hasCompactSupport_normed.contDiff_convolution_left _ (B k).contDiff_normed hloc
  · exact (B k).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) h.compact
  · refine (closure_minimal ?_ Metric.isClosed_cthickening).trans hδW
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    rw [(B k).support_normed_eq] at ha
    refine Metric.mem_cthickening_of_dist_le _ b _ _ (subset_closure hb) ?_
    have := (mem_ball_zero_iff.mp ha).le
    simpa [dist_eq_norm] using this.trans (hBδ k)
  · have h1 := key ψ h.smooth.continuous h.compact ε hε
    have h2 := eventually_all.mpr fun i => key _ (pd_cont h.smooth i) (h.pd_compact i) ε hε
    filter_upwards [h1, h2] with k h1 h2 x
    exact ⟨h1 x, fun i => by rw [hpd]; exact h2 i x⟩

/-- uniform convergence gives `L²` convergence on finite measure spaces -/
private lemma L2Lim.of_unif {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x, |f k x - g x| ≤ ε) : L2Lim μ f g := by
  refine ⟨hf, hg, ?_⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  set m := √(μ.real univ)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ε / (2 * (m + 1))) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (n2_nonneg _)]
  have := n2_le_of_abs_le (μ := μ) (C := ε / (2 * (m + 1))) (f := fun x => f k x - g x)
    (by positivity) (.of_forall fun x => hN k hk.le x)
  refine this.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- An `H¹(Ω)` function with its weak gradient. -/
private structure H1 (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop where
  mem : MemLp u 2 (om D)
  memD : ∀ i, MemLp (Du i) 2 (om D)
  weak : ∀ i, IsWeakPartialDerivOn D.carrier i u (Du i)

/-- `H¹(Ω)`-limits of `C¹_c(W)` functions. -/
private def Approx (D : C2Domain d) (W : Set (E d)) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop :=
  ∃ η : ℕ → E d → ℝ, (∀ k, C1c W (η k)) ∧ L2Lim (om D) η u ∧
    ∀ i, L2Lim (om D) (fun k => partialDeriv i (η k)) (Du i)

variable {D : C2Domain d}

/-- integration against functions supported in the domain -/
private lemma setIntegral_eq_of_supp {f : E d → ℝ} (h : ∀ x ∉ D.carrier, f x = 0) :
    ∫ x in D.carrier, f x = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h

private lemma C1c.eq_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) {x : E d} (hx : x ∉ W) :
    η x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.supp h')

private lemma C1c.pd_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) {x : E d}
    (hx : x ∉ W) :
    partialDeriv i η x = 0 :=
  pd_eq_zero i fun h' => hx (h.supp h')

private lemma integral_pd_zero {W : Set (E d)} {η : E d → ℝ} (h : C1c W η) (i : Fin d) :
    ∫ x, partialDeriv i η x = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := fun _ => (1 : ℝ)) (g := η) (v := EuclideanSpace.single i 1) (by simp)
    (by
      simp only [one_mul]
      exact (pd_cont h.smooth i).integrable_of_hasCompactSupport (h.pd_compact i))
    (by simpa using h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
    (fun _ _ => differentiableAt_const _) (fun x _ => h.smooth.differentiable one_ne_zero x)
  simpa [partialDeriv] using this

/-- `∫_Ω ∂ᵢ η = 0` for `η ∈ C¹_c(Ω)`. -/
private lemma integral_pd_zero_dom {η : E d → ℝ} (h : C1c D.carrier η) (i : Fin d) :
    ∫ x in D.carrier, partialDeriv i η x = 0 := by
  rw [setIntegral_eq_of_supp fun x hx => h.pd_zero i hx, integral_pd_zero h]

/-- smooth functions are in `H¹(Ω)`. -/
private lemma H1.of_smooth {η : E d → ℝ} (h : ContDiff ℝ 1 η) :
    H1 D η (fun i => partialDeriv i η) := by
  refine ⟨cont_memLp D h.continuous, fun i => cont_memLp D (pd_cont h i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  have h1 := integral_pd_zero_dom (hψ'.mul_left h) i
  simp only [pd_mul h hψ'.smooth] at h1
  rw [integral_add, add_comm] at h1
  · linarith
  · exact (cont_memLp D (pd_cont h i)).integrable_mul (hψ'.memLp _)
  · exact (cont_memLp D h.continuous).integrable_mul (hψ'.memLp_pd i _)

/-- weak derivatives can be tested with `C¹_c(Ω)` -/
private lemma H1.test {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {ψ : E d → ℝ}
    (hψ : C1c D.carrier ψ) (i : Fin d) :
    ∫ x in D.carrier, u x * partialDeriv i ψ x = -∫ x in D.carrier, Du i x * ψ x := by
  obtain ⟨η, hη, hlim⟩ := hψ.exists_smooth D.isOpen
  have h1 : L2Lim (om D) η ψ := L2Lim.of_unif (fun k => (C1c.of_test (hη k)).memLp _)
    (hψ.memLp _) fun ε hε => (hlim ε hε).mono fun k hk x => (hk x).1
  have h2 : L2Lim (om D) (fun k => partialDeriv i (η k)) (partialDeriv i ψ) :=
    L2Lim.of_unif (fun k => (C1c.of_test (hη k)).memLp_pd i _)
      (hψ.memLp_pd i _) fun ε hε => (hlim ε hε).mono fun k hk x => (hk x).2 i
  refine tendsto_nhds_unique ((L2Lim.const h.mem).integral_mul h2) ?_
  refine ((L2Lim.const (h.memD i)).integral_mul h1).neg.congr fun k => ?_
  exact (h.weak i _ (hη k)).symm

private lemma H1.of_lim {u : ℕ → E d → ℝ} {Du : ℕ → Fin d → E d → ℝ} {v : E d → ℝ}
    {Dv : Fin d → E d → ℝ} (h : ∀ k, H1 D (u k) (Du k)) (h0 : L2Lim (om D) u v)
    (h1 : ∀ i, L2Lim (om D) (fun k => Du k i) (Dv i)) : H1 D v Dv := by
  refine ⟨h0.mem_lim, fun i => (h1 i).mem_lim, fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  refine tendsto_nhds_unique (h0.integral_mul (L2Lim.const (hψ'.memLp_pd i _))) ?_
  refine ((h1 i).integral_mul (L2Lim.const (hψ'.memLp _))).neg.congr fun k => ?_
  exact ((h k).weak i _ hψ).symm

private lemma H1.congr {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h0 : u =ᵐ[om D] v)
    (h1 : ∀ i, Du i =ᵐ[om D] Dv i) : H1 D v Dv := by
  refine ⟨h.mem.ae_eq h0, fun i => (h.memD i).ae_eq (h1 i), fun i ψ hψ => ?_⟩
  have e0 : ∫ x in D.carrier, v x * partialDeriv i ψ x =
      ∫ x in D.carrier, u x * partialDeriv i ψ x :=
    integral_congr_ae (h0.mono fun x hx => by simp only [hx])
  have e1 : ∫ x in D.carrier, Dv i x * ψ x = ∫ x in D.carrier, Du i x * ψ x :=
    integral_congr_ae ((h1 i).mono fun x hx => by simp only [hx])
  rw [e0, e1, h.weak i ψ hψ]

private lemma H1.add {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D v Dv) :
    H1 D (fun x => u x + v x) (fun i x => Du i x + Dv i x) := by
  refine ⟨h.mem.add h'.mem, fun i => (h.memD i).add (h'.memD i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  simp only [add_mul]
  rw [integral_add (imul h.mem (hψ'.memLp_pd i _))
    (imul h'.mem (hψ'.memLp_pd i _)), integral_add
    (imul (h.memD i) (hψ'.memLp _)) (imul (h'.memD i) (hψ'.memLp _)),
    h.weak i ψ hψ, h'.weak i ψ hψ]
  ring

private lemma H1.const_mul {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) (c : ℝ) :
    H1 D (fun x => c * u x) (fun i x => c * Du i x) := by
  refine ⟨h.mem.const_mul c, fun i => (h.memD i).const_mul c, fun i ψ hψ => ?_⟩
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, h.weak i ψ hψ, mul_neg]

private lemma H1.neg {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) :
    H1 D (fun x => -u x) (fun i x => -Du i x) := by
  simpa using h.const_mul (-1)

private lemma H1.sub {u v : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D v Dv) :
    H1 D (fun x => u x - v x) (fun i x => Du i x - Dv i x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- `L²(Ω)`-orthogonality to all test functions gives zero -/
private lemma ae_zero_of_test {f : E d → ℝ} (hf : LocallyIntegrableOn f D.carrier)
    (h : ∀ ψ, IsTestFunctionOn D.carrier ψ → ∫ x in D.carrier, f x * ψ x = 0) :
    f =ᵐ[om D] 0 := by
  rw [Filter.EventuallyEq, om, ae_restrict_iff' D.isOpen.measurableSet]
  refine D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun g hg hgc hgs => ?_
  have := h g ⟨hg, hgc, hgs⟩
  rw [setIntegral_eq_of_supp fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hgs h'), mul_zero]] at this
  simpa [mul_comm] using this

private lemma ae_eq_of_test {f g : E d → ℝ} (hf : MemLp f 2 (om D)) (hg : MemLp g 2 (om D))
    (h : ∀ ψ, IsTestFunctionOn D.carrier ψ →
      ∫ x in D.carrier, f x * ψ x = ∫ x in D.carrier, g x * ψ x) : f =ᵐ[om D] g := by
  have hi : LocallyIntegrableOn (fun x => f x - g x) D.carrier :=
    (show IntegrableOn (fun x => f x - g x) D.carrier from isub2 hf hg).locallyIntegrableOn
  have := ae_zero_of_test hi fun ψ hψ => by
    have hψ' := (C1c.of_test hψ).memLp (om D)
    simp only [sub_mul]
    rw [integral_sub (imul hf hψ') (imul hg hψ'), h ψ hψ, sub_self]
  filter_upwards [this] with x hx
  exact sub_eq_zero.mp hx

private lemma H1.unique {u : E d → ℝ} {Du Dv : Fin d → E d → ℝ} (h : H1 D u Du) (h' : H1 D u Dv)
    (i : Fin d) : Du i =ᵐ[om D] Dv i := by
  refine ae_eq_of_test (h.memD i) (h'.memD i) fun ψ hψ => ?_
  have h1 := h.weak i ψ hψ
  have h2 := h'.weak i ψ hψ
  linarith

/-- product with a `C¹` function -/
private lemma H1.mul_C1 {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {a : E d → ℝ}
    (ha : ContDiff ℝ 1 a) :
    H1 D (fun x => a x * u x) (fun i x => partialDeriv i a x * u x + a x * Du i x) := by
  obtain ⟨C, _, hC⟩ := cont_bdd D ha.continuous
  have hdu (i : Fin d) : MemLp (fun x => partialDeriv i a x * u x) 2 (om D) := by
    obtain ⟨C', _, hC'⟩ := cont_bdd D (pd_cont ha i)
    exact memLp_mul_bdd (pd_cont ha i).aestronglyMeasurable hC' h.mem
  have hdv (i : Fin d) : MemLp (fun x => a x * Du i x) 2 (om D) :=
    memLp_mul_bdd ha.continuous.aestronglyMeasurable hC (h.memD i)
  refine ⟨memLp_mul_bdd ha.continuous.aestronglyMeasurable hC h.mem,
    fun i => (hdu i).add (hdv i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  have h1 := h.test (hψ'.mul_left ha) i
  simp only [pd_mul ha hψ'.smooth, mul_add] at h1
  have i1 := imul (hdu i) (hψ'.memLp (om D))
  have i2 := imul (memLp_mul_bdd ha.continuous.aestronglyMeasurable hC h.mem)
    (hψ'.memLp_pd i (om D))
  rw [integral_add (i1.congr (.of_forall fun x => by ring))
    (i2.congr (.of_forall fun x => by ring))] at h1
  simp only [add_mul]
  rw [integral_add i1 (imul (hdv i) (hψ'.memLp _))]
  have e1 : ∫ x in D.carrier, u x * (partialDeriv i a x * ψ x) =
      ∫ x in D.carrier, partialDeriv i a x * u x * ψ x := by congr 1; ext x; ring
  have e2 : ∫ x in D.carrier, u x * (a x * partialDeriv i ψ x) =
      ∫ x in D.carrier, a x * u x * partialDeriv i ψ x := by congr 1; ext x; ring
  have e3 : ∫ x in D.carrier, Du i x * (a x * ψ x) =
      ∫ x in D.carrier, a x * Du i x * ψ x := by congr 1; ext x; ring
  linarith

end Smooth

/-! #### `C²` domains are Lipschitz domains -/

section Lipschitz

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open MathlibExt.Analysis.PDE.CylinderSobolev
open WantedExt.Analysis.SobolevEmbeddingContinuousWanted (sobolev_embedding_continuous)

variable {d : ℕ}

/-- If `F` decreases along `ν` up to a small cone error on a ball, then `{F < 0}` lies above a
Lipschitz graph there. The graph function is an explicit supremum over `{0 ≤ F}`. -/
private lemma lipdom_graph {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : V → ℝ}
    {x₀ ν : V} {r m : ℝ} (hν : ‖ν‖ = 1) (hm : 0 < m) (hr : 0 < r) (h0 : 0 ≤ F x₀)
    (hF : ∀ z ∈ ball x₀ r, ∀ y ∈ ball x₀ r, F z - F y + m * ⟪z - y, ν⟫ ≤ m / 4 * ‖z - y‖) :
    ∃ K : ℝ≥0, ∃ γ : V → ℝ, LipschitzWith K γ ∧ (∀ (y : V) (c : ℝ), γ (y + c • ν) = γ y) ∧
      ∀ y ∈ ball x₀ r, (F y < 0 ↔ γ y < ⟪y, ν⟫) := by
  let q (w : V) : V := w - ⟪w, ν⟫ • ν
  have hq (w : V) : ‖q w‖ ≤ 2 * ‖w‖ := by
    have h1 := norm_sub_le w (⟪w, ν⟫ • ν)
    have h2 := abs_real_inner_le_norm w ν
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs] at h1
    rw [hν, mul_one] at h2
    change ‖w - ⟪w, ν⟫ • ν‖ ≤ _
    linarith
  let Z := {z : V // z ∈ ball x₀ r ∧ 0 ≤ F z}
  have : Nonempty Z := ⟨⟨x₀, mem_ball_self hr, h0⟩⟩
  let γ (y : V) : ℝ := ⨆ z : Z, (⟪z.1, ν⟫ - ‖q (y - z.1)‖)
  have hb (y : V) : BddAbove (range fun z : Z => ⟪z.1, ν⟫ - ‖q (y - z.1)‖) := by
    refine ⟨‖x₀‖ + r, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 := real_inner_le_norm z.1 ν
    have h2 := norm_le_norm_add_norm_sub' z.1 x₀
    have h3 := mem_ball_iff_norm.mp z.2.1
    rw [hν, mul_one] at h1
    have h4 := norm_nonneg (q (y - z.1))
    dsimp only
    linarith
  refine ⟨2, γ, LipschitzWith.of_le_add_mul 2 fun y y' => ?_, fun y c => ?_, fun y hy => ?_⟩
  · refine ciSup_le fun z => ?_
    have h1 := le_ciSup (hb y') z
    have h2 : q (y' - z.1) = q (y - z.1) + q (y' - y) := by
      simp only [q, inner_sub_left, sub_smul]; abel
    have h3 := norm_add_le (q (y - z.1)) (q (y' - y))
    have h4 := hq (y' - y)
    rw [← h2] at h3
    rw [dist_comm, dist_eq_norm]
    change _ ≤ γ y' at h1
    push_cast
    linarith
  · have (z : Z) : q (y + c • ν - z.1) = q (y - z.1) := by
      simp only [q, inner_sub_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        hν, sub_smul, add_smul]
      simp only [conj_trivial, one_pow, mul_one]
      abel
    simp only [γ, this]
  · constructor
    · intro hy0
      have key : γ y ≤ ⟪y, ν⟫ + 4 / 5 * (F y / m) := by
        refine ciSup_le fun z => ?_
        have h1 := hF z.1 z.2.1 y hy
        have h2 : ‖z.1 - y‖ ≤ ‖q (y - z.1)‖ + |⟪z.1 - y, ν⟫| := by
          have := norm_add_le (-q (y - z.1)) (⟪z.1 - y, ν⟫ • ν)
          rw [norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs] at this
          refine le_trans (le_of_eq ?_) this
          congr 1
          simp only [q, inner_sub_left, sub_smul]; abel
        have h3 := z.2.2
        have h4 := norm_nonneg (q (y - z.1))
        have h5 : m * (F y / m) = F y := by field_simp
        have h6 : ⟪z.1, ν⟫ = ⟪y, ν⟫ + ⟪z.1 - y, ν⟫ := by rw [inner_sub_left]; ring
        rw [h6]
        generalize ⟪z.1 - y, ν⟫ = t at *
        generalize ‖q (y - z.1)‖ = p at *
        have h7 : m * t ≤ m * ((p + |t|) / 4 + F y / m) := by nlinarith
        have h8 := le_of_mul_le_mul_left h7 hm
        have h9 : F y / m < 0 := div_neg_of_neg_of_pos hy0 hm
        rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h8 <;> linarith
      have : F y / m < 0 := div_neg_of_neg_of_pos hy0 hm
      linarith
    · intro hy0
      by_contra hc
      have := le_ciSup (hb y) ⟨y, hy, not_lt.mp hc⟩
      simp only [q, sub_self, inner_zero_left, zero_smul, norm_zero, sub_zero] at this
      exact absurd hy0 (not_lt.mpr this)

/-- **`C²` domains are bounded Lipschitz domains.** -/
private lemma isBoundedLipschitzDomain_of_C2 (D : C2Domain d) :
    IsBoundedLipschitzDomain D.carrier := by
  refine ⟨D.isOpen, D.isBounded, fun x₀ hx₀ => ?_⟩
  have h0 : D.ρ x₀ = 0 := by
    rw [D.carrier_eq] at hx₀
    exact frontier_lt_subset_eq D.contDiff_ρ.continuous continuous_const hx₀
  set g : E d := (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ D.ρ x₀) with hg
  have hgL (w : E d) : fderiv ℝ D.ρ x₀ w = ⟪w, g⟫ := by
    rw [real_inner_comm, hg, InnerProductSpace.toDual_symm_apply]
  have hm : 0 < ‖g‖ := by
    rw [hg, LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr (D.fderiv_ne_zero x₀ h0)
  have hs := (D.contDiff_ρ.contDiffAt (x := x₀)).hasStrictFDerivAt_fderiv two_ne_zero
  have hε := hs.isLittleO.def (show 0 < ‖g‖ / 4 by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hε
  set ν : E d := -(‖g‖⁻¹ • g) with hν'
  have hν : ‖ν‖ = 1 := by
    rw [hν', norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm.ne']
  have hνi (w : E d) : ‖g‖ * ⟪w, ν⟫ = -⟪w, g⟫ := by
    rw [hν', inner_neg_right, inner_smul_right]
    field_simp
  obtain ⟨K, γ, h1, h2, h3⟩ := lipdom_graph (F := D.ρ) hν hm hr h0.ge fun z hz y hy => by
    have := hball (z, y) (by rw [← ball_prod_same]; exact ⟨hz, hy⟩)
    rw [hgL] at this
    rw [hνi]
    exact (le_of_eq (by ring)).trans ((Real.le_norm_self _).trans this)
  refine ⟨r, hr, ν, hν, K, γ, h1, h2, ?_⟩
  ext y
  rw [D.carrier_eq]
  exact ⟨fun h => ⟨h.2, (h3 y h.2).mp h.1⟩, fun h => ⟨(h3 y h.1).mpr h.2, h.1⟩⟩

/-- `L²(Ω)` functions are locally integrable on `Ω`. -/
private lemma memLp_locInt {D : C2Domain d} {f : E d → ℝ} (h : MemLp f 2 (om D)) :
    LocallyIntegrableOn f D.carrier :=
  (show IntegrableOn f D.carrier volume from h.integrable (by norm_num)).locallyIntegrableOn

end Lipschitz

/-! #### Density of smooth functions

Mollification in inward directions and a partition of unity show that smooth functions with
compact support in `ℝᵈ` are dense in `H¹(Ω)`. -/

section Density

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal ContDiff Convolution Manifold
open ContinuousLinearMap (lsmul)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.PDE.WeakMollification
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d}

/-- the first order mixed derivative along one coordinate -/
private lemma mixed_single (i : Fin d) (φ : E d → ℝ) :
    mixedDeriv (Pi.single i 1 : Fin d → ℕ) φ = partialDeriv i φ := by
  have key : ∀ l : List (Fin d), l.Nodup →
      multiWord (Pi.single i 1 : Fin d → ℕ) l = if i ∈ l then [i] else [] := by
    intro l hl
    induction l with
    | nil => simp [multiWord]
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      have h := ih hl.2
      simp only [multiWord, List.flatMap_cons, List.mem_cons] at h ⊢
      rw [h]
      by_cases hj : j = i
      · subst hj; simp [hl.1]
      · simp [hj, Ne.symm hj]
  rw [← word_mixed, key _ (List.nodup_finRange d), ite_eq_left (List.mem_finRange i)]
  rfl

/-- multiplication of an `L²(Ω)`-convergent sequence by a continuous function -/
private lemma L2Lim.mul_C {f : ℕ → E d → ℝ} {g c : E d → ℝ} (hc : Continuous c)
    (h : L2Lim (om D) f g) :
    L2Lim (om D) (fun n x => c x * f n x) fun x => c x * g x := by
  obtain ⟨C, -, hC⟩ := cont_bdd D hc
  exact L2Lim.mul_bdd (fun _ => hc.aestronglyMeasurable) (fun _ => hC)
    (.of_forall fun _ => tendsto_const_nhds) h

/-- **Density**: `H¹(Ω)` functions are limits of smooth compactly supported functions. -/
private lemma H1.approx {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) : Approx D univ u Du :=
    by
  classical
  obtain ⟨I, r, a, δ, hcov, hI⟩ := finite_cone_cover (isBoundedLipschitzDomain_of_C2 D)
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E d) isClosed_closure
    (fun b : I => ball (b : E d) (r b)) (fun _ => isOpen_ball) (by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩)
  have hχs (b) : ContDiff ℝ 1 (χ b) := (χ b).contMDiff.contDiff.of_le (by simp)
  have hχc (b) : HasCompactSupport (χ b) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hχ b).trans ball_subset_closedBall)
  have hχ1 : ∀ x ∈ D.carrier, ∑ b, χ b x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]; exact χ.sum_eq_one (subset_closure hx)
  choose ψ p1 p2 p3 p4 p5 using fun b : I => unit_mass_in_ball (a b) (hI b b.2).2.1
  let e (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
  have he (n) := (scale_sequence.1 n)
  have hK (b n) := inward_kernel_properties (p1 b) (p2 b) (p3 b) (p4 b) (he n).1
  have hm {f : E d → ℝ} (hf : MemLp f 2 (om D)) : MemLp (D.carrier.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).mpr hf
  let S (b : I) (f : E d → ℝ) (n : ℕ) : E d → ℝ :=
    D.carrier.indicator f ⋆[lsmul ℝ ℝ] inward_kernel (ψ b) (e n)
  have hS (b n) {f : E d → ℝ} (hf : MemLp f 2 (om D)) : ContDiff ℝ 1 (S b f n) :=
    ((hK b n).2.1.contDiff_convolution_right _ ((hm hf).locallyIntegrable (by norm_num))
      (hK b n).1).of_le (by simp)
  have hSl (b) {f : E d → ℝ} (hf : MemLp f 2 (om D)) : L2Lim (om D) (S b f) f := by
    refine L2Lim.of_eLpNorm (fun n => cont_memLp D (hS b n hf).continuous) hf ?_
    have h1 := (smooth_tendsto (by norm_num) (by norm_num) (hm hf) (p1 b) (p2 b) (p3 b) (p4 b)
      (p5 b)).comp scale_sequence.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _
      Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    simp only [Pi.sub_apply, indicator_of_mem hx]; rfl
  have hSd (b : I) (n) (i : Fin d) {x : E d} (hx : x ∈ D.carrier) (hxb : x ∈ ball (b : E d) (r b)) :
      partialDeriv i (S b u n) x = S b (Du i) n x := by
    have hw : IsWeakDerivOn D.carrier (Pi.single i 1) u (Du i) := by
      refine ⟨memLp_locInt h.mem, memLp_locInt (h.memD i), fun φ hφ => ?_⟩
      rw [mixed_single, Finset.sum_pi_single' i 1, ite_eq_left (Finset.mem_univ i), pow_one,
        neg_one_mul]
      exact h.weak i φ hφ
    rw [← mixed_single]
    exact smooth_weak_mollification D.isOpen (by norm_num) h.mem hw (hK b n).1 (hK b n).2.1 x
      (inward_kernel_supported (he n).1 (fun w hw =>
        (hI b b.2).2.2 x ⟨subset_closure hx, hxb⟩ w hw _
        ⟨(he n).1, (he n).2.trans (by norm_num)⟩) (p5 b))
  refine ⟨fun n x => ∑ b, χ b x * S b u n x, fun n => ⟨ContDiff.sum fun b _ =>
    (hχs b).mul (hS b n h.mem), ?_, subset_univ _⟩, ?_, fun i => ?_⟩
  · have : (fun x => ∑ b, χ b x * S b u n x) = ∑ b, fun x => χ b x * S b u n x := by
      ext x; simp
    change HasCompactSupport fun x => ∑ b, χ b x * S b u n x
    rw [this]
    refine Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun b _ => (hχc b).mul_right
  · refine (L2Lim.sum Finset.univ fun b _ => L2Lim.mul_C (hχs b).continuous (hSl b h.mem)).congr
      (fun _ => .rfl) ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [← Finset.sum_mul, hχ1 x hx, one_mul]
  · refine (L2Lim.sum Finset.univ fun b _ => (L2Lim.mul_C (pd_cont (hχs b) i) (hSl b h.mem)).add
      (L2Lim.mul_C (hχs b).continuous (hSl b (h.memD i)))).congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      rw [pd_sum _ fun b _ => (hχs b).mul (hS b n h.mem)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pd_mul (hχs b) (hS b n h.mem)]
      by_cases hxb : x ∈ tsupport (χ b)
      · rw [hSd b n i hx (hχ b hxb)]
      · rw [image_eq_zero_of_notMem_tsupport hxb, zero_mul, zero_mul]
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have h0 : ∑ b, partialDeriv i (χ b) x = 0 := by
        rw [← pd_sum _ fun b _ => hχs b]
        have : (fun y => ∑ b, χ b y) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [D.isOpen.mem_nhds hx] with y hy using hχ1 y hy
        rw [partialDeriv, this.fderiv_eq]; simp
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, hχ1 x hx]; ring

end Density

/-! #### Chain and product rules

The chain rule for `C¹` functions with bounded derivative, and the product rule for a bounded
factor. -/

section Chain

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d}

private lemma contDiff_pi_comp {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {η : Fin m → E d → ℝ} (hη : ∀ k, ContDiff ℝ 1 (η k)) : ContDiff ℝ 1 fun x => G fun k => η k x :=
  hG.comp (contDiff_pi.mpr hη)

private lemma pd_comp {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    {η : Fin m → E d → ℝ} (hη : ∀ k, ContDiff ℝ 1 (η k)) (i : Fin d) (x : E d) :
    partialDeriv i (fun x => G fun k => η k x) x =
      ∑ k, fderiv ℝ G (fun k => η k x) (Pi.single k 1) * partialDeriv i (η k) x := by
  have h1 : HasFDerivAt (fun x => fun k => η k x)
      (ContinuousLinearMap.pi fun k => fderiv ℝ (η k) x) x :=
    hasFDerivAt_pi.mpr fun k => ((hη k).differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((hG.differentiable one_ne_zero (fun k => η k x)).hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (G ∘ fun x => fun k => η k x) x _ = _
  rw [h2]
  set v : Fin m → ℝ := fun k => partialDeriv i (η k) x with hv
  change fderiv ℝ G (fun k => η k x) v = _
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (v k) : Fin m → ℝ) = v k • Pi.single k 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_single_le {m : ℕ} {G : (Fin m → ℝ) → ℝ} {C : ℝ} (hC : ∀ p, ‖fderiv ℝ G p‖ ≤ C)
    (p : Fin m → ℝ) (k : Fin m) : |fderiv ℝ G p (Pi.single k 1)| ≤ C := by
  have := (fderiv ℝ G p).le_opNorm (Pi.single k 1)
  rw [Pi.norm_single, norm_one, mul_one] at this
  exact this.trans (hC p)

/-- chain rule in `H¹(Ω)` for a `C¹` function with bounded derivative -/
private lemma H1.chain {m : ℕ} {G : (Fin m → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) {C : ℝ}
    (hC : ∀ p, ‖fderiv ℝ G p‖ ≤ C) {u : Fin m → E d → ℝ} {Du : Fin m → Fin d → E d → ℝ}
    (h : ∀ k, H1 D (u k) (Du k)) :
    H1 D (fun x => G fun k => u k x)
      (fun i x => ∑ k, fderiv ℝ G (fun k => u k x) (Pi.single k 1) * Du k i x) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  choose η hη h0 h1 using fun k => (h k).approx
  obtain ⟨φ, hφ, hae⟩ := L2Lim.exists_ae_fin h0
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hsm (n : ℕ) : ContDiff ℝ 1 fun x => G fun k => η k (φ n) x :=
    contDiff_pi_comp hG fun k => (hη k _).smooth
  refine H1.of_lim (u := fun n x => G fun k => η k (φ n) x)
    (Du := fun n i x => ∑ k, fderiv ℝ G (fun k => η k (φ n) x) (Pi.single k 1) *
      partialDeriv i (η k (φ n)) x) (fun n => ?_) ?_ fun i => ?_
  · refine (H1.of_smooth (hsm n)).congr .rfl fun i => .of_forall fun x => ?_
    exact pd_comp hG (fun k => (hη k _).smooth) i x
  · have hum : AEStronglyMeasurable (fun x => fun k => u k x) (om D) :=
      (AEMeasurable.of_eval fun k =>
        (h k).mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hlip : ∀ p q, |G p - G q| ≤ C * ‖p - q‖ := fun p q => by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := G) (C := C)
        (fun x _ => hG.differentiable one_ne_zero x) (fun x _ => hC x) convex_univ
        (mem_univ q) (mem_univ p)
      simpa using this
    have hsum : MemLp (fun x => |G 0| + ∑ k, C * |u k x|) 2 (om D) :=
      (memLp_const _).add (memLp_finsetSum _ fun k _ => (h k).mem.abs.const_mul C)
    have hle : ∀ p : Fin m → ℝ, ‖p‖ ≤ ∑ k, |p k| := fun p => by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)).mpr fun k => ?_
      exact Finset.single_le_sum (f := fun k => |p k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have hGu : MemLp (fun x => G fun k => u k x) 2 (om D) := by
      refine hsum.mono (hG.continuous.comp_aestronglyMeasurable hum) (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have := hlip (fun k => u k x) 0
      rw [sub_zero] at this
      have h3 := mul_le_mul_of_nonneg_left (hle fun k => u k x) hC0
      rw [Finset.mul_sum] at h3
      have h4 := abs_sub_abs_le_abs_sub (G fun k => u k x) (G 0)
      linarith
    refine ⟨fun n => cont_memLp D (hsm n).continuous, hGu, ?_⟩
    have hs := (tendsto_finsetSum Finset.univ fun k _ =>
      (((h0 k).comp hφ.tendsto_atTop).lim.const_mul C))
    simp only [mul_zero, Finset.sum_const_zero] at hs
    refine squeeze_zero (fun n => n2_nonneg _) (fun n => ?_) hs
    have hm (k : Fin m) : MemLp (fun x => C * |η k (φ n) x - u k x|) 2 (om D) :=
      (((h0 k).mem _).sub (h0 k).mem_lim).abs.const_mul C
    refine (n2_le_of_ae (memLp_finsetSum Finset.univ fun k _ => hm k)
      (.of_forall fun x => ?_)).trans ((n2_sum_le _ fun k _ => hm k).trans
        (Finset.sum_le_sum fun k _ => ?_))
    · refine le_trans ((hlip _ _).trans (mul_le_mul_of_nonneg_left (hle _) hC0)) ?_
      rw [Finset.mul_sum]
      exact le_abs_self _
    · rw [n2_const_mul, abs_of_nonneg hC0]
      refine mul_le_mul_of_nonneg_left (n2_le_of_ae (((h0 k).mem _).sub (h0 k).mem_lim)
        (.of_forall fun x => ?_)) hC0
      simp
  · refine L2Lim.sum _ fun k _ => ?_
    refine L2Lim.mul_bdd (C := C) (fun n => ?_) (fun n => .of_forall fun x =>
      fderiv_single_le hC _ _) ?_ ((h1 k i).comp hφ.tendsto_atTop)
    · exact ((hcont.comp (continuous_pi fun k => (hη k _).smooth.continuous)).clm_apply
        continuous_const).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      exact ((hcont.clm_apply continuous_const).tendsto _).comp (tendsto_pi_nhds.mpr hx)

/-- Product rule: `b` bounded in `H¹`, `e` in `H¹`, with `e ∇b ∈ L²`. -/
private lemma H1.mul_bdd {b e : E d → ℝ} {Db De : Fin d → E d → ℝ} (hb : H1 D b Db) (he : H1 D e De)
    {M : ℝ} (hM : ∀ᵐ x ∂om D, |b x| ≤ M) (hL : ∀ i, MemLp (fun x => Db i x * e x) 2 (om D)) :
    H1 D (fun x => b x * e x) (fun i x => Db i x * e x + b x * De i x) := by
  have hbe : MemLp (fun x => b x * e x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM he.mem
  have hbD (i : Fin d) : MemLp (fun x => b x * De i x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (he.memD i)
  refine ⟨hbe, fun i => (hL i).add (hbD i), fun i ψ hψ => ?_⟩
  have hψ' := C1c.of_test hψ
  obtain ⟨η, hη, h0, h1⟩ := he.approx
  obtain ⟨Cψ, hCψ⟩ := hψ'.compact.exists_bound_of_continuous hψ'.smooth.continuous
  obtain ⟨Cp, hCp⟩ := (hψ'.pd_compact i).exists_bound_of_continuous (pd_cont hψ'.smooth i)
  -- test the equation of `b` with `η k * ψ`
  have key (k : ℕ) : (∫ x in D.carrier, b x * (partialDeriv i (η k) x * ψ x)) +
      (∫ x in D.carrier, b x * (η k x * partialDeriv i ψ x)) =
      -∫ x in D.carrier, Db i x * (η k x * ψ x) := by
    have := hb.test (hψ'.mul_left (hη k).smooth) i
    simp only [pd_mul (hη k).smooth hψ'.smooth, mul_add] at this
    rw [← this, integral_add]
    · exact imul hb.mem (cont_memLp D ((pd_cont (hη k).smooth i).mul hψ'.smooth.continuous))
    · exact imul hb.mem (cont_memLp D ((hη k).smooth.continuous.mul (pd_cont hψ'.smooth i)))
  have hψb : MemLp (fun x => b x * ψ x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (hψ'.memLp _)
  have hpb : MemLp (fun x => b x * partialDeriv i ψ x) 2 (om D) :=
    memLp_mul_bdd hb.mem.aestronglyMeasurable hM (hψ'.memLp_pd i _)
  have hDb : MemLp (fun x => ψ x * Db i x) 2 (om D) :=
    memLp_mul_bdd hψ'.smooth.continuous.aestronglyMeasurable (.of_forall fun x => hCψ x) (hb.memD i)
  have l1 := (L2Lim.const hψb).integral_mul (h1 i)
  have l2 := (L2Lim.const hpb).integral_mul h0
  have l3 := (L2Lim.const hDb).integral_mul h0
  have := tendsto_nhds_unique ((l1.add l2).congr fun k => by
    rw [show (∫ x, b x * ψ x * partialDeriv i (η k) x ∂om D) =
      ∫ x in D.carrier, b x * (partialDeriv i (η k) x * ψ x) by congr 1; ext x; ring,
      show (∫ x, b x * partialDeriv i ψ x * η k x ∂om D) =
      ∫ x in D.carrier, b x * (η k x * partialDeriv i ψ x) by congr 1; ext x; ring, key k,
      show (∫ x in D.carrier, Db i x * (η k x * ψ x)) =
      ∫ x, ψ x * Db i x * η k x ∂om D by congr 1; ext x; ring]) l3.neg
  simp only [add_mul]
  rw [integral_add (imul (hL i) (hψ'.memLp _)) (imul (hbD i) (hψ'.memLp _))]
  have e1 : ∫ x, b x * ψ x * De i x ∂om D = ∫ x in D.carrier, b x * De i x * ψ x := by
    congr 1; ext x; ring
  have e2 : ∫ x, b x * partialDeriv i ψ x * e x ∂om D =
      ∫ x in D.carrier, b x * e x * partialDeriv i ψ x := by congr 1; ext x; ring
  have e3 : ∫ x, ψ x * Db i x * e x ∂om D = ∫ x in D.carrier, Db i x * e x * ψ x := by
    congr 1; ext x; ring
  linarith

end Chain

end Sob

end

/-! ### Boundary layers -/

section

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Sob

/-! #### Boundary layers

The integral over `Ω` of the divergence of `F X` is the limit of integrals over the layers `{-2
/ n < ρ < -1 / n}`. -/

section Layer

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d}

/-- `θ = 1` on `(-∞,-2]`, `θ = 0` on `[-1,∞)`, decreasing. -/
private noncomputable def θ (s : ℝ) : ℝ := Real.smoothTransition (-1 - s)

private lemma θ_smooth : ContDiff ℝ 1 θ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma θ_one {s : ℝ} (h : s ≤ -2) : θ s = 1 := Real.smoothTransition.one_of_one_le
    (by linarith)
private lemma θ_zero {s : ℝ} (h : -1 ≤ s) : θ s = 0 := Real.smoothTransition.zero_of_nonpos
    (by linarith)
private lemma θ_nonneg (s : ℝ) : 0 ≤ θ s := Real.smoothTransition.nonneg _
private lemma θ_le_one (s : ℝ) : θ s ≤ 1 := Real.smoothTransition.le_one _

private lemma θ_anti : Antitone θ := fun a b h => Real.smoothTransition.monotone (by linarith)

private lemma θ'_nonpos (s : ℝ) : deriv θ s ≤ 0 := θ_anti.deriv_nonpos

private lemma θ'_eq_zero_of_lt {s : ℝ} (h : s < -2) : deriv θ s = 0 := by
  have : θ =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with r hr
    exact θ_one (le_of_lt hr)
  rw [this.deriv_eq]; simp

private lemma θ'_eq_zero_of_gt {s : ℝ} (h : -1 < s) : deriv θ s = 0 := by
  have : θ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with r hr
    exact θ_zero (le_of_lt hr)
  rw [this.deriv_eq]; simp

private lemma θ'_bound : ∃ C, 0 ≤ C ∧ ∀ s, |deriv θ s| ≤ C := by
  have hc : HasCompactSupport (deriv θ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := -1)) fun s hs => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    exact hs.elim θ'_eq_zero_of_lt θ'_eq_zero_of_gt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous (θ_smooth.continuous_deriv le_rfl)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private lemma rho_C1 (D : C2Domain d) : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le (by norm_num)

/-- interior cutoff `ζ_n(x) = θ (n ρ(x))` -/
private noncomputable def ζ (D : C2Domain d) (n : ℕ) (x : E d) : ℝ := θ (n * D.ρ x)

/-- layer density `L_n = - n θ'(n ρ)` -/
private noncomputable def lay (D : C2Domain d) (n : ℕ) (x : E d) : ℝ := -(n * deriv θ (n * D.ρ x))

private lemma lay_nonneg (n : ℕ) (x : E d) : 0 ≤ lay D n x := by
  have := θ'_nonpos (n * D.ρ x)
  rw [lay, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

private lemma lay_cont (D : C2Domain d) (n : ℕ) : Continuous (lay D n) :=
  (continuous_const.mul ((θ_smooth.continuous_deriv le_rfl).comp
    (continuous_const.mul (rho_C1 D).continuous))).neg

private lemma ζ_smooth (D : C2Domain d) (n : ℕ) : ContDiff ℝ 1 (ζ D n) :=
  θ_smooth.comp (contDiff_const.mul (rho_C1 D))

private lemma ζ_pd (D : C2Domain d) (n : ℕ) (i : Fin d) (x : E d) :
    partialDeriv i (ζ D n) x = -(lay D n x * partialDeriv i D.ρ x) := by
  have h1 : HasFDerivAt (fun x => (n : ℝ) * D.ρ x) ((n : ℝ) • fderiv ℝ D.ρ x) x :=
    ((rho_C1 D).differentiable one_ne_zero x).hasFDerivAt.const_mul _
  have h2 := ((θ_smooth.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x h1).fderiv
  change fderiv ℝ (θ ∘ fun x => (n : ℝ) * D.ρ x) x _ = _
  rw [h2]
  simp [lay, partialDeriv]; ring

/-- `ζ_n` is supported in the domain. -/
private lemma ζ_c1c (D : C2Domain d) (n : ℕ) {η : E d → ℝ} (h : ContDiff ℝ 1 η) :
    C1c D.carrier (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) := by
  have hK : IsCompact {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} :=
    D.isBounded.isCompact_closure.inter_right
      (isClosed_le (continuous_const.mul (rho_C1 D).continuous) continuous_const)
  have hKs : {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} ⊆ D.carrier := by
    rintro x ⟨-, hx⟩
    rw [D.carrier_eq]
    change D.ρ x < 0
    by_contra! h
    have : 0 ≤ (n + 1 : ℝ) * D.ρ x := by positivity
    linarith
  have hsub : Function.support (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) ⊆
      {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1} := by
    intro x hx
    rw [Function.mem_support] at hx
    have h1 : x ∈ D.carrier := by
      by_contra h
      exact hx (by simp [h])
    refine ⟨subset_closure h1, ?_⟩
    by_contra! h2
    apply hx
    rw [ζ, θ_zero (by push_cast; exact h2.le)]; simp
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK hsub,
    (closure_minimal hsub hK.isClosed).trans hKs⟩
  -- smoothness: near a point of the domain the indicator is `1`; elsewhere the function vanishes
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ D.carrier
  · have : (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
        fun x => ζ D (n + 1) x * η x := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      simp [hy]
    exact (((ζ_smooth D (n + 1)).mul h).contDiffAt).congr_of_eventuallyEq this
  · have hx' : x ∈ {x | x ∈ closure D.carrier ∧ (n + 1 : ℝ) * D.ρ x ≤ -1}ᶜ := fun h => hx (hKs h)
    have : (fun x => ζ D (n + 1) x * η x * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
        fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      by_contra h
      exact hy (hsub h)
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- divergence of `F X` -/
private noncomputable def divF (X : Fin d → E d → ℝ) (F : E d → ℝ) (x : E d) : ℝ :=
  ∑ i, (partialDeriv i F x * X i x + F x * partialDeriv i (X i) x)

/-- `X · ∇ρ` -/
private noncomputable def dotρ (D : C2Domain d) (X : Fin d → E d → ℝ) (x : E d) : ℝ :=
  ∑ i, X i x * partialDeriv i D.ρ x

private lemma divF_cont {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (divF X F) :=
  continuous_finsetSum _ fun i _ => ((pd_cont hF i).mul (hX i).continuous).add
    (hF.continuous.mul (pd_cont (hX i) i))

private lemma dotρ_cont (D : C2Domain d) {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) :
    Continuous (dotρ D X) :=
  continuous_finsetSum _ fun i _ => (hX i).continuous.mul (pd_cont (rho_C1 D) i)

/-- **Divergence as a boundary-layer limit.** -/
private lemma layer_limit {X : Fin d → E d → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i)) {F : E d → ℝ}
    (hF : ContDiff ℝ 1 F) :
    Tendsto (fun n : ℕ => ∫ x in D.carrier, lay D (n + 1) x * dotρ D X x * F x) atTop
      (𝓝 (∫ x in D.carrier, divF X F x)) := by
  have hd := divF_cont hX hF
  -- the identity for every `n`
  have key (n : ℕ) : ∫ x in D.carrier, lay D (n + 1) x * dotρ D X x * F x =
      ∫ x in D.carrier, ζ D (n + 1) x * divF X F x := by
    have hz (i : Fin d) := integral_pd_zero_dom (ζ_c1c D n (hF.mul (hX i))) i
    have hz' (i : Fin d) : ∫ x in D.carrier, (partialDeriv i (ζ D (n + 1)) x * (F x * X i x) +
        ζ D (n + 1) x * (partialDeriv i F x * X i x + F x * partialDeriv i (X i) x)) = 0 := by
      rw [← hz i]
      refine setIntegral_congr_fun D.isOpen.measurableSet fun x hx => ?_
      have : (fun x => ζ D (n + 1) x * (F x * X i x) * D.carrier.indicator (fun _ => 1) x) =ᶠ[𝓝 x]
          fun x => ζ D (n + 1) x * (F x * X i x) := by
        filter_upwards [D.isOpen.mem_nhds hx] with y hy
        simp [hy]
      rw [show partialDeriv i (fun x => ζ D (n + 1) x * (F x * X i x) *
        D.carrier.indicator (fun _ => 1) x) x = partialDeriv i
        (fun x => ζ D (n + 1) x * (F x * X i x)) x from by rw [partialDeriv, this.fderiv_eq]; rfl]
      rw [pd_mul (ζ_smooth D _) (hF.mul (hX i)), pd_mul hF (hX i)]
    have hs := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hz' i
    rw [← integral_finsetSum] at hs
    · have : ∫ x in D.carrier, (ζ D (n + 1) x * divF X F x - lay D (n + 1) x * dotρ D X x * F x) =
          0 := by
        rw [← hs]
        congr 1; ext x
        rw [divF, dotρ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ζ_pd]; ring
      rw [integral_sub] at this
      · linarith
      · exact (cont_memLp D ((ζ_smooth D _).continuous.mul hd)).integrable (by norm_num)
      · exact (cont_memLp D (((lay_cont D _).mul (dotρ_cont D hX)).mul hF.continuous)).integrable
          (by norm_num)
    · intro i _
      exact (cont_memLp D (((pd_cont (ζ_smooth D _) i).mul
        (hF.continuous.mul (hX i).continuous)).add ((ζ_smooth D _).continuous.mul
          (((pd_cont hF i).mul (hX i).continuous).add
          (hF.continuous.mul (pd_cont (hX i) i)))))).integrable (by norm_num)
  simp_rw [key]
  refine tendsto_integral_of_dominated_convergence (fun x => |divF X F x|)
    (fun n => ((ζ_smooth D _).continuous.mul hd).aestronglyMeasurable)
    ((cont_memLp D hd.abs).integrable (by norm_num)) (fun n => .of_forall fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [ζ, abs_of_nonneg (θ_nonneg _)]
    exact θ_le_one _
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    have h1 : ∀ᶠ n : ℕ in atTop, ζ D (n + 1) x = 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / -D.ρ x))]
        with n hn
      apply θ_one
      rw [div_le_iff₀ (by linarith)] at hn
      push_cast
      nlinarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with n hn
    rw [hn, one_mul]

end Layer

/-! #### Linear maps in coordinates -/

section Coordinates

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d}

/-- A linear map on `E d` applied to a vector, in coordinates. -/
private lemma tf_apply_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E d →L[ℝ] F)
    (v : E d) : L v = ∑ k, v k • L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  simp

/-- `|v k| ≤ ‖v‖`. -/
private lemma tf_abs_coord_le (v : E d) (k : Fin d) : |v k| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v k

end Coordinates

end Sob

end

/-! ### Functions on the cylinder -/

section

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl

namespace Sob

/-! #### Space-time functions

The product measure on the cylinder and the slices of space-time functions. -/

section SpaceTime

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- Lebesgue measure on `(0,T)` -/
private noncomputable abbrev tm (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

/-- the measure of the cylinder as a product -/
private noncomputable abbrev Qm (D : C2Domain d) (T : ℝ) : Measure (ℝ × E d) := (tm T).prod (om D)

private instance tm_finite (T : ℝ) : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩

/-- slices of a measurable function -/
private lemma slice_aesm {F : ℝ → E d → ℝ}
    (hF : AEStronglyMeasurable (Function.uncurry F) (Qm D T)) :
    ∀ᵐ t ∂tm T, AEStronglyMeasurable (F t) (om D) := hF.prodMk_left

private lemma ae_slice {p : ℝ × E d → Prop} (h : ∀ᵐ y ∂Qm D T, p y) :
    ∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, p (t, x) := Measure.ae_ae_of_ae_prod h

/-- slices of an `L²(Q)` function are in `L²(Ω)` -/
private lemma slice_memLp {F : ℝ → E d → ℝ} (hF : MemLp (Function.uncurry F) 2 (Qm D T)) :
    ∀ᵐ t ∂tm T, MemLp (F t) 2 (om D) := by
  filter_upwards [slice_aesm hF.aestronglyMeasurable, hF.integrable_sq.prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq h1).mpr h2

private lemma n2_sq_int {F : ℝ → E d → ℝ} (hF : MemLp (Function.uncurry F) 2 (Qm D T)) :
    n2 (Qm D T) (Function.uncurry F) ^ 2 = ∫ t in Ioo 0 T, n2 (om D) (F t) ^ 2 := by
  rw [n2_sq hF, integral_prod _ hF.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [n2_sq ht]; rfl

private lemma n2_sq_integrable {F : ℝ → E d → ℝ} (hF : MemLp (Function.uncurry F) 2 (Qm D T)) :
    Integrable (fun t => n2 (om D) (F t) ^ 2) (tm T) := by
  refine hF.integrable_sq.integral_prod_left.congr ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [n2_sq ht]; rfl

/-- the slice norm is an `L²(0,T)` function -/
private lemma n2_slice_memLp {F : ℝ → E d → ℝ} (hF : MemLp (Function.uncurry F) 2 (Qm D T)) :
    MemLp (fun t => n2 (om D) (F t)) 2 (tm T) := by
  have h := n2_sq_integrable hF
  have h1 : AEStronglyMeasurable (fun t => n2 (om D) (F t)) (tm T) := by
    refine (h.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).congr (.of_forall ?_)
    intro t
    exact Real.sqrt_sq (n2_nonneg _)
  exact (memLp_two_iff_integrable_sq h1).mpr h

private lemma integrable_slice_mul {F G : ℝ → E d → ℝ} (hF : MemLp (Function.uncurry F) 2 (Qm D T))
    (hG : MemLp (Function.uncurry G) 2 (Qm D T)) :
    Integrable (fun t => ∫ x in D.carrier, F t x * G t x) (tm T) :=
  (imul hF hG).integral_prod_left

/-- a function of `x` alone, as a space-time function -/
private lemma memLp_snd {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    MemLp (Function.uncurry fun (_ : ℝ) x => f x) 2 (Qm D T) := by
  have h1 : AEStronglyMeasurable (Function.uncurry fun (_ : ℝ) x => f x) (Qm D T) :=
    hf.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq h1).mpr ?_
  exact (hf.integrable_sq).comp_snd (tm T)

end SpaceTime

/-! #### Grönwall's inequality almost everywhere -/

section Gronwall

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.LactateDamageControl
variable {d : ℕ} {D : C2Domain d} {T : ℝ}

/-- Grönwall's inequality in integral form, almost everywhere. -/
private lemma gronwall_ae {y : ℝ → ℝ} {a b : ℝ} (hy : Integrable y (tm T))
    (hy0 : ∀ᵐ t ∂tm T, 0 ≤ y t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ᵐ t ∂tm T, y t ≤ a + b * ∫ s in Ioc 0 t, y s) :
    ∀ᵐ t ∂tm T, y t ≤ a * Real.exp (b * T) := by
  classical
  -- `u` is `y` on the good times and `0` elsewhere
  let S : Set ℝ := {t | 0 ≤ y t ∧ y t ≤ a + b * ∫ s in Ioc 0 t, y s}
  let u : ℝ → ℝ := S.indicator y
  have hS : ∀ᵐ t ∂tm T, t ∈ S := hy0.and h
  have hu0 : ∀ t, 0 ≤ u t := indicator_nonneg fun t ht => ht.1
  have huy : u =ᵐ[volume.restrict (Icc 0 T)] y := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hS] with t ht
    exact indicator_of_mem ht y
  have hyI : IntegrableOn y (Icc 0 T) := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hy
  have hint : ∀ t ∈ Icc 0 T, ∫ s in Ioc 0 t, y s = ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) huy.symm)
  have hle := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := u) (a := a) hb
    (Integrable.congr hyI huy.symm) (fun t _ => hu0 t) fun t ht => by
      by_cases hs : t ∈ S
      · rw [← hint t ht]
        exact (indicator_of_mem hs y).trans_le hs.2
      · have : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
          intervalIntegral.integral_nonneg ht.1 fun s _ => hu0 s
        exact (indicator_of_notMem hs y).trans_le (by positivity)
  filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t ht htT
  have h1 := hle t (Ioo_subset_Icc_self htT)
  rw [show u t = y t from indicator_of_mem ht y] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha)
  exact mul_le_mul_of_nonneg_left htT.2.le hb

end Gronwall

end Sob

end

/-! ### The Sobolev norm -/

section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

namespace Sob

variable {d : ℕ}

/-- the sum of the `L²(Ω)` norms of a function and of its gradient -/
private noncomputable def nH (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : ℝ :=
  n2 (om D) u + ∑ i, n2 (om D) (Du i)

end Sob

end

/-! ### Bounds by the Sobolev norm -/

section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

namespace Sob

variable {d : ℕ}

/-- `nH` is nonnegative -/
private lemma nH_nonneg (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : 0 ≤ nH D u Du :=
  add_nonneg (n2_nonneg _) (Finset.sum_nonneg fun _ _ => n2_nonneg _)

/-- the partial derivatives of the defining function are `C¹` -/
private lemma grho_C1 (D : C2Domain d) (i : Fin d) : ContDiff ℝ 1 (partialDeriv i D.ρ) :=
  (D.contDiff_ρ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

end Sob

end

/-! ### The embedding `H¹(Ω) ⊂ L⁶(Ω)` -/

section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

namespace Sob

variable {d : ℕ}

namespace S1

/-- the operator norm of the derivative is at most the sum of the partial derivatives -/
private lemma fderiv_le (η : E d → ℝ) (x : E d) : ‖fderiv ℝ η x‖ ≤ ∑ i, |partialDeriv i η x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
    fun v => ?_
  rw [tf_apply_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (tf_abs_coord_le v i) (abs_nonneg _)

/-- the size of `∇ρ` is controlled by `|∇ρ|² + |ρ|` -/
private lemma grho_le (D : C2Domain d) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D.carrier, ∑ i, |partialDeriv i D.ρ x| ≤
    C * (dotρ D (fun i => partialDeriv i D.ρ) x + |D.ρ x|) := by
  have hK := D.isBounded.isCompact_closure
  have hc : Continuous fun x => dotρ D (fun i => partialDeriv i D.ρ) x + |D.ρ x| :=
    (dotρ_cont D (grho_C1 D)).add (rho_C1 D).continuous.abs
  have hM : Continuous fun x => ∑ i, |partialDeriv i D.ρ x| :=
    continuous_finsetSum _ fun i _ => (grho_C1 D i).continuous.abs
  have hne : (closure D.carrier).Nonempty := D.isConnected.nonempty.closure
  obtain ⟨y, hy, hym⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨z, hz, hzm⟩ := hK.exists_isMaxOn hne hM.continuousOn
  have hdot (x : E d) : 0 ≤ dotρ D (fun i => partialDeriv i D.ρ) x :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hpos : 0 < dotρ D (fun i => partialDeriv i D.ρ) y + |D.ρ y| := by
    by_contra h
    have h1 := hdot y
    have h2 := abs_nonneg (D.ρ y)
    have h3 : D.ρ y = 0 := abs_eq_zero.mp (by linarith)
    have h4 : ∑ i, partialDeriv i D.ρ y * partialDeriv i D.ρ y = 0 := by
      change dotρ D (fun i => partialDeriv i D.ρ) y = 0
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h4
    refine D.fderiv_ne_zero y h3 (ContinuousLinearMap.ext fun v => ?_)
    rw [tf_apply_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : partialDeriv i D.ρ y = 0 := mul_self_eq_zero.mp (h4 i hi)
    rw [partialDeriv] at this
    rw [this, smul_zero]
  have hz0 : 0 ≤ ∑ i, |partialDeriv i D.ρ z| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨(∑ i, |partialDeriv i D.ρ z|) / (dotρ D (fun i => partialDeriv i D.ρ) y + |D.ρ y|),
    div_nonneg hz0 hpos.le, fun x hx => ?_⟩
  have h1 := isMinOn_iff.mp hym x (subset_closure hx)
  have h2 := isMaxOn_iff.mp hzm x (subset_closure hx)
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  exact mul_le_mul h2 h1 hpos.le hz0

/-- the layer density is of order `1 / |ρ|` -/
private lemma lay_rho : ∃ B, 0 ≤ B ∧ ∀ (D : C2Domain d) (n : ℕ), ∀ x ∈ D.carrier,
    lay D n x * |D.ρ x| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := θ'_bound
  refine ⟨C * 2, by positivity, fun D n x hx => ?_⟩
  have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
  have h1 : lay D n x * |D.ρ x| = -deriv θ (n * D.ρ x) * |n * D.ρ x| := by
    rw [lay, abs_mul, Nat.abs_cast]; ring
  rw [h1]
  by_cases hs : n * D.ρ x < -2
  · rw [θ'_eq_zero_of_lt hs, neg_zero, zero_mul]; positivity
  · have h2 : n * D.ρ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hρ.le
    refine mul_le_mul ((neg_le_abs _).trans (hC _)) ?_ (abs_nonneg _) hC0
    rw [abs_le]; constructor <;> linarith [not_lt.mp hs]

/-- the gradient of the cut-off function `ζ_n v` in `L¹` -/
private lemma cut_le (D : C2Domain d) : ∃ C, 0 ≤ C ∧ ∀ v : E d → ℝ, ContDiff ℝ 1 v → (∀ x, 0 ≤ v x)
    →
    ∀ n : ℕ, eLpNorm (fderiv ℝ fun x => ζ D (n + 1) x * v x *
      D.carrier.indicator (fun _ => 1) x) 1 volume ≤ ENNReal.ofReal
        (C * (∫ x in D.carrier, lay D (n + 1) x * dotρ D (fun i => partialDeriv i D.ρ) x * v x) +
          (C * (∫ x in D.carrier, v x) + ∫ x in D.carrier, ∑ i, |partialDeriv i v x|)) := by
  obtain ⟨A, hA0, hA⟩ := grho_le D
  obtain ⟨B, hB0, hB⟩ := lay_rho (d := d)
  refine ⟨A * (B + 1), by positivity, fun v hv hv0 n => ?_⟩
  set w : E d → ℝ := fun x => ζ D (n + 1) x * v x * D.carrier.indicator (fun _ => 1) x with hw
  have hwc : C1c D.carrier w := ζ_c1c D n hv
  set q : E d → ℝ := dotρ D (fun i => partialDeriv i D.ρ) with hq
  have hqc : Continuous q := dotρ_cont D (grho_C1 D)
  have hq0 (x : E d) : 0 ≤ q x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hpt (x : E d) (hx : x ∈ D.carrier) : ∑ i, |partialDeriv i w x| ≤
      A * (B + 1) * (lay D (n + 1) x * q x * v x) + (A * (B + 1) * v x +
        ∑ i, |partialDeriv i v x|) := by
    have hloc : w =ᶠ[𝓝 x] fun x => ζ D (n + 1) x * v x := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      simp [hw, hy]
    have h1 (i : Fin d) : |partialDeriv i w x| ≤
        lay D (n + 1) x * v x * |partialDeriv i D.ρ x| + |partialDeriv i v x| := by
      have : partialDeriv i w x = partialDeriv i (fun x => ζ D (n + 1) x * v x) x := by
        rw [partialDeriv, partialDeriv, hloc.fderiv_eq]
      rw [this, pd_mul (ζ_smooth D _) hv, ζ_pd]
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (lay_nonneg _ _), abs_of_nonneg (hv0 x)]
        ring
      · rw [abs_mul, ζ, abs_of_nonneg (θ_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (θ_le_one _)
    have hl := lay_nonneg (D := D) (n + 1) x
    have h2 : lay D (n + 1) x * v x * ∑ i, |partialDeriv i D.ρ x| ≤
        A * (lay D (n + 1) x * q x * v x) + A * (B * v x) := by
      refine (mul_le_mul_of_nonneg_left (hA x hx) (mul_nonneg hl (hv0 x))).trans ?_
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB D (n + 1) x hx) (hv0 x))
        hA0
      calc _ = A * (lay D (n + 1) x * q x * v x) + A * (lay D (n + 1) x * |D.ρ x| * v x) := by ring
        _ ≤ _ := by linarith
    have h4 : 0 ≤ lay D (n + 1) x * q x * v x := mul_nonneg (mul_nonneg hl (hq0 x)) (hv0 x)
    have h5 : A * (lay D (n + 1) x * q x * v x) ≤
        A * (B + 1) * (lay D (n + 1) x * q x * v x) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA0 (by linarith)) h4
    have h6 : A * (B * v x) ≤ A * (B + 1) * v x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA0) (hv0 x)
    have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h7
    linarith
  have hic {f : E d → ℝ} (hf : Continuous f) : Integrable f (om D) :=
    (cont_memLp D hf).integrable (by norm_num)
  have hI1 := (hic (((lay_cont D (n + 1)).mul hqc).mul hv.continuous)).const_mul (A * (B + 1))
  have hI2 := (hic hv.continuous).const_mul (A * (B + 1))
  have hI3 : Integrable (fun x => ∑ i, |partialDeriv i v x|) (om D) :=
    hic (continuous_finsetSum _ fun i _ => (pd_cont hv i).abs)
  have hI0 : Integrable (fun x => ∑ i, |partialDeriv i w x|) :=
    integrable_finsetSum _ fun i _ => ((pd_cont hwc.smooth i).abs).integrable_of_hasCompactSupport
      ((hwc.pd_compact i).abs)
  rw [eLpNorm_one_eq_lintegral_eNorm
    (hwc.smooth.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  calc ∫⁻ x, ‖fderiv ℝ w x‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (∑ i, |partialDeriv i w x|) :=
        lintegral_mono fun x => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (fderiv_le w x)
    _ = ENNReal.ofReal (∫ x, ∑ i, |partialDeriv i w x|) :=
        (ofReal_integral_eq_lintegral_ofReal hI0
          (.of_forall fun x => Finset.sum_nonneg fun i _ => abs_nonneg _)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← setIntegral_eq_of_supp (D := D) fun x hx =>
          Finset.sum_eq_zero fun i _ => by rw [hwc.pd_zero i hx, abs_zero]]
        refine (setIntegral_mono_on hI0.integrableOn (hI1.add (hI2.add hI3))
          D.isOpen.measurableSet hpt).trans (le_of_eq ?_)
        rw [integral_add' hI1 (hI2.add hI3), integral_add' hI2 hI3, integral_const_mul,
          integral_const_mul]
        rfl

/-- the embedding `W^{1,1}(Ω) ⊂ L^{d/(d-1)}(Ω)` for nonnegative `C¹` functions -/
private lemma w11 (D : C2Domain d) {p : ℝ≥0} (hp : NNReal.HolderConjugate d p) : ∃ C, 0 ≤ C ∧
    ∀ v : E d → ℝ, ContDiff ℝ 1 v → (∀ x, 0 ≤ v x) → eLpNorm v p (om D) ≤
      ENNReal.ofReal (C * ∫ x in D.carrier, (v x + ∑ i, |partialDeriv i v x|)) := by
  obtain ⟨A, hA0, hA⟩ := cut_le D
  set N : Fin d → E d → ℝ := fun i => partialDeriv i D.ρ with hN
  have hN1 : ∀ i, ContDiff ℝ 1 (N i) := grho_C1 D
  obtain ⟨M, hM0, hM⟩ := cont_bdd D (f := fun x => ∑ i, (|N i x| + |partialDeriv i (N i) x|))
    (continuous_finsetSum _ fun i _ => (hN1 i).continuous.abs.add (pd_cont (hN1 i) i).abs)
  have hp' : NNReal.HolderConjugate (Module.finrank ℝ (E d)) p := by
    rwa [finrank_euclideanSpace_fin]
  set K : ℝ≥0 := eLpNormLESNormFDerivOneConst (volume : Measure (E d)) p with hK
  refine ⟨K * (A * M + A + 1), by positivity, fun v hv hv0 => ?_⟩
  set w : ℕ → E d → ℝ := fun n x => ζ D (n + 1) x * v x * D.carrier.indicator (fun _ => 1) x with hw
  have hwc (n : ℕ) : C1c D.carrier (w n) := ζ_c1c D n hv
  have hic {f : E d → ℝ} (hf : Continuous f) : Integrable f (om D) :=
    (cont_memLp D hf).integrable (by norm_num)
  have hS : Continuous fun x => ∑ i, |partialDeriv i v x| :=
    continuous_finsetSum _ fun i _ => (pd_cont hv i).abs
  have h1 (n : ℕ) : eLpNorm (w n) p (om D) ≤ K * ENNReal.ofReal
      (A * (∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * v x) +
        (A * (∫ x in D.carrier, v x) + ∫ x in D.carrier, ∑ i, |partialDeriv i v x|)) :=
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_le_eLpNorm_fderiv_one volume (hwc n).smooth (hwc n).compact hp')).trans
      (mul_le_mul_right (hA v hv hv0 n) _)
  have h2 : Tendsto (fun n : ℕ => (K : ℝ≥0∞) * ENNReal.ofReal
      (A * (∫ x in D.carrier, lay D (n + 1) x * dotρ D N x * v x) +
        (A * (∫ x in D.carrier, v x) + ∫ x in D.carrier, ∑ i, |partialDeriv i v x|))) atTop
      (𝓝 (K * ENNReal.ofReal (A * (∫ x in D.carrier, divF N v x) +
        (A * (∫ x in D.carrier, v x) + ∫ x in D.carrier, ∑ i, |partialDeriv i v x|)))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      (((layer_limit hN1 hv).const_mul A).add_const _)) (.inr ENNReal.coe_ne_top)
  have h3 : ∀ᵐ x ∂om D, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hρ : D.ρ x < 0 := by rw [D.carrier_eq] at hx; exact hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / -D.ρ x))]
      with n hn
    rw [div_le_iff₀ (by linarith)] at hn
    have : ζ D (n + 1) x = 1 := by
      apply θ_one
      push_cast
      nlinarith
    simp [hw, this, hx]
  have h4 : ∫ x in D.carrier, divF N v x ≤
      M * ∫ x in D.carrier, (v x + ∑ i, |partialDeriv i v x|) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hic (divF_cont hN1 hv)) ((hic (hv.continuous.add hS)).const_mul M) ?_
    filter_upwards [hM] with x hx
    have hx' := (le_abs_self _).trans hx
    have h5 (i : Fin d) : |N i x| + |partialDeriv i (N i) x| ≤ M :=
      (Finset.single_le_sum (f := fun i => |N i x| + |partialDeriv i (N i) x|)
        (fun j _ => by positivity) (Finset.mem_univ i)).trans hx'
    have h6 : ∑ i, partialDeriv i v x * N i x ≤ M * ∑ i, |partialDeriv i v x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [h5 i, abs_nonneg (partialDeriv i (N i) x)])
        (abs_nonneg _)
    have h7 : ∑ i, v x * partialDeriv i (N i) x ≤ M * v x := by
      rw [← Finset.mul_sum, mul_comm]
      refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun i _ => ?_) hx') (hv0 x)
      linarith [le_abs_self (partialDeriv i (N i) x), abs_nonneg (N i x)]
    rw [divF, Finset.sum_add_distrib]
    linarith
  have h8 : ∫ x in D.carrier, (v x + ∑ i, |partialDeriv i v x|) =
      (∫ x in D.carrier, v x) + ∫ x in D.carrier, ∑ i, |partialDeriv i v x| :=
    integral_add (hic hv.continuous) (hic hS)
  have h9 : 0 ≤ ∫ x in D.carrier, v x := integral_nonneg hv0
  have h10 : 0 ≤ ∫ x in D.carrier, ∑ i, |partialDeriv i v x| :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => abs_nonneg _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hwc n).smooth.continuous.aestronglyMeasurable)
    v hv.continuous.aestronglyMeasurable h3).trans ?_
  refine (liminf_le_liminf (.of_forall h1)).trans ?_
  rw [h2.liminf_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  have h11 := mul_le_mul_of_nonneg_left h4 hA0
  have h12 := mul_nonneg hA0 h10
  rw [h8] at h11 ⊢
  linarith

/-- the embedding `W^{1,1}(Ω) ⊂ L^{3/2}(Ω)` in dimensions two and three -/
private lemma w11' (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ v : E d → ℝ, ContDiff ℝ 1 v → (∀ x, 0 ≤ v x) → eLpNorm v ((3 / 2 : ℝ≥0) : ℝ≥0∞) (om D) ≤
      ENNReal.ofReal (C * ∫ x in D.carrier, (v x + ∑ i, |partialDeriv i v x|)) := by
  rcases hd with rfl | rfl
  · have hp : NNReal.HolderConjugate ((2 : ℕ) : ℝ≥0) 2 :=
      NNReal.holderConjugate_iff.mpr ⟨by norm_num, by
        rw [← NNReal.coe_inj]; push_cast; norm_num⟩
    obtain ⟨C, hC0, hC⟩ := w11 D hp
    set V : ℝ := (om D univ ^ (1 / (((3 / 2 : ℝ≥0) : ℝ≥0∞)).toReal -
      1 / ((2 : ℝ≥0) : ℝ≥0∞).toReal)).toReal with hV
    refine ⟨C * V, mul_nonneg hC0 ENNReal.toReal_nonneg, fun v hv hv0 => ?_⟩
    have hle : ((3 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast; norm_num
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle
      hv.continuous.aestronglyMeasurable).trans ?_
    refine (mul_le_mul_left (hC v hv hv0) _).trans (le_of_eq ?_)
    have hfin : om D univ ^ (1 / (((3 / 2 : ℝ≥0) : ℝ≥0∞)).toReal -
        1 / ((2 : ℝ≥0) : ℝ≥0∞).toReal) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
      rw [ENNReal.coe_toReal, ENNReal.coe_toReal]; push_cast; norm_num
    rw [← ENNReal.ofReal_toReal hfin, ← hV, ← ENNReal.ofReal_mul']
    · congr 1; ring
    · exact ENNReal.toReal_nonneg
  · have hp : NNReal.HolderConjugate ((3 : ℕ) : ℝ≥0) (3 / 2) :=
      NNReal.holderConjugate_iff.mpr ⟨by norm_num, by
        rw [← NNReal.coe_inj]; push_cast; norm_num⟩
    exact w11 D hp

private lemma pd_pow4 {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => u y ^ 4) x = 4 * (u x ^ 3 * partialDeriv i u x) := by
  rw [partialDeriv, ((hu.differentiable one_ne_zero x).hasFDerivAt.pow 4).fderiv, partialDeriv]
  simp [mul_assoc]

/-- a continuous function is in every `L^p` of the bounded domain -/
private lemma cont_memLp' (D : C2Domain d) {f : E d → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (om D) := by
  obtain ⟨C, -, hC⟩ := cont_bdd D hf
  exact (memLp_top_of_bound hf.aestronglyMeasurable C hC).mono_exponent le_top

/-- the `L^p` norm of a power -/
private lemma eLpNorm_pow' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) (hn : 0 < n) (p : ℝ≥0∞) :
    eLpNorm (fun x => f x ^ n) p μ = eLpNorm f (p * n) μ ^ n := by
  have h := eLpNorm_norm_rpow (p := p) f hf (q := n) (by exact_mod_cast hn)
  rw [ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
  rw [← h]
  refine eLpNorm_congr_norm_ae (hf.pow n) (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.rpow_natCast, norm_pow, norm_pow, norm_norm]

/-- the embedding `H¹(Ω) ⊂ L⁶(Ω)` for `C¹` functions -/
private lemma sob6_C1 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ u : E d → ℝ, ContDiff ℝ 1 u →
      (eLpNorm u 6 (om D)).toReal ≤ C * nH D u (fun i => partialDeriv i u) := by
  obtain ⟨C, hC0, hC⟩ := w11' D hd
  refine ⟨4 * C, by positivity, fun u hu => ?_⟩
  have huc := hu.continuous
  have hm := huc.aestronglyMeasurable (μ := om D)
  set y := (eLpNorm u 6 (om D)).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have h6 : eLpNorm u 6 (om D) ≠ ⊤ := (cont_memLp' D huc 6).eLpNorm_ne_top
  have h3 : n2 (om D) (fun x => u x ^ 3) = y ^ 3 := by
    rw [n2, eLpNorm_pow' hm 3 (by norm_num), ENNReal.toReal_pow]
    norm_num [hy]
  have h4 : eLpNorm (fun x => u x ^ 4) ((3 / 2 : ℝ≥0) : ℝ≥0∞) (om D) = ENNReal.ofReal (y ^ 4) := by
    rw [eLpNorm_pow' hm 4 (by norm_num), ENNReal.ofReal_pow hy0, hy, ENNReal.ofReal_toReal h6]
    congr 2
    have : (((3 / 2 : ℝ≥0) * 4 : ℝ≥0) : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inj, ← NNReal.coe_inj]; push_cast; norm_num
    exact_mod_cast this
  have hu3 : MemLp (fun x => u x ^ 3) 2 (om D) := cont_memLp D (huc.pow 3)
  have hu2 : MemLp u 2 (om D) := cont_memLp D huc
  have hdu (i : Fin d) : MemLp (partialDeriv i u) 2 (om D) := cont_memLp D (pd_cont hu i)
  have h5 : ∫ x in D.carrier, (u x ^ 4 + ∑ i, |partialDeriv i (fun y => u y ^ 4) x|) ≤
      4 * (y ^ 3 * nH D u fun i => partialDeriv i u) := by
    have e1 : (fun x => u x ^ 4 + ∑ i, |partialDeriv i (fun y => u y ^ 4) x|) =
        fun x => u x ^ 3 * u x + ∑ i, 4 * |u x ^ 3 * partialDeriv i u x| := by
      funext x
      simp only [pd_pow4 hu, abs_mul (4 : ℝ), abs_of_pos (four_pos : (0 : ℝ) < 4)]
      ring
    have hi (i : Fin d) : Integrable (fun x => 4 * |u x ^ 3 * partialDeriv i u x|) (om D) :=
      (imul hu3 (hdu i)).abs.const_mul 4
    rw [e1, integral_add (imul hu3 hu2) (integrable_finsetSum _ fun i _ => hi i),
      integral_finsetSum _ fun i _ => hi i, nH, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
    · have := (le_abs_self _).trans (abs_integral_mul_le hu3 hu2)
      rw [h3] at this
      have h0 : 0 ≤ y ^ 3 * n2 (om D) u := mul_nonneg (pow_nonneg hy0 3) (n2_nonneg _)
      linarith
    · rw [integral_const_mul, ← h3]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (le_of_eq ?_).trans (((le_abs_self _).trans
        (abs_integral_mul_le hu3.abs (hdu i).abs)).trans (le_of_eq ?_))
      · simp only [Pi.abs_apply, abs_mul]
      · have e2 {f : E d → ℝ} (hf : MemLp f 2 (om D)) : n2 (om D) |f| = n2 (om D) f :=
          congrArg ENNReal.toReal (eLpNorm_norm f hf.aestronglyMeasurable)
        rw [e2 hu3, e2 (hdu i)]
  have h7 := hC _ (hu.pow 4) fun x => by positivity
  have hn : 0 ≤ nH D u fun i => partialDeriv i u :=
    add_nonneg (n2_nonneg _) (Finset.sum_nonneg fun i _ => n2_nonneg _)
  rw [h4, ENNReal.ofReal_le_ofReal_iff] at h7
  · by_cases hy1 : y = 0
    · rw [hy1]; positivity
    · have hy2 : 0 < y ^ 3 := pow_pos (lt_of_le_of_ne hy0 (Ne.symm hy1)) 3
      refine le_of_mul_le_mul_left ?_ hy2
      have h8 := h7.trans (mul_le_mul_of_nonneg_left h5 hC0)
      calc _ = y ^ 4 := by ring
        _ ≤ _ := h8
        _ = _ := by ring
  · exact mul_nonneg hC0 (integral_nonneg fun x => by positivity)

end S1

/-- the embedding `H¹(Ω) ⊂ L⁶(Ω)` -/
private theorem sob6 (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du →
      MemLp u 6 (om D) ∧ (eLpNorm u 6 (om D)).toReal ≤ C * nH D u Du := by
  obtain ⟨C, hC0, hC⟩ := S1.sob6_C1 D hd
  refine ⟨C, hC0, fun u Du h => ?_⟩
  obtain ⟨η, hη, h0, h1⟩ := h.approx
  obtain ⟨φ, hφ, hae⟩ := h0.exists_ae
  have hlim : Tendsto (fun k => nH D (η (φ k)) fun i => partialDeriv i (η (φ k))) atTop
      (𝓝 (nH D u Du)) :=
    ((h0.comp hφ.tendsto_atTop).n2).add
      (tendsto_finsetSum _ fun i _ => ((h1 i).comp hφ.tendsto_atTop).n2)
  have hle : eLpNorm u 6 (om D) ≤ ENNReal.ofReal (C * nH D u Du) := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => (hη (φ k)).smooth.continuous.aestronglyMeasurable) u
      h.mem.aestronglyMeasurable hae).trans ?_
    refine (liminf_le_liminf (.of_forall fun k => ?_)).trans
      (ENNReal.tendsto_ofReal (hlim.const_mul C)).liminf_eq.le
    rw [← ENNReal.ofReal_toReal
      (S1.cont_memLp' D (hη (φ k)).smooth.continuous 6).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hC _ (hη (φ k)).smooth)
  exact ⟨memLp_iff.mpr (hle.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (nH_nonneg D u Du)) hle⟩

/-- the cube of an `H¹(Ω)` function -/
private theorem cube_est (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du →
      MemLp (fun x => u x ^ 3) 2 (om D) ∧ n2 (om D) (fun x => u x ^ 3) ≤ C * nH D u Du ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := sob6 D hd
  refine ⟨C ^ 3, pow_nonneg hC0 3, fun u Du h => ?_⟩
  obtain ⟨h1, h2⟩ := hC u Du h
  have h3 : eLpNorm (fun x => u x ^ 3) 2 (om D) = eLpNorm u 6 (om D) ^ 3 := by
    rw [S1.eLpNorm_pow' h1.aestronglyMeasurable 3 (by norm_num)]
    norm_num
  refine ⟨memLp_iff.mpr ?_, ?_⟩
  · rw [h3]
    exact ENNReal.pow_lt_top h1.eLpNorm_lt_top
  · rw [n2, h3, ENNReal.toReal_pow, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 3

namespace S1

/-- Hölder's inequality with exponents `6` and `3` -/
private lemma holder63 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ eLpNorm f 6 μ * eLpNorm g 3 μ := by
  have : ENNReal.HolderTriple 6 3 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num [ENNReal.toReal_inv]⟩
  exact eLpNorm_smul_le_mul_eLpNorm hf hg

/-- interpolation of `L³` between `L²` and `L⁶` -/
private lemma interp3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 3 μ ≤ (eLpNorm g 2 μ * eLpNorm g 6 μ) ^ (1 / 2 : ℝ) := by
  have : ENNReal.HolderTriple 4 12 3 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num [ENNReal.toReal_inv]⟩
  have hs : AEStronglyMeasurable (fun x => ‖g x‖ ^ (1 / 2 : ℝ)) μ :=
    (hg.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 12) (r := 3) hs hs
  have h2 (p : ℝ≥0∞) := eLpNorm_norm_rpow (p := p) (q := 1 / 2) g hg (by norm_num)
  have h3 : (fun x => ‖g x‖ ^ (1 / 2 : ℝ)) • (fun x => ‖g x‖ ^ (1 / 2 : ℝ)) = fun x => ‖g x‖ := by
    funext x
    change ‖g x‖ ^ (1 / 2 : ℝ) * ‖g x‖ ^ (1 / 2 : ℝ) = ‖g x‖
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (norm_nonneg _)]
  have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 2 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h5 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 6 := by
    rw [← ENNReal.ofReal_ofNat 12, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rwa [h3, eLpNorm_norm g hg, h2, h2, h4, h5, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1

end S1

/-- products of `H¹(Ω)` functions: `‖u g‖ ≤ ‖u‖₆ ‖g‖₃` and `‖g‖₃² ≤ ‖g‖₂ ‖g‖₆` -/
private theorem mul_est (D : C2Domain d) (hd : d = 2 ∨ d = 3) : ∃ C, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ) (g : E d → ℝ) (Dg : Fin d → E d → ℝ),
      H1 D u Du → H1 D g Dg → MemLp (fun x => u x * g x) 2 (om D) ∧
        n2 (om D) (fun x => u x * g x) ≤
          C * nH D u Du * √(n2 (om D) g * nH D g Dg) := by
  obtain ⟨C, hC0, hC⟩ := sob6 D hd
  refine ⟨C * √C, by positivity, fun u Du g Dg hu hg => ?_⟩
  obtain ⟨u1, u2⟩ := hC u Du hu
  obtain ⟨g1, g2⟩ := hC g Dg hg
  have h1 : eLpNorm (fun x => u x * g x) 2 (om D) ≤
      eLpNorm u 6 (om D) * (eLpNorm g 2 (om D) * eLpNorm g 6 (om D)) ^ (1 / 2 : ℝ) :=
    (S1.holder63 u1.aestronglyMeasurable g1.aestronglyMeasurable).trans
      (mul_le_mul_right (S1.interp3 g1.aestronglyMeasurable) _)
  have h2 : eLpNorm u 6 (om D) * (eLpNorm g 2 (om D) * eLpNorm g 6 (om D)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top u1.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top hg.mem.eLpNorm_ne_top g1.eLpNorm_ne_top))
  refine ⟨memLp_iff.mpr (h1.trans_lt h2.lt_top), ?_⟩
  refine (ENNReal.toReal_mono h2 h1).trans ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← Real.sqrt_eq_rpow]
  change _ * √(n2 (om D) g * _) ≤ _
  have h3 : √(n2 (om D) g * (eLpNorm g 6 (om D)).toReal) ≤ √C * √(n2 (om D) g * nH D g Dg) := by
    rw [← Real.sqrt_mul hC0]
    refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left g2 (n2_nonneg _)).trans (le_of_eq ?_))
    ring
  refine (mul_le_mul u2 h3 (Real.sqrt_nonneg _)
    (mul_nonneg hC0 (nH_nonneg D u Du))).trans (le_of_eq ?_)
  ring

end Sob

end

/-! ### Definitions -/

section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

/-- `w` has the gradient field `Dw`, is continuous in time with values in `L²(Ω)`, and
`∂ₜw = div Y + f` holds weakly on `(0, T) × Ω` with the no-flux condition `Y · n = 0`. -/
private structure Par (D : C2Domain d) (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
    (f : ℝ → E d → ℝ) : Prop where
  hT : 0 < T
  hw : MemLp (uncurry w) 2 (Qm D T)
  hDw : ∀ i, MemLp (uncurry (Dw i)) 2 (Qm D T)
  hY : ∀ i, MemLp (uncurry (Y i)) 2 (Qm D T)
  hf : MemLp (uncurry f) 2 (Qm D T)
  h1 : ∀ᵐ t ∂tm T, H1 D (w t) fun i => Dw i t
  sl : ∀ t ∈ Icc 0 T, MemLp (w t) 2 (om D)
  ct : ∀ t ∈ Icc 0 T,
    Tendsto (fun s => n2 (om D) fun x => w s x - w t x) (𝓝[Icc 0 T] t) (𝓝 0)
  eq : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ (ζ : E d → ℝ) (Dζ : Fin d → E d → ℝ), H1 D ζ Dζ →
    ∫ x, (w t x - w s x) * ζ x ∂om D = ∫ r in Ioc s t, ((∫ x, f r x * ζ x ∂om D) -
      ∑ i, ∫ x, Y i r x * Dζ i x ∂om D)

/-- the time derivative of `∫_Ω η Ψ(w)`, where `Ψ1 = Ψ'` and `Ψ2 = Ψ''` -/
private noncomputable def CR (D : C2Domain d) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
    (f : ℝ → E d → ℝ) (η : E d → ℝ) (Ψ1 Ψ2 : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ x, f r x * (η x * Ψ1 (w r x)) ∂om D) -
    ∑ i, ∫ x, Y i r x * (partialDeriv i η x * Ψ1 (w r x) + η x * (Ψ2 (w r x) * Dw i r x)) ∂om D

/-- the integral identity for `∫_Ω η Ψ(w)` between the times `s` and `t` -/
private def CI (D : C2Domain d) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
    (f : ℝ → E d → ℝ) (η : E d → ℝ) (Ψ Ψ1 Ψ2 : ℝ → ℝ) (s t : ℝ) : Prop :=
  IntegrableOn (CR D w Dw Y f η Ψ1 Ψ2) (Ioc s t) ∧ Integrable (fun x => η x * Ψ (w s x)) (om D) ∧
    Integrable (fun x => η x * Ψ (w t x)) (om D) ∧
    (∫ x, η x * Ψ (w t x) ∂om D) - ∫ x, η x * Ψ (w s x) ∂om D =
      ∫ r in Ioc s t, CR D w Dw Y f η Ψ1 Ψ2 r

/-- a kernel on `Ω × Ω` that is nonnegative and has row and column integrals at most `C` -/
private structure Schur (D : C2Domain d) (k : E d → E d → ℝ) (C : ℝ) : Prop where
  meas : AEStronglyMeasurable (uncurry k) ((om D).prod (om D))
  nonneg : ∀ x y, 0 ≤ k x y
  row : ∀ᵐ x ∂om D, Integrable (k x) (om D) ∧ ∫ y, k x y ∂om D ≤ C
  col : ∀ᵐ y ∂om D, Integrable (fun x => k x y) (om D) ∧ ∫ x, k x y ∂om D ≤ C

/-- the integral operator with kernel `k`, applied to `|f|` -/
private noncomputable def Kop (D : C2Domain d) (k : E d → E d → ℝ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∫ y, k x y * |f y| ∂om D

/-- a bounded weak solution of `∂ₜw = div Y + f` for which `Y - α ∇w` and `f` are bounded by `β`
for some coefficient `α` with values in `[lam, Lam]` -/
private structure Ell (D : C2Domain d) (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
    (f : ℝ → E d → ℝ) (lam Lam β : ℝ) : Prop where
  par : Par D T w Dw Y f
  bdd : ∃ M, ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M
  str : ∀ᵐ z ∂Qm D T, |f z.1 z.2| ≤ β ∧ ∃ α, lam ≤ α ∧ α ≤ Lam ∧
    ∀ i, |Y i z.1 z.2 - α * Dw i z.1 z.2| ≤ β

/-- `Φ` is `C²` with derivatives `Φ1`, `Φ2`; on `[0, 1]` it is nonnegative with `Φ'² ≤ Φ''`, and
its derivatives are controlled by `Q` when multiplied with powers of `β` -/
private structure LogLike (Φ Φ1 Φ2 : ℝ → ℝ) (β Q : ℝ) : Prop where
  d1 : ∀ s, HasDerivAt Φ (Φ1 s) s
  d2 : ∀ s, HasDerivAt Φ1 (Φ2 s) s
  c2 : Continuous Φ2
  nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Φ s
  sq : ∀ s ∈ Icc (0 : ℝ) 1, Φ1 s ^ 2 ≤ Φ2 s
  q2 : ∀ s ∈ Icc (0 : ℝ) 1, β ^ 2 * Φ2 s ≤ Q
  q1 : ∀ s ∈ Icc (0 : ℝ) 1, β * |Φ1 s| ≤ Q

/-- the space-time set `(a, b) × B(x₀, ρ)` -/
private noncomputable def Cy (a b : ℝ) (x₀ : E d) (ρ : ℝ) : Set (ℝ × E d) := Ioo a b ×ˢ Metric.ball
    x₀ ρ

/-- the hypotheses on the coefficients of the model, in the form in which they are used -/
private structure Co (M : Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.Model d)
    (D : C2Domain d) (c₀ C₂ : ℝ) : Prop where
  T_pos : 0 < M.T
  A_pos : 0 < M.A
  B_pos : 0 < M.B
  c₀_pos : 0 < c₀
  F_C2 : ContDiff ℝ 2 M.F
  ell : ∀ᵐ x ∂om D, (∀ s, c₀ ≤ M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x) ∧
    0 ≤ M.kernelMass x ∧ M.kernelMass x ≤ C₂
  P_cont : Continuous M.P
  P_bdd : ∀ s, 0 ≤ M.P s ∧ M.P s ≤ C₂
  h_cont : Continuous M.h
  h_bdd : ∀ s, |M.h s| ≤ C₂
  F_low : ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ ∀ s, c₂ * s ^ 2 - c₁ ≤ M.F s
  F_up : ∃ c₃ c₄ : ℝ, 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ ∀ s, |deriv M.F s| ≤ c₃ * M.F s + c₄

/-- the equations of a weak solution, written with coordinate gradients, together with the
pointwise structure of the chemical potential and of its gradient -/
private structure Sol (M : Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.Model d)
    (D : C2Domain d) (k : E d → E d → ℝ) (C₁ : ℝ) (u v φ μ σ : ℝ → E d → ℝ)
    (Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ) : Prop where
  pφ : Par D M.T φ Dφ Dμ
    fun t x => M.P (φ t x) * (σ t x - μ t x) - M.h (φ t x) * u t x
  pσ : Par D M.T σ Dσ Dσ
    fun t x => -(M.P (φ t x) * (σ t x - μ t x)) + v t x
  hμ : ∀ᵐ t ∂tm M.T, ∀ᵐ x ∂om D,
    μ t x = M.A * deriv M.F (φ t x) + M.B * M.kernelMass x * φ t x - M.B * M.convolve (φ t) x ∧
    |M.convolve (φ t) x| ≤ Kop D k (φ t) x ∧
    ∀ i, |Dμ i t x - (M.A * iteratedDeriv 2 M.F (φ t x) + M.B * M.kernelMass x) * Dφ i t x| ≤
      C₁ * (|φ t x| + Kop D k (φ t) x)

end Reg

end

/-! ### Cut-off functions between balls -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Cut

/-- the derivative of the smooth transition function is bounded -/
private theorem deriv_bdd : ∃ C, 0 ≤ C ∧ ∀ s, |deriv Real.smoothTransition s| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C, hC0, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact hC s hs
  have h0 : deriv Real.smoothTransition s = 0 := by
    rcases not_and_or.1 hs with h | h
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.zero_of_nonpos (not_le.1 h).le]
      exact Real.smoothTransition.nonneg y
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.one_of_one_le (not_le.1 h).le]
      exact Real.smoothTransition.le_one y
  rw [h0, abs_zero]
  exact hC0

/-- the argument of the cut-off function -/
private noncomputable def q (x₀ : E d) (ρ₁ ρ₂ : ℝ) (x : E d) : ℝ :=
  (ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) * (ρ₂ ^ 2 - ρ₁ ^ 2)⁻¹

private theorem q_contDiff (x₀ : E d) (ρ₁ ρ₂ : ℝ) : ContDiff ℝ 1 (q x₀ ρ₁ ρ₂) :=
  (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).mul contDiff_const

private theorem q_pd (x₀ : E d) (ρ₁ ρ₂ : ℝ) (i : Fin d) (x : E d) :
    fderiv ℝ (q x₀ ρ₁ ρ₂) x (EuclideanSpace.single i 1) =
      -(2 * (x i - x₀ i)) * (ρ₂ ^ 2 - ρ₁ ^ 2)⁻¹ := by
  have h1 : HasFDerivAt (fun y : E d => y - x₀) (ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h2 := (h1.norm_sq.const_sub (ρ₂ ^ 2)).mul_const (ρ₂ ^ 2 - ρ₁ ^ 2)⁻¹
  have h3 : fderiv ℝ (q x₀ ρ₁ ρ₂) x = _ := h2.fderiv
  rw [h3]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- the elementary estimate behind the gradient bound -/
private theorem arith {C a ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (h1 : 0 < ρ₁) (h2 : ρ₁ < ρ₂) (ha : a ≤ ρ₂) :
    C * (2 * a * (ρ₂ ^ 2 - ρ₁ ^ 2)⁻¹) ≤ 2 * C / (ρ₂ - ρ₁) := by
  have h3 : 0 < ρ₂ - ρ₁ := sub_pos.2 h2
  have h4 : 0 < ρ₂ + ρ₁ := by linarith
  have h5 : ρ₂ ^ 2 - ρ₁ ^ 2 = (ρ₂ - ρ₁) * (ρ₂ + ρ₁) := by ring
  have h6 : a * (ρ₂ + ρ₁)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h4]
    linarith
  calc C * (2 * a * (ρ₂ ^ 2 - ρ₁ ^ 2)⁻¹)
      = 2 * C / (ρ₂ - ρ₁) * (a * (ρ₂ + ρ₁)⁻¹) := by
        rw [h5, mul_inv]
        ring
    _ ≤ 2 * C / (ρ₂ - ρ₁) * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := mul_one _

end Cut

/-- smooth cut-off functions between concentric balls -/
private theorem cutoff (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E d) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < ρ₂ →
    ∃ η : E d → ℝ, ContDiff ℝ 1 η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ ball x₀ ρ₁, η x = 1) ∧
      (∀ x, x ∉ ball x₀ ρ₂ → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) ∧
      ∀ i x, |partialDeriv i η x| ≤ C / (ρ₂ - ρ₁) := by
  obtain ⟨C, hC0, hC⟩ := Cut.deriv_bdd
  refine ⟨2 * C, by positivity, fun x₀ ρ₁ ρ₂ h1 h2 => ?_⟩
  have hs : 0 < ρ₂ ^ 2 - ρ₁ ^ 2 := by nlinarith
  have hq := Cut.q_contDiff x₀ ρ₁ ρ₂
  have hS : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hout : ∀ x, x ∉ ball x₀ ρ₂ → Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x) = 0 := by
    intro x hx
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    refine Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg ?_ (inv_nonneg.2 hs.le))
    nlinarith
  have hout' : ∀ x, x ∉ ball x₀ ρ₂ → ∀ i,
      partialDeriv i (fun x => Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x)) x = 0 := by
    intro x hx i
    have h : fderiv ℝ (fun x => Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x)) x = 0 := by
      refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
      simp only [hout x hx]
      exact Real.smoothTransition.nonneg _
    simp only [partialDeriv, h, zero_apply]
  refine ⟨fun x => Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x), hS.comp hq,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx => ?_,
    fun x hx => ⟨hout x hx, hout' x hx⟩, fun i x => ?_⟩
  · rw [mem_ball, dist_eq_norm] at hx
    refine Real.smoothTransition.one_of_one_le ?_
    rw [Cut.q, ← div_eq_mul_inv, one_le_div hs]
    nlinarith [norm_nonneg (x - x₀)]
  · by_cases hx : x ∈ ball x₀ ρ₂
    · rw [mem_ball, dist_eq_norm] at hx
      have h3 : fderiv ℝ (fun x => Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x)) x =
          deriv Real.smoothTransition (Cut.q x₀ ρ₁ ρ₂ x) • fderiv ℝ (Cut.q x₀ ρ₁ ρ₂) x :=
        ((hS.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
          (hq.differentiable one_ne_zero x).hasFDerivAt).fderiv
      have h4 : |x i - x₀ i| ≤ ‖x - x₀‖ := by
        simpa using PiLp.norm_apply_le (x - x₀) i
      rw [partialDeriv, h3, smul_apply, Cut.q_pd, smul_eq_mul, abs_mul,
        abs_mul, abs_neg, abs_mul, abs_two, abs_of_pos (inv_pos.2 hs)]
      refine (mul_le_mul_of_nonneg_right (hC _) (by positivity)).trans ?_
      exact Cut.arith hC0 h1 h2 (h4.trans hx.le)
    · rw [hout' x hx i, abs_zero]
      exact div_nonneg (by positivity) (sub_pos.2 h2).le

end Reg

end

/-! ### A regularized logarithm -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Log

/-- gluing of two differentiable functions with the same value and derivative at `a` -/
private theorem glue {f g f' g' : ℝ → ℝ} {a : ℝ} (hf : ∀ s ≤ a, HasDerivAt f (f' s) s)
    (hg : ∀ s, a ≤ s → HasDerivAt g (g' s) s) (h0 : f a = g a) (h1 : f' a = g' a) (s : ℝ) :
    HasDerivAt (fun s => if s ≤ a then f s else g s) (if s ≤ a then f' s else g' s) s := by
  rcases lt_trichotomy s a with hs | rfl | hs
  · rw [ite_eq_left hs.le]
    refine (hf s hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with y hy using ite_eq_left (le_of_lt hy)
  · rw [ite_eq_left le_rfl]
    have h2 : HasDerivWithinAt (fun y => if y ≤ s then f y else g y) (f' s) (Iic s) s :=
      (hf s le_rfl).hasDerivWithinAt.congr (fun y hy => ite_eq_left hy) (ite_eq_left le_rfl)
    have h3 : HasDerivWithinAt (fun y => if y ≤ s then f y else g y) (f' s) (Ici s) s := by
      rw [h1]
      refine (hg s le_rfl).hasDerivWithinAt.congr (fun y hy => ?_) ((ite_eq_left le_rfl).trans h0)
      rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | h
      · exact (ite_eq_left le_rfl).trans h0
      · exact ite_eq_right (not_le.2 h)
    have h4 := h2.union h3
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h4
  · rw [ite_eq_right (not_le.2 hs)]
    refine (hg s hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with y hy using ite_eq_right (not_le.2 hy)

/-- a `C²` version of `x ↦ x⁺` -/
private noncomputable def θ (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then x ^ 3 - x ^ 4 / 2 else x - 1 / 2

/-- the derivative of `θ` -/
private noncomputable def θ1 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 3 * x ^ 2 - 2 * x ^ 3 else 1

/-- the second derivative of `θ` -/
private noncomputable def θ2 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then 6 * x - 6 * x ^ 2 else 0

private theorem θ_d1 (x : ℝ) : HasDerivAt θ (θ1 x) x := by
  refine glue (f := fun _ => 0) (f' := fun _ => 0) (fun s _ => hasDerivAt_const s 0)
    (fun s _ => glue (f := fun x => x ^ 3 - x ^ 4 / 2) (g := fun x => x - 1 / 2)
      (f' := fun x => 3 * x ^ 2 - 2 * x ^ 3) (g' := fun _ => 1) (fun y _ => ?_)
      (fun y _ => (hasDerivAt_id y).sub_const _) (by norm_num) (by norm_num) s)
    (by simp) (by simp) x
  convert (hasDerivAt_pow 3 y).sub ((hasDerivAt_pow 4 y).div_const 2) using 1
  norm_num
  ring

private theorem θ_d2 (x : ℝ) : HasDerivAt θ1 (θ2 x) x := by
  refine glue (f := fun _ => 0) (f' := fun _ => 0) (fun s _ => hasDerivAt_const s 0)
    (fun s _ => glue (f := fun x => 3 * x ^ 2 - 2 * x ^ 3) (g := fun _ => 1)
      (f' := fun x => 6 * x - 6 * x ^ 2) (g' := fun _ => 0) (fun y _ => ?_)
      (fun y _ => hasDerivAt_const y 1) (by norm_num) (by norm_num) s)
    (by simp) (by simp) x
  convert ((hasDerivAt_pow 2 y).const_mul 3).sub ((hasDerivAt_pow 3 y).const_mul 2) using 1
  norm_num
  ring

private theorem θ2_cont : Continuous θ2 := by
  refine continuous_const.if_le (Continuous.if_le (by fun_prop) continuous_const continuous_id
    continuous_const fun x hx => ?_) continuous_id continuous_const fun x hx => ?_
  · have : x = 1 := hx
    subst this
    norm_num
  · have : x = 0 := hx
    subst this
    norm_num

private theorem θ1_mem (x : ℝ) : 0 ≤ θ1 x ∧ θ1 x ≤ 1 := by
  unfold θ1
  split_ifs with h h'
  · simp
  · rw [not_le] at h
    constructor <;> nlinarith [mul_nonneg h.le (sub_nonneg.2 h'), sq_nonneg (1 - x),
      mul_nonneg (sq_nonneg x) (sub_nonneg.2 h'), mul_nonneg (sq_nonneg (1 - x)) h.le]
  · simp

private theorem θ2_mem (x : ℝ) : 0 ≤ θ2 x ∧ θ2 x ≤ 3 / 2 := by
  unfold θ2
  split_ifs with h h'
  · norm_num
  · rw [not_le] at h
    constructor <;> nlinarith [mul_nonneg h.le (sub_nonneg.2 h'), sq_nonneg (2 * x - 1)]
  · norm_num

private theorem θ_bd (x : ℝ) : 0 ≤ θ x ∧ x - 1 / 2 ≤ θ x ∧ θ x ≤ max x 0 := by
  unfold θ
  split_ifs with h h'
  · exact ⟨le_rfl, by linarith, le_max_right _ _⟩
  · rw [not_le] at h
    have h1 : 0 ≤ 1 - x := sub_nonneg.2 h'
    have h2 : x ^ 3 - x ^ 4 / 2 = x ^ 3 * (1 - x) + x ^ 4 / 2 := by ring
    have h3 : x ^ 3 - x ^ 4 / 2 - (x - 1 / 2) = (1 - x) ^ 3 * (1 + x) / 2 := by ring
    have h4 : x - (x ^ 3 - x ^ 4 / 2) = x * ((1 - x) * (1 + x)) + x ^ 4 / 2 := by ring
    refine ⟨h2 ▸ by positivity, sub_nonneg.1 (h3 ▸ by positivity), ?_⟩
    exact (sub_nonneg.1 (h4 ▸ by positivity)).trans (le_max_left _ _)
  · rw [not_le] at h h'
    exact ⟨by linarith, le_rfl, (by linarith : x - 1 / 2 ≤ x).trans (le_max_left _ _)⟩

/-- a `C²` extension of `-log` from `[e, ∞)` to the real line -/
private noncomputable def L (e y : ℝ) : ℝ :=
  if y ≤ e then -Real.log e - (y - e) / e + (y - e) ^ 2 / (2 * e ^ 2) else -Real.log y

/-- the derivative of `L e` -/
private noncomputable def L1 (e y : ℝ) : ℝ := if y ≤ e then -(1 / e) + (y - e) / e ^ 2 else -y⁻¹

/-- the second derivative of `L e` -/
private noncomputable def L2 (e y : ℝ) : ℝ := if y ≤ e then 1 / e ^ 2 else (y ^ 2)⁻¹

private theorem L_d1 {e : ℝ} (he : 0 < e) (y : ℝ) : HasDerivAt (L e) (L1 e y) y := by
  refine glue (f := fun y => -Real.log e - (y - e) / e + (y - e) ^ 2 / (2 * e ^ 2))
    (g := fun y => -Real.log y) (f' := fun y => -(1 / e) + (y - e) / e ^ 2)
    (g' := fun y => -y⁻¹) (fun s _ => ?_)
    (fun s hs => (Real.hasDerivAt_log (he.trans_le hs).ne').neg) (by simp) (by simp) y
  have h := (hasDerivAt_id s).sub_const e
  refine (((h.div_const e).const_sub (-Real.log e)).add
    ((h.pow 2).div_const (2 * e ^ 2))).congr_deriv ?_
  norm_num
  field_simp

private theorem L_d2 {e : ℝ} (he : 0 < e) (y : ℝ) : HasDerivAt (L1 e) (L2 e y) y := by
  refine glue (f := fun y => -(1 / e) + (y - e) / e ^ 2) (g := fun y => -y⁻¹)
    (f' := fun _ => 1 / e ^ 2) (g' := fun y => (y ^ 2)⁻¹)
    (fun s _ => (((hasDerivAt_id s).sub_const e).div_const (e ^ 2)).const_add _)
    (fun s hs => ?_) (by simp) (by simp) y
  convert (hasDerivAt_inv (he.trans_le hs).ne').neg using 1
  simp

private theorem L2_cont {e : ℝ} (he : 0 < e) : Continuous (L2 e) := by
  have h : L2 e = fun y => (max y e ^ 2)⁻¹ := by
    funext y
    unfold L2
    split_ifs with h
    · rw [max_eq_right h, one_div]
    · rw [max_eq_left (not_le.1 h).le]
  rw [h]
  exact ((continuous_id.max continuous_const).pow 2).inv₀ fun y =>
    (pow_pos (he.trans_le (le_max_right _ _)) 2).ne'

private theorem L_eq {e y : ℝ} (hy : e ≤ y) : L e y = -Real.log y := by
  rcases eq_or_lt_of_le hy with rfl | h
  · simp [L]
  · exact ite_eq_right (not_le.2 h)

private theorem L1_eq {e y : ℝ} (hy : e ≤ y) : L1 e y = -y⁻¹ := by
  rcases eq_or_lt_of_le hy with rfl | h
  · simp [L1]
  · exact ite_eq_right (not_le.2 h)

private theorem L2_eq {e y : ℝ} (hy : e ≤ y) : L2 e y = (y⁻¹) ^ 2 := by
  rcases eq_or_lt_of_le hy with rfl | h
  · simp [L2]
  · rw [inv_pow]
    exact ite_eq_right (not_le.2 h)

/-- `Φ'² ≤ Φ''` -/
private theorem ar1 {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
    (a * -c) ^ 2 ≤ b * (-c) ^ 2 + a * c ^ 2 := by
  have h1 : a ^ 2 * c ^ 2 ≤ a * c ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
    nlinarith
  have h2 : 0 ≤ b * c ^ 2 := by positivity
  linarith [mul_pow a c 2, neg_sq c, show (a * -c) ^ 2 = a ^ 2 * c ^ 2 by ring,
    show b * (-c) ^ 2 = b * c ^ 2 by ring]

/-- the bound for `Φ''` -/
private theorem ar2 {a b c e β Q : ℝ} (ha' : a ≤ 1) (hb' : b ≤ 3 / 2) (hc : 0 ≤ c) (he : 0 < e)
    (hce : c ≤ e⁻¹) (hQ : 9 * β ^ 2 ≤ Q * e ^ 2) : β ^ 2 * (b * (-c) ^ 2 + a * c ^ 2) ≤ Q := by
  have h1 : b * (-c) ^ 2 + a * c ^ 2 = (a + b) * c ^ 2 := by ring
  have h2 : c ^ 2 ≤ (e⁻¹) ^ 2 := pow_le_pow_left₀ hc hce 2
  have h3 : (a + b) * c ^ 2 ≤ 9 * (e⁻¹) ^ 2 :=
    mul_le_mul (by linarith) h2 (sq_nonneg c) (by norm_num)
  calc β ^ 2 * (b * (-c) ^ 2 + a * c ^ 2) ≤ β ^ 2 * (9 * (e⁻¹) ^ 2) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg β)
    _ = 9 * β ^ 2 * (e⁻¹) ^ 2 := by ring
    _ ≤ Q * e ^ 2 * (e⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    _ = Q := by field_simp

/-- the bound for `Φ'` -/
private theorem ar3 {a c e β Q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c) (he : 0 < e)
    (hce : c ≤ e⁻¹) (hβ : 0 ≤ β) (hQ : 3 * β ≤ Q * e) : β * |a * -c| ≤ Q := by
  have h1 : |a * -c| = a * c := by
    rw [abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg hc]
  have h2 : a * c ≤ 1 * e⁻¹ := mul_le_mul ha' hce hc zero_le_one
  calc β * |a * -c| ≤ β * (1 * e⁻¹) := h1 ▸ mul_le_mul_of_nonneg_left h2 hβ
    _ = β * e⁻¹ := by ring
    _ ≤ Q * e * e⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 he.le)
    _ = Q := by field_simp

end Log

/-- the regularized logarithm `(log (h / (s + e)))⁺`, made `C²` -/
private theorem logLike_exists {e h : ℝ} (he : 0 < e) (heh : e < h) (hh : h ≤ 1) :
    ∃ Φ Φ1 Φ2 : ℝ → ℝ, (∀ β Q : ℝ, 0 ≤ β → 9 * β ^ 2 ≤ Q * e ^ 2 → 3 * β ≤ Q * e →
        LogLike Φ Φ1 Φ2 β Q) ∧ (∀ s, h ≤ s → Φ s = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Real.log (h / (s + e)) - 1 ≤ Φ s ∧ Φ s ≤ Real.log (h / e) := by
  have hh0 : 0 < h := he.trans heh
  have hd : ∀ s, HasDerivAt (fun s => Real.log h + Log.L e (s + e)) (Log.L1 e (s + e)) s :=
    fun s => ((Log.L_d1 he (s + e)).comp_add_const s e).const_add _
  have hd2 : ∀ s, HasDerivAt (fun s => Log.L1 e (s + e)) (Log.L2 e (s + e)) s :=
    fun s => (Log.L_d2 he (s + e)).comp_add_const s e
  have hc : Continuous fun s => Real.log h + Log.L e (s + e) :=
    continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hc1 : Continuous fun s => Log.L1 e (s + e) :=
    continuous_iff_continuousAt.2 fun s => (hd2 s).continuousAt
  have hc2 : Continuous fun s => Log.L2 e (s + e) :=
    (Log.L2_cont he).comp (continuous_id.add continuous_const)
  have hθ1 : Continuous Log.θ1 :=
    continuous_iff_continuousAt.2 fun s => (Log.θ_d2 s).continuousAt
  have hv : ∀ s, 0 ≤ s → Real.log h + Log.L e (s + e) = Real.log (h / (s + e)) := by
    intro s hs
    rw [Log.L_eq (by linarith), Real.log_div hh0.ne' (by positivity)]
    ring
  have hi : ∀ s, 0 ≤ s → 0 ≤ (s + e)⁻¹ ∧ (s + e)⁻¹ ≤ e⁻¹ := fun s hs =>
    ⟨by positivity, inv_anti₀ he (by linarith)⟩
  refine ⟨fun s => Log.θ (Real.log h + Log.L e (s + e)),
    fun s => Log.θ1 (Real.log h + Log.L e (s + e)) * Log.L1 e (s + e),
    fun s => Log.θ2 (Real.log h + Log.L e (s + e)) * Log.L1 e (s + e) ^ 2 +
      Log.θ1 (Real.log h + Log.L e (s + e)) * Log.L2 e (s + e),
    fun β Q hβ h9 h3 => ⟨fun s => (Log.θ_d1 _).comp s (hd s), fun s => ?_, ?_,
      fun s _ => (Log.θ_bd _).1, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · refine (((Log.θ_d2 _).comp s (hd s)).mul (hd2 s)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · exact ((Log.θ2_cont.comp hc).mul (hc1.pow 2)).add ((hθ1.comp hc).mul hc2)
  · rw [Log.L1_eq (by linarith [hs.1]), Log.L2_eq (by linarith [hs.1])]
    exact Log.ar1 (Log.θ1_mem _).1 (Log.θ1_mem _).2 (Log.θ2_mem _).1
  · rw [Log.L1_eq (by linarith [hs.1]), Log.L2_eq (by linarith [hs.1])]
    exact Log.ar2 (Log.θ1_mem _).2 (Log.θ2_mem _).2 (hi s hs.1).1 he (hi s hs.1).2 h9
  · rw [Log.L1_eq (by linarith [hs.1])]
    exact Log.ar3 (Log.θ1_mem _).1 (Log.θ1_mem _).2 (hi s hs.1).1 he (hi s hs.1).2 hβ h3
  · have hs0 : 0 ≤ s := hh0.le.trans hs
    refine ite_eq_left ?_
    rw [hv s hs0]
    exact Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  · have h1 := (Log.θ_bd (Real.log h + Log.L e (s + e))).2.1
    rw [← hv s hs.1]
    linarith
  · refine (Log.θ_bd _).2.2.trans ?_
    rw [hv s hs.1]
    have hs0 := hs.1
    refine max_le (Real.log_le_log (by positivity) ?_) (Real.log_nonneg ?_)
    · exact div_le_div_of_nonneg_left hh0.le he (by linarith)
    · exact (one_le_div he).2 heh.le

end Reg

end

/-! ### Inward directions and volumes of balls -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Seg

/-- near a point with `ρ ≤ 0`, short segments from `{ρ ≤ 0}` in directions near `X` enter
`{ρ < 0}` -/
private theorem loc {ρ : E d → ℝ} {X : E d → E d} (hρ : ContDiff ℝ 1 ρ) (hX : Continuous X)
    (x₀ : E d)
    (h₀ : ρ x₀ < 0 ∨ fderiv ℝ ρ x₀ (X x₀) < 0) :
    ∃ ε > 0, ∀ x ∈ ball x₀ ε, ρ x ≤ 0 → ∀ w : E d, ‖w‖ < ε → ∀ τ ∈ Ioo 0 ε,
      ρ (x + τ • (X x + w)) < 0 := by
  have hc : Continuous fun p : E d × E d × ℝ => p.1 + p.2.2 • (X p.1 + p.2.1) := by fun_prop
  have hd := hρ.continuous_fderiv one_ne_zero
  rcases h₀ with h | h
  · have hf : Continuous fun p : E d × E d × ℝ => ρ (p.1 + p.2.2 • (X p.1 + p.2.1)) :=
      hρ.continuous.comp hc
    have hev : ∀ᶠ p in 𝓝 (x₀, (0 : E d), (0 : ℝ)), ρ (p.1 + p.2.2 • (X p.1 + p.2.1)) < 0 :=
      hf.continuousAt.eventually_lt_const (by simpa using h)
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun x hx _ w hw τ hτ => H (y := (x, w, τ)) ?_⟩
    simpa [Prod.dist_eq, abs_of_pos hτ.1] using ⟨mem_ball.1 hx, hw, hτ.2⟩
  · have hf : Continuous fun p : E d × E d × ℝ =>
        fderiv ℝ ρ (p.1 + p.2.2 • (X p.1 + p.2.1)) (X p.1 + p.2.1) :=
      (hd.comp hc).clm_apply (by fun_prop)
    have hev : ∀ᶠ p in 𝓝 (x₀, (0 : E d), (0 : ℝ)),
        fderiv ℝ ρ (p.1 + p.2.2 • (X p.1 + p.2.1)) (X p.1 + p.2.1) < 0 :=
      hf.continuousAt.eventually_lt_const (by simpa using h)
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun x hx hx0 w hw τ hτ => ?_⟩
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ρ (x + s • (X x + w)))
        (fderiv ℝ ρ (x + s • (X x + w)) (X x + w)) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => x + s • (X x + w)) (X x + w) s := by
        simpa using ((hasDerivAt_id s).smul_const (X x + w)).const_add x
      exact ((hρ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s h1
    obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope _ _ hτ.1
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s _ => hder s
    have h2 : fderiv ℝ ρ (x + s • (X x + w)) (X x + w) < 0 := by
      refine H (y := (x, w, s)) ?_
      simpa [Prod.dist_eq, abs_of_pos hs.1] using ⟨mem_ball.1 hx, hw, hs.2.trans hτ.2⟩
    rw [hs', sub_zero, zero_smul, add_zero] at h2
    have h3 := (div_neg_iff.1 h2).resolve_left fun h => absurd h.2 hτ.1.not_gt
    linarith [h3.1]

/-- `ρ ≤ 0` on the closed domain -/
private theorem closure_le (D : C2Domain d) {x : E d} (hx : x ∈ closure D.carrier) : D.ρ x ≤ 0 := by
  have h : closure D.carrier ⊆ {x | D.ρ x ≤ 0} :=
    closure_minimal (fun y hy => by
      rw [D.carrier_eq] at hy
      exact le_of_lt (mem_ofPred.1 hy))
      (isClosed_le D.contDiff_ρ.continuous continuous_const)
  exact h hx

/-- volume of a ball -/
private theorem vol_ball (x : E d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E d)).real (ball x r) =
      r ^ d * (volume : Measure (E d)).real (ball 0 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]

/-- the unit ball has positive volume -/
private theorem vol_one : 0 < (volume : Measure (E d)).real (ball 0 1) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

end Seg

/-- a field `X` pointing into the domain: from every point of the closed domain, all segments with
directions near `X x` stay in the domain -/
private theorem inward (D : C2Domain d) : ∃ (X : E d → E d) (c s₀ L : ℝ), Continuous X ∧ 0 < c ∧ 0 <
    s₀ ∧
    s₀ ≤ 1 ∧ (∀ x ∈ closure D.carrier, ‖X x‖ + c ≤ L) ∧
    ∀ x ∈ closure D.carrier, ∀ v : E d, ‖v‖ ≤ 1 → ∀ τ ∈ Ioc 0 s₀,
      x + τ • (X x + c • v) ∈ D.carrier := by
  have hρ : ContDiff ℝ 1 D.ρ := D.contDiff_ρ.of_le one_le_two
  let X : E d → E d := fun x => -(InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ D.ρ x)
  have hX : Continuous X := ((InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hρ.continuous_fderiv one_ne_zero)).neg
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  have key : ∃ ε > 0, ∀ x ∈ closure D.carrier, D.ρ x ≤ 0 → ∀ w : E d, ‖w‖ < ε →
      ∀ τ ∈ Ioo 0 ε, D.ρ (x + τ • (X x + w)) < 0 := by
    refine hK.induction_on (p := fun S => ∃ ε > 0, ∀ x ∈ S, D.ρ x ≤ 0 → ∀ w : E d, ‖w‖ < ε →
      ∀ τ ∈ Ioo 0 ε, D.ρ (x + τ • (X x + w)) < 0) ⟨1, one_pos, by simp⟩
      (fun s t hst ⟨ε, hε, h⟩ => ⟨ε, hε, fun x hx => h x (hst hx)⟩) ?_ fun x₀ hx₀ => ?_
    · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', lt_min hε hε', ?_⟩
      rintro x (hx | hx) hx0 w hw τ hτ
      · exact h x hx hx0 w (hw.trans_le (min_le_left _ _)) τ
          ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
      · exact h' x hx hx0 w (hw.trans_le (min_le_right _ _)) τ
          ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    · have h₀ : D.ρ x₀ < 0 ∨ fderiv ℝ D.ρ x₀ (X x₀) < 0 := by
        refine (Seg.closure_le D hx₀).lt_or_eq.imp_right fun h => ?_
        have h1 : fderiv ℝ D.ρ x₀ (X x₀) = -‖fderiv ℝ D.ρ x₀‖ ^ 2 := by
          rw [map_neg, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
            LinearIsometryEquiv.norm_map]
        have h2 := norm_pos_iff.2 (D.fderiv_ne_zero x₀ h)
        rw [h1]
        exact neg_neg_of_pos (by positivity)
      obtain ⟨ε, hε, h⟩ := Seg.loc hρ hX x₀ h₀
      exact ⟨ball x₀ ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε), ε, hε, h⟩
  obtain ⟨ε, hε, h⟩ := key
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hX.continuousOn
  refine ⟨X, ε / 2, min (ε / 2) 1, B + ε / 2, hX, half_pos hε, lt_min (half_pos hε) one_pos,
    min_le_right _ _, fun x hx => by linarith [hB x hx], fun x hx v hv τ hτ => ?_⟩
  rw [D.carrier_eq]
  refine h x hx (Seg.closure_le D hx) _ ?_ τ
    ⟨hτ.1, (hτ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε)⟩
  rw [norm_smul, Real.norm_of_nonneg (half_pos hε).le]
  exact (mul_le_of_le_one_right (half_pos hε).le hv).trans_lt (half_lt_self hε)

/-- balls centred in the closed domain have a fixed portion of their volume in the domain -/
private theorem vol_lower (D : C2Domain d) : ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ x₀ ∈ closure D.carrier, ∀ r, 0 < r → r ≤ r₀ → c * r ^ d ≤ (om D).real (ball x₀ r) := by
  obtain ⟨X, c, s₀, L, -, hc, hs, hs1, hL, H⟩ := inward D
  have hL' : 0 < |L| + 1 := by positivity
  refine ⟨(s₀ / (|L| + 1) * c) ^ d * (volume : Measure (E d)).real (ball 0 1), 1,
    mul_pos (by positivity) Seg.vol_one, one_pos, le_rfl, fun x₀ hx₀ r hr hr1 => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = r * (s₀ / (|L| + 1)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτs : τ ≤ s₀ := by
    rw [hτ]
    have : s₀ / (|L| + 1) ≤ s₀ := div_le_self hs.le (by linarith [abs_nonneg L])
    exact (mul_le_of_le_one_left (by positivity) hr1).trans this
  have hτL : τ * L < r := by
    have h1 : τ * (|L| + 1) = r * s₀ := by rw [hτ]; field_simp
    have h2 : τ * L ≤ τ * |L| := mul_le_mul_of_nonneg_left (le_abs_self L) hτ0.le
    have h3 : r * s₀ ≤ r := mul_le_of_le_one_right hr.le hs1
    linarith
  have hsub : ball (x₀ + τ • X x₀) (τ * c) ⊆ ball x₀ r ∩ D.carrier := by
    intro z hz
    obtain ⟨v, hv⟩ : ∃ v, v = (τ * c)⁻¹ • (z - (x₀ + τ • X x₀)) := ⟨_, rfl⟩
    have hτc : 0 < τ * c := mul_pos hτ0 hc
    have hv1 : ‖v‖ ≤ 1 := by
      rw [hv, norm_smul, Real.norm_of_nonneg (inv_pos.2 hτc).le, inv_mul_le_one₀ hτc]
      exact (mem_ball_iff_norm.1 hz).le
    have hz' : z = x₀ + τ • (X x₀ + c • v) := by
      rw [smul_add, smul_smul, hv, smul_inv_smul₀ hτc.ne']
      abel
    refine ⟨?_, hz' ▸ H x₀ hx₀ v hv1 τ ⟨hτ0, hτs⟩⟩
    rw [mem_ball_iff_norm, hz', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ0.le]
    refine (mul_le_mul_of_nonneg_left ?_ hτ0.le).trans_lt hτL
    refine ((norm_add_le _ _).trans (add_le_add_right ?_ _)).trans (hL x₀ hx₀)
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_of_le_one_right hc.le hv1
  have h1 := measureReal_mono (μ := (volume : Measure (E d))) hsub
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  rw [Seg.vol_ball _ (mul_pos hτ0 hc)] at h1
  rw [measureReal_restrict_apply measurableSet_ball]
  refine le_of_eq_of_le ?_ h1
  rw [hτ]
  ring

/-- volumes of balls and of spherical shells -/
private theorem vol_upper (D : C2Domain d) : ∃ V : ℝ, 0 < V ∧ ∀ (x₀ : E d) (r : ℝ), 0 < r →
    (om D).real (ball x₀ r) ≤ V * r ^ d ∧ ∀ θ ∈ Ioo (0 : ℝ) 1,
      (om D).real (ball x₀ r) ≤ (om D).real (ball x₀ (θ * r)) + V * (1 - θ ^ d) * r ^ d := by
  have hle : ∀ (x₀ : E d) (r : ℝ) (S : Set (E d)), S ⊆ ball x₀ r →
      (om D).real S ≤ (volume : Measure (E d)).real S := fun x₀ r S hS =>
    ENNReal.toReal_mono ((measure_mono hS).trans_lt measure_ball_lt_top).ne
      (Measure.restrict_apply_le _ _)
  refine ⟨(volume : Measure (E d)).real (ball 0 1), Seg.vol_one, fun x₀ r hr => ⟨?_, ?_⟩⟩
  · refine (hle x₀ r _ subset_rfl).trans_eq ?_
    rw [Seg.vol_ball _ hr, mul_comm]
  · intro θ hθ
    have hsub : ball x₀ (θ * r) ⊆ ball x₀ r :=
      ball_subset_ball (mul_le_of_le_one_left hr.le hθ.2.le)
    have hfin : (om D) (ball x₀ r) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    have h1 := hle x₀ r (ball x₀ r \ ball x₀ (θ * r)) sdiff_subset
    rw [measureReal_sdiff hsub measurableSet_ball hfin,
      measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne, Seg.vol_ball _ hr,
      Seg.vol_ball _ (mul_pos hθ.1 hr), mul_pow] at h1
    linarith

end Reg

end

/-! ### The Faber–Krahn inequality -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace FK

/-- the domain is covered by finitely many patches, each with a common cone of directions -/
private lemma patches (D : C2Domain d) : ∃ (ι : Type) (_ : Fintype ι) (P : ι → Set (E d))
    (a : ι → E d) (δ : ι → ℝ), D.carrier = ⋃ b, P b ∧ ∀ b, MeasurableSet (P b) ∧
      P b ⊆ D.carrier ∧ 0 < δ b ∧ ∀ x ∈ P b, ∀ w ∈ ball (a b) (δ b), ∀ t ∈ Ioc (0 : ℝ) 1,
        x + t • w ∈ D.carrier := by
  obtain ⟨I, r, a, δ, hcov, hI⟩ := MathlibExt.Analysis.PDE.WeakMollification.finite_cone_cover
    (isBoundedLipschitzDomain_of_C2 D)
  refine ⟨I, inferInstance, fun b => D.carrier ∩ ball (b : E d) (r b), fun b => a b,
    fun b => δ b, ?_, fun b => ⟨D.isOpen.measurableSet.inter measurableSet_ball,
      inter_subset_left, (hI b b.2).2.1,
      fun x hx => (hI b b.2).2.2 x ⟨subset_closure hx.1, hx.2⟩⟩⟩
  rw [← inter_iUnion]
  refine (inter_eq_left.2 fun x hx => ?_).symm
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov (subset_closure hx))
  exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩

/-- the Cauchy–Schwarz inequality on a finite measure space -/
private lemma lint_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ≥0∞)
    (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ x, f x ∂μ) ^ 2 ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ univ ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
        rw [mul_comm]

/-- a directional derivative is bounded by the partial derivatives -/
private lemma fderiv_sq_le (ψ : E d → ℝ) (y w : E d) :
    fderiv ℝ ψ y w ^ 2 ≤ ‖w‖ ^ 2 * ∑ i, partialDeriv i ψ y ^ 2 := by
  have h2 : fderiv ℝ ψ y w = ∑ i, w i * partialDeriv i ψ y := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [partialDeriv]
  rw [h2, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- the square of the gradient on the domain, extended by zero -/
private noncomputable def gs (D : C2Domain d) (ψ : E d → ℝ) : E d → ℝ≥0∞ :=
  D.carrier.indicator fun y => ENNReal.ofReal (∑ i, partialDeriv i ψ y ^ 2)

private lemma gs_meas (D : C2Domain d) {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) : Measurable (gs D ψ) :=
  (Finset.measurable_sum _ fun i _ => ((pd_cont h1 i).measurable.pow_const 2)).ennreal_ofReal
    |>.indicator D.isOpen.measurableSet

private lemma gs_int (D : C2Domain d) {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) :
    ∫⁻ y, gs D ψ y = ENNReal.ofReal (∑ i, n2 (om D) (partialDeriv i ψ) ^ 2) := by
  have h (i : Fin d) := cont_memLp D (pd_cont h1 i)
  unfold gs
  rw [lintegral_indicator D.isOpen.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => (h i).integrable_sq)
      (.of_forall fun y => Finset.sum_nonneg fun i _ => sq_nonneg _),
    integral_finsetSum _ fun i _ => (h i).integrable_sq]
  simp only [n2_sq (h _)]

/-- the fundamental theorem along a ray, squared -/
private lemma ray_sq (D : C2Domain d) {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) {x w : E d} {s M : ℝ}
    (hs : 0 < s) (hM : ‖w‖ ≤ M) (hx : ∀ t ∈ Ioc 0 s, x + t • w ∈ D.carrier) :
    ‖ψ x - ψ (x + s • w)‖ₑ ^ 2 ≤
      ENNReal.ofReal (s * M ^ 2) * ∫⁻ t in Ioc 0 s, gs D ψ (x + t • w) := by
  have hdc : Continuous (fderiv ℝ ψ) := h1.continuous_fderiv one_ne_zero
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ψ (x + t • w)) (fderiv ℝ ψ (x + t • w) w) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact ((h1.differentiable one_ne_zero) (x + t • w)).hasFDerivAt.comp_hasDerivAt t h2
  have hcont : Continuous fun t : ℝ => fderiv ℝ ψ (x + t • w) w :=
    (hdc.comp (by fun_prop)).clm_apply continuous_const
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => hder t) (hcont.intervalIntegrable _ _)
  simp only [zero_smul, add_zero] at hF
  rw [← eNorm_neg, neg_sub, ← hF, intervalIntegral.integral_of_le hs.le]
  refine (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans ?_
  refine (lint_sq_le _ hcont.eNorm.measurable.aemeasurable).trans ?_
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hs.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [gs, indicator_of_mem (hx t ht), Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg M), sq_abs]
  refine ENNReal.ofReal_le_ofReal ((fderiv_sq_le ψ _ w).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM 2)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- translations of a smooth function -/
private lemma trans_smooth (D : C2Domain d) {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) {P : Set (E d)}
    (hPm : MeasurableSet P) {w : E d} {s M : ℝ} (hs : 0 < s) (hM : ‖w‖ ≤ M)
    (hx : ∀ x ∈ P, ∀ t ∈ Ioc 0 s, x + t • w ∈ D.carrier) :
    ∫⁻ x in P, ‖ψ x - ψ (x + s • w)‖ₑ ^ 2 ≤
      ENNReal.ofReal (s ^ 2 * M ^ 2 * ∑ i, n2 (om D) (partialDeriv i ψ) ^ 2) := by
  have hm : Measurable fun q : E d × ℝ => gs D ψ (q.1 + q.2 • w) :=
    (gs_meas D h1).comp (by fun_prop)
  calc ∫⁻ x in P, ‖ψ x - ψ (x + s • w)‖ₑ ^ 2
      ≤ ∫⁻ x in P, ENNReal.ofReal (s * M ^ 2) * ∫⁻ t in Ioc 0 s, gs D ψ (x + t • w) :=
        setLIntegral_mono' hPm fun x hxP => ray_sq D h1 hs hM (hx x hxP)
    _ ≤ ∫⁻ x, ENNReal.ofReal (s * M ^ 2) * ∫⁻ t in Ioc 0 s, gs D ψ (x + t • w) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (s * M ^ 2) * ∫⁻ t in Ioc 0 s, ∫⁻ x, gs D ψ (x + t • w) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        exact hm.aemeasurable
    _ = _ := by
        simp only [lintegral_add_right_eq_self (gs D ψ), gs_int D h1, lintegral_const]
        rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          mul_comm (ENNReal.ofReal (∑ i, _)), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- translations of an `H¹(Ω)` function -/
private lemma trans_H1 (D : C2Domain d) {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du)
    {P : Set (E d)} (hPm : MeasurableSet P) (hP : P ⊆ D.carrier) {w : E d} {s M : ℝ}
    (hs : 0 < s) (hM : ‖w‖ ≤ M) (hx : ∀ x ∈ P, ∀ t ∈ Ioc 0 s, x + t • w ∈ D.carrier) :
    ∫⁻ x in P, ‖u x - u (x + s • w)‖ₑ ^ 2 ≤
      ENNReal.ofReal (s ^ 2 * M ^ 2 * ∑ i, n2 (om D) (Du i) ^ 2) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.approx
  obtain ⟨φ, hφ, hae⟩ := h0.exists_ae
  have hb : Tendsto (fun k => ENNReal.ofReal (s ^ 2 * M ^ 2 *
      ∑ i, n2 (om D) (partialDeriv i (ψ (φ k))) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (s ^ 2 * M ^ 2 * ∑ i, n2 (om D) (Du i) ^ 2))) :=
    ENNReal.tendsto_ofReal ((tendsto_finsetSum _ fun i _ =>
      ((h1 i).n2.comp hφ.tendsto_atTop).pow 2).const_mul _)
  have hae' : ∀ᵐ x ∂volume.restrict P,
      Tendsto (fun k => ψ (φ k) (x + s • w)) atTop (𝓝 (u (x + s • w))) := by
    have h2 := (ae_restrict_iff' D.isOpen.measurableSet).1 hae
    have h3 := (measurePreserving_add_right (volume : Measure (E d))
      (s • w)).quasiMeasurePreserving.ae h2
    filter_upwards [ae_restrict_of_ae h3, ae_restrict_mem hPm] with x h4 hxP
    exact h4 (hx x hxP s ⟨hs, le_rfl⟩)
  have hlim : ∀ᵐ x ∂volume.restrict P, Tendsto (fun k => ‖ψ (φ k) x - ψ (φ k) (x + s • w)‖ₑ ^ 2)
      atTop (𝓝 (‖u x - u (x + s • w)‖ₑ ^ 2)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hP hae, hae'] with x h4 h5
    exact ((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_eNorm.tendsto _).comp
      (h4.sub h5))
  have hc (k : ℕ) : Continuous (ψ (φ k)) := (hψ _).smooth.continuous
  calc ∫⁻ x in P, ‖u x - u (x + s • w)‖ₑ ^ 2
      = ∫⁻ x in P, liminf (fun k => ‖ψ (φ k) x - ψ (φ k) (x + s • w)‖ₑ ^ 2) atTop :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ x in P, ‖ψ (φ k) x - ψ (φ k) (x + s • w)‖ₑ ^ 2) atTop :=
        lintegral_liminf_le fun k =>
          ((hc k).sub ((hc k).comp (by fun_prop))).eNorm.measurable.pow_const 2
    _ ≤ _ := (liminf_le_liminf (.of_forall fun k =>
        trans_smooth D (hψ _).smooth hPm hs hM hx)).trans hb.liminf_eq.le

/-- the volume of the set of directions that lead from `x` into `N` -/
private lemma vol_dir (N : Set (E d)) {s : ℝ} (hs : 0 < s) (x : E d) :
    volume {w : E d | x + s • w ∈ N} = ENNReal.ofReal (s ^ d)⁻¹ * volume N := by
  have h1 : {w : E d | x + s • w ∈ N} = (s • ·) ⁻¹' ((x + ·) ⁻¹' N) := rfl
  rw [h1, Measure.addHaar_preimage_smul _ hs.ne', finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), measure_preimage_add]

/-- **The local estimate.** If the set where `u ≠ 0` is so small that at least half of the
directions lead out of it, then `u` is bounded by its increments in these directions. -/
private lemma patch (D : C2Domain d) {P : Set (E d)} (hPm : MeasurableSet P) (hP : P ⊆ D.carrier)
    {a : E d} {δ s : ℝ} (hδ : 0 < δ) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : ∀ x ∈ P, ∀ w ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • w ∈ D.carrier)
    {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {S : Set (E d)}
    (hu : ∀ᵐ x ∂om D, x ∉ S → u x = 0)
    (hS : (om D) S ≤ ENNReal.ofReal (s ^ d) * (volume (ball a δ) / 2)) :
    ∫⁻ x in P, ‖u x‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal (s ^ 2 * (‖a‖ + δ) ^ 2 * ∑ i, n2 (om D) (Du i) ^ 2) := by
  set Q := ENNReal.ofReal (s ^ 2 * (‖a‖ + δ) ^ 2 * ∑ i, n2 (om D) (Du i) ^ 2)
  set V := volume (ball a δ) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ hδ).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hum := h.mem.aestronglyMeasurable
  set v := hum.mk u
  have hvm : Measurable v := hum.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[om D] v := hum.ae_eq_mk
  have hv : H1 D v Du := h.congr huv fun _ => .rfl
  set N : Set (E d) := D.carrier ∩ {y | v y ≠ 0} with hN
  have hNm : MeasurableSet N :=
    D.isOpen.measurableSet.inter (hvm (measurableSet_singleton 0).compl)
  have hNS : volume N ≤ (om D) S := by
    have h1 : volume N = om D {y | v y ≠ 0} := by
      rw [om, Measure.restrict_apply' D.isOpen.measurableSet, inter_comm]
    rw [h1]
    refine measure_mono_ae ?_
    filter_upwards [hu, huv] with x h2 h3 h4
    by_contra h5
    exact h4 (h3 ▸ h2 h5)
  have hdir (x : E d) : volume {w : E d | x + s • w ∈ N} ≤ V / 2 := by
    rw [vol_dir N hs.1]
    refine (mul_le_mul_right (hNS.trans hS) _).trans (le_of_eq ?_)
    have : 0 < s ^ d := pow_pos hs.1 d
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ this.ne',
      ENNReal.ofReal_one, one_mul]
  have hlow : ∀ x ∈ P, V / 2 * ‖v x‖ₑ ^ 2 ≤ ∫⁻ w in ball a δ, ‖v x - v (x + s • w)‖ₑ ^ 2 := by
    intro x hxP
    have hm : MeasurableSet {w : E d | x + s • w ∈ N} :=
      hNm.preimage (by fun_prop : Measurable fun w : E d => x + s • w)
    calc V / 2 * ‖v x‖ₑ ^ 2
        ≤ volume (ball a δ \ {w : E d | x + s • w ∈ N}) * ‖v x‖ₑ ^ 2 := by
          refine mul_le_mul_left ?_ _
          refine le_trans ?_ le_measure_sdiff
          rw [← hV]
          refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (hdir x) V)
          exact (ENNReal.sub_half hVt).symm
      _ = ∫⁻ w in ball a δ \ {w : E d | x + s • w ∈ N}, ‖v x‖ₑ ^ 2 := by
          rw [setLIntegral_const, mul_comm]
      _ = ∫⁻ w in ball a δ \ {w : E d | x + s • w ∈ N}, ‖v x - v (x + s • w)‖ₑ ^ 2 := by
          refine setLIntegral_congr_fun (measurableSet_ball.diff hm) fun w hw => ?_
          have h1 : v (x + s • w) = 0 := by
            by_contra h2
            exact hw.2 ⟨hx x hxP w hw.1 s hs, h2⟩
          simp only [h1, sub_zero]
      _ ≤ _ := lintegral_mono_set sdiff_subset
  have hswap : Measurable fun q : E d × E d => ‖v q.1 - v (q.1 + s • q.2)‖ₑ ^ 2 :=
    ((hvm.comp measurable_fst).sub (hvm.comp (by fun_prop))).eNorm.pow_const 2
  have hmain : V / 2 * ∫⁻ x in P, ‖v x‖ₑ ^ 2 ≤ V * Q := by
    calc V / 2 * ∫⁻ x in P, ‖v x‖ₑ ^ 2 = ∫⁻ x in P, V / 2 * ‖v x‖ₑ ^ 2 :=
          (lintegral_const_mul _ (hvm.eNorm.pow_const 2)).symm
      _ ≤ ∫⁻ x in P, ∫⁻ w in ball a δ, ‖v x - v (x + s • w)‖ₑ ^ 2 :=
          setLIntegral_mono' hPm hlow
      _ = ∫⁻ w in ball a δ, ∫⁻ x in P, ‖v x - v (x + s • w)‖ₑ ^ 2 :=
          lintegral_lintegral_swap hswap.aemeasurable
      _ ≤ ∫⁻ _ in ball a δ, Q := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          refine trans_H1 D hv hPm hP hs.1 ?_ fun x hxP t ht =>
            hx x hxP w hw t ⟨ht.1, ht.2.trans hs.2⟩
          have := norm_add_le (w - a) a
          rw [sub_add_cancel] at this
          rw [mem_ball, dist_eq_norm] at hw
          linarith
      _ = V * Q := by rw [setLIntegral_const, mul_comm]
  have huv' : ∫⁻ x in P, ‖u x‖ₑ ^ 2 = ∫⁻ x in P, ‖v x‖ₑ ^ 2 :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hP huv).mono fun x hx => by
      simp only [hx])
  rw [huv']
  have h2 : V * ∫⁻ x in P, ‖v x‖ₑ ^ 2 ≤ V * (2 * Q) := by
    calc V * ∫⁻ x in P, ‖v x‖ₑ ^ 2 = 2 * (V / 2 * ∫⁻ x in P, ‖v x‖ₑ ^ 2) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ ≤ 2 * (V * Q) := mul_le_mul_right hmain 2
      _ = V * (2 * Q) := by ring
  exact (ENNReal.mul_le_mul_iff_right hV0 hVt).1 h2

/-- the square integral as a lower integral -/
private lemma lint_sq {D : C2Domain d} {u : E d → ℝ} (hu : MemLp u 2 (om D)) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 ∂om D = ENNReal.ofReal (∫ x, u x ^ 2 ∂om D) := by
  rw [ofReal_integral_eq_lintegral_ofReal hu.integrable_sq (.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- the estimate on the scale `s`, for sets of measure at most `c * s ^ d` -/
private lemma scale (D : C2Domain d) : ∃ A K : ℝ, 0 ≤ A ∧ 1 ≤ K ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d),
      (∀ᵐ x ∂om D, x ∉ S → u x = 0) → ∀ s ∈ Ioc (0 : ℝ) 1, K * (om D).real S ≤ s ^ d →
      ∫ x, u x ^ 2 ∂om D ≤ A * s ^ 2 * ∑ i, ∫ x, Du i x ^ 2 ∂om D := by
  obtain ⟨ι, _, P, a, δ, hcov, hP⟩ := patches D
  have hV (b : ι) : 0 < volume.real (ball (a b) (δ b)) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (hP b).2.2.1).ne' measure_ball_lt_top.ne
  refine ⟨∑ b, 2 * (‖a b‖ + δ b) ^ 2, 1 + ∑ b, 2 / volume.real (ball (a b) (δ b)),
    Finset.sum_nonneg fun b _ => by positivity,
    le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => (div_pos two_pos (hV b)).le),
    fun u Du h S hu s hs hS => ?_⟩
  have hJ : ∑ i, ∫ x, Du i x ^ 2 ∂om D = ∑ i, n2 (om D) (Du i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (n2_sq (h.memD i)).symm
  have hJ0 : 0 ≤ ∑ i, n2 (om D) (Du i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSb (b : ι) : (om D) S ≤ ENNReal.ofReal (s ^ d) * (volume (ball (a b) (δ b)) / 2) := by
    have h1 : 2 / volume.real (ball (a b) (δ b)) * (om D).real S ≤ s ^ d := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg) hS
      have := Finset.single_le_sum (f := fun b => 2 / volume.real (ball (a b) (δ b)))
        (fun b _ => (div_pos two_pos (hV b)).le) (Finset.mem_univ b)
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (hV b)] at h1
    have h2 : (om D).real S ≤ s ^ d * (volume.real (ball (a b) (δ b)) / 2) := by linarith
    have h3 : ENNReal.ofReal (volume.real (ball (a b) (δ b)) / 2) =
        volume (ball (a b) (δ b)) / 2 := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ofReal_measureReal measure_ball_lt_top.ne,
        ENNReal.ofReal_ofNat]
    rw [← h3, ← ENNReal.ofReal_mul (pow_nonneg hs.1.le d),
      ← ofReal_measureReal (measure_ne_top _ S)]
    exact ENNReal.ofReal_le_ofReal h2
  have hmain : ENNReal.ofReal (∫ x, u x ^ 2 ∂om D) ≤
      ENNReal.ofReal ((∑ b, 2 * (‖a b‖ + δ b) ^ 2) * s ^ 2 * ∑ i, n2 (om D) (Du i) ^ 2) := by
    have hle : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂om D ≤ ∑ b, ∫⁻ x in P b, ‖u x‖ₑ ^ 2 := by
      rw [om, hcov]
      exact (lintegral_iUnion_le _ _).trans (tsum_fintype _).le
    rw [← lint_sq h.mem]
    refine hle.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
    refine Finset.sum_le_sum fun b _ => ?_
    refine (patch D (hP b).1 (hP b).2.1 (hP b).2.2.1 hs (hP b).2.2.2 h hu (hSb b)).trans
      (le_of_eq ?_)
    refine (congrArg (· * ENNReal.ofReal _) (ENNReal.ofReal_ofNat 2).symm).trans ?_
    rw [← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [hJ]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg
    (Finset.sum_nonneg fun b _ => by positivity) (sq_nonneg _)) hJ0)).1 hmain

end FK

/-- the Faber–Krahn inequality: a function that vanishes outside a small set is small -/
private theorem faber_krahn (D : C2Domain d) (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d), MeasurableSet S →
      (∀ᵐ x ∂om D, x ∉ S → u x = 0) →
      ∫ x, u x ^ 2 ∂om D ≤ C * (om D).real S ^ (2 / (d : ℝ)) *
        ((∫ x, u x ^ 2 ∂om D) + ∑ i, ∫ x, Du i x ^ 2 ∂om D) := by
  obtain ⟨A, K, hA, hK, h⟩ := FK.scale D
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨(A + 1) * K ^ (2 / (d : ℝ)), by positivity, fun u Du hu S _ hS => ?_⟩
  have hm0 : 0 ≤ (om D).real S := measureReal_nonneg
  have hI0 : 0 ≤ ∫ x, u x ^ 2 ∂om D := integral_nonneg fun x => sq_nonneg _
  have hJ0 : 0 ≤ ∑ i, ∫ x, Du i x ^ 2 ∂om D :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  rw [mul_assoc (A + 1), ← Real.mul_rpow hK0 hm0]
  set s := (K * (om D).real S) ^ (1 / (d : ℝ)) with hsdef
  have hKS : 0 ≤ K * (om D).real S := mul_nonneg hK0 hm0
  have hs0 : 0 ≤ s := Real.rpow_nonneg hKS _
  have hs2 : (K * (om D).real S) ^ (2 / (d : ℝ)) = s ^ 2 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hKS]
    congr 1
    push_cast
    ring
  have hsd : s ^ d = K * (om D).real S := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hKS, one_div_mul_cancel hd', Real.rpow_one]
  rw [hs2]
  rcases hm0.eq_or_lt with h0 | h0
  · have h1 : (om D) S = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm
    have h2 : ∫ x, u x ^ 2 ∂om D = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hS, measure_eq_zero_iff_ae_notMem.1 h1] with x h3 h4
      simp [h3 h4]
    rw [h2]
    positivity
  · have hs1 : 0 < s := Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans_le hK) h0) _
    have hAs : 0 ≤ A * s ^ 2 := by positivity
    rcases le_or_gt s 1 with h1 | h1
    · refine (h u Du hu S hS s ⟨hs1, h1⟩ hsd.ge).trans ?_
      nlinarith [mul_nonneg hAs hI0, mul_nonneg (sq_nonneg s) hI0, mul_nonneg (sq_nonneg s) hJ0]
    · have h2 : 1 ≤ s ^ 2 := one_le_pow₀ h1.le
      nlinarith [mul_nonneg hAs hI0, mul_nonneg hAs hJ0, mul_nonneg (sq_nonneg s) hJ0,
        mul_le_mul_of_nonneg_right h2 hI0]

end Reg

end

/-! ### A local Poincaré inequality -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Poi

private lemma sum_abs_nonneg (G : Fin d → E d → ℝ) (y : E d) : 0 ≤ ∑ i, |G i y| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- a directional derivative is bounded by the partial derivatives -/
private lemma fderiv_le (ψ : E d → ℝ) (y w : E d) :
    |fderiv ℝ ψ y w| ≤ ‖w‖ * ∑ i, |partialDeriv i ψ y| := by
  have h2 : fderiv ℝ ψ y w = ∑ i, w i * partialDeriv i ψ y := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [partialDeriv]
  rw [h2, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le w i) (abs_nonneg _)

/-- Fatou's lemma for an almost everywhere convergent sequence -/
private lemma lint_le_of_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞} {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hm : ∀ k, AEMeasurable (F k) μ) (h : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (ha : ∀ k, ∫⁻ x, F k x ∂μ ≤ a k) (hab : Tendsto a atTop (𝓝 b)) : ∫⁻ x, G x ∂μ ≤ b := by
  calc ∫⁻ x, G x ∂μ = ∫⁻ x, liminf (fun k => F k x) atTop ∂μ :=
        lintegral_congr_ae (h.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ x, F k x ∂μ) atTop := lintegral_liminf_le' hm
    _ ≤ liminf a atTop := liminf_le_liminf (.of_forall ha)
    _ = b := hab.liminf_eq

/-- the `L²` norm as a lower integral -/
private lemma lint_sq_n2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (n2 μ f) ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero
    hf.aestronglyMeasurable
  rw [← eLpNorm_eq_n2 hf]
  simpa using h.symm

/-- the fundamental theorem along a segment, squared -/
private lemma ray_sq {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) {W : Set (E d)} {x z : E d} {M : ℝ}
    (hM : ‖z - x‖ ≤ M) (hx : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (z - x) ∈ W) :
    ‖ψ x - ψ z‖ₑ ^ 2 ≤ ENNReal.ofReal M ^ 2 * ∫⁻ t in Ioo (0 : ℝ) 1,
      W.indicator (fun y => ‖∑ i, |partialDeriv i ψ y|‖ₑ ^ 2) (x + t • (z - x)) := by
  have hdc : Continuous (fderiv ℝ ψ) := h1.continuous_fderiv one_ne_zero
  have hline : Continuous fun t : ℝ => x + t • (z - x) := by fun_prop
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ψ (x + t • (z - x)))
      (fderiv ℝ ψ (x + t • (z - x)) (z - x)) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => x + t • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    exact ((h1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h2
  have hcont : Continuous fun t : ℝ => fderiv ℝ ψ (x + t • (z - x)) (z - x) :=
    (hdc.comp hline).clm_apply continuous_const
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hder t) (hcont.intervalIntegrable _ _)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hF
  have hgc : Continuous fun y => ∑ i, |partialDeriv i ψ y| :=
    continuous_finsetSum _ fun i _ => (pd_cont h1 i).abs
  have hle : ‖ψ x - ψ z‖ₑ ≤ ENNReal.ofReal M *
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖∑ i, |partialDeriv i ψ (x + t • (z - x))|‖ₑ := by
    rw [← eNorm_neg, neg_sub, ← hF, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_Ioo_eq_restrict_Ioc]
    refine lintegral_mono fun t => ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_of_nonneg (sum_abs_nonneg _ _),
      ← ENNReal.ofReal_mul ((norm_nonneg _).trans hM)]
    refine ENNReal.ofReal_le_ofReal ((fderiv_le ψ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right hM (sum_abs_nonneg _ _)
  refine (pow_le_pow_left' hle 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ((FK.lint_sq_le _ (hgc.comp hline).measurable.eNorm.aemeasurable).trans
    ?_) _
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  rw [indicator_of_mem (hx t ht)]
  exact le_rfl

/-- the change of variables `z ↦ a + t z` -/
private lemma lint_shift {F : E d → ℝ≥0∞} (hF : Measurable F) {t : ℝ} (ht : 1 / 2 ≤ t) (a : E d) :
    ∫⁻ z, F (a + t • z) ≤ ENNReal.ofReal (2 ^ d) * ∫⁻ y, F y := by
  have ht0 : 0 < t := by linarith
  have h1 := Measure.map_addHaar_smul (volume : Measure (E d)) ht0.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h1
  have h2 : ∫⁻ z, F (a + t • z) =
      ∫⁻ y, F (a + y) ∂(Measure.map (t • ·) (volume : Measure (E d))) :=
    (lintegral_map (hF.comp (measurable_const_add a)) (measurable_const_smul t)).symm
  rw [h2, h1, lintegral_smul_measure, smul_eq_mul, lintegral_add_left_eq_self]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  rw [inv_le_comm₀ ht0 two_pos]
  linarith

/-- integrals over segments between two sets -/
private lemma lint_seg {F : E d → ℝ≥0∞} (hF : Measurable F) (P Q : Set (E d)) {t : ℝ} :
    ∫⁻ p, F (p.1 + t • (p.2 - p.1)) ∂(volume.restrict P).prod (volume.restrict Q) ≤
      ENNReal.ofReal (2 ^ d) * (volume P + volume Q) * ∫⁻ y, F y := by
  have hm : Measurable fun p : E d × E d => F (p.1 + t • (p.2 - p.1)) := hF.comp (by fun_prop)
  rcases le_total (1 / 2) t with ht | ht
  · rw [lintegral_prod _ hm.aemeasurable]
    calc ∫⁻ x in P, ∫⁻ z in Q, F (x + t • (z - x))
        ≤ ∫⁻ _ in P, ENNReal.ofReal (2 ^ d) * ∫⁻ y, F y := by
          refine lintegral_mono fun x => (setLIntegral_le_lintegral _ _).trans ?_
          have h (z : E d) : x + t • (z - x) = (x - t • x) + t • z := by
            rw [smul_sub]; abel
          simp only [h]
          exact lint_shift hF ht _
      _ = ENNReal.ofReal (2 ^ d) * volume P * ∫⁻ y, F y := by
          rw [setLIntegral_const]; ring
      _ ≤ _ := by gcongr; exact le_self_add
  · rw [lintegral_prod_symm _ hm.aemeasurable]
    calc ∫⁻ z in Q, ∫⁻ x in P, F (x + t • (z - x))
        ≤ ∫⁻ _ in Q, ENNReal.ofReal (2 ^ d) * ∫⁻ y, F y := by
          refine lintegral_mono fun z => (setLIntegral_le_lintegral _ _).trans ?_
          have h (x : E d) : x + t • (z - x) = t • z + (1 - t) • x := by
            rw [smul_sub, sub_smul, one_smul]; abel
          simp only [h]
          exact lint_shift hF (by linarith) _
      _ = ENNReal.ofReal (2 ^ d) * volume Q * ∫⁻ y, F y := by
          rw [setLIntegral_const]; ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- the double integral of the squared differences of a smooth function -/
private lemma dbl_smooth {ψ : E d → ℝ} (h1 : ContDiff ℝ 1 ψ) {P Q W : Set (E d)} {M : ℝ}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hW : MeasurableSet W)
    (hM : ∀ x ∈ P, ∀ z ∈ Q, ‖z - x‖ ≤ M)
    (hx : ∀ x ∈ P, ∀ z ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (z - x) ∈ W) :
    ∫⁻ p, ‖ψ p.1 - ψ p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q) ≤
      ENNReal.ofReal M ^ 2 * (ENNReal.ofReal (2 ^ d) * (volume P + volume Q) *
        ∫⁻ y in W, ‖∑ i, |partialDeriv i ψ y|‖ₑ ^ 2) := by
  have hgc : Continuous fun y => ∑ i, |partialDeriv i ψ y| :=
    continuous_finsetSum _ fun i _ => (pd_cont h1 i).abs
  set G : E d → ℝ≥0∞ := W.indicator fun y => ‖∑ i, |partialDeriv i ψ y|‖ₑ ^ 2 with hG
  have hGm : Measurable G := (hgc.measurable.eNorm.pow_const 2).indicator hW
  rw [← lintegral_indicator hW, ← hG]
  calc ∫⁻ p, ‖ψ p.1 - ψ p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q)
      ≤ ∫⁻ p, (ENNReal.ofReal M ^ 2 * ∫⁻ t in Ioo (0 : ℝ) 1, G (p.1 + t • (p.2 - p.1)))
          ∂(volume.restrict P).prod (volume.restrict Q) := by
        rw [Measure.prod_restrict]
        exact setLIntegral_mono' (hP.prod hQ) fun p hp =>
          ray_sq h1 (hM _ hp.1 _ hp.2) (hx _ hp.1 _ hp.2)
    _ = ENNReal.ofReal M ^ 2 * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ p, G (p.1 + t • (p.2 - p.1))
          ∂(volume.restrict P).prod (volume.restrict Q) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap]
        have hq : Measurable fun q : (E d × E d) × ℝ => q.1.1 + q.2 • (q.1.2 - q.1.1) := by
          fun_prop
        exact (hGm.comp hq).aemeasurable
    _ ≤ ENNReal.ofReal M ^ 2 * ∫⁻ _ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (2 ^ d) * (volume P + volume Q) * ∫⁻ y, G y :=
        mul_le_mul_right (lintegral_mono fun t => lint_seg hGm P Q) _
    _ = _ := by simp

/-- restriction of the measure preserves convergence in `L²` -/
private lemma lim_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ}
    (h : L2Lim μ f g) (s : Set α) : L2Lim (μ.restrict s) f g :=
  .of_eLpNorm (fun k => (h.mem k).restrict s) (h.mem_lim.restrict s)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.eLpNorm
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- the double integral of the squared differences of an `H¹(Ω)` function -/
private lemma dbl_H1 {D : C2Domain d} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du)
    {P Q B : Set (E d)} {M : ℝ} (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hB : MeasurableSet B) (hPD : P ⊆ D.carrier) (hQD : Q ⊆ D.carrier)
    (hM : ∀ x ∈ P, ∀ z ∈ Q, ‖z - x‖ ≤ M)
    (hx : ∀ x ∈ P, ∀ z ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (z - x) ∈ B ∩ D.carrier) :
    ∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q) ≤
      ENNReal.ofReal M ^ 2 * (ENNReal.ofReal (2 ^ d) * (volume P + volume Q) *
        ENNReal.ofReal (∑ i, n2 ((om D).restrict B) (Du i)) ^ 2) := by
  have hfin {A : Set (E d)} (hA : A ⊆ D.carrier) : volume A ≠ ⊤ :=
    (D.isBounded.subset hA).measure_lt_top.ne
  have hPf := hfin hPD
  have hQf := hfin hQD
  obtain ⟨ψ, hψ, h0, h1⟩ := h.approx
  obtain ⟨φ, hφ, hae⟩ := h0.exists_ae
  have hlim := tendsto_finsetSum Finset.univ fun i _ =>
    ((lim_restrict (h1 i) B).comp hφ.tendsto_atTop).n2
  have hlim2 := ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.tendsto_ofReal hlim)
  refine lint_le_of_tendsto (F := fun k p => ‖ψ (φ k) p.1 - ψ (φ k) p.2‖ₑ ^ 2)
    (a := fun k => ENNReal.ofReal M ^ 2 * (ENNReal.ofReal (2 ^ d) * (volume P + volume Q) *
        ENNReal.ofReal (∑ i, n2 ((om D).restrict B) (partialDeriv i (ψ (φ k)))) ^ 2))
    (fun k => ?_) ?_ (fun k => ?_) ?_
  · have hc := (hψ (φ k)).smooth.continuous
    exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).measurable.eNorm.pow_const 2
      |>.aemeasurable
  · have ha1 := Measure.quasiMeasurePreserving_fst (μ := volume.restrict P)
      (ν := volume.restrict Q) |>.ae (ae_restrict_of_ae_restrict_of_subset hPD hae)
    have ha2 := Measure.quasiMeasurePreserving_snd (μ := volume.restrict P)
      (ν := volume.restrict Q) |>.ae (ae_restrict_of_ae_restrict_of_subset hQD hae)
    filter_upwards [ha1, ha2] with p h3 h4
    exact ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp (h3.sub h4))
  · have hs := (hψ (φ k)).smooth
    have hm (i : Fin d) : MemLp (partialDeriv i (ψ (φ k))) 2 ((om D).restrict B) :=
      ((h1 i).mem _).restrict B
    refine (dbl_smooth hs hP hQ (hB.inter D.isOpen.measurableSet) hM hx).trans ?_
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    have hsum : MemLp (fun y => ∑ i, |partialDeriv i (ψ (φ k)) y|) 2 ((om D).restrict B) :=
      memLp_finsetSum _ fun i _ => (hm i).abs
    rw [← Measure.restrict_restrict hB, lint_sq_n2 hsum]
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
    refine (n2_sum_le _ fun i _ => (hm i).abs).trans (Finset.sum_le_sum fun i _ => ?_)
    exact n2_le_of_ae (hm i) (.of_forall fun y => (abs_abs _).le)
  · exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hlim2
      (Or.inr (by finiteness))) (Or.inr (by finiteness))

private lemma esq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- a function that vanishes on `S` is estimated by the double integral of its differences -/
private lemma vanish {u : E d → ℝ} {P Q S : Set (E d)} (hSP : S ⊆ P)
    (huP : AEMeasurable u (volume.restrict P)) (huQ : AEMeasurable u (volume.restrict Q))
    (hS : ∀ᵐ x ∂volume.restrict S, u x = 0) {A : ℝ≥0∞}
    (hA : ∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q) ≤ A) :
    volume Q * ∫⁻ x in P, ‖u x‖ₑ ^ 2 ≤ 2 * A + 2 * (volume P * ∫⁻ x in Q, ‖u x‖ₑ ^ 2) ∧
      volume S * ∫⁻ x in Q, ‖u x‖ₑ ^ 2 ≤ A := by
  have hf := huP.eNorm.pow_const 2
  have hg := huQ.eNorm.pow_const 2
  have hfst : ∫⁻ p, ‖u p.1‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q) =
      volume Q * ∫⁻ x in P, ‖u x‖ₑ ^ 2 := by
    have := lintegral_prod_mul (ν := volume.restrict Q) hf (aemeasurable_const (b := 1))
    simpa [mul_comm] using this
  have hsnd (R : Set (E d)) :
      ∫⁻ p, ‖u p.2‖ₑ ^ 2 ∂(volume.restrict R).prod (volume.restrict Q) =
      volume R * ∫⁻ x in Q, ‖u x‖ₑ ^ 2 := by
    have := lintegral_prod_mul (μ := volume.restrict R) (aemeasurable_const (b := 1)) hg
    simpa using this
  constructor
  · rw [← hfst, ← hsnd P]
    calc ∫⁻ p, ‖u p.1‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q)
        ≤ ∫⁻ p, (2 * ‖u p.1 - u p.2‖ₑ ^ 2 + 2 * ‖u p.2‖ₑ ^ 2)
            ∂(volume.restrict P).prod (volume.restrict Q) := by
          refine lintegral_mono fun p => ?_
          rw [esq, esq, esq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le,
            ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [sq_nonneg (u p.1 - 2 * u p.2)]
      _ = 2 * (∫⁻ p, ‖u p.1 - u p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q)) +
            2 * ∫⁻ p, ‖u p.2‖ₑ ^ 2 ∂(volume.restrict P).prod (volume.restrict Q) := by
          rw [lintegral_add_right', lintegral_const_mul' _ _ (by finiteness),
            lintegral_const_mul' _ _ (by finiteness)]
          exact (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).const_mul 2
      _ ≤ _ := by gcongr
  · rw [← hsnd S]
    refine le_trans ?_ hA
    refine le_trans ?_ (lintegral_mono' (Measure.prod_mono
      (Measure.restrict_mono hSP le_rfl) le_rfl) le_rfl)
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS] with p hp
    rw [hp, zero_sub, eNorm_neg]

/-- the final arithmetic -/
private lemma arith {w e ρ c₁ iP iQ A M N : ℝ} (hw : 0 < w) (he : 0 < e) (hρ : 0 < ρ) (hc : 0 < c₁)
    (h1 : w * (e * ρ) * iP ≤ 2 * A + 2 * (w * ρ * iQ)) (h2 : c₁ * ρ * iQ ≤ A)
    (h3 : A = M ^ 2 * (e * (w * ρ + w * (e * ρ)) * N ^ 2)) :
    iP ≤ 2 * (1 + w / c₁) * (1 + e) * M ^ 2 * N ^ 2 := by
  have h4 : ρ * iQ ≤ A / c₁ := by rw [le_div_iff₀ hc]; linarith
  have h5 : w * (ρ * iQ) ≤ w * (A / c₁) := mul_le_mul_of_nonneg_left h4 hw.le
  have h6 : w * (e * ρ) * iP ≤ 2 * (1 + w / c₁) * A := by
    have : 2 * (1 + w / c₁) * A = 2 * A + 2 * (w * (A / c₁)) := by ring
    rw [this]; linarith
  refine le_of_mul_le_mul_left (h6.trans_eq ?_) (show 0 < w * (e * ρ) by positivity)
  rw [h3]; ring

/-- the geometry: all segments from the points near `x₀` to the points of some ball of comparable
size stay in the domain -/
private lemma geom (D : C2Domain d) : ∃ κ r₀ : ℝ, 1 ≤ κ ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
    ∀ x₀ ∈ closure D.carrier, ∀ r, 0 < r → r ≤ r₀ → ∃ y₀ : E d,
      ∀ z ∈ ball y₀ (2 * r), z ∈ ball x₀ (κ * r) ∧ ∀ x ∈ D.carrier, x ∈ ball x₀ r →
        ∀ t ∈ Ioc (0 : ℝ) 1, x + t • (z - x) ∈ ball x₀ (κ * r) ∩ D.carrier := by
  obtain ⟨X, c, s₀, L, hX, hc, hs₀, hs1, hL, hin⟩ := inward D
  have hK : IsCompact (closure D.carrier) := D.isBounded.isCompact_closure
  obtain ⟨δ, hδ, hδX⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hX.continuousOn) (c / 4) (by positivity)
  refine ⟨max 1 (4 * L / c), min (min δ 1) (c * s₀ / 4), le_max_left _ _, by positivity,
    (min_le_left _ _).trans (min_le_right _ _), fun x₀ hx₀ r hr hr0 => ?_⟩
  have hrδ : r ≤ δ := hr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrs : r ≤ c * s₀ / 4 := hr0.trans (min_le_right _ _)
  set s := 4 * r / c with hs
  have hs0 : 0 < s := by positivity
  have hss : s ≤ s₀ := by rw [hs, div_le_iff₀ hc]; linarith
  have hsc : s * c = 4 * r := by rw [hs]; field_simp
  have hκ : s * L ≤ max 1 (4 * L / c) * r := by
    have : s * L = 4 * L / c * r := by rw [hs]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  have hκ1 : r ≤ max 1 (4 * L / c) * r := le_mul_of_one_le_left hr.le (le_max_left _ _)
  refine ⟨x₀ + s • X x₀, fun z hz => ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  have hzB : z ∈ ball x₀ (max 1 (4 * L / c) * r) := by
    rw [mem_ball, dist_eq_norm]
    have h1 : z - x₀ = (z - (x₀ + s • X x₀)) + s • X x₀ := by abel
    have h2 := norm_add_le (z - (x₀ + s • X x₀)) (s • X x₀)
    rw [← h1, norm_smul, Real.norm_of_nonneg hs0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left (hL x₀ hx₀) hs0.le
    rw [mul_add, hsc] at h3
    linarith
  refine ⟨hzB, fun x hxD hx t ht => ⟨?_, ?_⟩⟩
  · have := (convex_ball x₀ (max 1 (4 * L / c) * r)).add_smul_sub_mem
      (ball_subset_ball hκ1 hx) hzB ⟨ht.1.le, ht.2⟩
    exact this
  · have hxc := subset_closure hxD
    have hxX := hδX x₀ hx₀ x hxc (by rw [dist_comm]; exact (mem_ball.1 hx).trans_le hrδ)
    rw [dist_eq_norm] at hxX
    rw [mem_ball, dist_comm, dist_eq_norm] at hx
    set v := c⁻¹ • (s⁻¹ • (z - x) - X x) with hv
    have hsv : s • (X x + c • v) = z - x := by
      rw [hv, smul_inv_smul₀ hc.ne', add_sub_cancel, smul_inv_smul₀ hs0.ne']
    have hv1 : ‖v‖ ≤ 1 := by
      have h1 : (s * c) • v = (z - (x₀ + s • X x₀)) + (x₀ - x) + s • (X x₀ - X x) := by
        rw [mul_smul, smul_sub]
        have : s • c • v = z - x - s • X x := by rw [← hsv, smul_add]; abel
        rw [this]; abel
      have h2 := norm_add₃_le (a := z - (x₀ + s • X x₀)) (b := x₀ - x) (c := s • (X x₀ - X x))
      rw [← h1, hsc, norm_smul (4 * r) v, norm_smul s, Real.norm_of_nonneg hs0.le,
        Real.norm_of_nonneg (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left hxX.le hs0.le
      have h4 : s * (c / 4) = r := by linarith
      rw [h4] at h3
      have h5 : 4 * r * ‖v‖ ≤ 4 * r * 1 := by linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    have := hin x hxc v hv1 (t * s) ⟨mul_pos ht.1 hs0,
      (mul_le_of_le_one_left hs0.le ht.2).trans hss⟩
    rwa [mul_smul, hsv] at this

/-- the volume of a ball -/
private lemma vol_ball (x : E d) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (volume.real (ball (0 : E d) 1) * r ^ d) := by
  rw [Measure.addHaar_ball_of_pos _ _ hr, finrank_euclideanSpace_fin, mul_comm,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal measure_ball_lt_top.ne]

end Poi

/-- the Poincaré inequality on small balls for functions that vanish on a fixed portion -/
private theorem poinc_part (D : C2Domain d) : ∃ κ r₀ : ℝ, 1 ≤ κ ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ c₁ : ℝ, 0 < c₁
    →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ closure D.carrier, ∀ r, 0 < r → r ≤ r₀ →
      ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d), MeasurableSet S →
        S ⊆ ball x₀ r → c₁ * r ^ d ≤ (om D).real S → (∀ᵐ x ∂om D, x ∈ S → u x = 0) →
        ∫ x in ball x₀ r, u x ^ 2 ∂om D ≤
          C * r ^ 2 * ∑ i, ∫ x in ball x₀ (κ * r), Du i x ^ 2 ∂om D := by
  obtain ⟨κ, r₀, hκ, hr₀, hr1, hgeo⟩ := Poi.geom D
  set w := volume.real (ball (0 : E d) 1) with hw
  have hw0 : 0 < w := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨κ, r₀, hκ, hr₀, hr1, fun c₁ hc₁ => ⟨2 * (1 + w / c₁) * (1 + 2 ^ d) * (2 * κ) ^ 2 * d,
    by positivity, fun x₀ hx₀ r hr hrr u Du h S hS hSr hSc huS => ?_⟩⟩
  obtain ⟨y₀, hy⟩ := hgeo x₀ hx₀ r hr hrr
  have hDm : MeasurableSet D.carrier := D.isOpen.measurableSet
  set P := ball x₀ r ∩ D.carrier with hP
  set Q := ball y₀ (2 * r) with hQ
  have hPm : MeasurableSet P := measurableSet_ball.inter hDm
  have hPD : P ⊆ D.carrier := inter_subset_right
  have hκr : r ≤ κ * r := le_mul_of_one_le_left hr.le hκ
  have hQD : Q ⊆ D.carrier := by
    obtain ⟨x, hx, hxr⟩ := Metric.mem_closure_iff.1 hx₀ r hr
    intro z hz
    have := ((hy z hz).2 x hx (mem_ball'.2 hxr) 1 ⟨one_pos, le_rfl⟩).2
    rwa [one_smul, add_sub_cancel] at this
  have hM : ∀ x ∈ P, ∀ z ∈ Q, ‖z - x‖ ≤ 2 * κ * r := fun x hx z hz => by
    have h1 := mem_ball.1 hx.1
    have h2 := mem_ball.1 (hy z hz).1
    have h3 := dist_triangle_right z x x₀
    rw [← dist_eq_norm]
    linarith
  have hdbl := Poi.dbl_H1 h hPm measurableSet_ball (measurableSet_ball (x := x₀) (ε := κ * r))
    hPD hQD hM fun x hx z hz t ht => (hy z hz).2 x hx.2 hx.1 t ⟨ht.1, ht.2.le⟩
  have hmP : MemLp u 2 (volume.restrict P) :=
    h.mem.mono_measure (Measure.restrict_mono hPD le_rfl)
  have hmQ : MemLp u 2 (volume.restrict Q) :=
    h.mem.mono_measure (Measure.restrict_mono hQD le_rfl)
  have hSm : MeasurableSet (S ∩ D.carrier) := hS.inter hDm
  have hS0 : ∀ᵐ x ∂volume.restrict (S ∩ D.carrier), u x = 0 := by
    rw [ae_restrict_iff' hSm]
    filter_upwards [(ae_restrict_iff' hDm).1 huS] with x hx hxS using hx hxS.2 hxS.1
  obtain ⟨h1, h2⟩ := Poi.vanish (inter_subset_inter_left _ hSr)
    hmP.aestronglyMeasurable.aemeasurable hmQ.aestronglyMeasurable.aemeasurable hS0 hdbl
  set N := ∑ i, n2 ((om D).restrict (ball x₀ (κ * r))) (Du i) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => n2_nonneg _
  have hP2 : ∫⁻ x in P, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in P, u x ^ 2) := by
    rw [Poi.lint_sq_n2 hmP, ← ENNReal.ofReal_pow (n2_nonneg _), n2_sq hmP]
  have hQ2 : ∫⁻ x in Q, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in Q, u x ^ 2) := by
    rw [Poi.lint_sq_n2 hmQ, ← ENNReal.ofReal_pow (n2_nonneg _), n2_sq hmQ]
  have hiP : 0 ≤ ∫ x in P, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hiQ : 0 ≤ ∫ x in Q, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hvP : volume P ≤ ENNReal.ofReal (w * r ^ d) :=
    (measure_mono inter_subset_left).trans (Poi.vol_ball x₀ hr).le
  have hvQ : volume Q = ENNReal.ofReal (w * (2 ^ d * r ^ d)) := by
    rw [hQ, Poi.vol_ball y₀ (by positivity), mul_pow]
  have hvS : ENNReal.ofReal (c₁ * r ^ d) ≤ volume (S ∩ D.carrier) := by
    rw [← Measure.restrict_apply hS]
    exact ENNReal.ofReal_le_of_le_toReal hSc
  set A := (2 * κ * r) ^ 2 * (2 ^ d * (w * r ^ d + w * (2 ^ d * r ^ d)) * N ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAle : ENNReal.ofReal (2 * κ * r) ^ 2 * (ENNReal.ofReal (2 ^ d) *
      (volume P + volume Q) * ENNReal.ofReal N ^ 2) ≤ ENNReal.ofReal A := by
    rw [hA, ENNReal.ofReal_mul (p := (2 * κ * r) ^ 2) (by positivity),
      ENNReal.ofReal_mul (q := N ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 ^ d) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (p := 2 * κ * r) (by positivity), ENNReal.ofReal_pow hN0, hvQ]
    gcongr
  have h1' : w * (2 ^ d * r ^ d) * ∫ x in P, u x ^ 2 ≤
      2 * A + 2 * (w * r ^ d * ∫ x in Q, u x ^ 2) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_mul (p := w * (2 ^ d * r ^ d)) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul (p := w * r ^ d) (by positivity),
      ENNReal.ofReal_ofNat,
      ← hvQ, ← hP2, ← hQ2]
    refine h1.trans ?_
    gcongr
  have h2' : c₁ * r ^ d * ∫ x in Q, u x ^ 2 ≤ A := by
    rw [← ENNReal.ofReal_le_ofReal_iff hA0,
      ENNReal.ofReal_mul (p := c₁ * r ^ d) (by positivity), ← hQ2]
    refine le_trans ?_ (h2.trans hAle)
    gcongr
  have h3 := Poi.arith hw0 (by positivity) (by positivity) hc₁ h1' h2' hA
  have hNsq : N ^ 2 ≤ d * ∑ i, ∫ x in ball x₀ (κ * r), Du i x ^ 2 ∂om D := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => n2 ((om D).restrict (ball x₀ (κ * r))) (Du i))
    rw [Finset.card_univ, Fintype.card_fin] at h4
    refine h4.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    exact n2_sq ((h.memD i).restrict _)
  have hPe : ∫ x in ball x₀ r, u x ^ 2 ∂om D = ∫ x in P, u x ^ 2 := by
    rw [Measure.restrict_restrict measurableSet_ball]
  rw [hPe]
  refine h3.trans ((mul_le_mul_of_nonneg_left hNsq (by positivity)).trans_eq ?_)
  ring

end Reg

end

/-! ### Compositions of Sobolev functions -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Comp

/-- the clamp of `s` to `[-M, M]` has absolute value at most `M` -/
private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : |max (-M) (min M s)| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- the `C¹` function with bounded derivative that agrees with `G` on `[-M, M]` -/
private lemma exists_ext {G G1 : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G1 s) s) (hc : Continuous G1)
    {M : ℝ}
    (hM : 0 ≤ M) : ∃ H H1 : ℝ → ℝ, (∀ s, HasDerivAt H (H1 s) s) ∧ Continuous H1 ∧
      (∃ K, ∀ s, |H1 s| ≤ K) ∧ ∀ s, |s| ≤ M → H s = G s ∧ H1 s = G1 s := by
  have hcl : Continuous fun s : ℝ => G1 (max (-M) (min M s)) := by fun_prop
  have hid : ∀ s : ℝ, |s| ≤ M → max (-M) (min M s) = s := fun s hs => by
    rw [min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨fun s => G 0 + ∫ r in (0 : ℝ)..s, G1 (max (-M) (min M r)),
    fun s => G1 (max (-M) (min M s)), fun s => ?_, hcl, ⟨K, fun s => ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · exact (hcl.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _
  · exact hK _ (abs_le.mp (abs_clamp_le hM s))
  · have h1 : ∫ r in (0 : ℝ)..s, G1 (max (-M) (min M r)) = ∫ r in (0 : ℝ)..s, G1 r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      have h2 : |r| ≤ M := by
        have := abs_sub_left_of_mem_uIcc hr
        simp only [sub_zero] at this
        exact this.trans hs
      simp only [hid r h2]
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun r _ => hG r) (hc.intervalIntegrable _ _)
    change G 0 + ∫ r in (0 : ℝ)..s, G1 (max (-M) (min M r)) = G s
    rw [h1, h3]
    ring
  · change G1 (max (-M) (min M s)) = G1 s
    rw [hid s hs]

/-- the continuous approximation of the indicator function of `(k, ∞)` -/
private noncomputable def ramp (k : ℝ) (n : ℕ) (s : ℝ) : ℝ := max 0
    (min 1 (((n : ℝ) + 1) * (s - k)))

private lemma ramp_cont (k : ℝ) (n : ℕ) : Continuous (ramp k n) := by
  unfold ramp
  fun_prop

private lemma ramp_abs (k : ℝ) (n : ℕ) (s : ℝ) : |ramp k n s| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private lemma ramp_zero {k s : ℝ} (n : ℕ) (h : s ≤ k) : ramp k n s = 0 := by
  have : ((n : ℝ) + 1) * (s - k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
  exact max_eq_left ((min_le_right _ _).trans this)

private lemma ramp_tendsto (k s : ℝ) :
    Tendsto (fun n => ramp k n s) atTop (𝓝 (if k < s then 1 else 0)) := by
  split_ifs with h
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (s - k)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (sub_pos.mpr h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    rw [ramp, min_eq_left hn, max_eq_right zero_le_one]
  · simp only [ramp_zero _ (not_lt.mp h), tendsto_const_nhds]

/-- the primitives of `ramp` converge to the positive part -/
private lemma prim_tendsto (k s : ℝ) :
    Tendsto (fun n => ∫ r in k..s, ramp k n r) atTop (𝓝 (max (s - k) 0)) := by
  rcases le_or_gt s k with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro r hr
    rw [uIcc_of_ge h] at hr
    exact ramp_zero n hr.2
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    have h1 : ∫ _ in k..s, (1 : ℝ) = s - k := by simp
    rw [← h1]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun n => (ramp_cont k n).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun r _ => ramp_abs k n r)
      intervalIntegrable_const (.of_forall fun r hr => ?_)
    rw [uIoc_of_le h.le] at hr
    simpa only [hr.1, ite_true] using ramp_tendsto k r

private lemma prim_abs (k : ℝ) (n : ℕ) (s : ℝ) : |∫ r in k..s, ramp k n r| ≤ |s - k| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := k) (b := s) (C := 1)
    (f := ramp k n) fun r _ => ramp_abs k n r

end Comp

/-- composition of a function in `H¹(Ω)` with a `C¹` function with bounded derivative -/
private theorem h1_comp_lip {D : C2Domain d} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du)
    {G G1 : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G1 s) s) (hc : Continuous G1) {K : ℝ}
    (hK : ∀ s, |G1 s| ≤ K) : H1 D (fun x => G (u x)) fun i x => G1 (u x) * Du i x := by
  have hd (p : Fin 1 → ℝ) : HasFDerivAt (fun p : Fin 1 → ℝ => G (p 0))
      (G1 (p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) p :=
    (hG (p 0)).comp_hasFDerivAt p
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have hf (p : Fin 1 → ℝ) : fderiv ℝ (fun p : Fin 1 → ℝ => G (p 0)) p =
      G1 (p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 := (hd p).fderiv
  have h1 : ContDiff ℝ 1 fun p : Fin 1 → ℝ => G (p 0) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun p => (hd p).differentiableAt, ?_⟩
    rw [funext hf]
    exact (hc.comp (continuous_apply 0)).smul continuous_const
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have h2 (p : Fin 1 → ℝ) : ‖fderiv ℝ (fun p : Fin 1 → ℝ => G (p 0)) p‖ ≤ K := by
    rw [hf]
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_
    change ‖G1 (p 0) * v 0‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hK _) (norm_le_pi_norm v 0) (norm_nonneg _) hK0
  refine (H1.chain h1 h2 (u := fun _ => u) (Du := fun _ => Du) fun _ => h).congr .rfl
    fun i => .of_forall fun x => ?_
  simp [hf]

/-- composition of a bounded function in `H¹(Ω)` with a `C¹` function -/
private theorem h1_comp_bdd {D : C2Domain d} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du)
    {G G1 : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G1 s) s) (hc : Continuous G1) {M : ℝ}
    (hM : ∀ᵐ x ∂om D, |u x| ≤ M) : H1 D (fun x => G (u x)) fun i x => G1 (u x) * Du i x := by
  obtain ⟨H, H1, hH, hHc, ⟨K, hK⟩, he⟩ := Comp.exists_ext hG hc (abs_nonneg M)
  have hM' : ∀ᵐ x ∂om D, |u x| ≤ |M| := hM.mono fun x hx => hx.trans (le_abs_self M)
  refine (h1_comp_lip h hH hHc hK).congr (hM'.mono fun x hx => (he _ hx).1)
    fun i => hM'.mono fun x hx => ?_
  simp only [(he _ hx).2]

/-- truncation from below of a function in `H¹(Ω)` -/
private theorem h1_pos_part {D : C2Domain d} {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du)
    (k : ℝ) : H1 D (fun x => max (u x - k) 0) fun i x => if k < u x then Du i x else 0 := by
  have hd (n : ℕ) (s : ℝ) :
      HasDerivAt (fun s => ∫ r in k..s, Comp.ramp k n r) (Comp.ramp k n s) s :=
    ((Comp.ramp_cont k n).integral_hasStrictDerivAt k s).hasDerivAt
  have hn (n : ℕ) := h1_comp_lip h (hd n) (Comp.ramp_cont k n) (Comp.ramp_abs k n)
  refine H1.of_lim hn ?_ fun i => ?_
  · exact L2Lim.of_dominated (B := fun x => |u x - k|)
      (fun n => (hn n).mem.aestronglyMeasurable) (h.mem.sub (memLp_const k)).abs
      (fun n => .of_forall fun x => Comp.prim_abs k n (u x))
      (.of_forall fun x => Comp.prim_tendsto k (u x))
  · refine (L2Lim.mul_bdd (C := 1)
      (fun n => (Comp.ramp_cont k n).comp_aestronglyMeasurable h.mem.aestronglyMeasurable)
      (fun n => .of_forall fun x => Comp.ramp_abs k n (u x))
      (.of_forall fun x => Comp.ramp_tendsto k (u x)) (L2Lim.const (h.memD i))).congr
      (fun n => .rfl) (.of_forall fun x => ?_)
    simp only [ite_mul, one_mul, zero_mul]

end Reg

end

/-! ### The gradient of a composition without growth conditions -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

/-- the gradient of the chemical potential: if `q = G(u)` and `u` are in `H¹(Ω)`, then
`∇q = G'(u) ∇u`, without any growth condition on the `C¹` function `G` -/
private theorem h1_comp_grad {D : C2Domain d} {u q : E d → ℝ} {Du Dq : Fin d → E d → ℝ}
    (hu : H1 D u Du)
    (hq : H1 D q Dq) {G G1 : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G1 s) s) (hc : Continuous G1)
    (hqu : ∀ᵐ x ∂om D, q x = G (u x)) : ∀ᵐ x ∂om D, ∀ i, Dq i x = G1 (u x) * Du i x := by
  have key (m : ℕ) : ∀ᵐ x ∂om D, ∀ i, |u x| < m + 2 → Dq i x = G1 (u x) * Du i x := by
    let χ : ContDiffBump (0 : ℝ) := ⟨m + 1, m + 2, by positivity, by linarith⟩
    have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
    have hχd (s : ℝ) : HasDerivAt χ (deriv χ s) s :=
      (hχ1.differentiable one_ne_zero s).hasDerivAt
    have hχc : Continuous (deriv χ) := hχ1.continuous_deriv le_rfl
    have hGc : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
    obtain ⟨K, hK⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hχc
    obtain ⟨K', hK'⟩ := (χ.hasCompactSupport.deriv.mul_right (f' := G)).exists_bound_of_continuous
      (hχc.mul hGc)
    obtain ⟨K'', hK''⟩ := (χ.hasCompactSupport.mul_right (f' := G1)).exists_bound_of_continuous
      (χ.continuous.mul hc)
    -- the gradient of `χ(u) q` by the chain rule
    have h1 := h1_comp_lip hu (G := fun s => χ s * G s) (fun s => (hχd s).mul (hG s))
      ((hχc.mul hGc).add (χ.continuous.mul hc)) (K := K' + K'')
      fun s => (abs_add_le _ _).trans (add_le_add (hK' s) (hK'' s))
    -- the gradient of `χ(u) q` by the product rule
    have hL (i : Fin d) : MemLp (fun x => deriv χ (u x) * Du i x * q x) 2 (om D) := by
      refine (memLp_mul_bdd (C := K') ((hχc.mul hGc).comp_aestronglyMeasurable
        hu.mem.aestronglyMeasurable) (.of_forall fun x => hK' (u x)) (hu.memD i)).ae_eq ?_
      filter_upwards [hqu] with x hx
      simp only [Pi.mul_apply, hx]
      ring
    have h2 := (h1_comp_lip hu hχd hχc hK).mul_bdd hq (M := 1)
      (.of_forall fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) hL
    have h3 := h1.congr (v := fun x => χ (u x) * q x)
      (hqu.mono fun x hx => by simp only [hx]) fun i => .rfl
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [hqu, h2.unique h3 i] with x hx h4 h5
    have h6 : χ (u x) ≠ 0 := (χ.pos_of_mem_ball (by simpa using h5)).ne'
    refine mul_left_cancel₀ h6 ?_
    rw [hx] at h4
    linear_combination h4
  filter_upwards [ae_all_iff.mpr key] with x hx i
  obtain ⟨m, hm⟩ := exists_nat_gt |u x|
  exact hx m i (by linarith)

end Reg

end

/-! ### The parabolic chain rule -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

variable {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
  {f : ℝ → E d → ℝ}

namespace Chain0

/-- the product of Lebesgue measure in time with the measure of the domain -/
private noncomputable abbrev Vm (D : C2Domain d) : Measure (ℝ × E d) := (volume : Measure ℝ).prod
    (om D)

/-- pairing with a time shift -/
private noncomputable def P (D : C2Domain d) (K F : ℝ × E d → ℝ) (q : ℝ) : ℝ :=
  ∫ z, K z * F (z.1 + q, z.2) ∂Vm D

private lemma mp_shift (q : ℝ) : MeasurePreserving (fun z : ℝ × E d => (z.1 + q, z.2)) (Vm D)
    (Vm D) :=
  (measurePreserving_add_right volume q).prod (MeasurePreserving.id _)

/-- pairings with time shifts are continuous in the shift -/
private lemma P_cont {K F : ℝ × E d → ℝ} (hK : MemLp K 2 (Vm D)) (hF : MemLp F 2 (Vm D)) :
    Continuous (P D K F) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let g : ℝ → C(ℝ × E d, ℝ × E d) := fun q => ⟨fun z => (z.1 + q, z.2), by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × (ℝ × E d) => (p.2.1 + p.1, p.2.2)
    fun_prop)
  have hgm : ∀ q, MeasurePreserving (g q) (Vm D) (Vm D) := fun q => mp_shift q
  have h1 : Continuous fun q => Lp.compMeasurePreserving (g q) (hgm q) (hF.toLp F) :=
    continuous_const.compMeasurePreservingLp hg hgm (by norm_num)
  refine ((continuous_const (y := hK.toLp K)).inner (𝕜 := ℝ) h1).congr fun q => ?_
  rw [Lp.toLp_compMeasurePreserving hF (hgm q), ← integral_mul_eq_inner hK]
  rfl

/-- Fubini's theorem for pairings with time shifts, integrated over a set of shifts -/
private lemma P_fub {K F : ℝ × E d → ℝ} (hK : MemLp K 2 (Vm D)) (hF : MemLp F 2 (Vm D)) (A : Set ℝ)
    [IsFiniteMeasure (volume.restrict A)] :
    (∀ᵐ r : ℝ, IntegrableOn (fun q => ∫ x, K (r, x) * F (r + q, x) ∂om D) A) ∧
    Integrable (fun r => ∫ q in A, ∫ x, K (r, x) * F (r + q, x) ∂om D) ∧
    ∫ r, ∫ q in A, ∫ x, K (r, x) * F (r + q, x) ∂om D = ∫ q in A, P D K F q := by
  have hs : MeasurePreserving (fun p : ℝ × (ℝ × E d) => (p.1, (p.2.1 + p.1, p.2.2)))
      ((volume.restrict A).prod (Vm D)) ((volume.restrict A).prod (Vm D)) :=
    (MeasurePreserving.id _).skew_product (g := fun q (z : ℝ × E d) => (z.1 + q, z.2))
      (by fun_prop) (.of_forall fun q => (mp_shift q).map_eq)
  have h1 : MemLp (fun p : ℝ × (ℝ × E d) => F (p.2.1 + p.1, p.2.2)) 2
      ((volume.restrict A).prod (Vm D)) := (hF.comp_snd _).comp_measurePreserving hs
  have h2 : Integrable (fun p : ℝ × (ℝ × E d) => K p.2 * F (p.2.1 + p.1, p.2.2))
      ((volume.restrict A).prod (Vm D)) := imul (hK.comp_snd _) h1
  have h3 : Integrable (fun p : (ℝ × ℝ) × E d => K (p.1.2, p.2) * F (p.1.2 + p.1.1, p.2))
      (((volume.restrict A).prod volume).prod (om D)) :=
    (measurePreserving_prodAssoc (volume.restrict A) volume (om D)).integrable_comp_of_integrable h2
  have h4 := h3.integral_prod_left
  refine ⟨h4.prod_left_ae, h4.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun q r => ∫ x, K (r, x) * F (r + q, x) ∂om D) h4]
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact (integral_prod (fun z : ℝ × E d => K z * F (z.1 + q, z.2))
    (imul hK (hF.comp_measurePreserving (mp_shift q)))).symm

/-- Fubini's theorem for pairings with time shifts, integrated over an interval of shifts -/
private lemma P_fub' {K F : ℝ × E d → ℝ} (hK : MemLp K 2 (Vm D)) (hF : MemLp F 2 (Vm D)) (σ : ℝ) :
    (∀ᵐ r : ℝ, IntervalIntegrable (fun q => ∫ x, K (r, x) * F (r + q, x) ∂om D) volume 0 σ) ∧
    Integrable (fun r => ∫ q in (0 : ℝ)..σ, ∫ x, K (r, x) * F (r + q, x) ∂om D) ∧
    ∫ r, ∫ q in (0 : ℝ)..σ, ∫ x, K (r, x) * F (r + q, x) ∂om D =
      ∫ q in (0 : ℝ)..σ, P D K F q := by
  have : IsFiniteMeasure (volume.restrict (uIoc 0 σ)) := ⟨by simp [uIoc]⟩
  obtain ⟨h1, h2, h3⟩ := P_fub hK hF (uIoc 0 σ)
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, intervalIntegrable_iff]
  exact ⟨h1, h2.smul (if 0 ≤ σ then (1 : ℝ) else -1), by rw [integral_smul, h3]⟩

/-- extension by zero in time -/
private noncomputable def ex (A : Set ℝ) (F : ℝ → E d → ℝ) : ℝ × E d → ℝ :=
  (A ×ˢ univ).indicator (uncurry F)

private lemma ex_of {A : Set ℝ} (F : ℝ → E d → ℝ) {r : ℝ} (hr : r ∈ A) (x : E d) :
    ex A F (r, x) = F r x := indicator_of_mem (s := A ×ˢ univ) ⟨hr, mem_univ x⟩ _

private lemma ex_not {A : Set ℝ} (F : ℝ → E d → ℝ) {r : ℝ} (hr : r ∉ A) (x : E d) :
    ex A F (r, x) = 0 := indicator_of_notMem (s := A ×ˢ univ) (fun h => hr h.1) _

private lemma ex_memLp {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {F : ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) : MemLp (ex (Ioc s t) F) 2 (Vm D) := by
  rw [ex, memLp_indicator_iff_restrict (measurableSet_Ioc.prod .univ).nullMeasurableSet,
    Vm, ← Measure.prod_restrict, Measure.restrict_univ, ← restrict_Ioo_eq_restrict_Ioc]
  exact hF.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl)
    le_rfl)

/-- projection of the time axis to `[0, T]` -/
private noncomputable def cl (T r : ℝ) : ℝ := max 0 (min r T)

private lemma cl_mem (hT : 0 < T) (r : ℝ) : cl T r ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private lemma cl_of {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ T) : cl T r = r := by
  rw [cl, min_eq_left h1, max_eq_right h0]

private lemma cl_mono {a b : ℝ} (h : a ≤ b) : cl T a ≤ cl T b := by
  unfold cl; gcongr

private lemma cl_cont : Continuous (cl T) := by
  unfold cl; fun_prop

private lemma cl_Ioc (a b : ℝ) : Ioc (cl T a) (cl T b) = Ioc a b ∩ Ioc 0 T := by
  ext x
  simp only [cl, mem_Ioc, mem_inter_iff, max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
  grind

/-- the equation for the constant extension of `w` in time -/
private lemma eq_ext (hP : Par D T w Dw Y f) (a b : ℝ) {ζ : E d → ℝ} {Dζ : Fin d → E d → ℝ}
    (hζ : H1 D ζ Dζ) : ∫ x, (w (cl T b) x - w (cl T a) x) * ζ x ∂om D =
      ∫ q in a..b, ((∫ x, ex (Ioc 0 T) f (q, x) * ζ x ∂om D) -
        ∑ i, ∫ x, ex (Ioc 0 T) (Y i) (q, x) * Dζ i x ∂om D) := by
  have key : ∀ a b, a ≤ b → ∫ x, (w (cl T b) x - w (cl T a) x) * ζ x ∂om D =
      ∫ q in a..b, ((∫ x, ex (Ioc 0 T) f (q, x) * ζ x ∂om D) -
        ∑ i, ∫ x, ex (Ioc 0 T) (Y i) (q, x) * Dζ i x ∂om D) := by
    intro a b hab
    rw [hP.eq _ _ (cl_mem hP.hT a).1 (cl_mono hab) (cl_mem hP.hT b).2 ζ Dζ hζ, cl_Ioc,
      intervalIntegral.integral_of_le hab, ← setIntegral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q ∈ Ioc 0 T
    · simp only [indicator_of_mem hq, ex_of _ hq]
    · simp only [indicator_of_notMem hq, ex_not _ hq, zero_mul, integral_zero,
        Finset.sum_const_zero, sub_zero]
  rcases le_total a b with h | h
  · exact key a b h
  · rw [intervalIntegral.integral_symm, ← key b a h, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by ring)

/-- integrated increments of `w` against a function with values in `H¹(Ω)` -/
private lemma inc (hP : Par D T w Dw Y f) {k : ℝ → E d → ℝ} {Dk : Fin d → ℝ → E d → ℝ}
    (hk : MemLp (uncurry k) 2 (Qm D T)) (hDk : ∀ i, MemLp (uncurry (Dk i)) 2 (Qm D T))
    (h1 : ∀ᵐ t ∂tm T, H1 D (k t) fun i => Dk i t) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    ∃ p : ℝ → ℝ, Continuous p ∧ p 0 = (∫ r in Ioc s t, ((∫ x, f r x * k r x ∂om D) -
        ∑ i, ∫ x, Y i r x * Dk i r x ∂om D)) ∧ ∀ σ,
      IntegrableOn (fun r => ∫ x, (w (cl T (r + σ)) x - w (cl T r) x) * k r x ∂om D) (Ioc s t) ∧
      ∫ r in Ioc s t, ∫ x, (w (cl T (r + σ)) x - w (cl T r) x) * k r x ∂om D =
        ∫ q in (0 : ℝ)..σ, p q := by
  have hK := ex_memLp hs ht hk
  have hDK := fun i => ex_memLp hs ht (hDk i)
  have hF := ex_memLp le_rfl le_rfl hP.hf
  have hY := fun i => ex_memLp le_rfl le_rfl (hP.hY i)
  have hcf := P_cont hK hF
  have hcY := fun i => P_cont (hDK i) (hY i)
  refine ⟨fun q => P D (ex (Ioc s t) k) (ex (Ioc 0 T) f) q -
    ∑ i, P D (ex (Ioc s t) (Dk i)) (ex (Ioc 0 T) (Y i)) q,
    hcf.sub (continuous_finsetSum _ fun i _ => hcY i), ?_, fun σ => ?_⟩
  · have hsl : ∀ {F G : ℝ → E d → ℝ}, MemLp (ex (Ioc s t) G) 2 (Vm D) →
        MemLp (ex (Ioc 0 T) F) 2 (Vm D) →
        IntegrableOn (fun r => ∫ x, F r x * G r x ∂om D) (Ioc s t) ∧
        P D (ex (Ioc s t) G) (ex (Ioc 0 T) F) 0 =
          ∫ r in Ioc s t, ∫ x, F r x * G r x ∂om D := by
      intro F G hG hF
      have e : ∀ r, ∫ x, ex (Ioc s t) G (r, x) * ex (Ioc 0 T) F (r, x) ∂om D =
          (Ioc s t).indicator (fun r => ∫ x, F r x * G r x ∂om D) r := by
        intro r
        by_cases hr : r ∈ Ioc s t
        · have hr' : r ∈ Ioc 0 T := ⟨hs.trans_lt hr.1, hr.2.trans ht⟩
          simp only [indicator_of_mem hr, ex_of _ hr, ex_of _ hr', mul_comm]
        · simp only [indicator_of_notMem hr, ex_not _ hr, zero_mul, integral_zero]
      have hi := imul hG hF
      constructor
      · rw [← integrable_indicator_iff measurableSet_Ioc]
        exact hi.integral_prod_left.congr (.of_forall e)
      · rw [← integral_indicator measurableSet_Ioc, P]
        simp only [add_zero, Prod.mk.eta]
        rw [integral_prod _ hi]
        exact integral_congr_ae (.of_forall e)
    beta_reduce
    rw [(hsl hK hF).2, integral_sub (hsl hK hF).1
      (integrable_finsetSum _ fun i _ => (hsl (hDK i) (hY i)).1),
      integral_finsetSum _ fun i _ => (hsl (hDK i) (hY i)).1]
    simp only [fun i => (hsl (hDK i) (hY i)).2]
  · obtain ⟨a1, a2, a3⟩ := P_fub' hK hF σ
    have b := fun i => P_fub' (hDK i) (hY i) σ
    set W : ℝ → ℝ := fun r => (∫ q in (0 : ℝ)..σ, ∫ x, ex (Ioc s t) k (r, x) *
      ex (Ioc 0 T) f (r + q, x) ∂om D) - ∑ i, ∫ q in (0 : ℝ)..σ, ∫ x,
        ex (Ioc s t) (Dk i) (r, x) * ex (Ioc 0 T) (Y i) (r + q, x) ∂om D with hW
    have hWi : Integrable W := a2.sub (integrable_finsetSum _ fun i _ => (b i).2.1)
    have hWe : ∫ r, W r = ∫ q in (0 : ℝ)..σ, (P D (ex (Ioc s t) k) (ex (Ioc 0 T) f) q -
        ∑ i, P D (ex (Ioc s t) (Dk i)) (ex (Ioc 0 T) (Y i)) q) := by
      rw [hW, integral_sub a2 (integrable_finsetSum _ fun i _ => (b i).2.1), a3,
        integral_finsetSum _ fun i _ => (b i).2.1, intervalIntegral.integral_sub
          (hcf.intervalIntegrable _ _) ((continuous_finsetSum _ fun i _ =>
            hcY i).intervalIntegrable _ _), intervalIntegral.integral_finsetSum fun i _ =>
              (hcY i).intervalIntegrable _ _]
      simp only [fun i => (b i).2.2]
    have h1' : ∀ᵐ r : ℝ, r ∈ Ioo 0 T → H1 D (k r) fun i => Dk i r :=
      (ae_restrict_iff' measurableSet_Ioo).1 h1
    have hT' : ∀ᵐ r : ℝ, r ≠ T := by simp [ae_iff]
    have he : W =ᵐ[volume] (Ioc s t).indicator
        fun r => ∫ x, (w (cl T (r + σ)) x - w (cl T r) x) * k r x ∂om D := by
      filter_upwards [a1, ae_all_iff.2 fun i => (b i).1, h1', hT'] with r c1 c2 c3 c4
      by_cases hr : r ∈ Ioc s t
      · have hr' : r ∈ Ioo 0 T := ⟨hs.trans_lt hr.1, lt_of_le_of_ne (hr.2.trans ht) c4⟩
        have := eq_ext hP r (r + σ) (c3 hr')
        rw [indicator_of_mem hr, this, hW]
        have e2 := intervalIntegral.integral_comp_add_left (a := 0) (b := σ) (fun q =>
          (∫ x, ex (Ioc 0 T) f (q, x) * k r x ∂om D) -
          ∑ i, ∫ x, ex (Ioc 0 T) (Y i) (q, x) * Dk i r x ∂om D) r
        rw [add_zero] at e2
        rw [← e2]
        simp only [ex_of _ hr] at c1 c2 ⊢
        rw [← intervalIntegral.integral_finsetSum fun i _ => c2 i,
          ← intervalIntegral.integral_sub c1
            (intervalIntegrable_iff.2 (integrable_finsetSum _ fun i _ =>
              intervalIntegrable_iff.1 (c2 i)))]
        simp only [mul_comm]
      · rw [indicator_of_notMem hr, hW]
        simp only [ex_not _ hr, zero_mul, integral_zero, intervalIntegral.integral_zero,
          Finset.sum_const_zero, sub_zero]
    constructor
    · rw [← integrable_indicator_iff measurableSet_Ioc]
      exact hWi.congr he
    · rw [← integral_indicator measurableSet_Ioc, ← integral_congr_ae he, hWe]

/-- a function with bounded derivative is Lipschitz continuous -/
private lemma lip1 {Ψ1 Ψ2 : ℝ → ℝ} (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    (a b : ℝ) : |Ψ1 b - Ψ1 a| ≤ K * |b - a| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := Ψ2)
    (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => hK x) (mem_univ a) (mem_univ b)

/-- Taylor's formula of first order with a bounded second derivative -/
private lemma taylor {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K) (a b : ℝ) :
    |Ψ b - Ψ a - (b - a) * Ψ1 a| ≤ K * (b - a) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hd : ∀ x ∈ uIcc a b, HasDerivWithinAt (fun s => Ψ s - s * Ψ1 a) (Ψ1 x - 1 * Ψ1 a)
      (uIcc a b) x := fun x _ => ((h1 x).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * |b - a|) hd
    (fun x hx => ?_) left_mem_uIcc right_mem_uIcc
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  · rw [one_mul, Real.norm_eq_abs]
    exact (lip1 h2 hK a x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hK0)

/-- composition of an `L²` function with a function that has a bounded derivative -/
private lemma comp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Ψ1 Ψ2 : ℝ → ℝ} (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {u : α → ℝ} (hu : MemLp u 2 μ) : MemLp (fun x => Ψ1 (u x)) 2 μ := by
  have hc : Continuous Ψ1 := continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt
  refine ((memLp_const |Ψ1 0|).add (hu.abs.const_mul K)).mono'
    (hc.comp_aestronglyMeasurable hu.aestronglyMeasurable) (.of_forall fun x => ?_)
  have := lip1 h2 hK 0 (u x)
  rw [sub_zero] at this
  rw [Real.norm_eq_abs]
  have h3 := abs_add_le (Ψ1 0) (Ψ1 (u x) - Ψ1 0)
  rw [add_sub_cancel] at h3
  exact h3.trans (add_le_add le_rfl this)

/-- composition of an `L²` function with a function that has a bounded second derivative -/
private lemma comp_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {u : α → ℝ} (hu : MemLp u 2 μ) : Integrable (fun x => Ψ (u x)) μ := by
  have hc : Continuous Ψ := continuous_iff_continuousAt.2 fun s => (h1 s).continuousAt
  have hu1 : Integrable u μ := hu.integrable (by norm_num)
  have h3 : Integrable (fun x => Ψ (u x) - (Ψ 0 + u x * Ψ1 0)) μ := by
    refine (hu.integrable_sq.const_mul K).mono' ((hc.comp_aestronglyMeasurable
      hu.aestronglyMeasurable).sub (aestronglyMeasurable_const.add
        (hu.aestronglyMeasurable.mul_const _))) (.of_forall fun x => ?_)
    have := taylor h1 h2 hK 0 (u x)
    rw [sub_zero, sub_sub] at this
    exact this
  refine (h3.add ((integrable_const (Ψ 0)).add (hu1.mul_const (Ψ1 0)))).congr
    (.of_forall fun x => ?_)
  simp

/-- the remainder in Taylor's formula, integrated over the domain -/
private lemma rem {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {η : E d → ℝ} (hη : Continuous η) {C : ℝ} (hCa : ∀ᵐ x ∂om D, |η x| ≤ C) {u : E d → ℝ}
    (hu : MemLp u 2 (om D)) :
    Integrable (fun x => η x * Ψ (u x)) (om D) ∧ MemLp (fun x => η x * Ψ1 (u x)) 2 (om D) ∧
    ∀ v, MemLp v 2 (om D) → |(∫ x, η x * Ψ (v x) ∂om D) - (∫ x, η x * Ψ (u x) ∂om D) -
      ∫ x, (v x - u x) * (η x * Ψ1 (u x)) ∂om D| ≤ C * K * ∫ x, (v x - u x) ^ 2 ∂om D := by
  have hi : ∀ {v}, MemLp v 2 (om D) → Integrable (fun x => η x * Ψ (v x)) (om D) := fun hv =>
    (comp_int h1 h2 hK hv).bdd_mul hη.aestronglyMeasurable hCa
  have hm : MemLp (fun x => η x * Ψ1 (u x)) 2 (om D) :=
    memLp_mul_bdd hη.aestronglyMeasurable hCa (comp_memLp h2 hK hu)
  refine ⟨hi hu, hm, fun v hv => ?_⟩
  have hvu : MemLp (fun x => v x - u x) 2 (om D) := hv.sub hu
  have hvi : Integrable (fun x => η x * Ψ (v x) - η x * Ψ (u x)) (om D) := (hi hv).sub (hi hu)
  rw [← integral_sub (hi hv) (hi hu), ← integral_sub hvi (imul hvu hm),
    ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hvu.integrable_sq.const_mul _) ?_
  filter_upwards [hCa] with x hx
  have h3 := taylor h1 h2 hK (u x) (v x)
  have e : η x * Ψ (v x) - η x * Ψ (u x) - (v x - u x) * (η x * Ψ1 (u x)) =
    η x * (Ψ (v x) - Ψ (u x) - (v x - u x) * Ψ1 (u x)) := by ring
  rw [e, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul hx h3 (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- `∫ η Ψ(w)` is continuous in time -/
private lemma g_cont (hP : Par D T w Dw Y f) {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {η : E d → ℝ} (hη : Continuous η) :
    Continuous fun r => ∫ x, η x * Ψ (w (cl T r) x) ∂om D := by
  obtain ⟨C, hC0, hC⟩ := cont_bdd D hη
  have h3 : ContinuousOn (fun r => ∫ x, η x * Ψ (w r x) ∂om D) (Icc 0 T) := by
    intro t ht
    obtain ⟨-, a2, a3⟩ := rem (D := D) h1 h2 hK hη hC (hP.sl t ht)
    have hn := hP.ct t ht
    have hl := ((hn.pow 2).const_mul (C * K)).add
      (hn.mul_const (n2 (om D) fun x => η x * Ψ1 (w t x)))
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hl)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hd : MemLp (fun x => w r x - w t x) 2 (om D) := (hP.sl r hr).sub (hP.sl t ht)
    have b1 := a3 _ (hP.sl r hr)
    have b2 := abs_integral_mul_le hd a2
    have b3 := n2_sq hd
    rw [← b3] at b1
    have b4 := abs_add_le ((∫ x, η x * Ψ (w r x) ∂om D) - (∫ x, η x * Ψ (w t x) ∂om D) -
      ∫ x, (w r x - w t x) * (η x * Ψ1 (w t x)) ∂om D)
      (∫ x, (w r x - w t x) * (η x * Ψ1 (w t x)) ∂om D)
    rw [sub_add_cancel] at b4
    exact b4.trans (add_le_add b1 b2)
  exact h3.comp_continuous cl_cont fun r => cl_mem hP.hT r

/-- the test function `η Ψ'(w)` and its gradient -/
private lemma test_fun (hP : Par D T w Dw Y f) {Ψ1 Ψ2 : ℝ → ℝ} (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s)
    (hc : Continuous Ψ2) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K) {η : E d → ℝ} (hη : ContDiff ℝ 1 η) :
    MemLp (uncurry fun r x => η x * Ψ1 (w r x)) 2 (Qm D T) ∧
    (∀ i, MemLp (uncurry fun r x => partialDeriv i η x * Ψ1 (w r x) +
      η x * (Ψ2 (w r x) * Dw i r x)) 2 (Qm D T)) ∧
    ∀ᵐ t ∂tm T, H1 D (fun x => η x * Ψ1 (w t x)) fun i x =>
      partialDeriv i η x * Ψ1 (w t x) + η x * (Ψ2 (w t x) * Dw i t x) := by
  have a1 : MemLp (fun z : ℝ × E d => Ψ1 (w z.1 z.2)) 2 (Qm D T) := comp_memLp h2 hK hP.hw
  have a2 : ∀ i, MemLp (fun z : ℝ × E d => Ψ2 (w z.1 z.2) * Dw i z.1 z.2) 2 (Qm D T) := fun i =>
    memLp_mul_bdd (hc.comp_aestronglyMeasurable hP.hw.aestronglyMeasurable)
      (.of_forall fun z => hK _) (hP.hDw i)
  have a3 : ∀ {a : E d → ℝ} {F : ℝ × E d → ℝ}, Continuous a → MemLp F 2 (Qm D T) →
      MemLp (fun z : ℝ × E d => a z.2 * F z) 2 (Qm D T) := by
    intro a F ha hF
    obtain ⟨C, -, hC⟩ := cont_bdd D ha
    exact memLp_mul_bdd (ha.comp continuous_snd).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_snd.ae hC) hF
  refine ⟨a3 hη.continuous a1, fun i => (a3 (pd_cont hη i) a1).add (a3 hη.continuous (a2 i)), ?_⟩
  filter_upwards [hP.h1] with t ht
  exact (h1_comp_lip ht h2 hc hK).mul_C1 hη

/-- the time derivative of the integral of a continuous function over a moving interval -/
private lemma shift_deriv {G : ℝ → ℝ} (hG : Continuous G) (s t : ℝ) :
    HasDerivAt (fun σ => ∫ r in s..t, (G (r + σ) - G r)) (G t - G s) 0 := by
  have hi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hG.intervalIntegrable a b
  have h1 : ∀ a, HasDerivAt (fun σ => ∫ r in (0 : ℝ)..a + σ, G r) (G a) 0 := by
    intro a
    have h2 : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, G r) (G a) (a + 0) := by
      rw [add_zero]
      exact intervalIntegral.integral_hasDerivAt_right (hi _ _)
        (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
    simpa using h2.comp_const_add a 0
  refine (((h1 t).sub (h1 s)).sub_const (∫ r in s..t, G r)).congr_of_eventuallyEq
    (.of_forall fun σ => ?_)
  have h3 : IntervalIntegrable (fun r => G (r + σ)) volume s t :=
    (hG.comp (continuous_add_const σ)).intervalIntegrable _ _
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub h3 (hi _ _), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]

/-- the remainder in the chain rule for the time step `σ`, integrated in time -/
private lemma defect (hP : Par D T w Dw Y f) {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) (hc : Continuous Ψ2) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {η : E d → ℝ} (hη : ContDiff ℝ 1 η) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ HasDerivAt φ ((∫ x, η x * Ψ (w t x) ∂om D) -
        (∫ x, η x * Ψ (w s x) ∂om D) - ∫ r in Ioc s t, CR D w Dw Y f η Ψ1 Ψ2 r) 0 ∧
      ∀ σ, IntegrableOn (fun r => (∫ x, η x * Ψ (w (cl T (r + σ)) x) ∂om D) -
          (∫ x, η x * Ψ (w (cl T r) x) ∂om D) -
          ∫ x, (w (cl T (r + σ)) x - w (cl T r) x) * (η x * Ψ1 (w r x)) ∂om D) (Ioc s t) ∧
        φ σ = ∫ r in Ioc s t, ((∫ x, η x * Ψ (w (cl T (r + σ)) x) ∂om D) -
          (∫ x, η x * Ψ (w (cl T r) x) ∂om D) -
          ∫ x, (w (cl T (r + σ)) x - w (cl T r) x) * (η x * Ψ1 (w r x)) ∂om D) := by
  obtain ⟨b1, b2, b3⟩ := test_fun hP h2 hc hK hη
  obtain ⟨p, hp, hp0, hpσ⟩ := inc hP b1 b2 b3 hs ht
  have hG := g_cont hP h1 h2 hK hη.continuous
  set G : ℝ → ℝ := fun r => ∫ x, η x * Ψ (w (cl T r) x) ∂om D with hGd
  have hGt : G t = ∫ x, η x * Ψ (w t x) ∂om D := by
    simp only [hGd, cl_of (hs.trans hst) ht]
  have hGs : G s = ∫ x, η x * Ψ (w s x) ∂om D := by
    simp only [hGd, cl_of hs (hst.trans ht)]
  refine ⟨fun σ => (∫ r in s..t, (G (r + σ) - G r)) - ∫ q in (0 : ℝ)..σ, p q, by simp, ?_,
    fun σ => ?_⟩
  · have h3 : HasDerivAt (fun σ => ∫ q in (0 : ℝ)..σ, p q) (p 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
        (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
    rw [← hGt, ← hGs]
    exact hp0 ▸ (shift_deriv hG s t).sub h3
  · have h4 : IntegrableOn (fun r => G (r + σ) - G r) (Ioc s t) :=
      (((hG.comp (continuous_add_const σ)).sub hG).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine ⟨h4.sub (hpσ σ).1, ?_⟩
    beta_reduce
    rw [intervalIntegral.integral_of_le hst, ← (hpσ σ).2, ← integral_sub h4 (hpσ σ).1]

end Chain0

/-- the chain rule for `∫ η Ψ(w)` when `Ψ''` is bounded -/
private theorem Par.chain (hP : Par D T w Dw Y f) {Ψ Ψ1 Ψ2 : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s)
    (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s) (hc : Continuous Ψ2) {K : ℝ} (hK : ∀ s, |Ψ2 s| ≤ K)
    {η : E d → ℝ} (hη : ContDiff ℝ 1 η) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    CI D w Dw Y f η Ψ Ψ1 Ψ2 s t := by
  obtain ⟨C, hC0, hC⟩ := cont_bdd D hη.continuous
  have hts : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hss : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  obtain ⟨φ, p0, p1, p2⟩ := Chain0.defect hP h1 h2 hc hK hη hs hst ht
  obtain ⟨ψ, q0, q1, q2⟩ := Chain0.defect hP (Ψ := fun s => s ^ 2) (Ψ1 := fun s => 2 * s)
    (Ψ2 := fun _ => 2) (K := 2) (fun s => by simpa using hasDerivAt_pow 2 s)
    (fun s => by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)) continuous_const
    (fun s => by norm_num) (η := fun _ => 1) contDiff_const hs hst ht
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
  have hle : ∀ σ, |φ σ| ≤ C * K * ψ σ := by
    intro σ
    rw [(p2 σ).2, (q2 σ).2, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((q2 σ).1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : Chain0.cl T r = r := Chain0.cl_of (hs.trans hr.1.le) (hr.2.trans ht)
    have hu := hP.sl _ (Chain0.cl_mem hP.hT r)
    have hv := hP.sl _ (Chain0.cl_mem hP.hT (r + σ))
    have key := (Chain0.rem (D := D) h1 h2 hK hη.continuous hC hu).2.2 _ hv
    rw [hr0] at key hu ⊢
    refine key.trans (le_of_eq ?_)
    have hvu : MemLp (fun x => w (Chain0.cl T (r + σ)) x - w r x) 2 (om D) := hv.sub hu
    have hsq : Integrable (fun x => w (Chain0.cl T (r + σ)) x ^ 2 - w r x ^ 2) (om D) :=
      hv.integrable_sq.sub hu.integrable_sq
    simp only [one_mul]
    rw [← integral_sub hv.integrable_sq hu.integrable_sq,
      ← integral_sub hsq (imul hvu (hu.const_mul 2))]
    congr 2; ext x; ring
  have hplus : IsLocalMin (fun σ => C * K * ψ σ + φ σ) 0 := .of_forall fun σ => by
    simp only [p0, q0, mul_zero, add_zero]
    linarith [neg_abs_le (φ σ), hle σ]
  have hminus : IsLocalMin (fun σ => C * K * ψ σ - φ σ) 0 := .of_forall fun σ => by
    simp only [p0, q0, mul_zero, sub_zero]
    linarith [le_abs_self (φ σ), hle σ]
  have e1 := hplus.hasDerivAt_eq_zero ((q1.const_mul (C * K)).add p1)
  have e2 := hminus.hasDerivAt_eq_zero ((q1.const_mul (C * K)).sub p1)
  obtain ⟨b1, b2, -⟩ := Chain0.test_fun hP h2 hc hK hη
  have hint : IntegrableOn (CR D w Dw Y f η Ψ1 Ψ2) (Ioo 0 T) :=
    (integrable_slice_mul hP.hf b1).sub
      (integrable_finsetSum _ fun i _ => integrable_slice_mul (hP.hY i) (b2 i))
  refine ⟨?_, (Chain0.rem (D := D) h1 h2 hK hη.continuous hC (hP.sl s hss)).1,
    (Chain0.rem (D := D) h1 h2 hK hη.continuous hC (hP.sl t hts)).1, by linarith⟩
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hint.mono_set hsub

end Reg

end

/-! ### Consequences of the parabolic chain rule -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Chain

/-- the time interval `(s, t]` is part of `(0, T)` up to a null set -/
private lemma ae_Ioc {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    (volume : Measure ℝ).restrict (Ioc s t) ≤ tm T := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl

/-- `CI` only depends on the values of `Ψ`, `Ψ'`, `Ψ''` on the range of `w` -/
private lemma ci_congr {D : C2Domain d} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} {η : E d → ℝ} {P P1 P2 R R1 R2 : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, ∀ᵐ x ∂om D, P (w r x) = R (w r x) ∧ P1 (w r x) = R1 (w r x) ∧
      P2 (w r x) = R2 (w r x)) (hP : CI D w Dw Y f η P P1 P2 s t) :
    CI D w Dw Y f η R R1 R2 s t := by
  have e0 : ∀ r ∈ Icc s t, (fun x => η x * P (w r x)) =ᵐ[om D] fun x => η x * R (w r x) :=
    fun r hr => (h r hr).mono fun x hx => by simp only [hx.1]
  have e1 : ∀ r ∈ Ioc s t, CR D w Dw Y f η P1 P2 r = CR D w Dw Y f η R1 R2 r := by
    intro r hr
    have hr' := h r (Ioc_subset_Icc_self hr)
    unfold CR
    congr 1
    · exact integral_congr_ae (hr'.mono fun x hx => by simp only [hx.2.1])
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_congr_ae (hr'.mono fun x hx => by simp only [hx.2.1, hx.2.2])
  have hs := e0 s ⟨le_rfl, hst⟩
  have ht := e0 t ⟨hst, le_rfl⟩
  obtain ⟨a1, a2, a3, a4⟩ := hP
  refine ⟨a1.congr_fun e1 measurableSet_Ioc, a2.congr hs, a3.congr ht, ?_⟩
  rw [← integral_congr_ae hs, ← integral_congr_ae ht, a4]
  exact setIntegral_congr_fun measurableSet_Ioc e1

private lemma cont_prim {g : ℝ → ℝ} (hg : Continuous g) (c a s : ℝ) :
    HasDerivAt (fun u => c + ∫ x in a..u, g x) (g s) s :=
  (hg.integral_hasStrictDerivAt a s).hasDerivAt.const_add c

/-- a `C²` function agrees on `[-M, M]` with a `C²` function with bounded second derivative -/
private lemma extend {P P1 P2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt P (P1 s) s)
    (h2 : ∀ s, HasDerivAt P1 (P2 s) s) (hc : Continuous P2) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R R1 R2 : ℝ → ℝ, (∀ s, HasDerivAt R (R1 s) s) ∧ (∀ s, HasDerivAt R1 (R2 s) s) ∧
      Continuous R2 ∧ (∃ K, ∀ s, |R2 s| ≤ K) ∧
      ∀ s, |s| ≤ M → R s = P s ∧ R1 s = P1 s ∧ R2 s = P2 s := by
  have hcl : ∀ s : ℝ, max (-M) (min M s) ∈ Icc (-M) M := fun s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hid : ∀ s : ℝ, |s| ≤ M → max (-M) (min M s) = s := fun s hs => by
    rw [min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
  have hsub : ∀ s : ℝ, |s| ≤ M → ∀ r ∈ uIcc 0 s, |r| ≤ M := fun s hs r hr => by
    have := abs_sub_left_of_mem_uIcc hr
    simp only [sub_zero] at this
    exact this.trans hs
  have c2 : Continuous fun s : ℝ => P2 (max (-M) (min M s)) := by fun_prop
  have c1 : Continuous P1 := continuous_iff_continuousAt.mpr fun s => (h2 s).continuousAt
  have d1 := cont_prim c2 (P1 0) 0
  have c1' : Continuous fun u => P1 0 + ∫ x in (0 : ℝ)..u, P2 (max (-M) (min M x)) :=
    continuous_iff_continuousAt.mpr fun s => (d1 s).continuousAt
  have e1 : ∀ s, |s| ≤ M → P1 0 + ∫ x in (0 : ℝ)..s, P2 (max (-M) (min M x)) = P1 s := by
    intro s hs
    have : ∫ x in (0 : ℝ)..s, P2 (max (-M) (min M x)) = ∫ x in (0 : ℝ)..s, P2 x :=
      intervalIntegral.integral_congr fun r hr => by simp only [hid r (hsub s hs r hr)]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h2 r)
      (hc.intervalIntegrable _ _)]
    ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨_, _, _, cont_prim c1' (P 0) 0, d1, c2, ⟨K, fun s => hK _ (hcl s)⟩, fun s hs =>
    ⟨?_, e1 s hs, by simp only [hid s hs]⟩⟩
  have : ∫ u in (0 : ℝ)..s, (P1 0 + ∫ x in (0 : ℝ)..u, P2 (max (-M) (min M x))) =
      ∫ x in (0 : ℝ)..s, P1 x :=
    intervalIntegral.integral_congr fun r hr => e1 r (hsub s hs r hr)
  rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
    (c1.intervalIntegrable _ _)]
  ring

private lemma bd1 {a b c C B q : ℝ} (hb : |b| ≤ C) (hc : |c| ≤ B * q) :
    |a * (b * c)| ≤ |a| * (C * (B * q)) := by
  have := (abs_nonneg c).trans hc
  rw [abs_mul, abs_mul]
  gcongr
  exact (abs_nonneg b).trans hb

private lemma bd2 {a b b' c e g C B q : ℝ} (hb : |b| ≤ C) (hb' : |b'| ≤ C)
    (hc : |c| ≤ B * q) (he : |e| ≤ B) :
    |a * (b * c + b' * (e * g))| ≤ |a| * (C * (B * q) + C * (B * |g|)) := by
  have hC := (abs_nonneg b).trans hb
  have hB := (abs_nonneg e).trans he
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg a)
  rw [abs_mul, abs_mul, abs_mul]
  gcongr

/-- passage to the limit in `CI` for functions `Ψ` with uniformly quadratic growth -/
private lemma ci_lim {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} (hP : Par D T w Dw Y f) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    {P P1 P2 : ℕ → ℝ → ℝ} {R R1 R2 : ℝ → ℝ} {s t B k : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (c0 : ∀ n, Continuous (P n)) (c1 : ∀ n, Continuous (P1 n))
    (c2 : ∀ n, Continuous (P2 n)) (b0 : ∀ n a, |P n a| ≤ B * (a - k) ^ 2)
    (b1 : ∀ n a, |P1 n a| ≤ B * |a - k|) (b2 : ∀ n a, |P2 n a| ≤ B)
    (l0 : ∀ a, Tendsto (fun n => P n a) atTop (𝓝 (R a)))
    (l1 : ∀ a, Tendsto (fun n => P1 n a) atTop (𝓝 (R1 a)))
    (l2 : ∀ a, Tendsto (fun n => P2 n a) atTop (𝓝 (R2 a)))
    (h : ∀ n, CI D w Dw Y f η (P n) (P1 n) (P2 n) s t) : CI D w Dw Y f η R R1 R2 s t := by
  obtain ⟨C0, -, hC0⟩ := cont_bdd D hη.continuous
  choose C' hC'0 hC' using fun i => cont_bdd D (pd_cont hη i)
  obtain ⟨C, hC, hCi⟩ : ∃ C, C0 ≤ C ∧ ∀ i, C' i ≤ C :=
    ⟨|C0| + ∑ i, C' i, (le_abs_self C0).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => hC'0 i)), fun i => (Finset.single_le_sum
      (fun j _ => hC'0 j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have hE : ∀ᵐ x ∂om D, |η x| ≤ C := hC0.mono fun x hx => hx.trans hC
  have hE' : ∀ i, ∀ᵐ x ∂om D, |partialDeriv i η x| ≤ C := fun i =>
    (hC' i).mono fun x hx => hx.trans (hCi i)
  have mη : AEStronglyMeasurable η (om D) := hη.continuous.aestronglyMeasurable
  have mη' : ∀ i, AEStronglyMeasurable (partialDeriv i η) (om D) := fun i =>
    (pd_cont hη i).aestronglyMeasurable
  -- the slices at fixed times
  have slice : ∀ r ∈ Icc 0 T, Integrable (fun x => η x * R (w r x)) (om D) ∧
      Tendsto (fun n => ∫ x, η x * P n (w r x) ∂om D) atTop
        (𝓝 (∫ x, η x * R (w r x) ∂om D)) := by
    intro r hr
    have hw := hP.sl r hr
    have mm : ∀ n, AEStronglyMeasurable (fun x => η x * P n (w r x)) (om D) := fun n =>
      mη.mul ((c0 n).comp_aestronglyMeasurable hw.aestronglyMeasurable)
    have hbi : Integrable (fun x => C * (B * (w r x - k) ^ 2)) (om D) :=
      (((hw.sub (memLp_const k)).integrable_sq).const_mul B).const_mul C
    have hb : ∀ n, ∀ᵐ x ∂om D, ‖η x * P n (w r x)‖ ≤ C * (B * (w r x - k) ^ 2) := by
      intro n
      filter_upwards [hE] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have := b0 n (w r x)
      gcongr
      exact (abs_nonneg _).trans hx
    have hl : ∀ᵐ x ∂om D, Tendsto (fun n => η x * P n (w r x)) atTop (𝓝 (η x * R (w r x))) :=
      .of_forall fun x => (l0 _).const_mul _
    refine ⟨hbi.mono' (aestronglyMeasurable_of_tendsto_ae atTop mm hl) ?_,
      tendsto_integral_of_dominated_convergence _ mm hbi hb hl⟩
    filter_upwards [ae_all_iff.mpr hb, hl] with x h1 h2
    exact le_of_tendsto h2.norm (Eventually.of_forall h1)
  have hmu := ae_Ioc (T := T) hs ht
  have mq : MemLp (uncurry fun r x => C * (B * |w r x - k|)) 2 (Qm D T) :=
    (((hP.hw.sub (memLp_const k)).abs).const_mul B).const_mul C
  have mD : ∀ i, MemLp (uncurry fun r x => C * (B * |Dw i r x|)) 2 (Qm D T) := fun i =>
    (((hP.hDw i).abs).const_mul B).const_mul C
  have mf : MemLp (uncurry fun r x => |f r x|) 2 (Qm D T) := hP.hf.abs
  have mY : ∀ i, MemLp (uncurry fun r x => |Y i r x|) 2 (Qm D T) := fun i => (hP.hY i).abs
  have hBi : IntegrableOn (fun r => (∫ x, |f r x| * (C * (B * |w r x - k|)) ∂om D) +
      ∑ i, ∫ x, |Y i r x| * (C * (B * |w r x - k|) + C * (B * |Dw i r x|)) ∂om D) (Ioc s t) := by
    refine Integrable.mono_measure ?_ hmu
    exact (integrable_slice_mul mf mq).add
      (integrable_finsetSum _ fun i _ => integrable_slice_mul (mY i) (mq.add (mD i)))
  have key : ∀ᵐ r ∂volume.restrict (Ioc s t),
      (∀ n, ‖CR D w Dw Y f η (P1 n) (P2 n) r‖ ≤
        (∫ x, |f r x| * (C * (B * |w r x - k|)) ∂om D) +
        ∑ i, ∫ x, |Y i r x| * (C * (B * |w r x - k|) + C * (B * |Dw i r x|)) ∂om D) ∧
      Tendsto (fun n => CR D w Dw Y f η (P1 n) (P2 n) r) atTop (𝓝 (CR D w Dw Y f η R1 R2 r)) := by
    refine ae_mono hmu ?_
    filter_upwards [slice_memLp hP.hw, slice_memLp hP.hf, ae_all_iff.mpr fun i =>
      slice_memLp (hP.hY i), ae_all_iff.mpr fun i => slice_memLp (hP.hDw i)] with r sw sf sY sD
    have q1 : MemLp (fun x => C * (B * |w r x - k|)) 2 (om D) :=
      (((sw.sub (memLp_const k)).abs).const_mul B).const_mul C
    have q2 : ∀ i, MemLp (fun x => C * (B * |w r x - k|) + C * (B * |Dw i r x|)) 2 (om D) :=
      fun i => q1.add ((((sD i).abs).const_mul B).const_mul C)
    have i1 : Integrable (fun x => |f r x| * (C * (B * |w r x - k|))) (om D) := imul sf.abs q1
    have i2 : ∀ i, Integrable (fun x => |Y i r x| * (C * (B * |w r x - k|) +
        C * (B * |Dw i r x|))) (om D) := fun i => imul (sY i).abs (q2 i)
    have e1 : ∀ n, ∀ᵐ x ∂om D, ‖f r x * (η x * P1 n (w r x))‖ ≤
        |f r x| * (C * (B * |w r x - k|)) := fun n => by
      filter_upwards [hE] with x hx
      exact bd1 hx (b1 n _)
    have e2 : ∀ i n, ∀ᵐ x ∂om D, ‖Y i r x * (partialDeriv i η x * P1 n (w r x) +
        η x * (P2 n (w r x) * Dw i r x))‖ ≤
        |Y i r x| * (C * (B * |w r x - k|) + C * (B * |Dw i r x|)) := fun i n => by
      filter_upwards [hE, hE' i] with x hx hx'
      exact bd2 hx' hx (b1 n _) (b2 n _)
    have m1 : ∀ n, AEStronglyMeasurable (fun x => P1 n (w r x)) (om D) := fun n =>
      (c1 n).comp_aestronglyMeasurable sw.aestronglyMeasurable
    have m2 : ∀ n, AEStronglyMeasurable (fun x => P2 n (w r x)) (om D) := fun n =>
      (c2 n).comp_aestronglyMeasurable sw.aestronglyMeasurable
    constructor
    · intro n
      unfold CR
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)))
      · exact norm_integral_le_of_norm_le i1 (e1 n)
      · exact norm_integral_le_of_norm_le (i2 i) (e2 i n)
    · unfold CR
      refine Tendsto.sub ?_ (tendsto_finsetSum _ fun i _ => ?_)
      · exact tendsto_integral_of_dominated_convergence _
          (fun n => sf.aestronglyMeasurable.mul (mη.mul (m1 n))) i1 e1
          (.of_forall fun x => ((l1 _).const_mul _).const_mul _)
      · exact tendsto_integral_of_dominated_convergence _
          (fun n => (sY i).aestronglyMeasurable.mul (((mη' i).mul (m1 n)).add
            (mη.mul ((m2 n).mul (sD i).aestronglyMeasurable)))) (i2 i) (e2 i)
          (.of_forall fun x => (((l1 _).const_mul _).add
            (((l2 _).mul_const _).const_mul _)).const_mul _)
  have mC : ∀ n, AEStronglyMeasurable (CR D w Dw Y f η (P1 n) (P2 n))
      (volume.restrict (Ioc s t)) := fun n => (h n).1.aestronglyMeasurable
  have kl := key.mono fun r hr => hr.2
  have ss := slice s ⟨hs, hst.trans ht⟩
  have st := slice t ⟨hs.trans hst, ht⟩
  refine ⟨hBi.mono' (aestronglyMeasurable_of_tendsto_ae atTop mC kl) ?_, ss.1, st.1, ?_⟩
  · filter_upwards [key] with r hr
    exact le_of_tendsto hr.2.norm (Eventually.of_forall hr.1)
  · refine tendsto_nhds_unique (st.2.sub ss.2) ?_
    refine (tendsto_integral_of_dominated_convergence _ mC hBi
      (fun n => key.mono fun r hr => hr.1 n) kl).congr fun n => ?_
    exact (h n).2.2.2.symm

/-- continuous approximation of the second derivative of `((a - k)⁺)²` -/
private noncomputable def ap (k : ℝ) (n : ℕ) (a : ℝ) : ℝ := 2 * max 0 (min 1 (n * (a - k)))

private lemma ap_cont (k : ℝ) (n : ℕ) : Continuous (ap k n) := by unfold ap; fun_prop

private lemma ap_abs (k : ℝ) (n : ℕ) (a : ℝ) : |ap k n a| ≤ 2 := by
  have h1 : max 0 (min 1 (n * (a - k))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h0 : 0 ≤ max 0 (min 1 (n * (a - k))) := le_max_left _ _
  rw [ap, abs_of_nonneg (by linarith)]
  linarith

private lemma ap_lim (k a : ℝ) :
    Tendsto (fun n => ap k n a) atTop (𝓝 (if k < a then 2 else 0)) := by
  split_ifs with h
  · have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (a - k)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    rw [ap, min_eq_left hn, max_eq_right zero_le_one, mul_one]
  · refine tendsto_const_nhds.congr fun n => ?_
    have : (n : ℝ) * (a - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith [not_lt.mp h])
    rw [ap, max_eq_left ((min_le_right _ _).trans this), mul_zero]

/-- the first primitive of `ap` -/
private noncomputable def ap1 (k : ℝ) (n : ℕ) (a : ℝ) : ℝ := 0 + ∫ x in k..a, ap k n x

/-- the second primitive of `ap` -/
private noncomputable def ap0 (k : ℝ) (n : ℕ) (a : ℝ) : ℝ := 0 + ∫ x in k..a, ap1 k n x

private lemma ap1_deriv (k : ℝ) (n : ℕ) (a : ℝ) : HasDerivAt (ap1 k n) (ap k n a) a :=
  cont_prim (ap_cont k n) 0 k a

private lemma ap1_cont (k : ℝ) (n : ℕ) : Continuous (ap1 k n) :=
  continuous_iff_continuousAt.mpr fun s => (ap1_deriv k n s).continuousAt

private lemma ap0_deriv (k : ℝ) (n : ℕ) (a : ℝ) : HasDerivAt (ap0 k n) (ap1 k n a) a :=
  cont_prim (ap1_cont k n) 0 k a

private lemma ap0_cont (k : ℝ) (n : ℕ) : Continuous (ap0 k n) :=
  continuous_iff_continuousAt.mpr fun s => (ap0_deriv k n s).continuousAt

private lemma ap1_abs (k : ℝ) (n : ℕ) (a : ℝ) : |ap1 k n a| ≤ 2 * |a - k| := by
  rw [ap1, zero_add]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := ap k n) fun x _ =>
    (Real.norm_eq_abs _).trans_le (ap_abs k n x)

private lemma ap1_abs_le (k : ℝ) (n : ℕ) {a x : ℝ} (hx : x ∈ uIoc k a) : |ap1 k n x| ≤ 2 * |a -
    k| := by
  have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)
  exact (ap1_abs k n x).trans (by linarith)

private lemma ap0_abs (k : ℝ) (n : ℕ) (a : ℝ) : |ap0 k n a| ≤ 2 * (a - k) ^ 2 := by
  rw [ap0, zero_add, ← sq_abs, pow_two, ← mul_assoc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := ap1 k n) fun x hx =>
    (Real.norm_eq_abs _).trans_le (ap1_abs_le k n hx)

private lemma ap1_lim (k a : ℝ) : Tendsto (fun n => ap1 k n a) atTop (𝓝 (2 * max (a - k) 0)) := by
  have e : ∫ x in k..a, (if k < x then (2 : ℝ) else 0) = 2 * max (a - k) 0 := by
    rcases le_total k a with h | h
    · rw [intervalIntegral.integral_congr_uIoo (g := fun _ => 2)]
      · rw [intervalIntegral.integral_const, max_eq_left (by linarith), smul_eq_mul, mul_comm]
      · intro x hx
        rw [uIoo_of_le h] at hx
        exact ite_eq_left hx.1
    · rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · rw [intervalIntegral.integral_zero, max_eq_right (by linarith), mul_zero]
      · intro x hx
        rw [uIcc_of_ge h] at hx
        exact ite_eq_right (not_lt.mpr hx.2)
  rw [← e]
  simp only [ap1, zero_add]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    (.of_forall fun n => (ap_cont k n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x _ => ap_abs k n x) intervalIntegrable_const
    (.of_forall fun x _ => ap_lim k x)

private lemma sq_deriv (k x : ℝ) : HasDerivAt (fun x => (x - k) ^ 2) (2 * (x - k)) x := by
  have := ((hasDerivAt_id x).sub_const k).fun_pow 2
  simpa using this

private lemma ap0_lim (k a : ℝ) : Tendsto (fun n => ap0 k n a) atTop (𝓝 (max (a - k) 0 ^ 2)) := by
  have e : ∫ x in k..a, 2 * max (x - k) 0 = max (a - k) 0 ^ 2 := by
    rcases le_total k a with h | h
    · rw [intervalIntegral.integral_congr (g := fun x => 2 * (x - k))]
      · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x - k) ^ 2)
          (fun x _ => sq_deriv k x)
          (Continuous.intervalIntegrable (by fun_prop) _ _), max_eq_left (by linarith)]
        ring
      · intro x hx
        rw [uIcc_of_le h] at hx
        simp only [max_eq_left (sub_nonneg.mpr hx.1)]
    · rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · rw [intervalIntegral.integral_zero, max_eq_right (by linarith)]
        ring
      · intro x hx
        rw [uIcc_of_ge h] at hx
        simp only [max_eq_right (sub_nonpos.mpr hx.2), mul_zero]
  rw [← e]
  simp only [ap0, zero_add]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * |a - k|) (.of_forall fun n => (ap1_cont k n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x hx => ap1_abs_le k n hx) intervalIntegrable_const
    (.of_forall fun x _ => ap1_lim k x)

end Chain

variable {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
  {f : ℝ → E d → ℝ}

/-- a bound that holds almost everywhere on a cylinder holds on every time slice -/
private theorem Par.le_slice (hP : Par D T w Dw Y f) {U : Set (E d)} (hU : MeasurableSet U)
    {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (h : ∀ᵐ z ∂Qm D T, z.1 ∈ Ioo a b → z.2 ∈ U → w z.1 z.2 ≤ M) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂om D, x ∈ U → w t x ≤ M := by
  intro t ht
  have _ := hU
  have hd : Dense {r : ℝ | r ∈ Ioo 0 T → ∀ᵐ x ∂om D, r ∈ Ioo a b → x ∈ U → w r x ≤ M} :=
    Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp (ae_slice h))
  have hex : ∀ n : ℕ, ∃ r ∈ Ioo a b, |r - t| < 1 / ((n : ℝ) + 1) ∧
      ∀ᵐ x ∂om D, x ∈ U → w r x ≤ M := by
    intro n
    have hne : (Ioo a b ∩ ball t (1 / ((n : ℝ) + 1))).Nonempty := by
      have ht' : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
      obtain ⟨r, h1, h2⟩ := Metric.mem_closure_iff.mp ht' _ (Nat.one_div_pos_of_nat (n := n))
      exact ⟨r, h1, by rwa [mem_ball, dist_comm]⟩
    obtain ⟨r, hr, h1, h2⟩ := hd.exists_mem_open (isOpen_Ioo.inter isOpen_ball) hne
    exact ⟨r, h1, h2, (hr ⟨ha.trans_lt h1.1, h1.2.trans_le hb⟩).mono fun x hx => hx h1⟩
  choose r hr hrt hrU using hex
  have hrT : ∀ n, r n ∈ Icc 0 T := fun n => ⟨ha.trans (hr n).1.le, (hr n).2.le.trans hb⟩
  have htT : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hlim : Tendsto r atTop (𝓝[Icc 0 T] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hrT⟩
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hrt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hL : L2Lim (om D) (fun n => w (r n)) (w t) :=
    ⟨fun n => hP.sl _ (hrT n), hP.sl t htT, (hP.ct t htT).comp hlim⟩
  obtain ⟨φ, -, hφ⟩ := hL.exists_ae
  filter_upwards [hφ, ae_all_iff.mpr hrU] with x h1 h2 hx
  exact le_of_tendsto h1 (.of_forall fun n => h2 _ hx)

/-- affine images of solutions are solutions -/
private theorem Par.affine (hP : Par D T w Dw Y f) (c e : ℝ) :
    Par D T (fun t x => c * w t x + e) (fun i t x => c * Dw i t x) (fun i t x => c * Y i t x)
      fun t x => c * f t x := by
  have he : H1 D (fun _ => e) (fun _ _ => 0) :=
    (H1.of_smooth (contDiff_const (c := e))).congr .rfl fun i => .of_forall fun x => by
      simp [partialDeriv]
  refine ⟨hP.hT, (hP.hw.const_mul c).add (memLp_const e), fun i => (hP.hDw i).const_mul c,
    fun i => (hP.hY i).const_mul c, hP.hf.const_mul c, ?_, fun t ht =>
    ((hP.sl t ht).const_mul c).add (memLp_const e), fun t ht => ?_, ?_⟩
  · filter_upwards [hP.h1] with t ht
    simpa using (ht.const_mul c).add he
  · have := (hP.ct t ht).const_mul |c|
    rw [mul_zero] at this
    refine this.congr fun s => ?_
    rw [← n2_const_mul]
    congr 1
    ext x
    ring
  · intro s t hs hst ht ζ Dζ hζ
    have e1 : ∀ x, (c * w t x + e - (c * w s x + e)) * ζ x = c * ((w t x - w s x) * ζ x) :=
      fun x => by ring
    simp only [e1, mul_assoc, integral_const_mul]
    rw [hP.eq s t hs hst ht ζ Dζ hζ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r => ?_)
    simp only [mul_sub, Finset.mul_sum]

/-- the chain rule for `∫ η Ψ(w)` when `w` is bounded -/
private theorem Par.chain_bdd (hP : Par D T w Dw Y f) {M : ℝ} (hM : ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M)
    {Ψ Ψ1 Ψ2 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Ψ (Ψ1 s) s) (h2 : ∀ s, HasDerivAt Ψ1 (Ψ2 s) s)
    (hc : Continuous Ψ2) {η : E d → ℝ} (hη : ContDiff ℝ 1 η) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : CI D w Dw Y f η Ψ Ψ1 Ψ2 s t := by
  obtain ⟨R, R1, R2, r1, r2, r3, ⟨K, hK⟩, r4⟩ := Chain.extend h1 h2 hc (abs_nonneg M)
  have u1 := hP.le_slice MeasurableSet.univ le_rfl hP.hT le_rfl
    (hM.mono fun z hz _ _ => (abs_le.mp hz).2)
  have u2 := (hP.affine (-1) 0).le_slice MeasurableSet.univ le_rfl hP.hT le_rfl (M := M)
    (hM.mono fun z hz _ _ => by linarith [(abs_le.mp hz).1])
  refine Chain.ci_congr hst (fun r hr => ?_) (hP.chain r1 r2 r3 hK hη hs hst ht)
  have hr' : r ∈ Icc 0 T := ⟨hs.trans hr.1, hr.2.trans ht⟩
  filter_upwards [u1 r hr', u2 r hr'] with x a1 a2
  refine r4 _ (le_trans (abs_le.mpr ⟨?_, a1 trivial⟩) (le_abs_self M))
  linarith [a2 trivial]

/-- the chain rule for the square of the truncation `(w - k)⁺` -/
private theorem Par.chain_pos (hP : Par D T w Dw Y f) (k : ℝ) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    CI D w Dw Y f η (fun a => max (a - k) 0 ^ 2) (fun a => 2 * max (a - k) 0)
      (fun a => if k < a then 2 else 0) s t :=
  Chain.ci_lim hP hη hs hst ht (Chain.ap0_cont k) (Chain.ap1_cont k)
    (Chain.ap_cont k) (Chain.ap0_abs k) (Chain.ap1_abs k) (Chain.ap_abs k) (Chain.ap0_lim k)
    (Chain.ap1_lim k) (Chain.ap_lim k) fun n =>
    hP.chain (Chain.ap0_deriv k n) (Chain.ap1_deriv k n) (Chain.ap_cont k n) (Chain.ap_abs k n) hη
      hs hst ht

end Reg

end

/-! ### Integral operators with Schur kernels -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Schur

/-- the Cauchy–Schwarz inequality for the measure with density `κ` -/
private theorem cs {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ F : X → ℝ≥0∞}
    (hκ : AEMeasurable κ μ) (hF : AEMeasurable F μ) :
    (∫⁻ y, κ y * F y ∂μ) ^ 2 ≤ (∫⁻ y, κ y ∂μ) * ∫⁻ y, κ y * F y ^ 2 ∂μ := by
  have hr (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  have hm (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    rw [← sq, ← ENNReal.rpow_two, hr]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hκ.pow_const (1 / 2 : ℝ)) ((hκ.pow_const (1 / 2 : ℝ)).mul hF)
  have e1 : ∫⁻ y, κ y * F y ∂μ = ∫⁻ y, ((fun y => κ y ^ (1 / 2 : ℝ)) *
      ((fun y => κ y ^ (1 / 2 : ℝ)) * F)) y ∂μ := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, hm]
  have e2 : ∫⁻ y, ((fun y => κ y ^ (1 / 2 : ℝ)) * F) y ^ (2 : ℝ) ∂μ =
      ∫⁻ y, κ y * F y ^ 2 ∂μ := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hr, ENNReal.rpow_two]
  simp only [hr] at h
  rw [← e1, e2] at h
  calc (∫⁻ y, κ y * F y ∂μ) ^ 2 ≤ ((∫⁻ y, κ y ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, κ y * F y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, sq, hm, sq, hm]

/-- the fourth-power version of the Cauchy–Schwarz inequality -/
private theorem cs4 {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ F : X → ℝ≥0∞}
    (hκ : AEMeasurable κ μ) (hF : AEMeasurable F μ) :
    (∫⁻ y, κ y * F y ∂μ) ^ 4 ≤ (∫⁻ y, κ y ∂μ) ^ 3 * ∫⁻ y, κ y * F y ^ 4 ∂μ := by
  have h2 := cs hκ (hF.pow_const 2)
  simp only [← pow_mul] at h2
  calc (∫⁻ y, κ y * F y ∂μ) ^ 4 = ((∫⁻ y, κ y * F y ∂μ) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((∫⁻ y, κ y ∂μ) * ∫⁻ y, κ y * F y ^ 2 ∂μ) ^ 2 := by gcongr; exact cs hκ hF
    _ = (∫⁻ y, κ y ∂μ) ^ 2 * (∫⁻ y, κ y * F y ^ 2 ∂μ) ^ 2 := mul_pow _ _ _
    _ ≤ (∫⁻ y, κ y ∂μ) ^ 2 * ((∫⁻ y, κ y ∂μ) * ∫⁻ y, κ y * F y ^ 4 ∂μ) := by gcongr
    _ = _ := by ring

/-- the integral of a function of the second variable against a kernel with bounded columns -/
private theorem col_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {κ : X → X → ℝ≥0∞} (hκ : AEMeasurable (uncurry κ) (μ.prod μ)) {c : ℝ≥0∞}
    (hc : ∀ᵐ y ∂μ, ∫⁻ x, κ x y ∂μ ≤ c) {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) :
    ∫⁻ x, ∫⁻ y, κ x y * H y ∂μ ∂μ ≤ c * ∫⁻ y, H y ∂μ := by
  rw [lintegral_lintegral_swap (hκ.mul hH.comp_snd), ← lintegral_const_mul'' _ hH]
  refine lintegral_mono_ae ?_
  filter_upwards [hc, hκ.prod_swap.aestronglyMeasurable.prodMk_left] with y hy hm
  rw [lintegral_mul_const'' _ (show AEMeasurable (fun x => κ x y) μ from hm.aemeasurable)]
  gcongr

/-- the weighted bound for the integral operator in terms of Lebesgue integrals -/
private theorem weighted_aux {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {κ : X → X → ℝ≥0∞} (hκ : AEMeasurable (uncurry κ) (μ.prod μ)) {c : ℝ≥0∞}
    (hr : ∀ᵐ x ∂μ, ∫⁻ y, κ x y ∂μ ≤ c) (hc : ∀ᵐ y ∂μ, ∫⁻ x, κ x y ∂μ ≤ c)
    {F G : X → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ)
    (hFG : ∀ x y, G x * F y ^ 2 ≤ G x * F x ^ 2 + G y * F y ^ 2) :
    ∫⁻ x, G x * (∫⁻ y, κ x y * F y ∂μ) ^ 2 ∂μ ≤ 2 * c ^ 2 * ∫⁻ x, G x * F x ^ 2 ∂μ := by
  have hH : AEMeasurable (fun x => G x * F x ^ 2) μ := hG.mul (hF.pow_const 2)
  have h1 : ∀ᵐ x ∂μ, G x * (∫⁻ y, κ x y * F y ∂μ) ^ 2 ≤
      c * (c * (G x * F x ^ 2) + ∫⁻ y, κ x y * (G y * F y ^ 2) ∂μ) := by
    filter_upwards [hr, hκ.aestronglyMeasurable.prodMk_left] with x hx hm
    have hm' : AEMeasurable (κ x) μ := hm.aemeasurable
    calc G x * (∫⁻ y, κ x y * F y ∂μ) ^ 2
        ≤ G x * (c * ∫⁻ y, κ x y * F y ^ 2 ∂μ) := by
          gcongr
          exact (cs hm' hF).trans (by gcongr)
      _ = c * ∫⁻ y, G x * (κ x y * F y ^ 2) ∂μ := by
          have hp : AEMeasurable (fun y => κ x y * F y ^ 2) μ := hm'.mul (hF.pow_const 2)
          rw [lintegral_const_mul'' _ hp]; ring
      _ ≤ c * ∫⁻ y, (κ x y * (G x * F x ^ 2) + κ x y * (G y * F y ^ 2)) ∂μ := by
          gcongr with y
          calc G x * (κ x y * F y ^ 2) = κ x y * (G x * F y ^ 2) := by ring
            _ ≤ κ x y * (G x * F x ^ 2 + G y * F y ^ 2) := by gcongr; exact hFG x y
            _ = _ := mul_add _ _ _
      _ ≤ _ := by
          rw [lintegral_add_left' (hm'.mul_const _), lintegral_mul_const'' _ hm']
          gcongr
  calc _ ≤ ∫⁻ x, c * (c * (G x * F x ^ 2) + ∫⁻ y, κ x y * (G y * F y ^ 2) ∂μ) ∂μ :=
        lintegral_mono_ae h1
    _ = c * (c * ∫⁻ x, G x * F x ^ 2 ∂μ + ∫⁻ x, ∫⁻ y, κ x y * (G y * F y ^ 2) ∂μ ∂μ) := by
        have hi : AEMeasurable (fun x => ∫⁻ y, κ x y * (G y * F y ^ 2) ∂μ) μ :=
          (hκ.mul hH.comp_snd).lintegral_prod_right'
        rw [← lintegral_const_mul'' _ hH, ← lintegral_add_left' (hH.const_mul c)]
        exact lintegral_const_mul'' _ ((hH.const_mul c).add hi)
    _ ≤ c * (c * ∫⁻ x, G x * F x ^ 2 ∂μ + c * ∫⁻ x, G x * F x ^ 2 ∂μ) := by
        gcongr
        exact col_le hκ hc hH
    _ = _ := by ring

/-- the bound of fourth powers for the integral operator in terms of Lebesgue integrals -/
private theorem four_aux {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {κ : X → X → ℝ≥0∞} (hκ : AEMeasurable (uncurry κ) (μ.prod μ)) {c : ℝ≥0∞} (hct : c ≠ ⊤)
    (hr : ∀ᵐ x ∂μ, ∫⁻ y, κ x y ∂μ ≤ c) (hc : ∀ᵐ y ∂μ, ∫⁻ x, κ x y ∂μ ≤ c)
    {F : X → ℝ≥0∞} (hF : AEMeasurable F μ) :
    ∫⁻ x, (∫⁻ y, κ x y * F y ∂μ) ^ 4 ∂μ ≤ c ^ 4 * ∫⁻ x, F x ^ 4 ∂μ := by
  calc _ ≤ ∫⁻ x, c ^ 3 * ∫⁻ y, κ x y * F y ^ 4 ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hr, hκ.aestronglyMeasurable.prodMk_left] with x hx hm
        have hm' : AEMeasurable (κ x) μ := hm.aemeasurable
        exact (cs4 hm' hF).trans (by gcongr)
    _ = c ^ 3 * ∫⁻ x, ∫⁻ y, κ x y * F y ^ 4 ∂μ ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top hct)
    _ ≤ c ^ 3 * (c * ∫⁻ x, F x ^ 4 ∂μ) := by
        gcongr
        exact col_le hκ hc (hF.pow_const 4)
    _ = _ := by ring

/-- a bound of Lebesgue integrals gives integrability and a bound of Bochner integrals -/
private theorem to_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {h g : X → ℝ} {c : ℝ}
    (hh : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x) (hg : Integrable g μ)
    (g0 : ∀ x, 0 ≤ g x) (hc : 0 ≤ c)
    (H : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (g x) ∂μ) :
    Integrable h μ ∧ ∫ x, h x ∂μ ≤ c * ∫ x, g x ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ g0), ← ENNReal.ofReal_mul hc] at H
  have hi : Integrable h μ :=
    ⟨hh, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (H.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at H
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg g0))).1 H⟩

variable {D : C2Domain d} {k : E d → E d → ℝ} {C : ℝ}

/-- the row and column bounds in terms of Lebesgue integrals -/
private theorem bounds (hk : Schur D k C) :
    AEMeasurable (uncurry fun x y => ENNReal.ofReal (k x y)) ((om D).prod (om D)) ∧
      (∀ᵐ x ∂om D, ∫⁻ y, ENNReal.ofReal (k x y) ∂om D ≤ ENNReal.ofReal C) ∧
      ∀ᵐ y ∂om D, ∫⁻ x, ENNReal.ofReal (k x y) ∂om D ≤ ENNReal.ofReal C := by
  refine ⟨hk.meas.aemeasurable.ennreal_ofReal, ?_, ?_⟩
  · filter_upwards [hk.row] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1 (ae_of_all _ (hk.nonneg x))]
    exact ENNReal.ofReal_le_ofReal hx.2
  · filter_upwards [hk.col] with y hy
    rw [← ofReal_integral_eq_lintegral_ofReal hy.1 (ae_of_all _ fun x => hk.nonneg x y)]
    exact ENNReal.ofReal_le_ofReal hy.2

/-- the integral operator has nonnegative values -/
private theorem kop_nonneg (hk : Schur D k C) (f : E d → ℝ) (x : E d) : 0 ≤ Kop D k f x :=
  integral_nonneg fun y => mul_nonneg (hk.nonneg x y) (abs_nonneg _)

/-- the integral operator is bounded by the corresponding Lebesgue integral -/
private theorem kop_le (hk : Schur D k C) (f : E d → ℝ) (x : E d) : ENNReal.ofReal (Kop D k f x) ≤
    ∫⁻ y, ENNReal.ofReal (k x y) * ENNReal.ofReal |f y| ∂om D := by
  rw [← Real.eNorm_of_nonneg (kop_nonneg hk f x)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
  rw [Real.eNorm_of_nonneg (mul_nonneg (hk.nonneg x y) (abs_nonneg _)),
    ENNReal.ofReal_mul (hk.nonneg x y)]

/-- the integral operator gives measurable functions -/
private theorem kop_meas (hk : Schur D k C) {f : E d → ℝ} (hf : AEStronglyMeasurable f (om D)) :
    AEStronglyMeasurable (Kop D k f) (om D) := by
  have h : AEStronglyMeasurable (fun z : E d × E d => k z.1 z.2 * |f z.2|)
      ((om D).prod (om D)) := hk.meas.mul (hf.comp_snd.norm)
  exact h.integral_prod_right'

/-- powers of the nonnegative part of the constant -/
private theorem ofReal_pow_le (C : ℝ) {n : ℕ} (h0 : n ≠ 0) :
    ENNReal.ofReal C ^ n ≤ ENNReal.ofReal (C ^ n) := by
  rcases le_total 0 C with h | h
  · rw [ENNReal.ofReal_pow h]
  · simp [ENNReal.ofReal_of_nonpos h, h0]

/-- the monotonicity inequality behind the weighted bound -/
private theorem weight_ineq {g : ℝ → ℝ} (hg : ∀ s, 0 ≤ g s) (hm : MonotoneOn g (Ici 0)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : g a * b ^ 2 ≤ g a * a ^ 2 + g b * b ^ 2 := by
  rcases le_total a b with h | h
  · have := mul_le_mul_of_nonneg_right (hm ha hb h) (sq_nonneg b)
    have := mul_nonneg (hg a) (sq_nonneg a)
    linarith
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) (hg a)
    have := mul_nonneg (hg b) (sq_nonneg b)
    linarith

end Schur

variable {D : C2Domain d} {k : E d → E d → ℝ} {C : ℝ}

/-- a weighted bound of the integral operator, with a weight that increases with `|f|` -/
private theorem Schur.weighted (hk : Schur D k C) {f : E d → ℝ} (hf : MemLp f 2 (om D)) {g : ℝ → ℝ}
    (hg : ∀ s, 0 ≤ g s) (hm : MonotoneOn g (Ici 0)) {K : ℝ} (hK : ∀ s, g s ≤ K) :
    Integrable (fun x => g |f x| * Kop D k f x ^ 2) (om D) ∧
      ∫ x, g |f x| * Kop D k f x ^ 2 ∂om D ≤ 2 * C ^ 2 * ∫ x, g |f x| * f x ^ 2 ∂om D := by
  have hfs : AEStronglyMeasurable f (om D) := hf.aestronglyMeasurable
  have hfm : AEMeasurable f (om D) := hfs.aemeasurable
  have hg' : Measurable fun s => g (max s 0) := by
    refine Monotone.measurable fun s t h => ?_
    exact hm (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 h)
  have hG : AEMeasurable (fun x => g |f x|) (om D) := by
    refine (hg'.comp_aemeasurable hfm.norm).congr (ae_of_all _ fun x => ?_)
    simp
  obtain ⟨b1, b2, b3⟩ := Schur.bounds hk
  refine Schur.to_real (hG.aestronglyMeasurable.mul ((Schur.kop_meas hk hfs).pow 2))
    (fun x => mul_nonneg (hg _) (sq_nonneg _)) ?_ (fun x => mul_nonneg (hg _) (sq_nonneg _))
    (by positivity) ?_
  · refine hf.integrable_sq.bdd_mul hG.aestronglyMeasurable (c := K) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hg _)]
    exact hK _
  · have key := Schur.weighted_aux b1 b2 b3 (F := fun x => ENNReal.ofReal |f x|)
      (G := fun x => ENNReal.ofReal (g |f x|)) hfm.norm.ennreal_ofReal hG.ennreal_ofReal
      (fun x y => by
        have := Schur.weight_ineq hg hm (abs_nonneg (f x)) (abs_nonneg (f y))
        simp only [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (hg _)]
        rw [← ENNReal.ofReal_add (mul_nonneg (hg _) (sq_nonneg _))
          (mul_nonneg (hg _) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal this)
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (g |f x|) *
          (∫⁻ y, ENNReal.ofReal (k x y) * ENNReal.ofReal |f y| ∂om D) ^ 2 ∂om D := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_mul (hg _), ENNReal.ofReal_pow (Schur.kop_nonneg hk f x)]
          gcongr
          exact Schur.kop_le hk f x
      _ ≤ _ := key
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          gcongr with x
          · exact Schur.ofReal_pow_le C two_ne_zero
          · rw [ENNReal.ofReal_mul (hg _), ← sq_abs (f x), ENNReal.ofReal_pow (abs_nonneg _)]

/-- the integral operator is bounded on `L²(Ω)` -/
private theorem Schur.two (hk : Schur D k C) {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    MemLp (Kop D k f) 2 (om D) ∧
      ∫ x, Kop D k f x ^ 2 ∂om D ≤ 2 * C ^ 2 * ∫ x, f x ^ 2 ∂om D := by
  have hfs : AEStronglyMeasurable f (om D) := hf.aestronglyMeasurable
  have h := hk.weighted hf (g := fun _ => 1) (fun _ => zero_le_one) monotoneOn_const (K := 1)
    fun _ => le_rfl
  simp only [one_mul] at h
  exact ⟨(memLp_two_iff_integrable_sq (Schur.kop_meas hk hfs)).2 h.1, h.2⟩

/-- the integral operator is bounded on `L⁴(Ω)` -/
private theorem Schur.four (hk : Schur D k C) {f : E d → ℝ} (hf : MemLp f 2 (om D))
    (hf4 : Integrable (fun x => f x ^ 4) (om D)) :
    Integrable (fun x => Kop D k f x ^ 4) (om D) ∧
      ∫ x, Kop D k f x ^ 4 ∂om D ≤ C ^ 4 * ∫ x, f x ^ 4 ∂om D := by
  have h4 : Even 4 := ⟨2, rfl⟩
  have hfs : AEStronglyMeasurable f (om D) := hf.aestronglyMeasurable
  obtain ⟨b1, b2, b3⟩ := Schur.bounds hk
  refine Schur.to_real ((Schur.kop_meas hk hfs).pow 4) (fun x => h4.pow_nonneg _) hf4
    (fun x => h4.pow_nonneg _) (h4.pow_nonneg _) ?_
  calc _ ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (k x y) * ENNReal.ofReal |f y| ∂om D) ^ 4 ∂om D := by
        refine lintegral_mono fun x => ?_
        rw [ENNReal.ofReal_pow (Schur.kop_nonneg hk f x)]
        gcongr
        exact Schur.kop_le hk f x
    _ ≤ _ := Schur.four_aux b1 ENNReal.ofReal_ne_top b2 b3 hfs.aemeasurable.norm.ennreal_ofReal
    _ ≤ _ := by
        gcongr with x
        · exact Schur.ofReal_pow_le C four_ne_zero
        · rw [← ENNReal.ofReal_pow (abs_nonneg _), h4.pow_abs]

/-- the integral operator is bounded on `L^∞(Ω)` -/
private theorem Schur.sup (hk : Schur D k C) {f : E d → ℝ} (hf : MemLp f 2 (om D)) {M : ℝ}
    (hM : ∀ᵐ x ∂om D, |f x| ≤ M) : ∀ᵐ x ∂om D, 0 ≤ Kop D k f x ∧ Kop D k f x ≤ C * M := by
  have _ := hf
  filter_upwards [hM, hk.row] with x hx hr
  refine ⟨Schur.kop_nonneg hk f x, ?_⟩
  have h : Kop D k f x ≤ ∫ y, k x y * M ∂om D := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun y => mul_nonneg (hk.nonneg x y) (abs_nonneg _)) (hr.1.mul_const M) ?_
    filter_upwards [hM] with y hy
    exact mul_le_mul_of_nonneg_left hy (hk.nonneg x y)
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right hr.2 ((abs_nonneg _).trans hx))

end Reg

end

/-! ### The non-local operators -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (Model)

namespace Conv

/-- differences of points of the domain lie in a fixed ball -/
private lemma dom_rad (D : C2Domain d) :
    ∃ R : ℝ, ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, x - y ∈ closedBall (0 : E d) R := by
  obtain ⟨R, hR⟩ := D.isBounded.exists_norm_le
  refine ⟨R + R, fun x hx y hy => ?_⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_sub_le x y).trans (add_le_add (hR x hx) (hR y hy))

/-- a locally integrable function cut off to a ball is integrable -/
private lemma cut_int {g : E d → ℝ} (hg : LocallyIntegrable g volume) (R : ℝ) :
    Integrable ((closedBall (0 : E d) R).indicator g) volume :=
  (hg.integrableOn_isCompact (isCompact_closedBall 0 R)).integrable_indicator
    measurableSet_closedBall

/-- the integrand of a convolution is integrable on `Ω × Ω` -/
private lemma ker_int (D : C2Domain d) {g f : E d → ℝ} (hg : LocallyIntegrable g volume)
    (hf : Integrable f (om D)) :
    Integrable (fun p : E d × E d => g (p.1 - p.2) * f p.2) ((om D).prod (om D)) := by
  obtain ⟨R, hR⟩ := dom_rad D
  have hm := D.isOpen.measurableSet
  have h1 := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    ((integrable_indicator_iff hm).2 hf) (cut_int hg R)
  rw [Measure.prod_restrict]
  refine (h1.integrableOn (s := D.carrier ×ˢ D.carrier)).congr_fun ?_ (hm.prod hm)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [ContinuousLinearMap.mul_apply', indicator_of_mem hy, indicator_of_mem (hR x hx y hy)]
  exact mul_comm _ _

/-- the rows of a convolution kernel on the domain -/
private lemma row_bd {D : C2Domain d} {g : E d → ℝ} (hg : LocallyIntegrable g volume)
    (h0 : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, x - y ∈ closedBall (0 : E d) R)
    {x : E d} (hx : x ∈ D.carrier) :
    Integrable (fun y => g (x - y)) (om D) ∧
      ∫ y, g (x - y) ∂om D ≤ ∫ z, (closedBall (0 : E d) R).indicator g z := by
  have hm := D.isOpen.measurableSet
  have h1 : Integrable (fun y => (closedBall (0 : E d) R).indicator g (x - y)) volume :=
    (cut_int hg R).comp_sub_left x
  have he : EqOn (fun y => (closedBall (0 : E d) R).indicator g (x - y)) (fun y => g (x - y))
      D.carrier := fun y hy => indicator_of_mem (hR x hx y hy) _
  refine ⟨h1.integrableOn.congr_fun he hm, ?_⟩
  rw [← setIntegral_congr_fun hm he, ← integral_sub_left_eq_self _ volume x]
  exact setIntegral_le_integral h1 (.of_forall fun y => indicator_nonneg (fun z _ => h0 z) _)

/-- the columns of a convolution kernel on the domain -/
private lemma col_bd {D : C2Domain d} {g : E d → ℝ} (hg : LocallyIntegrable g volume)
    (h0 : ∀ z, 0 ≤ g z)
    {R : ℝ} (hR : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier, x - y ∈ closedBall (0 : E d) R)
    {y : E d} (hy : y ∈ D.carrier) :
    Integrable (fun x => g (x - y)) (om D) ∧
      ∫ x, g (x - y) ∂om D ≤ ∫ z, (closedBall (0 : E d) R).indicator g z := by
  have hm := D.isOpen.measurableSet
  have h1 : Integrable (fun x => (closedBall (0 : E d) R).indicator g (x - y)) volume :=
    (cut_int hg R).comp_sub_right y
  have he : EqOn (fun x => (closedBall (0 : E d) R).indicator g (x - y)) (fun x => g (x - y))
      D.carrier := fun x hx => indicator_of_mem (hR x hx y hy) _
  refine ⟨h1.integrableOn.congr_fun he hm, ?_⟩
  rw [← setIntegral_congr_fun hm he, ← integral_sub_right_eq_self (μ := volume) _ y]
  exact setIntegral_le_integral h1 (.of_forall fun y => indicator_nonneg (fun z _ => h0 z) _)

/-- a nonnegative locally integrable convolution kernel is a Schur kernel on the domain -/
private lemma schur (D : C2Domain d) {g : E d → ℝ} (hg : LocallyIntegrable g volume)
    (h0 : ∀ z, 0 ≤ g z) : ∃ C, 0 ≤ C ∧ Schur D (fun x y => g (x - y)) C := by
  obtain ⟨R, hR⟩ := dom_rad D
  have hm := D.isOpen.measurableSet
  refine ⟨_, integral_nonneg fun z => indicator_nonneg (fun z _ => h0 z) z, ?_, fun x y => h0 _,
    (ae_restrict_mem hm).mono fun x hx => row_bd hg h0 hR hx,
    (ae_restrict_mem hm).mono fun y hy => col_bd hg h0 hR hy⟩
  have h1 := (ker_int D hg (integrable_const (1 : ℝ))).aestronglyMeasurable
  simp only [mul_one] at h1
  exact h1

/-- Fubini for a convolution over the domain tested with a bounded function of compact support
in the domain -/
private lemma fub (D : C2Domain d) {g f ζ : E d → ℝ} (hg : LocallyIntegrable g volume)
    (hf : Integrable f (om D)) (hc : Continuous ζ) (hs : ∀ x ∉ D.carrier, ζ x = 0) :
    ∫ x in D.carrier, (∫ y, g (x - y) * f y ∂om D) * ζ x =
      ∫ y, f y * (∫ z, g z * ζ (z + y)) ∂om D := by
  obtain ⟨C, -, hC⟩ := cont_bdd D hc
  have h1 : Integrable (fun p : E d × E d => g (p.1 - p.2) * f p.2 * ζ p.1)
      ((om D).prod (om D)) :=
    (ker_int D hg hf).mul_bdd (c := C) (hc.comp continuous_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae hC)
  calc _ = ∫ x, ∫ y, g (x - y) * f y * ζ x ∂om D ∂om D := by
        simp only [integral_mul_const]
    _ = ∫ y, ∫ x, g (x - y) * f y * ζ x ∂om D ∂om D := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul,
          setIntegral_eq_of_supp (D := D) fun x hx => by rw [hs x hx, mul_zero],
          ← integral_add_right_eq_self _ y]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [add_sub_cancel_right]
        ring

/-- the weak derivative of a convolution over the domain -/
private lemma weak (D : C2Domain d) {g g' f : E d → ℝ} {i : Fin d} (hg : LocallyIntegrable g volume)
    (hg' : LocallyIntegrable g' volume) (hf : Integrable f (om D))
    (h : ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, g z * partialDeriv i ψ z = -∫ z, g' z * ψ z)
    {ψ : E d → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (h3 : C1c D.carrier ψ) :
    ∫ x in D.carrier, (∫ y, g (x - y) * f y ∂om D) * partialDeriv i ψ x =
      -∫ x in D.carrier, (∫ y, g' (x - y) * f y ∂om D) * ψ x := by
  rw [fub D hg hf (pd_cont h3.smooth i) fun x hx => h3.pd_zero i hx,
    fub D hg' hf h3.smooth.continuous fun x hx => h3.eq_zero hx, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h4 := h (fun z => ψ (z + y)) (h1.comp (contDiff_id.add contDiff_const))
    (h2.comp_homeomorph (Homeomorph.addRight y))
  have h5 : ∀ z, partialDeriv i (fun z => ψ (z + y)) z = partialDeriv i ψ (z + y) := fun z => by
    simp only [partialDeriv, fderiv_comp_add_right]
  simp only [h5] at h4
  simp only [h4, mul_neg]

/-- a convolution over the domain of an `L²` function is in `H¹`, with pointwise bounds -/
private lemma h1 (D : C2Domain d) {J k : E d → ℝ} {G : Fin d → E d → ℝ} {C : ℝ}
    (hJ : LocallyIntegrable J volume) (hG : ∀ i, LocallyIntegrable (G i) volume)
    (hk : LocallyIntegrable k volume) (hS : Schur D (fun x y => k (x - y)) C)
    (hJk : ∀ z, |J z| ≤ k z) (hGk : ∀ i z, |G i z| ≤ k z)
    (h : ∀ i, ∀ ψ : E d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, J z * partialDeriv i ψ z = -∫ z, G i z * ψ z)
    {f : E d → ℝ} (hf : MemLp f 2 (om D)) :
    H1 D (fun x => ∫ y, J (x - y) * f y ∂om D) (fun i x => ∫ y, G i (x - y) * f y ∂om D) ∧
      ∀ᵐ x ∂om D, |∫ y, J (x - y) * f y ∂om D| ≤ Kop D (fun x y => k (x - y)) f x ∧
        ∀ i, |∫ y, G i (x - y) * f y ∂om D| ≤ Kop D (fun x y => k (x - y)) f x := by
  have hf1 : Integrable f (om D) := hf.integrable one_le_two
  have hK := (ker_int D hk hf1.abs).prod_right_ae
  have key : ∀ g : E d → ℝ, (∀ z, |g z| ≤ k z) → ∀ᵐ x ∂om D,
      |∫ y, g (x - y) * f y ∂om D| ≤ Kop D (fun x y => k (x - y)) f x := fun g hg => by
    filter_upwards [hK] with x hx
    refine norm_integral_le_of_norm_le (G := ℝ) hx (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)
  have mem : ∀ g : E d → ℝ, LocallyIntegrable g volume → (∀ z, |g z| ≤ k z) →
      MemLp (fun x => ∫ y, g (x - y) * f y ∂om D) 2 (om D) := fun g hg hgk =>
    (hS.two hf).1.mono' (ker_int D hg hf1).aestronglyMeasurable.integral_prod_right' (key g hgk)
  refine ⟨⟨mem J hJ hJk, fun i => mem _ (hG i) (hGk i), fun i ψ hψ => ?_⟩, ?_⟩
  · exact weak D hJ (hG i) hf1 (h i) hψ.1 hψ.2.1 (C1c.of_test hψ)
  · filter_upwards [key J hJk, ae_all_iff.2 fun i => key _ (hGk i)] with x h1 h2 using ⟨h1, h2⟩

end Conv

/-- under hypothesis A2 the non-local operators map `L²(Ω)` to `H¹(Ω)`, with pointwise bounds of
the value and of the gradient by one integral operator with a Schur kernel -/
private theorem conv_h1 (M : Model d) (D : C2Domain d) (hD : M.Ω = D.carrier) (h : M.A2) :
    ∃ (k : E d → E d → ℝ) (C : ℝ), 0 ≤ C ∧ Schur D k C ∧
      (∃ Da : Fin d → E d → ℝ, H1 D M.kernelMass Da ∧
        ∀ᵐ x ∂om D, |M.kernelMass x| ≤ C ∧ ∀ i, |Da i x| ≤ C) ∧
      ∀ f : E d → ℝ, MemLp f 2 (om D) → ∃ Dg : Fin d → E d → ℝ, H1 D (M.convolve f) Dg ∧
        ∀ᵐ x ∂om D, |M.convolve f x| ≤ Kop D k f x ∧ ∀ i, |Dg i x| ≤ Kop D k f x := by
  obtain ⟨⟨DJ, ⟨hJ, hDJ, hw⟩, -⟩, -⟩ := h
  rw [locallyIntegrableOn_univ] at hJ hDJ
  have hG : ∀ i, LocallyIntegrable (fun z => DJ z i) volume := fun i x => by
    obtain ⟨s, hs, hi⟩ := hDJ x
    exact ⟨s, hs, (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi⟩
  have hk : LocallyIntegrable (fun z => |M.J z| + ‖DJ z‖) volume := fun x =>
    (hJ x).norm.add (hDJ x).norm
  obtain ⟨C, hC, hS⟩ := Conv.schur D hk fun z => add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hc : ∀ f : E d → ℝ, M.convolve f = fun x => ∫ y, M.J (x - y) * f y ∂om D := fun f => by
    funext x
    rw [Model.convolve, hD]
  have hm : M.kernelMass = fun x => ∫ y, M.J (x - y) * (fun _ => (1 : ℝ)) y ∂om D := by
    funext x
    simp only [Model.kernelMass, hD, mul_one]
  have main := fun (f : E d → ℝ) (hf : MemLp f 2 (om D)) =>
    Conv.h1 D hJ hG hk hS (fun z => le_add_of_nonneg_right (norm_nonneg _))
      (fun i z => (PiLp.norm_apply_le (DJ z) i).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (fun i ψ h1 h2 => by
        have := hw ψ ⟨h1, h2⟩ (subset_univ _) (EuclideanSpace.single i 1)
        simpa [partialDeriv, EuclideanSpace.inner_single_right] using this) hf
  refine ⟨_, C, hC, hS, ?_, fun f hf => ?_⟩
  · have h1 : MemLp (fun _ : E d => (1 : ℝ)) 2 (om D) := memLp_const 1
    obtain ⟨h2, h3⟩ := main _ h1
    rw [← hm] at h2
    refine ⟨_, h2, ?_⟩
    filter_upwards [h3, hS.sup h1 (M := 1) (.of_forall fun _ => by simp)] with x h4 h5
    rw [mul_one] at h5
    rw [hm]
    exact ⟨h4.1.trans h5.2, fun i => (h4.2 i).trans h5.2⟩
  · rw [hc]
    exact ⟨_, main f hf⟩

end Reg

end

/-! ### The integrated weak formulation -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (IsTestFunction IsTimeTest)

namespace Weak

/-- A continuous function on `[0, T]` whose distributional derivative on `(0, T)` is integrable is
the integral of that derivative. -/
private theorem ftc_of_weak {T : ℝ} (hT : 0 < T) {F f : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T))
    (hf : IntegrableOn f (Ioo 0 T))
    (h : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioo 0 T →
      ∫ r in Ioo 0 T, F r * deriv a r = -∫ r in Ioo 0 T, f r * a r) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, F t - F s = ∫ r in s..t, f r := by
  have hfi : IntervalIntegrable f volume 0 T := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  set Φ : ℝ → ℝ := fun r => F r - ∫ u in (0 : ℝ)..r, f u with hΦ
  have hPc : ContinuousOn (fun r => ∫ u in (0 : ℝ)..r, f u) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval
      (hfi.1.congr_set_ae Ioc_ae_eq_Icc.symm |> fun h => by rwa [uIcc_of_le hT.le])
    rwa [uIcc_of_le hT.le] at this
  have hΦc : ContinuousOn Φ (Icc 0 T) := hF.sub hPc
  have hΦi : IntegrableOn Φ (Ioo 0 T) := (hΦc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  -- `Φ` is orthogonal to derivatives of test functions
  have h1 : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ioo 0 T →
      ∫ r in Ioo 0 T, Φ r * deriv a r = 0 := by
    intro a ha hac has
    have hda : Continuous (deriv a) := ha.continuous_deriv (by simp)
    have ha0 : a 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (has h).1.false
    have haT : a T = 0 := image_eq_zero_of_notMem_tsupport fun h => (has h).2.false
    have h2 := (hfi.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).integral_mul_deriv_eq_deriv_mul
      (ha.of_le (by simp) : ContDiff ℝ 1 a).contDiffOn.absolutelyContinuousOnInterval
    rw [ha0, haT, mul_zero, mul_zero, sub_zero, zero_sub] at h2
    have h3 : ∫ r in (0 : ℝ)..T, deriv (fun r => ∫ u in (0 : ℝ)..r, f u) r * a r =
        ∫ r in Ioo 0 T, f r * a r := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae hfi.ae_hasDerivAt_integral] with r hr h4
      have h5 : r ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hr
      rw [(h4 h5 0 (by simp)).deriv]
    rw [h3, intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at h2
    have e1 : IntegrableOn (fun r => F r * deriv a r) (Ioo 0 T) :=
      ((hF.mul hda.continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have e2 : IntegrableOn (fun r => (∫ u in (0 : ℝ)..r, f u) * deriv a r) (Ioo 0 T) :=
      ((hPc.mul hda.continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    simp only [hΦ, sub_mul]
    rw [integral_sub e1 e2, h a ha hac has, h2]
    ring
  -- a fixed bump function
  obtain ⟨κ, hκ1, hκ2, hκ3, hκ4⟩ : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ Ioo 0 T ∧ ∫ r in Ioo 0 T, κ r = 1 := by
    let b : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
    have hs : tsupport (b.normed volume) ⊆ Ioo 0 T := by
      rw [b.tsupport_normed_eq]
      intro r hr
      rw [mem_closedBall, Real.dist_eq, abs_le] at hr
      have h1 : b.rOut = T / 4 := rfl
      rw [h1] at hr
      constructor <;> linarith [hr.1, hr.2]
    refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hs, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
    exact b.integral_normed
  set C := ∫ r in Ioo 0 T, Φ r * κ r with hC
  have h2 : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 T →
      ∫ r in Ioo 0 T, (Φ r - C) * g r = 0 := by
    intro g hg hgc hgs
    set c := ∫ r in Ioo 0 T, g r with hc
    set d : ℝ → ℝ := fun r => g r - c * κ r with hd
    have hdc : ContDiff ℝ ∞ d := hg.sub (contDiff_const.mul hκ1)
    set a : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, d u with ha
    have hder : ∀ r, HasDerivAt a (d r) r := fun r =>
      intervalIntegral.integral_hasDerivAt_right (hdc.continuous.intervalIntegrable _ _)
        (hdc.continuous.stronglyMeasurableAtFilter _ _) hdc.continuous.continuousAt
    have hda : deriv a = d := funext fun r => (hder r).deriv
    have hac : ContDiff ℝ ∞ a := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨fun r => (hder r).differentiableAt, by rwa [hda]⟩
    -- the support of `d` lies in a compact interval
    have hK : IsCompact (tsupport g ∪ tsupport κ) := hgc.union hκ2
    have hKs : tsupport g ∪ tsupport κ ⊆ Ioo 0 T := union_subset hgs hκ3
    have hd0 : ∀ r ∉ tsupport g ∪ tsupport κ, d r = 0 := by
      intro r hr
      rw [mem_union, not_or] at hr
      simp [hd, image_eq_zero_of_notMem_tsupport hr.1, image_eq_zero_of_notMem_tsupport hr.2]
    have hκne : (tsupport g ∪ tsupport κ).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, union_empty_iff] at hne
      have : ∀ r, κ r = 0 := fun r => image_eq_zero_of_notMem_tsupport (by simp [hne.2])
      simp [this] at hκ4
    obtain ⟨α, hα, hα'⟩ := hK.exists_isLeast hκne
    obtain ⟨β, hβ, hβ'⟩ := hK.exists_isGreatest hκne
    have hα0 := hKs hα
    have hβ0 := hKs hβ
    have hdlt : ∀ r < α, d r = 0 := fun r hr => hd0 r fun h => (hα' h).not_gt hr
    have hdgt : ∀ r > β, d r = 0 := fun r hr => hd0 r fun h => (hβ' h).not_gt hr
    have htot : ∫ u in (0 : ℝ)..T, d u = 0 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, hd,
        integral_sub (hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn
        ((hκ1.continuous.integrable_of_hasCompactSupport hκ2).integrableOn.const_mul c),
        integral_const_mul, hκ4, ← hc]
      ring
    have hz1 : ∀ r < α, a r = 0 := by
      intro r hr
      simp only [ha]
      refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
      exact hdlt u ((mem_uIcc.1 hu).elim (fun h => h.2.trans_lt hr) fun h => h.2.trans_lt hα0.1)
    have hz2 : ∀ r > β, a r = 0 := by
      intro r hr
      have : a r = a T + ∫ u in T..r, d u := by
        simp only [ha]
        rw [intervalIntegral.integral_add_adjacent_intervals] <;>
          exact hdc.continuous.intervalIntegrable _ _
      rw [this]
      simp only [ha, htot, zero_add]
      refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
      exact hdgt u ((mem_uIcc.1 hu).elim (fun h => hβ0.2.trans_le h.1) fun h => hr.trans_le h.1)
    have hsupp : tsupport a ⊆ Icc α β := by
      refine closure_minimal (fun r hr => ?_) isClosed_Icc
      by_contra h
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact hr (h.elim (hz1 r) (hz2 r))
    have h3 := h1 a hac (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp)
      (hsupp.trans fun r hr => ⟨hα0.1.trans_le hr.1, hr.2.trans_lt hβ0.2⟩)
    rw [hda] at h3
    have hgi : IntegrableOn (fun r => Φ r * g r) (Ioo 0 T) :=
      ((hΦc.mul hg.continuous.continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hκi : IntegrableOn (fun r => Φ r * κ r) (Ioo 0 T) :=
      ((hΦc.mul hκ1.continuous.continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have e1 : ∫ r in Ioo 0 T, Φ r * d r = (∫ r in Ioo 0 T, Φ r * g r) - c * C := by
      rw [hC, ← integral_const_mul, ← integral_sub hgi (hκi.const_mul c)]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [hd]; ring
    have e2 : ∫ r in Ioo 0 T, (Φ r - C) * g r = (∫ r in Ioo 0 T, Φ r * g r) - C * c := by
      rw [hc, ← integral_const_mul, ← integral_sub hgi
        ((hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn.const_mul C)]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only; ring
    rw [e2]
    linarith
  -- hence `Φ` is constant
  have h3 : ∀ᵐ r, r ∈ Ioo 0 T → Φ r - C = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hΦi.sub (integrableOn_const (by simp))).locallyIntegrableOn) fun g hg hgc hgs => ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgs h), zero_smul]]
    simpa only [smul_eq_mul, mul_comm] using h2 g hg hgc hgs
  have h4 : ∀ r ∈ Icc 0 T, Φ r = C := by
    have h5 : EqOn Φ (fun _ => C) (Ioo 0 T) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
        (hΦc.mono Ioo_subset_Icc_self) continuousOn_const
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [h3] with r hr hr' using sub_eq_zero.1 (hr hr')
    have h6 := h5.of_subset_closure hΦc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
    exact h6
  intro s hs t ht
  have h5 := h4 s hs
  have h6 := h4 t ht
  simp only [hΦ] at h5 h6
  have h7 : (∫ u in (0 : ℝ)..s, f u) + ∫ u in s..t, f u = ∫ u in (0 : ℝ)..t, f u := by
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact hfi.mono_set (by
        rw [uIcc_of_le hT.le, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    · exact hfi.mono_set (by
        rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc hs ht)
  linarith

/-- the pairing of a slice with a fixed function is integrable in time -/
private lemma int_pair {D : C2Domain d} {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {F : ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) {ζ : E d → ℝ} (hζ : MemLp ζ 2 (om D)) :
    IntegrableOn (fun r => ∫ x, F r x * ζ x ∂om D) (Ioc s t) :=
  (integrable_slice_mul hF (memLp_snd hζ)).mono_measure (Chain.ae_Ioc hs ht)

/-- the time integral of the pairing is continuous in the test function -/
private lemma lim_pair {D : C2Domain d} {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {F : ℝ → E d → ℝ}
    (hF : MemLp (uncurry F) 2 (Qm D T)) {ζ : ℕ → E d → ℝ} {ζ' : E d → ℝ}
    (h : L2Lim (om D) ζ ζ') :
    Tendsto (fun k => ∫ r in Ioc s t, ∫ x, F r x * ζ k x ∂om D) atTop
      (𝓝 (∫ r in Ioc s t, ∫ x, F r x * ζ' x ∂om D)) := by
  have hle := Chain.ae_Ioc hs ht
  have hn : Integrable (fun r => n2 (om D) (F r)) (volume.restrict (Ioc s t)) :=
    ((n2_slice_memLp hF).integrable (by norm_num)).mono_measure hle
  have hm : ∀ᵐ r ∂volume.restrict (Ioc s t), MemLp (F r) 2 (om D) :=
    (slice_memLp hF).filter_mono (ae_mono hle)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := h.lim.const_mul (∫ r in Ioc s t, n2 (om D) (F r))
  rw [mul_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h0
  rw [← integral_sub (int_pair hs ht hF (h.mem k)) (int_pair hs ht hF h.mem_lim),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hn.mul_const _) ?_
  filter_upwards [hm] with r hr
  rw [← integral_sub (imul hr (h.mem k)) (imul hr h.mem_lim), Real.norm_eq_abs]
  refine le_of_eq_of_le ?_ (abs_integral_mul_le hr ((h.mem k).sub h.mem_lim))
  congr 1
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)

/-- the right-hand side of the integrated equation, term by term -/
private lemma rhs_eq {D : C2Domain d} {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T)
    {Y : Fin d → ℝ → E d → ℝ} {f : ℝ → E d → ℝ} (hY : ∀ i, MemLp (uncurry (Y i)) 2 (Qm D T))
    (hf : MemLp (uncurry f) 2 (Qm D T)) {ζ : E d → ℝ} {Dζ : Fin d → E d → ℝ}
    (hζ : MemLp ζ 2 (om D)) (hD : ∀ i, MemLp (Dζ i) 2 (om D)) :
    ∫ r in Ioc s t, ((∫ x, f r x * ζ x ∂om D) - ∑ i, ∫ x, Y i r x * Dζ i x ∂om D) =
      (∫ r in Ioc s t, ∫ x, f r x * ζ x ∂om D) -
        ∑ i, ∫ r in Ioc s t, ∫ x, Y i r x * Dζ i x ∂om D := by
  rw [integral_sub (int_pair hs ht hf hζ)
    (integrable_finsetSum _ fun i _ => int_pair hs ht (hY i) (hD i)),
    integral_finsetSum _ fun i _ => int_pair hs ht (hY i) (hD i)]

/-- the integrated equation passes to `H¹`-limits of the test function -/
private lemma eq_of_lim {D : C2Domain d} {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {u : E d → ℝ}
    (hu : MemLp u 2 (om D)) {Y : Fin d → ℝ → E d → ℝ} {f : ℝ → E d → ℝ}
    (hY : ∀ i, MemLp (uncurry (Y i)) 2 (Qm D T)) (hf : MemLp (uncurry f) 2 (Qm D T))
    {ζ : ℕ → E d → ℝ} {Dζ : ℕ → Fin d → E d → ℝ} {ζ' : E d → ℝ} {Dζ' : Fin d → E d → ℝ}
    (h : L2Lim (om D) ζ ζ') (hD : ∀ i, L2Lim (om D) (fun k => Dζ k i) (Dζ' i))
    (he : ∀ k, ∫ x, u x * ζ k x ∂om D = ∫ r in Ioc s t, ((∫ x, f r x * ζ k x ∂om D) -
      ∑ i, ∫ x, Y i r x * Dζ k i x ∂om D)) :
    ∫ x, u x * ζ' x ∂om D = ∫ r in Ioc s t, ((∫ x, f r x * ζ' x ∂om D) -
      ∑ i, ∫ x, Y i r x * Dζ' i x ∂om D) := by
  rw [rhs_eq hs ht hY hf h.mem_lim fun i => (hD i).mem_lim]
  refine tendsto_nhds_unique ((L2Lim.const hu).integral_mul h) ?_
  refine ((lim_pair hs ht hf h).sub
    (tendsto_finsetSum _ fun i _ => lim_pair hs ht (hY i) (hD i))).congr fun k => ?_
  rw [he k, rhs_eq hs ht hY hf (h.mem k) fun i => (hD i).mem k]

/-- pairing with a fixed function is continuous in time -/
private lemma cont_pair {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ}
    (sl : ∀ t ∈ Icc 0 T, MemLp (w t) 2 (om D))
    (ct : ∀ t ∈ Icc 0 T,
      Tendsto (fun s => n2 (om D) fun x => w s x - w t x) (𝓝[Icc 0 T] t) (𝓝 0))
    {ζ : E d → ℝ} (hζ : MemLp ζ 2 (om D)) :
    ContinuousOn (fun t => ∫ x, w t x * ζ x ∂om D) (Icc 0 T) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 := (ct t ht).mul_const (n2 (om D) ζ)
  rw [zero_mul] at h0
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_sub (imul (sl s hs) hζ) (imul (sl t ht) hζ), Real.norm_eq_abs]
  refine le_of_eq_of_le ?_ (abs_integral_mul_le ((sl s hs).sub (sl t ht)) hζ)
  congr 1
  exact integral_congr_ae (.of_forall fun x => by simp only; ring)

/-- a time factor can be moved out of the space integral -/
private lemma fub {D : C2Domain d} {T : ℝ} {F : ℝ → E d → ℝ} (hF : MemLp (uncurry F) 2 (Qm D T))
    {ζ : E d → ℝ} (hζ : MemLp ζ 2 (om D)) {a : ℝ → ℝ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ r, ‖a r‖ ≤ C) :
    Integrable (fun z : ℝ × E d => F z.1 z.2 * ζ z.2 * a z.1) (Qm D T) ∧
      ∫ z, F z.1 z.2 * ζ z.2 * a z.1 ∂Qm D T =
        ∫ r in Ioo 0 T, (∫ x, F r x * ζ x ∂om D) * a r := by
  have hi : Integrable (fun z : ℝ × E d => F z.1 z.2 * ζ z.2 * a z.1) (Qm D T) :=
    (imul hF (memLp_snd hζ)).mul_bdd (c := C) (ha.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun z => hC z.1)
  refine ⟨hi, (integral_prod _ hi).trans ?_⟩
  exact integral_congr_ae (.of_forall fun r => integral_mul_const (a r) fun x => F r x * ζ x)

/-- the integrated equation for smooth test functions -/
private lemma eq_smooth {D : C2Domain d} {T : ℝ} (hT : 0 < T) {w : ℝ → E d → ℝ}
    {Y : Fin d → ℝ → E d → ℝ} {f : ℝ → E d → ℝ} (hw : MemLp (uncurry w) 2 (Qm D T))
    (hY : ∀ i, MemLp (uncurry (Y i)) 2 (Qm D T)) (hf : MemLp (uncurry f) 2 (Qm D T))
    (sl : ∀ t ∈ Icc 0 T, MemLp (w t) 2 (om D))
    (ct : ∀ t ∈ Icc 0 T,
      Tendsto (fun s => n2 (om D) fun x => w s x - w t x) (𝓝[Icc 0 T] t) (𝓝 0))
    {ζ : E d → ℝ} (hζ : IsTestFunction ζ)
    (heq : ∀ θ : ℝ → ℝ, IsTimeTest T θ →
      ∫ z, (-(w z.1 z.2 * ζ z.2 * deriv θ z.1) +
        ((∑ i, Y i z.1 z.2 * partialDeriv i ζ z.2) - f z.1 z.2 * ζ z.2) * θ z.1) ∂Qm D T = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ x, (w t x - w s x) * ζ x ∂om D = ∫ r in Ioc s t, ((∫ x, f r x * ζ x ∂om D) -
      ∑ i, ∫ x, Y i r x * partialDeriv i ζ x ∂om D) := by
  have hζ1 : C1c univ ζ := ⟨hζ.1.of_le (by simp), hζ.2, subset_univ _⟩
  have hζ2 : MemLp ζ 2 (om D) := hζ1.memLp _
  have hD2 : ∀ i, MemLp (partialDeriv i ζ) 2 (om D) := fun i => hζ1.memLp_pd i _
  have hsI : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hGi : IntegrableOn (fun r => (∫ x, f r x * ζ x ∂om D) -
      ∑ i, ∫ x, Y i r x * partialDeriv i ζ x ∂om D) (Ioo 0 T) :=
    (integrable_slice_mul hf (memLp_snd hζ2)).sub (integrable_finsetSum _ fun i _ =>
      integrable_slice_mul (hY i) (memLp_snd (hD2 i)))
  have h1 := ftc_of_weak hT (cont_pair sl ct hζ2) hGi ?_ s hsI t htI
  · rw [intervalIntegral.integral_of_le hst] at h1
    rw [← h1, ← integral_sub (imul (sl t htI) hζ2) (imul (sl s hsI) hζ2)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  intro a ha hac has
  have hda : Continuous (deriv a) := ha.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := ha.continuous.bounded_above_of_compact_support hac
  obtain ⟨C', hC'⟩ := hda.bounded_above_of_compact_support hac.deriv
  have e1 := fub hw hζ2 hda hC'
  have e2 := fub hf hζ2 ha.continuous hC
  have e3 := fun i => fub (hY i) (hD2 i) ha.continuous hC
  have h2 := heq a ⟨ha, hac, has⟩
  have h3 : ∫ z, (-(w z.1 z.2 * ζ z.2 * deriv a z.1) +
      ((∑ i, Y i z.1 z.2 * partialDeriv i ζ z.2) - f z.1 z.2 * ζ z.2) * a z.1) ∂Qm D T =
      -(∫ z, w z.1 z.2 * ζ z.2 * deriv a z.1 ∂Qm D T) +
        ((∑ i, ∫ z, Y i z.1 z.2 * partialDeriv i ζ z.2 * a z.1 ∂Qm D T) -
          ∫ z, f z.1 z.2 * ζ z.2 * a z.1 ∂Qm D T) := by
    have i1 : Integrable (fun z : ℝ × E d => -(w z.1 z.2 * ζ z.2 * deriv a z.1)) (Qm D T) :=
      e1.1.neg
    have i3 := integrable_finsetSum Finset.univ fun i _ => (e3 i).1
    have i4 : Integrable (fun z : ℝ × E d => (∑ i, Y i z.1 z.2 * partialDeriv i ζ z.2 * a z.1) -
      f z.1 z.2 * ζ z.2 * a z.1) (Qm D T) := i3.sub e2.1
    rw [← integral_neg, ← integral_finsetSum _ fun i _ => (e3 i).1, ← integral_sub i3 e2.1,
      ← integral_add i1 i4]
    exact integral_congr_ae (.of_forall fun z => by simp only [sub_mul, Finset.sum_mul])
  have h4 : ∫ r in Ioo 0 T, ((∫ x, f r x * ζ x ∂om D) -
      ∑ i, ∫ x, Y i r x * partialDeriv i ζ x ∂om D) * a r =
      (∫ z, f z.1 z.2 * ζ z.2 * a z.1 ∂Qm D T) -
        ∑ i, ∫ z, Y i z.1 z.2 * partialDeriv i ζ z.2 * a z.1 ∂Qm D T := by
    have i2 : Integrable (fun r => (∫ x, f r x * ζ x ∂om D) * a r) (tm T) :=
      (integrable_slice_mul hf (memLp_snd hζ2)).mul_bdd (c := C)
        ha.continuous.aestronglyMeasurable (.of_forall hC)
    have i3 : ∀ i, Integrable (fun r => (∫ x, Y i r x * partialDeriv i ζ x ∂om D) * a r)
        (tm T) := fun i => (integrable_slice_mul (hY i) (memLp_snd (hD2 i))).mul_bdd (c := C)
        ha.continuous.aestronglyMeasurable (.of_forall hC)
    simp only [sub_mul, Finset.sum_mul]
    rw [integral_sub i2 (integrable_finsetSum _ fun i _ => i3 i),
      integral_finsetSum _ fun i _ => i3 i, e2.2, Finset.sum_congr rfl fun i _ => (e3 i).2]
  rw [h3] at h2
  rw [h4, ← e1.2]
  linarith

end Weak

/-- the weak formulation with product test functions gives the integrated form in `Par` -/
private theorem par_of_weak {D : C2Domain d} {T : ℝ} (hT : 0 < T) {w : ℝ → E d → ℝ}
    {Dw Y : Fin d → ℝ → E d → ℝ} {f : ℝ → E d → ℝ} (hw : MemLp (uncurry w) 2 (Qm D T))
    (hDw : ∀ i, MemLp (uncurry (Dw i)) 2 (Qm D T)) (hY : ∀ i, MemLp (uncurry (Y i)) 2 (Qm D T))
    (hf : MemLp (uncurry f) 2 (Qm D T)) (h1 : ∀ᵐ t ∂tm T, H1 D (w t) fun i => Dw i t)
    (sl : ∀ t ∈ Icc 0 T, MemLp (w t) 2 (om D))
    (ct : ∀ t ∈ Icc 0 T,
      Tendsto (fun s => n2 (om D) fun x => w s x - w t x) (𝓝[Icc 0 T] t) (𝓝 0))
    (heq : ∀ θ : ℝ → ℝ, IsTimeTest T θ → ∀ ζ : E d → ℝ, IsTestFunction ζ →
      ∫ z, (-(w z.1 z.2 * ζ z.2 * deriv θ z.1) +
        ((∑ i, Y i z.1 z.2 * partialDeriv i ζ z.2) - f z.1 z.2 * ζ z.2) * θ z.1) ∂Qm D T = 0) :
    Par D T w Dw Y f := by
  refine ⟨hT, hw, hDw, hY, hf, h1, sl, ct, fun s t hs hst ht ζ Dζ hζ => ?_⟩
  have hu : MemLp (fun x => w t x - w s x) 2 (om D) :=
    (sl t ⟨hs.trans hst, ht⟩).sub (sl s ⟨hs, hst.trans ht⟩)
  obtain ⟨η, hη, h0, hD⟩ := hζ.approx
  refine Weak.eq_of_lim hs ht hu hY hf h0 hD fun k => ?_
  obtain ⟨ξ, hξ, hlim⟩ := (hη k).exists_smooth isOpen_univ
  refine Weak.eq_of_lim hs ht hu hY hf (ζ := ξ) (Dζ := fun j i => partialDeriv i (ξ j))
    (L2Lim.of_unif (fun j => (C1c.of_test (hξ j)).memLp _) ((hη k).memLp _)
      fun ε hε => (hlim ε hε).mono fun j hj x => (hj x).1)
    (fun i => L2Lim.of_unif (fun j => (C1c.of_test (hξ j)).memLp_pd i _) ((hη k).memLp_pd i _)
      fun ε hε => (hlim ε hε).mono fun j hj x => (hj x).2 i) fun j => ?_
  have hj : IsTestFunction (ξ j) := ⟨(hξ j).1, (hξ j).2.1⟩
  exact Weak.eq_smooth hT hw hY hf sl ct hj (fun θ hθ => heq θ hθ _ hj) hs hst ht

end Reg

end

/-! ### Reduction of the model -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (Model)

namespace SolW

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

/-- the domain is measurable -/
private lemma meas_dom (D : C2Domain d) : MeasurableSet D.carrier := by
  rw [D.carrier_eq]
  exact (isOpen_lt D.contDiff_ρ.continuous continuous_const).measurableSet

/-- a directional derivative in coordinates -/
private lemma fderiv_sum (ζ : E d → ℝ) (x v : E d) :
    fderiv ℝ ζ x v = ∑ i, v i * partialDeriv i ζ x := by
  have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : E d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

/-- weak gradients in coordinates -/
private lemma h1_of_weak {D : C2Domain d} {f : E d → ℝ} {G : E d → E d}
    (h : IsWeakGradientOn D.carrier f G) (hf : MemLp f 2 (om D))
    (hG : ∀ i, MemLp (fun x => G x i) 2 (om D)) : H1 D f fun i x => G x i := by
  refine ⟨hf, hG, fun i ψ hψ => ?_⟩
  have h1 := h.2.2 ψ ⟨hψ.1, hψ.2.1⟩ hψ.2.2 (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_right, partialDeriv] using h1

/-- components of a vector field in `L²` -/
private lemma comp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → E d}
    (hG : MemLp G 2 μ) (i : Fin d) : MemLp (fun x => G x i) 2 μ := by
  refine hG.mono ?_ (ae_of_all _ fun x => PiLp.norm_apply_le (G x) i)
  exact (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
    hG.aestronglyMeasurable

/-- continuity in time in terms of `n2` -/
private lemma ct_n2 {D : C2Domain d} {T : ℝ} {f : ℝ → E d → ℝ} {t : ℝ}
    (h : Tendsto (fun s => eLpNorm (f s - f t) 2 (om D)) (𝓝[Icc 0 T] t) (𝓝 0)) :
    Tendsto (fun s => n2 (om D) fun x => f s x - f t x) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  exact h1

/-- the initial value is attained -/
private lemma init {D : C2Domain d} {T : ℝ} (hT : 0 < T) {f : ℝ → E d → ℝ} {f₀ : E d → ℝ}
    (h : Tendsto (fun s => eLpNorm (f s - f 0) 2 (om D)) (𝓝[Icc 0 T] 0) (𝓝 0))
    (h' : Tendsto (fun t => eLpNorm (f t - f₀) 2 (om D)) (𝓝[>] 0) (𝓝 0)) :
    f 0 =ᵐ[om D] f₀ := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hT]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have h2 := (h.mono_left hle).add h'
  rw [add_zero] at h2
  have h3 : eLpNorm (f 0 - f₀) 2 (om D) ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    refine Eventually.of_forall fun s => ?_
    have e : f 0 - f₀ = (f s - f₀) - (f s - f 0) := by abel
    rw [e, add_comm]
    exact eLpNorm_sub_le (by norm_num)
  have h4 := (eLpNorm_eq_zero_iff (by norm_num)).1
    (le_antisymm h3 bot_le)
  filter_upwards [h4] with x hx
  exact sub_eq_zero.1 hx

/-- `F'` and `F''` of a `C²` function -/
private lemma deriv_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    (∀ s, HasDerivAt (deriv F) (iteratedDeriv 2 F s) s) ∧ Continuous (iteratedDeriv 2 F) := by
  have h2 : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨fun s => ?_, hF.continuous_iteratedDeriv 2 le_rfl⟩
  have h1 : ContDiff ℝ 1 (deriv F) := by
    have : ContDiff ℝ (1 + 1) F := by simpa [one_add_one_eq_two] using hF
    exact (contDiff_succ_iff_deriv.1 this).2.2
  rw [h2]
  exact ((h1.differentiable (by norm_num)) s).hasDerivAt

/-- the gradient of the chemical potential on one time slice -/
private lemma mu_slice {M : Model d} {D : C2Domain d} {k : E d → E d → ℝ} {C : ℝ}
    (hF : ContDiff ℝ 2 M.F) (hB : 0 < M.B) (hC : 0 ≤ C)
    {Da : Fin d → E d → ℝ} (ha : H1 D M.kernelMass Da)
    (ha' : ∀ᵐ x ∂om D, |M.kernelMass x| ≤ C ∧ ∀ i, |Da i x| ≤ C)
    {f m : E d → ℝ} {Df Dm Dg : Fin d → E d → ℝ} (hf : H1 D f Df) (hm : H1 D m Dm)
    (hg : H1 D (M.convolve f) Dg)
    (hg' : ∀ᵐ x ∂om D, |M.convolve f x| ≤ Kop D k f x ∧ ∀ i, |Dg i x| ≤ Kop D k f x)
    (he : ∀ᵐ x ∂om D, m x = M.A * deriv M.F (f x) + M.B * M.kernelMass x * f x -
      M.B * M.convolve f x) :
    ∀ᵐ x ∂om D, ∀ i,
      |Dm i x - (M.A * iteratedDeriv 2 M.F (f x) + M.B * M.kernelMass x) * Df i x| ≤
        M.B * (C + 1) * (|f x| + Kop D k f x) := by
  have hp := ha.mul_bdd hf (ha'.mono fun x hx => hx.1) fun i =>
    memLp_mul_bdd (ha.memD i).aestronglyMeasurable (ha'.mono fun x hx => hx.2 i) hf.mem
  have hq := (hm.sub (hp.const_mul M.B)).add (hg.const_mul M.B)
  obtain ⟨d1, d2⟩ := deriv_two hF
  have key := h1_comp_grad hf hq (G := fun s => M.A * deriv M.F s)
    (G1 := fun s => M.A * iteratedDeriv 2 M.F s) (fun s => (d1 s).const_mul M.A)
    (continuous_const.mul d2) (he.mono fun x hx => by simp only [hx]; ring)
  filter_upwards [key, ha', hg'] with x h1 h2 h3 i
  have h4 := h1 i
  have e : Dm i x - (M.A * iteratedDeriv 2 M.F (f x) + M.B * M.kernelMass x) * Df i x =
      M.B * (Da i x * f x - Dg i x) := by linear_combination h4
  have h5 : |Da i x * f x| ≤ C * |f x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h2.2 i) (abs_nonneg _)
  have h6 := h3.2 i
  have h7 : 0 ≤ Kop D k f x := (abs_nonneg _).trans h6
  rw [e, abs_mul, abs_of_pos hB, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  have h8 := abs_sub (Da i x * f x) (Dg i x)
  nlinarith [mul_nonneg hC h7, abs_nonneg (f x)]

end SolW

/-- the coefficient hypotheses in the form in which they are used -/
private theorem co_of_hyp (M : Model d) (D : C2Domain d) (hD : M.Ω = D.carrier) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB7 : M.B7) (hχ : M.χ = 0) : ∃ c₀ C₂ : ℝ, Co M D c₀ C₂ := by
  obtain ⟨⟨hA, hB, -⟩, ⟨-, -, hk0, a, ha⟩, ⟨hF, c₀, hc₀, h3⟩, ⟨c₁, c₂, hc₂, h4⟩,
    ⟨z, c₃, c₄, hz, -, hc₃, hc₄, h5⟩, ⟨hP, c₅, q, -, -, -, h6⟩, ⟨hh, Ch, h7⟩⟩ := hM
  obtain ⟨Cp, h8⟩ := hB7
  rw [hχ] at hc₀ hc₂
  rw [hD] at hk0 h3 ha
  refine ⟨c₀, |a| + |Cp| + |Ch|, hT, hA, hB, by simpa using hc₀, hF, ?_, hP,
    fun s => ⟨(h6 s).1, ?_⟩, hh, fun s => ?_, ⟨c₁, c₂, by simpa using hc₂, fun s => ?_⟩,
    ⟨c₃, c₄ + 1, hc₃.le, by linarith,
    fun s => ?_⟩⟩
  · filter_upwards [hk0, h3, ae_restrict_mem (SolW.meas_dom D)] with x h1 h2 hx
    refine ⟨h2, h1, ?_⟩
    have h9 : M.kernelMass x ≤ a := by
      refine le_trans ?_ (ha x hx).2
      rw [Model.kernelMass, hD]
      exact integral_mono (ha x hx).1 (ha x hx).1.abs fun y => le_abs_self _
    linarith [le_abs_self a, abs_nonneg Cp, abs_nonneg Ch]
  · linarith [le_abs_self (M.P s), h8 s, le_abs_self Cp, abs_nonneg a, abs_nonneg Ch]
  · linarith [h7 s, le_abs_self Ch, abs_nonneg a, abs_nonneg Cp]
  · simpa [sq_abs] using h4 s
  · have h9 := h5 s
    have h10 : |deriv M.F s| ≤ 1 + |deriv M.F s| ^ z := by
      rcases le_total |deriv M.F s| 1 with h | h
      · linarith [Real.rpow_nonneg (abs_nonneg (deriv M.F s)) z]
      · linarith [Real.self_le_rpow_of_one_le h hz.le]
    linarith

/-- weak solutions of the model satisfy the reduced system `Sol` -/
private theorem sol_of_weak (M : Model d) (D : C2Domain d) (hD : M.Ω = D.carrier) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB7 : M.B7) (hχ : M.χ = 0) :
    ∃ (k : E d → E d → ℝ) (Ck C₁ : ℝ), 0 ≤ Ck ∧ 0 ≤ C₁ ∧ Schur D k Ck ∧
      ∀ (u v : ℝ → E d → ℝ), MemLp (uncurry u) ⊤ (Qm D M.T) → MemLp (uncurry v) ⊤ (Qm D M.T) →
      ∀ (φ₀ σ₀ : E d → ℝ), MemLp φ₀ 2 (om D) → MemLp σ₀ 2 (om D) →
      ∀ (φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : ℝ → E d → E d),
        M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ →
        Sol M D k C₁ u v φ μ σ (fun i t x => Dφ t x i) (fun i t x => Dμ t x i)
          (fun i t x => Dσ t x i) ∧ φ 0 =ᵐ[om D] φ₀ ∧ σ 0 =ᵐ[om D] σ₀ := by
  obtain ⟨c₀, C₂, co⟩ := co_of_hyp M D hD hT hM hB7 hχ
  obtain ⟨k, C, hC, hk, ⟨Da, ha, ha'⟩, hcv⟩ := conv_h1 M D hD hM.2.1
  refine ⟨k, C, M.B * (C + 1), hC, mul_nonneg co.B_pos.le (by linarith), hk, ?_⟩
  intro u v hu hv φ₀ σ₀ _ _ φ μ σ Dφ Dμ Dσ hs
  obtain ⟨⟨hg, hμe, hweak, hiφ, hiσ⟩, ⟨wφ, wDφ, -, sφ, cφ, -⟩, wμ, wDμ,
    ⟨wσ, wDσ, -, sσ, cσ, -⟩⟩ := hs
  simp only [Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.cylinder, hD]
    at hg hμe hweak hiφ hiσ wφ wDφ sφ cφ wμ wDμ wσ wDσ sσ cσ
  have hu2 : MemLp (uncurry u) 2 (Qm D M.T) := hu.mono_exponent le_top
  have hv2 : MemLp (uncurry v) 2 (Qm D M.T) := hv.mono_exponent le_top
  have mφ := fun i => SolW.comp_memLp wDφ i
  have mμ := fun i => SolW.comp_memLp wDμ i
  have mσ := fun i => SolW.comp_memLp wDσ i
  have hR : MemLp (fun z : ℝ × E d => M.P (φ z.1 z.2) * (σ z.1 z.2 - μ z.1 z.2)) 2 (Qm D M.T) :=
    memLp_mul_bdd (C := C₂) (co.P_cont.comp_aestronglyMeasurable wφ.aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [abs_of_nonneg (co.P_bdd _).1]; exact (co.P_bdd _).2)
      (wσ.sub wμ)
  have hH : MemLp (fun z : ℝ × E d => M.h (φ z.1 z.2) * u z.1 z.2) 2 (Qm D M.T) :=
    memLp_mul_bdd (C := C₂) (co.h_cont.comp_aestronglyMeasurable wφ.aestronglyMeasurable)
      (ae_of_all _ fun z => co.h_bdd _) hu2
  have h1φ : ∀ᵐ t ∂tm M.T, H1 D (φ t) fun i x => Dφ t x i := by
    filter_upwards [hg, slice_memLp wφ, ae_all_iff.2 fun i => slice_memLp (F := fun t x => Dφ t x i)
      (mφ i)] with t h1 h2 h3
    exact SolW.h1_of_weak h1.1 h2 h3
  have h1μ : ∀ᵐ t ∂tm M.T, H1 D (μ t) fun i x => Dμ t x i := by
    filter_upwards [hg, slice_memLp wμ, ae_all_iff.2 fun i => slice_memLp (F := fun t x => Dμ t x i)
      (mμ i)] with t h1 h2 h3
    exact SolW.h1_of_weak h1.2.1 h2 h3
  have h1σ : ∀ᵐ t ∂tm M.T, H1 D (σ t) fun i x => Dσ t x i := by
    filter_upwards [hg, slice_memLp wσ, ae_all_iff.2 fun i => slice_memLp (F := fun t x => Dσ t x i)
      (mσ i)] with t h1 h2 h3
    exact SolW.h1_of_weak h1.2.2 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, SolW.init hT (cφ 0 ⟨le_rfl, hT.le⟩) hiφ,
    SolW.init hT (cσ 0 ⟨le_rfl, hT.le⟩) hiσ⟩
  · refine par_of_weak hT wφ mφ mμ (hR.sub hH) h1φ sφ (fun t ht => SolW.ct_n2 (cφ t ht)) ?_
    intro θ hθ ζ hζ
    rw [← (hweak θ hθ ζ hζ).2.1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Model.flux, hχ, SolW.fderiv_sum]
    ring
  · refine par_of_weak hT wσ mσ mσ (hR.neg.add hv2) h1σ sσ (fun t ht => SolW.ct_n2 (cσ t ht)) ?_
    intro θ hθ ζ hζ
    rw [← (hweak θ hθ ζ hζ).2.2.2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Model.flux, hχ, zero_smul, sub_zero, SolW.fderiv_sum]
    ring
  · filter_upwards [h1φ, h1μ, ae_slice hμe] with t h1 h2 h3
    obtain ⟨Dg, hg1, hg2⟩ := hcv (φ t) h1.mem
    have h4 : ∀ᵐ x ∂om D, μ t x = M.A * deriv M.F (φ t x) + M.B * M.kernelMass x * φ t x -
        M.B * M.convolve (φ t) x := by
      filter_upwards [h3] with x hx
      rw [hx, Model.chemicalPotential, hχ]; ring
    filter_upwards [h4, hg2, SolW.mu_slice co.F_C2 co.B_pos hC ha ha' h1 h2 hg1 hg2 h4]
      with x h5 h6 h7
    exact ⟨h5, h6.1, h7⟩

end Reg

end

/-! ### A bound in `L⁴` -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace L4

/-- powers of the positive part are differentiable -/
private lemma hasDerivAt_pos (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n + 2)) ((n + 2) * max x 0 ^ (n + 1)) x := by
  have h1 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ (n + 2)) 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun y hy => by simp [max_eq_right (mem_Iic.mp hy)]) (by simp)
  have h2 : HasDerivWithinAt (fun y : ℝ => max y 0 ^ (n + 2)) 0 (Ici 0) 0 := by
    have := (hasDerivAt_pow (n + 2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
    simp only [Nat.add_one_sub_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero] at this
    exact this.congr (fun y hy => by simp [max_eq_left (mem_Ici.mp hy)]) (by simp)
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h3 : (fun y : ℝ => max y 0 ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (mem_Iio.mp hy).le]
    simpa [max_eq_right h.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h3
  · simpa [Iic_union_Ici] using h1.union h2
  · have h3 : (fun y : ℝ => max y 0 ^ (n + 2)) =ᶠ[𝓝 x] fun y => y ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (mem_Ioi.mp hy).le]
    simpa [max_eq_left h.le] using (hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq h3

/-- powers of the truncation from below -/
private lemma hasDerivAt_up (n : ℕ) (m x : ℝ) :
    HasDerivAt (fun y : ℝ => max (y - m) 0 ^ (n + 2)) ((n + 2) * max (x - m) 0 ^ (n + 1)) x := by
  have h := (hasDerivAt_pos n (x - m)).comp x ((hasDerivAt_id x).sub_const m)
  rw [mul_one] at h
  exact h

/-- powers of the truncation from above -/
private lemma hasDerivAt_dn (n : ℕ) (m x : ℝ) : HasDerivAt (fun y : ℝ => max (-y - m) 0 ^ (n + 2))
    (-((n + 2) * max (-x - m) 0 ^ (n + 1))) x := by
  have h := (hasDerivAt_pos n (-x - m)).comp x ((hasDerivAt_id x).neg.sub_const m)
  rw [mul_neg, mul_one] at h
  exact h

/-- a function with second derivative `12 min(|s|, m)²` -/
private noncomputable def P0 (m s : ℝ) : ℝ := s ^ 4 - 4 * m *
    (max (s - m) 0 ^ 3 + max (-s - m) 0 ^ 3) -
  max (s - m) 0 ^ 4 - max (-s - m) 0 ^ 4

/-- the derivative of `P0` -/
private noncomputable def P1 (m s : ℝ) : ℝ := 4 * s ^ 3 -
  12 * m * (max (s - m) 0 ^ 2 - max (-s - m) 0 ^ 2) - 4 * (max (s - m) 0 ^ 3 - max (-s - m) 0 ^ 3)

/-- the second derivative of `P0` -/
private noncomputable def P2 (m s : ℝ) : ℝ := 12 * min |s| m ^ 2

/-- a function with derivative `min(|s|, m)` -/
private noncomputable def G0 (m s : ℝ) : ℝ := (max (s - 0) 0 ^ 2 - max (-s - 0) 0 ^ 2 -
  max (s - m) 0 ^ 2 + max (-s - m) 0 ^ 2) / 2

/-- the three cases in the definition of the truncated functions -/
private lemma cases {m : ℝ} (hm : 0 < m) (s : ℝ) :
    (|s| ≤ m ∧ max (s - m) 0 = 0 ∧ max (-s - m) 0 = 0 ∧ min |s| m = |s|) ∨
    (∃ x, 0 < x ∧ s = m + x ∧ |s| = m + x ∧ max (s - m) 0 = x ∧ max (-s - m) 0 = 0 ∧
      min |s| m = m) ∨
    (∃ x, 0 < x ∧ s = -(m + x) ∧ |s| = m + x ∧ max (s - m) 0 = 0 ∧ max (-s - m) 0 = x ∧
      min |s| m = m) := by
  rcases le_or_gt |s| m with h | h
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    exact .inl ⟨h, max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left h⟩
  · rcases le_or_gt 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at h ⊢
      exact .inr (.inl ⟨s - m, by linarith, by ring, by ring, max_eq_left (by linarith),
        max_eq_right (by linarith), min_eq_right h.le⟩)
    · rw [abs_of_neg h0] at h ⊢
      exact .inr (.inr ⟨-s - m, by linarith, by ring, by ring, max_eq_right (by linarith),
        max_eq_left (by linarith), min_eq_right h.le⟩)

private lemma d0 (m s : ℝ) : HasDerivAt (P0 m) (P1 m s) s := by
  have h := ((((hasDerivAt_pow 4 s).sub (((hasDerivAt_up 1 m s).add
    (hasDerivAt_dn 1 m s)).const_mul (4 * m)))).sub (hasDerivAt_up 2 m s)).sub
    (hasDerivAt_dn 2 m s)
  refine h.congr_deriv ?_
  rw [P1]; push_cast; ring

private lemma d1 {m : ℝ} (hm : 0 < m) (s : ℝ) : HasDerivAt (P1 m) (P2 m s) s := by
  have h := (((hasDerivAt_pow 3 s).const_mul 4).sub (((hasDerivAt_up 0 m s).sub
    (hasDerivAt_dn 0 m s)).const_mul (12 * m))).sub (((hasDerivAt_up 1 m s).sub
    (hasDerivAt_dn 1 m s)).const_mul 4)
  refine h.congr_deriv ?_
  rw [P2]
  rcases cases hm s with ⟨-, h1, h2, h3⟩ | ⟨x, -, rfl, -, h1, h2, h3⟩ | ⟨x, -, rfl, -, h1, h2, h3⟩
  · rw [h1, h2, h3, sq_abs]; push_cast; ring
  · rw [h1, h2, h3]; push_cast; ring
  · rw [h1, h2, h3]; push_cast; ring

private lemma dG {m : ℝ} (hm : 0 < m) (s : ℝ) : HasDerivAt (G0 m) (min |s| m) s := by
  have h := ((((hasDerivAt_up 0 0 s).sub (hasDerivAt_dn 0 0 s)).sub (hasDerivAt_up 0 m s)).add
    (hasDerivAt_dn 0 m s)).div_const 2
  refine h.congr_deriv ?_
  have h0 : max (s - 0) 0 + max (-s - 0) 0 = |s| := by
    rcases le_total 0 s with h | h
    · rw [sub_zero, sub_zero, max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [sub_zero, sub_zero, max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  have h4 : max (s - 0) 0 + max (-s - 0) 0 - max (s - m) 0 - max (-s - m) 0 = min |s| m := by
    rw [h0]
    rcases cases hm s with ⟨-, h1, h2, h3⟩ | ⟨x, -, -, h, h1, h2, h3⟩ | ⟨x, -, -, h, h1, h2, h3⟩
    · rw [h1, h2, h3]; ring
    · rw [h1, h2, h3, h]; ring
    · rw [h1, h2, h3, h]; ring
  rw [← h4]; push_cast; ring

private lemma G0_sq {m : ℝ} (hm : 0 < m) (s : ℝ) : (|s| ≤ m ∧ 4 * G0 m s ^ 2 = |s| ^ 4) ∨
    ∃ x, 0 < x ∧ |s| = m + x ∧ 4 * G0 m s ^ 2 = (m ^ 2 + 2 * m * x) ^ 2 := by
  rw [G0]
  rcases cases hm s with ⟨h, h1, h2, -⟩ | ⟨x, hx, hs, h, h1, h2, -⟩ | ⟨x, hx, hs, h, h1, h2, -⟩
  · refine .inl ⟨h, ?_⟩
    rw [h1, h2]
    rcases le_total 0 s with h | h
    · rw [sub_zero, sub_zero, max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [sub_zero, sub_zero, max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  · refine .inr ⟨x, hx, h, ?_⟩
    rw [h1, h2, sub_zero, sub_zero, max_eq_left (by linarith), max_eq_right (by linarith), hs]
    ring
  · refine .inr ⟨x, hx, h, ?_⟩
    rw [h1, h2, sub_zero, sub_zero, max_eq_right (by linarith), max_eq_left (by linarith), hs]
    ring

/-- the values of `P0` in terms of `|s|` -/
private lemma P0_eq {m : ℝ} (hm : 0 < m) (s : ℝ) :
    (|s| ≤ m ∧ min |s| m = |s| ∧ P0 m s = |s| ^ 4) ∨ ∃ x, 0 < x ∧ |s| = m + x ∧ min |s| m = m ∧
      P0 m s = m ^ 4 + 4 * m ^ 3 * x + 6 * m ^ 2 * x ^ 2 := by
  rw [P0]
  rcases cases hm s with ⟨h, h1, h2, h3⟩ | ⟨x, hx, hs, h, h1, h2, h3⟩ | ⟨x, hx, hs, h, h1, h2, h3⟩
  · refine .inl ⟨h, h3, ?_⟩
    rw [h1, h2, show |s| ^ 4 = (|s| ^ 2) ^ 2 by ring, sq_abs]; ring
  · refine .inr ⟨x, hx, h, h3, ?_⟩
    rw [h1, h2, hs]; ring
  · refine .inr ⟨x, hx, h, h3, ?_⟩
    rw [h1, h2, hs]; ring

private lemma low {m : ℝ} (hm : 0 < m) (s : ℝ) : (min |s| m * s) ^ 2 ≤ P0 m s := by
  rw [mul_pow, ← sq_abs s]
  rcases P0_eq hm s with ⟨-, h2, h3⟩ | ⟨x, hx, h1, h2, h3⟩
  · rw [h2, h3]; exact le_of_eq (by ring)
  · rw [h2, h3, h1]
    have : 0 ≤ 2 * m ^ 3 * x + 5 * m ^ 2 * x ^ 2 := by positivity
    linarith

private lemma P0_nonneg {m : ℝ} (hm : 0 < m) (s : ℝ) : 0 ≤ P0 m s := (sq_nonneg _).trans (low hm s)

private lemma up {m : ℝ} (hm : 0 < m) (s : ℝ) : P0 m s ≤ |s| ^ 4 := by
  rcases P0_eq hm s with ⟨-, h2, h3⟩ | ⟨x, hx, h1, h2, h3⟩
  · rw [h3]
  · rw [h3, h1]
    have : 0 ≤ 4 * m * x ^ 3 + x ^ 4 := by positivity
    linarith

private lemma G0_le {m : ℝ} (hm : 0 < m) (s : ℝ) : G0 m s ^ 2 ≤ P0 m s := by
  rcases P0_eq hm s with ⟨h1, h2, h3⟩ | ⟨x, hx, h1, h2, h3⟩ <;>
    rcases G0_sq hm s with ⟨h4, h5⟩ | ⟨y, hy, h4, h5⟩
  · have : 0 ≤ |s| ^ 4 := by positivity
    linarith
  · linarith
  · linarith
  · obtain rfl : x = y := by linarith
    have : 0 ≤ 3 * m ^ 4 + 12 * m ^ 3 * x + 20 * m ^ 2 * x ^ 2 := by positivity
    linarith

private lemma cub {a : ℝ} (ha : 0 ≤ a) : a ^ 3 ≤ 3 / 4 * a ^ 4 + 1 / 4 := by
  nlinarith [mul_nonneg (sq_nonneg (a - 1)) (sq_nonneg a), sq_nonneg (a - 1),
    sq_nonneg (a ^ 2 - a)]

private lemma le_G0 {m : ℝ} (hm : 0 < m) (s : ℝ) : |s| * min |s| m ^ 2 ≤ 1 + 4 * G0 m s ^ 2 := by
  rcases P0_eq hm s with ⟨h1, h2, h3⟩ | ⟨x, hx, h1, h2, h3⟩ <;>
    rcases G0_sq hm s with ⟨h4, h5⟩ | ⟨y, hy, h4, h5⟩
  · rw [h5, h2]
    have := cub (abs_nonneg s)
    have h0 : 0 ≤ |s| ^ 4 := by positivity
    linarith
  · linarith
  · linarith
  · obtain rfl : x = y := by linarith
    rw [h5, h2, h1]
    have h6 := cub hm.le
    have h7 : 0 ≤ 4 * m ^ 3 * x := by positivity
    have h8 : m ^ 2 * x ≤ 4 * m ^ 2 * x ^ 2 + m ^ 2 / 16 := by
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (2 * x - 1 / 4))]
    have h9 : m ^ 2 / 16 ≤ 1 / 32 + m ^ 4 / 32 := by nlinarith [sq_nonneg (m ^ 2 - 1)]
    have h0 : 0 ≤ m ^ 4 := by positivity
    linarith

/-- the source term -/
private lemma src {m : ℝ} (hm : 0 < m) {s f b : ℝ} (hb : 0 ≤ b) (h : f * s ≤ b * |s|) :
    f * P1 m s ≤ 12 * b * (|s| * min |s| m ^ 2) := by
  have h0 : 0 ≤ 12 * b * (|s| * min |s| m ^ 2) := by positivity
  rw [P1]
  rcases cases hm s with ⟨h1, h2, h3, h4⟩ | ⟨x, hx, hs, h1, h2, h3, h4⟩ |
    ⟨x, hx, hs, h1, h2, h3, h4⟩
  · rw [h2, h3, h4]
    have := mul_le_mul_of_nonneg_right h (sq_nonneg s)
    rw [← sq_abs s] at this
    have h5 : 0 ≤ b * |s| ^ 3 := by positivity
    have h6 : f * s ^ 3 = f * s * |s| ^ 2 := by rw [sq_abs]; ring
    linarith
  · rw [h4, h2, h3, h1, hs]
    rw [h1, hs] at h
    have h5 : f ≤ b := le_of_mul_le_mul_right h (by linarith)
    have h6 : 0 ≤ 4 * m ^ 3 + 12 * m ^ 2 * x := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    have h8 : 0 ≤ b * m ^ 3 := by positivity
    linarith
  · rw [h4, h2, h3, h1, hs]
    rw [h1, hs] at h
    have h5 : -f ≤ b := le_of_mul_le_mul_right (by linarith) (show 0 < m + x by linarith)
    have h6 : 0 ≤ 4 * m ^ 3 + 12 * m ^ 2 * x := by positivity
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    have h8 : 0 ≤ b * m ^ 3 := by positivity
    linarith

private lemma P1_le {m : ℝ} (hm : 0 < m) (s : ℝ) : |P1 m s| ≤ 12 * m ^ 2 * |s| := by
  have h := cases hm s
  rw [P1]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨x, hx, hs, h1, h2, h3, h4⟩ | ⟨x, hx, hs, h1, h2, h3, h4⟩
  · rw [h2, h3]
    have h5 : 4 * s ^ 3 - 12 * m * (0 ^ 2 - 0 ^ 2) - 4 * (0 ^ 3 - 0 ^ 3) = 4 * s ^ 2 * s := by ring
    have h6 : s ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith [abs_le.mp h1]) (abs_le.mp h1).2
    rw [h5, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg s)
  · rw [h1, h2, h3, hs, abs_of_nonneg]
    · have h8 : 0 ≤ m ^ 3 := by positivity
      linarith
    · have : 0 ≤ 4 * m ^ 3 + 12 * m ^ 2 * x := by positivity
      linarith
  · rw [h1, h2, h3, hs, abs_of_nonpos]
    · have h8 : 0 ≤ m ^ 3 := by positivity
      linarith
    · have : 0 ≤ 4 * m ^ 3 + 12 * m ^ 2 * x := by positivity
      linarith

/-- the flux term -/
private lemma flx {lam C₁ α y p a K c : ℝ} (hlam : 0 < lam) (hα : lam ≤ α)
    (h : |y - α * p| ≤ C₁ * (|a| + K)) :
    -(y * (12 * c ^ 2 * p)) ≤ -(6 * lam * (c * p) ^ 2) +
      12 * C₁ ^ 2 / lam * ((c * a) ^ 2 + c ^ 2 * K ^ 2) := by
  have h1 : (y - α * p) ^ 2 ≤ 2 * C₁ ^ 2 * (a ^ 2 + K ^ 2) := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    have h3 : (|a| + K) ^ 2 ≤ 2 * (a ^ 2 + K ^ 2) := by
      nlinarith [sq_nonneg (|a| - K), sq_abs a]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg C₁)
    linarith [mul_pow C₁ (|a| + K) 2]
  have h5 : -((y - α * p) * p) ≤ lam / 2 * p ^ 2 + (y - α * p) ^ 2 / (2 * lam) := by
    have h6 : 0 ≤ (lam * p + (y - α * p)) ^ 2 / (2 * lam) := by positivity
    have h7 : (lam * p + (y - α * p)) ^ 2 / (2 * lam) =
        lam / 2 * p ^ 2 + (y - α * p) * p + (y - α * p) ^ 2 / (2 * lam) := by
      field_simp; ring
    linarith
  have h8 : (y - α * p) ^ 2 / (2 * lam) ≤ C₁ ^ 2 / lam * (a ^ 2 + K ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have h9 : -(y * p) ≤ -(lam / 2 * p ^ 2) + C₁ ^ 2 / lam * (a ^ 2 + K ^ 2) := by
    have := mul_le_mul_of_nonneg_right hα (sq_nonneg p)
    linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 12 * c ^ 2 by positivity)
  have h11 : 12 * c ^ 2 * (-(lam / 2 * p ^ 2) + C₁ ^ 2 / lam * (a ^ 2 + K ^ 2)) =
    -(6 * lam * (c * p) ^ 2) + 12 * C₁ ^ 2 / lam * ((c * a) ^ 2 + c ^ 2 * K ^ 2) := by ring
  linarith

/-- the source term after Young's inequality -/
private lemma src' {m : ℝ} (hm : 0 < m) {C₁ s f a K : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K)
    (h : f * a ≤ C₁ * (1 + |s| + |a| + K) * |a|) :
    f * P1 m a ≤ 12 * C₁ * ((1 + |s|) * (1 + 4 * G0 m a ^ 2)) +
      18 * C₁ * ((min |a| m * a) ^ 2 + min |a| m ^ 2 * K ^ 2) := by
  refine (src hm (by positivity) h).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (le_G0 hm a) (show 0 ≤ 1 + |s| by positivity)
  have h2 : (|a| + K) * |a| ≤ 3 / 2 * (a ^ 2 + K ^ 2) := by
    nlinarith [sq_nonneg (|a| - K), sq_abs a, sq_nonneg K]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (min |a| m))
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) (show 0 ≤ 12 * C₁ by positivity)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> ring

/-- absorption of the source term -/
private lemma young {Q ε N H : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (hH : 0 ≤ H) :
    Q * (H * √(N * H)) ≤ ε * H ^ 2 + Q ^ 4 / (8 * ε ^ 3) * N ^ 2 := by
  have hz := Real.sq_sqrt (mul_nonneg hN hH)
  set z := √(N * H)
  have h1 : 0 ≤ (ε * H - Q * z) ^ 2 / (2 * ε) := by positivity
  have h2 : (ε * H - Q * z) ^ 2 / (2 * ε) =
      ε / 2 * H ^ 2 - Q * (H * z) + Q ^ 2 / (2 * ε) * (N * H) := by
    rw [← hz]; field_simp; ring
  have h3 : 0 ≤ (2 * ε ^ 2 * H - Q ^ 2 * N) ^ 2 / (8 * ε ^ 3) := by positivity
  have h4 : (2 * ε ^ 2 * H - Q ^ 2 * N) ^ 2 / (8 * ε ^ 3) =
      ε / 2 * H ^ 2 - Q ^ 2 / (2 * ε) * (N * H) + Q ^ 4 / (8 * ε ^ 3) * N ^ 2 := by
    field_simp; ring
  linarith

/-- the final combination of the estimates on a time slice -/
private lemma fin_ineq {C₁ lam B q y S N1 CE H L V a1 g2 a3 a4 a5 I n n4 z Ck : ℝ} (hC₁ : 0 ≤ C₁)
    (hlam : 0 < lam) (hB : 0 ≤ B) (hq : 0 ≤ q) (hy : 0 ≤ y) (hS : 0 ≤ S) (hN1 : 0 ≤ N1)
    (hn4 : 0 ≤ n4) (hV : 0 ≤ V) (hn : n ≤ S)
    (h : L ≤ 12 * C₁ * (V + a1 + 4 * g2 + 4 * a3) + B * (a4 + a5) - 6 * lam * I)
    (t1 : a1 ≤ n * N1) (t2 : g2 ≤ y) (t3 : a3 ≤ n * n4) (t4 : a4 ≤ y)
    (t5 : a5 ≤ 2 * Ck ^ 2 * a4) (t6 : n4 ≤ CE * H * z)
    (t7 : 48 * C₁ * (S * CE) * (H * z) ≤ lam * H ^ 2 + q * g2) (t8 : H ^ 2 ≤ 2 * g2 + 6 * I) :
    L ≤ (12 * C₁ * (V + S * N1) + (48 * C₁ + q + 2 * lam + B * (1 + 2 * Ck ^ 2))) * (1 + y) := by
  have s1 : 12 * C₁ * a1 ≤ 12 * C₁ * (S * N1) :=
    mul_le_mul_of_nonneg_left (t1.trans (mul_le_mul_of_nonneg_right hn hN1)) (by positivity)
  have s2 : 48 * C₁ * g2 ≤ 48 * C₁ * y := mul_le_mul_of_nonneg_left t2 (by positivity)
  have s3 : 48 * C₁ * a3 ≤ 48 * C₁ * (S * CE) * (H * z) := by
    refine (mul_le_mul_of_nonneg_left (t3.trans ((mul_le_mul_of_nonneg_right hn hn4).trans
      (mul_le_mul_of_nonneg_left t6 hS))) (show 0 ≤ 48 * C₁ by positivity)).trans (le_of_eq ?_)
    ring
  have s4 : lam * H ^ 2 ≤ lam * (2 * g2 + 6 * I) := mul_le_mul_of_nonneg_left t8 hlam.le
  have s5 : (q + 2 * lam) * g2 ≤ (q + 2 * lam) * y := mul_le_mul_of_nonneg_left t2 (by positivity)
  have s6 : B * (a4 + a5) ≤ B * (y + 2 * Ck ^ 2 * y) :=
    mul_le_mul_of_nonneg_left (add_le_add t4 (t5.trans (mul_le_mul_of_nonneg_left t4
      (by positivity)))) hB
  have s7 : 0 ≤ 12 * C₁ * (V + S * N1) * y := by positivity
  have s8 : 0 ≤ 48 * C₁ + q + 2 * lam + B * (1 + 2 * Ck ^ 2) := by positivity
  linarith

/-- linearity of the integral for the bound on a time slice -/
private lemma lin {X : Type*} [MeasurableSpace X] {μ : Measure X} {g0 g1 g2 g3 g4 g5 g6 : X → ℝ}
    (h0 : Integrable g0 μ) (h1 : Integrable g1 μ) (h2 : Integrable g2 μ) (h3 : Integrable g3 μ)
    (h4 : Integrable g4 μ) (h5 : Integrable g5 μ) (h6 : Integrable g6 μ) (A B c : ℝ) :
    Integrable (fun x => A * (g0 x + g1 x + 4 * g2 x + 4 * g3 x) + B * (g4 x + g5 x) - c * g6 x) μ ∧
    ∫ x, (A * (g0 x + g1 x + 4 * g2 x + 4 * g3 x) + B * (g4 x + g5 x) - c * g6 x) ∂μ =
      A * (∫ x, g0 x ∂μ + ∫ x, g1 x ∂μ + 4 * ∫ x, g2 x ∂μ + 4 * ∫ x, g3 x ∂μ) +
        B * (∫ x, g4 x ∂μ + ∫ x, g5 x ∂μ) - c * ∫ x, g6 x ∂μ := by
  have a1 : Integrable (fun x => g0 x + g1 x) μ := h0.add h1
  have a2 : Integrable (fun x => g0 x + g1 x + 4 * g2 x) μ := a1.add (h2.const_mul 4)
  have a3 : Integrable (fun x => g0 x + g1 x + 4 * g2 x + 4 * g3 x) μ := a2.add (h3.const_mul 4)
  have a4 : Integrable (fun x => g4 x + g5 x) μ := h4.add h5
  have a5 : Integrable (fun x => A * (g0 x + g1 x + 4 * g2 x + 4 * g3 x) + B * (g4 x + g5 x)) μ :=
    (a3.const_mul A).add (a4.const_mul B)
  refine ⟨a5.sub (h6.const_mul c), ?_⟩
  rw [integral_sub a5 (h6.const_mul c), integral_add (a3.const_mul A) (a4.const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add a2 (h3.const_mul 4),
    integral_add a1 (h2.const_mul 4), integral_add h0 h1, integral_add h4 h5,
    integral_const_mul, integral_const_mul]

/-- the bound of the time derivative on one time slice, uniformly in the truncation level -/
private lemma slice (D : C2Domain d) (hd : d = 2 ∨ d = 3) {lam C₁ S Ck : ℝ} (hlam : 0 < lam)
    (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) : ∃ C, 0 ≤ C ∧
    ∀ (m : ℝ) (w : E d → ℝ) (Dw Y : Fin d → E d → ℝ) (f s : E d → ℝ), 0 < m → H1 D w Dw →
      (∀ i, MemLp (Y i) 2 (om D)) → MemLp f 2 (om D) → MemLp s 2 (om D) → n2 (om D) s ≤ S →
      Integrable (fun x => P0 m (w x)) (om D) →
      (∀ᵐ x ∂om D, (∃ α, lam ≤ α ∧ ∀ i, |Y i x - α * Dw i x| ≤ C₁ * (|w x| + Kop D k w x)) ∧
        f x * w x ≤ C₁ * (1 + |s x| + |w x| + Kop D k w x) * |w x|) →
      (∫ x, f x * P1 m (w x) ∂om D) - ∑ i, ∫ x, Y i x * (P2 m (w x) * Dw i x) ∂om D ≤
        C * (1 + ∫ x, P0 m (w x) ∂om D) := by
  obtain ⟨CE, hCE0, hCE⟩ := mul_est D hd
  set V := ∫ _, (1 : ℝ) ∂om D with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => zero_le_one
  set Q := 48 * C₁ * (|S| * CE) with hQ
  set B := 18 * C₁ + d * (12 * C₁ ^ 2 / lam) with hB
  have hB0 : 0 ≤ B := by positivity
  set N1 := n2 (om D) fun _ => (1 : ℝ) with hN1
  have hN10 : 0 ≤ N1 := n2_nonneg _
  have hq : 0 ≤ Q ^ 4 / (8 * lam ^ 3) := by positivity
  have hdR : (d : ℝ) ≤ 3 := by rcases hd with rfl | rfl <;> norm_num
  refine ⟨12 * C₁ * (V + |S| * N1) + (48 * C₁ + Q ^ 4 / (8 * lam ^ 3) + 2 * lam +
    B * (1 + 2 * Ck ^ 2)), by positivity, fun m w Dw Y f s hm hw hY hf hs hsS hP hst => ?_⟩
  have hwm := hw.mem.aestronglyMeasurable
  have hcc : Continuous fun a : ℝ => min |a| m := by fun_prop
  have hc0 (a : ℝ) : 0 ≤ min |a| m := le_min (abs_nonneg a) hm.le
  have hcb (a : ℝ) : |min |a| m| ≤ m := by rw [abs_of_nonneg (hc0 a)]; exact min_le_right _ _
  -- the truncated functions
  have hG : H1 D (fun x => G0 m (w x)) fun i x => min |w x| m * Dw i x :=
    h1_comp_lip hw (dG hm) hcc hcb
  obtain ⟨hGG, hGE⟩ := hCE _ _ _ _ hG hG
  have hcw : MemLp (fun x => min |w x| m * w x) 2 (om D) :=
    memLp_mul_bdd (hcc.comp_aestronglyMeasurable hwm) (.of_forall fun x => hcb (w x)) hw.mem
  obtain ⟨hKi, hKb⟩ := hk.weighted hw.mem (g := fun a => min |a| m ^ 2) (fun a => sq_nonneg _)
    (fun a ha b hb hab => pow_le_pow_left₀ (hc0 a) (min_le_min_right m (by
      rwa [abs_of_nonneg (mem_Ici.mp ha), abs_of_nonneg (mem_Ici.mp hb)])) 2)
    (K := m ^ 2) (fun a => pow_le_pow_left₀ (hc0 a) (min_le_right _ _) 2)
  simp only [abs_abs] at hKi hKb
  have hKop (x : E d) : 0 ≤ Kop D k w x :=
    integral_nonneg fun y => mul_nonneg (hk.nonneg x y) (abs_nonneg _)
  have hP1 : MemLp (fun x => P1 m (w x)) 2 (om D) := by
    have hc : Continuous (P1 m) :=
      continuous_iff_continuousAt.mpr fun a => (d1 hm a).continuousAt
    refine (hw.mem.const_mul (12 * m ^ 2)).mono (hc.comp_aestronglyMeasurable hwm)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (12 * m ^ 2),
      abs_of_nonneg (show 0 ≤ 12 * m ^ 2 by positivity)]
    exact P1_le hm (w x)
  have hP2 (i : Fin d) : MemLp (fun x => P2 m (w x) * Dw i x) 2 (om D) := by
    refine memLp_mul_bdd (C := 12 * m ^ 2) ?_ (.of_forall fun x => ?_) (hw.memD i)
    · exact ((hcc.pow 2).const_mul 12).comp_aestronglyMeasurable hwm
    · rw [P2, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc0 _) (min_le_right _ _) 2) (by simp)
  have i1 := imul hf hP1
  have i2 (i : Fin d) := imul (hY i) (hP2 i)
  -- the pointwise inequality
  have hpt : ∀ᵐ x ∂om D, f x * P1 m (w x) - ∑ i, Y i x * (P2 m (w x) * Dw i x) ≤
      12 * C₁ * ((1 + |s x|) * (1 + 4 * G0 m (w x) ^ 2)) +
        B * ((min |w x| m * w x) ^ 2 + min |w x| m ^ 2 * Kop D k w x ^ 2) -
        6 * lam * ∑ i, (min |w x| m * Dw i x) ^ 2 := by
    filter_upwards [hst] with x hx
    obtain ⟨⟨α, hα, h1⟩, h2⟩ := hx
    have h3 := src' hm hC₁ (hKop x) h2
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      flx (c := min |w x| m) hlam hα (h1 i)
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h4
    simp only [P2]
    rw [hB]
    linarith
  -- integration
  have hs1 : MemLp (fun x => |s x|) 2 (om D) := hs.abs
  have hone : MemLp (fun _ : E d => (1 : ℝ)) 2 (om D) := memLp_const 1
  have j1 : Integrable (fun x => |s x| * 1) (om D) := imul hs1 hone
  have j2 : Integrable (fun x => G0 m (w x) ^ 2) (om D) := hG.mem.integrable_sq
  have j3 := imul hs1 hGG
  have j4 : Integrable (fun x => (min |w x| m * w x) ^ 2) (om D) := hcw.integrable_sq
  have j5 (i : Fin d) : Integrable (fun x => (min |w x| m * Dw i x) ^ 2) (om D) :=
    (hG.memD i).integrable_sq
  have j6 : Integrable (fun _ : E d => (1 : ℝ)) (om D) := integrable_const 1
  have j7 := integrable_finsetSum Finset.univ fun i _ => j5 i
  obtain ⟨l1, l2⟩ := lin j6 j1 j2 j3 j4 hKi j7 (12 * C₁) B (6 * lam)
  have i3 := integrable_finsetSum Finset.univ fun i _ => i2 i
  have hint := integral_mono_ae (i1.sub i3) l1 (hpt.mono fun x hx => hx.trans (le_of_eq (by ring)))
  simp only [Pi.sub_apply] at hint
  rw [integral_sub i1 i3, integral_finsetSum _ fun i _ => i2 i, l2,
    integral_finsetSum _ fun i _ => j5 i] at hint
  -- the single terms
  have t1 := (le_abs_self _).trans (abs_integral_mul_le hs1 hone)
  have t2 : ∫ x, G0 m (w x) ^ 2 ∂om D ≤ ∫ x, P0 m (w x) ∂om D :=
    integral_mono j2 hP fun x => G0_le hm (w x)
  have t3 := (le_abs_self _).trans (abs_integral_mul_le hs1 hGG)
  have t4 : ∫ x, (min |w x| m * w x) ^ 2 ∂om D ≤ ∫ x, P0 m (w x) ∂om D :=
    integral_mono j4 hP fun x => low hm (w x)
  have hsn : n2 (om D) (fun x => |s x|) ≤ |S| := by
    refine le_trans (n2_le_of_ae hs (.of_forall fun x => ?_)) (hsS.trans (le_abs_self S))
    rw [abs_abs]
  have t5 : ∑ i, ∫ x, (min |w x| m * Dw i x) ^ 2 ∂om D =
      ∑ i, n2 (om D) (fun x => min |w x| m * Dw i x) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (n2_sq (hG.memD i)).symm
  have t6 := n2_sq hG.mem
  have t7 : ∫ x, min |w x| m ^ 2 * w x ^ 2 ∂om D = ∫ x, (min |w x| m * w x) ^ 2 ∂om D := by
    simp only [mul_pow]
  rw [t7] at hKb
  rw [t5] at hint
  rw [← t6] at hint t2
  have hH0 := nH_nonneg D (fun x => G0 m (w x)) fun i x => min |w x| m * Dw i x
  have hH2 : nH D (fun x => G0 m (w x)) (fun i x => min |w x| m * Dw i x) ^ 2 ≤
      2 * n2 (om D) (fun x => G0 m (w x)) ^ 2 +
        6 * ∑ i, n2 (om D) (fun x => min |w x| m * Dw i x) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i => n2 (om D) fun x => min |w x| m * Dw i x)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : 0 ≤ ∑ i, n2 (om D) (fun x => min |w x| m * Dw i x) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hdR h2
    rw [nH]
    exact (add_sq_le).trans (by linarith)
  have hN0 := n2_nonneg (μ := om D) fun x => G0 m (w x)
  have hY1 := young (Q := Q) hlam hN0 hH0
  exact fin_ineq hC₁ hlam hB0 hq (integral_nonneg fun x => P0_nonneg hm (w x)) (abs_nonneg S)
    hN10 (n2_nonneg _) hV0 hsn hint t1 t2 t3 t4 hKb hGE hY1 hH2

/-- passage to the limit in the truncation level -/
private lemma fatou {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ} {R : ℝ}
    (hu : AEStronglyMeasurable u μ) (hR : 0 ≤ R)
    (hi : ∀ n : ℕ, Integrable (fun x => (min |u x| (n + 1) * u x) ^ 2) μ)
    (h : ∀ n : ℕ, ∫ x, (min |u x| (n + 1) * u x) ^ 2 ∂μ ≤ R) :
    Integrable (fun x => u x ^ 4) μ ∧ ∫ x, u x ^ 4 ∂μ ≤ R := by
  have h1 (x : X) : liminf (fun n : ℕ => ENNReal.ofReal ((min |u x| (n + 1) * u x) ^ 2)) atTop =
      ENNReal.ofReal (u x ^ 4) := by
    refine (tendsto_const_nhds.congr' ?_).liminf_eq
    obtain ⟨N, hN⟩ := exists_nat_ge |u x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have h2 : |u x| ≤ n + 1 := hN.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    rw [min_eq_left h2, mul_pow, sq_abs]
    congr 1
    ring
  have h2 : ∫⁻ x, ENNReal.ofReal (u x ^ 4) ∂μ ≤ ENNReal.ofReal R := by
    simp only [← h1]
    refine (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      |>.trans ?_
    refine (liminf_le_liminf (.of_forall fun n => ?_)).trans (liminf_const (ENNReal.ofReal R)).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h n)
  have h3 : AEStronglyMeasurable (fun x => u x ^ 4) μ := hu.pow 4
  have h4 : 0 ≤ᵐ[μ] fun x => u x ^ 4 := .of_forall fun x => by positivity
  refine ⟨⟨h3, (hasFiniteIntegral_iff_ofReal h4).mpr (h2.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h4 h3]
  exact ENNReal.toReal_le_of_le_ofReal hR h2

/-- Gronwall's inequality for functions with an integrable derivative -/
private lemma gron {T : ℝ} {z g : ℝ → ℝ} {a C : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hz : ∀ t, 0 ≤ z t) (hz0 : z 0 ≤ a) (hg : IntegrableOn g (Ioc 0 T))
    (he : ∀ t ∈ Icc 0 T, z t - z 0 = ∫ r in Ioc 0 t, g r)
    (hle : ∀ᵐ r ∂tm T, g r ≤ C * z r) :
    ∀ t ∈ Icc 0 T, z t ≤ a + C * (T * (a * Real.exp (C * T))) := by
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hcont : ContinuousOn z (Icc 0 T) := by
    have h1 : ContinuousOn (fun t => z 0 + ∫ r in Ioc 0 t, g r) (Icc 0 T) :=
      continuousOn_const.add
        (intervalIntegral.continuousOn_primitive ((integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp hg))
    exact h1.congr fun t ht => by linarith [he t ht]
  have hzi : IntegrableOn z (Icc 0 T) := hcont.integrableOn_compact isCompact_Icc
  have hzi' : IntegrableOn z (Ioc 0 T) := hzi.mono_set Ioc_subset_Icc_self
  have hle' : ∀ᵐ r ∂volume.restrict (Ioc 0 T), g r ≤ C * z r := by
    rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T))]
  have key : ∀ t ∈ Icc 0 T, z t ≤ a + C * ∫ r in Ioc 0 t, z r := by
    intro t ht
    have h1 : ∫ r in Ioc 0 t, g r ≤ ∫ r in Ioc 0 t, C * z r :=
      integral_mono_ae (hg.mono_set (hsub ht)) ((hzi'.mono_set (hsub ht)).const_mul C)
        (ae_restrict_of_ae_restrict_of_subset (hsub ht) hle')
    rw [integral_const_mul] at h1
    linarith [he t ht]
  have h2 := gronwall_ae (T := T) (hzi.mono_set Ioo_subset_Icc_self) (.of_forall hz) ha hC
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => key t (Ioo_subset_Icc_self ht))
  have h3 : ∀ᵐ r ∂volume.restrict (Ioc 0 T), z r ≤ a * Real.exp (C * T) := by
    rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := T))]
  intro t ht
  refine (key t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) a)
  have h4 : ∫ r in Ioc 0 T, z r ≤ ∫ _ in Ioc 0 T, a * Real.exp (C * T) :=
    integral_mono_ae hzi' (integrable_const _) h3
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul] at h4
  exact (setIntegral_mono_set hzi' (.of_forall hz)
    (.of_forall fun _ hx => hsub ht hx)).trans h4

private lemma P2_cont (m : ℝ) : Continuous (P2 m) := by
  unfold P2; fun_prop

private lemma P2_le {m : ℝ} (hm : 0 < m) (s : ℝ) : |P2 m s| ≤ 12 * m ^ 2 := by
  rw [P2, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min (abs_nonneg s) hm.le) (min_le_right _ _) 2) (by simp)

end L4

/-- a bound in `L^∞(0, T; L⁴(Ω))` that depends on the solution only through the bound `S` of the
source `s` in `L^∞(0, T; L²(Ω))` -/
private theorem L4_bound (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T : ℝ} (hT : 0 < T)
    {lam C₁ S Φ0 Ck : ℝ}
    (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f s : ℝ → E d → ℝ),
      Par D T w Dw Y f → (∀ᵐ t ∂tm T, MemLp (s t) 2 (om D) ∧ n2 (om D) (s t) ≤ S) →
      (∀ᵐ x ∂om D, |w 0 x| ≤ Φ0) →
      (∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, (∃ α, lam ≤ α ∧
          ∀ i, |Y i t x - α * Dw i t x| ≤ C₁ * (|w t x| + Kop D k (w t) x)) ∧
        f t x * w t x ≤ C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x) * |w t x|) →
      ∀ t ∈ Icc 0 T, Integrable (fun x => w t x ^ 4) (om D) ∧ ∫ x, w t x ^ 4 ∂om D ≤ R := by
  obtain ⟨C, hC0, hC⟩ := L4.slice D hd (S := S) hlam hC₁ hk
  set a := 1 + ∫ _, Φ0 ^ 4 ∂om D with ha
  have ha0 : 0 ≤ a := add_nonneg zero_le_one (integral_nonneg fun _ => by positivity)
  have hR0 : 0 ≤ a + C * (T * (a * Real.exp (C * T))) := by positivity
  refine ⟨_, hR0, fun w Dw Y f s hP hs h0 hst t ht => ?_⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have main {m : ℝ} (hm : 0 < m) : Integrable (fun x => L4.P0 m (w t x)) (om D) ∧
      ∫ x, L4.P0 m (w t x) ∂om D ≤ a + C * (T * (a * Real.exp (C * T))) := by
    have hci {r : ℝ} (hr : r ∈ Icc 0 T) := hP.chain (L4.d0 m) (L4.d1 hm) (L4.P2_cont m)
      (L4.P2_le hm) (η := fun _ => 1) contDiff_const le_rfl hr.1 hr.2
    have hi {r : ℝ} (hr : r ∈ Icc 0 T) : Integrable (fun x => L4.P0 m (w r x)) (om D) := by
      simpa only [one_mul] using (hci hr).2.2.1
    refine ⟨hi ht, ?_⟩
    have hg := L4.gron (z := fun r => 1 + ∫ x, L4.P0 m (w r x) ∂om D)
      (g := CR D w Dw Y f (fun _ => 1) (L4.P1 m) (L4.P2 m)) hT ha0 hC0
      (fun r => add_nonneg zero_le_one (integral_nonneg fun x => L4.P0_nonneg hm _)) ?_
      (hci ⟨hT.le, le_rfl⟩).1 (fun r hr => ?_) ?_ t ht
    · exact (le_add_of_nonneg_left zero_le_one).trans hg
    · refine add_le_add_right (integral_mono_ae (hi h0T) (integrable_const _) ?_) 1
      filter_upwards [h0] with x hx
      exact (L4.up hm _).trans (pow_le_pow_left₀ (abs_nonneg _) hx 4)
    · have h1 := (hci hr).2.2.2
      simp only [one_mul] at h1
      rw [← h1]
      ring
    · filter_upwards [hP.h1, ae_all_iff.mpr fun i => slice_memLp (hP.hY i), slice_memLp hP.hf, hs,
        hst, ae_restrict_mem measurableSet_Ioo] with r h1 h2 h3 h4 h5 h6
      have h7 := hC m (w r) (fun i => Dw i r) (fun i => Y i r) (f r) (s r) hm h1 h2 h3 h4.1 h4.2
        (hi (Ioo_subset_Icc_self h6)) h5
      simpa [CR, partialDeriv] using h7
  refine L4.fatou (hP.sl t ht).aestronglyMeasurable hR0 (fun n => ?_) fun n => ?_
  · have hm : (0 : ℝ) < n + 1 := by positivity
    refine (main hm).1.mono' ?_ (.of_forall fun x => ?_)
    · have hc : Continuous fun a : ℝ => (min |a| (n + 1) * a) ^ 2 := by fun_prop
      exact hc.comp_aestronglyMeasurable (hP.sl t ht).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact L4.low hm _
  · have hm : (0 : ℝ) < n + 1 := by positivity
    exact (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) (main hm).1
      (.of_forall fun x => L4.low hm _)).trans (main hm).2

end Reg

end

/-! ### The global bound from above -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Sup

/-- fast geometric convergence in De Giorgi's iteration, for levels `k + m ^ 3` -/
private lemma fast {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) : ∃ H, 0 ≤ H ∧ ∀ (X : ℝ → ℝ) (k₀ : ℝ),
    Antitone X → (∀ k, 0 ≤ X k) → X k₀ ≤ A ^ 6 →
    (∀ k, k₀ ≤ k → ∀ S, 0 ≤ S → ∀ m, 0 < m → X k ≤ S ^ 6 → X (k + m ^ 3) * m ^ 7 ≤ C * S ^ 7) →
    X (k₀ + H) = 0 := by
  set M : ℝ := 1 + C * A * 2 ^ 49 with hM
  have hCA : 0 ≤ C * A * 2 ^ 49 := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hM7 : C * A * 2 ^ 49 ≤ M ^ 7 :=
    (by linarith : C * A * 2 ^ 49 ≤ M).trans (le_self_pow₀ hM1 (by norm_num))
  refine ⟨M ^ 3, by positivity, fun X k₀ hX h0 hA6 h => ?_⟩
  have key (n : ℕ) : ∃ k, k₀ ≤ k ∧ k ≤ k₀ + M ^ 3 * (1 - ((1 / 2 : ℝ) ^ n) ^ 3) ∧
      X k ≤ (A * ((1 / 2 : ℝ) ^ n) ^ 7) ^ 6 := by
    induction n with
    | zero => exact ⟨k₀, le_rfl, by simp, by simpa using hA6⟩
    | succ n ih =>
      obtain ⟨k, h1, h2, h3⟩ := ih
      rw [pow_succ (1 / 2 : ℝ) n]
      set p : ℝ := (1 / 2 : ℝ) ^ n
      have hp : 0 < p := by positivity
      have hm : 0 < M * p / 2 := by positivity
      have h4 := h k h1 (A * p ^ 7) (by positivity) _ hm h3
      refine ⟨k + (M * p / 2) ^ 3, h1.trans (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
      · have h5 : 0 ≤ M ^ 3 * p ^ 3 := by positivity
        have e1 : (M * p / 2) ^ 3 = M ^ 3 * p ^ 3 / 8 := by ring
        have e2 : M ^ 3 * (1 - (p * (1 / 2)) ^ 3) = M ^ 3 - M ^ 3 * p ^ 3 / 8 := by ring
        have e3 : M ^ 3 * (1 - p ^ 3) = M ^ 3 - M ^ 3 * p ^ 3 := by ring
        rw [e1, e2]
        rw [e3] at h2
        linarith
      · refine le_of_mul_le_mul_right (h4.trans ?_) (pow_pos hm 7)
        have e1 : C * (A * p ^ 7) ^ 7 = C * A * 2 ^ 49 * (A ^ 6 * p ^ 49 / 2 ^ 49) := by ring
        have e2 : (A * (p * (1 / 2)) ^ 7) ^ 6 * (M * p / 2) ^ 7 =
            M ^ 7 * (A ^ 6 * p ^ 49 / 2 ^ 49) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right hM7 (by positivity)
  have hlim : Tendsto (fun n : ℕ => (A * ((1 / 2 : ℝ) ^ n) ^ 7) ^ 6) atTop (𝓝 0) := by
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).pow 7).const_mul A).pow 6
    simpa using this
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) (h0 _)
  obtain ⟨k, -, h2, h3⟩ := key n
  refine (hX (h2.trans ?_)).trans h3
  have : 0 ≤ M ^ 3 * ((1 / 2 : ℝ) ^ n) ^ 3 := by positivity
  rw [mul_sub]
  linarith

/-- the indicator of `{w > k}` -/
private noncomputable def chi (w : ℝ → E d → ℝ) (k t : ℝ) (x : E d) : ℝ := if k < w t x then 1 else
    0

/-- the truncation `(w - k)⁺` -/
private noncomputable def pos (w : ℝ → E d → ℝ) (k t : ℝ) (x : E d) : ℝ := max (w t x - k) 0

/-- the gradient of the truncation -/
private noncomputable def dpos (w : ℝ → E d → ℝ) (Dw : Fin d → ℝ → E d → ℝ) (k : ℝ) (i : Fin d)
    (t : ℝ)
    (x : E d) : ℝ := if k < w t x then Dw i t x else 0

variable {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
  {f : ℝ → E d → ℝ}

private lemma chi_memLp (hw : MemLp (uncurry w) 2 (Qm D T)) (k : ℝ) :
    MemLp (uncurry (chi w k)) 2 (Qm D T) := by
  have hm : Measurable fun a : ℝ => if k < a then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  refine MemLp.of_bound (hm.comp_aemeasurable
    hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable 1 (.of_forall fun z => ?_)
  change ‖if k < uncurry w z then (1 : ℝ) else 0‖ ≤ 1
  split_ifs <;> simp

private lemma pos_memLp (hw : MemLp (uncurry w) 2 (Qm D T)) (k : ℝ) :
    MemLp (uncurry (pos w k)) 2 (Qm D T) := (hw.sub (memLp_const k)).pos_part

private lemma dpos_memLp (hw : MemLp (uncurry w) 2 (Qm D T))
    (hDw : ∀ i, MemLp (uncurry (Dw i)) 2 (Qm D T)) (k : ℝ) (i : Fin d) :
    MemLp (uncurry (dpos w Dw k i)) 2 (Qm D T) := by
  refine (memLp_mul_bdd (C := 1) (chi_memLp hw k).aestronglyMeasurable (.of_forall fun z => ?_)
    (hDw i)).ae_eq (.of_forall fun z => ?_)
  · simp only [uncurry, chi]; split_ifs <;> simp
  · simp only [uncurry, chi, dpos]; split_ifs <;> simp

/-- the square of the `H¹` norm and the sum of the squares -/
private lemma nH_sq (D : C2Domain d) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : nH D u Du ^ 2 ≤
    (2 + 2 * d) * (n2 (om D) u ^ 2 + ∑ i, n2 (om D) (Du i) ^ 2) := by
  have h1 : (∑ i, n2 (om D) (Du i)) ^ 2 ≤ d * ∑ i, n2 (om D) (Du i) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => n2 (om D) (Du i))
  have h2 : 0 ≤ ∑ i, n2 (om D) (Du i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : (0 : ℝ) ≤ d * n2 (om D) u ^ 2 := by positivity
  rw [nH]
  linarith [add_sq_le (a := n2 (om D) u) (b := ∑ i, n2 (om D) (Du i))]

/-- absorption of the term of lower order -/
private lemma young {n s Z C B lam : ℝ} (hs : 0 ≤ s) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (hlam : 0 < lam) (h : n ^ 2 ≤ C * s * Z) :
    2 * (B * n) ≤ lam * Z + B ^ 2 * C / lam * s := by
  have h1 : 0 ≤ lam * Z + B ^ 2 * C / lam * s := by positivity
  refine le_of_sq_le_sq ?_ h1
  have h2 : B ^ 2 * n ^ 2 ≤ B ^ 2 * (C * s * Z) := mul_le_mul_of_nonneg_left h (sq_nonneg B)
  have e : lam * Z * (B ^ 2 * C / lam * s) = B ^ 2 * (C * s * Z) := by
    field_simp
  nlinarith [sq_nonneg (lam * Z - B ^ 2 * C / lam * s)]

/-- the pointwise estimate behind `rate` -/
private lemma rate_pt {k lam f g q u : ℝ} {y Du : Fin d → ℝ}
    (h : k < u → lam * ∑ i, Du i ^ 2 - q ≤ ∑ i, y i * Du i ∧ f ≤ g) :
    f * (2 * max (u - k) 0) - ∑ i, y i * (2 * if k < u then Du i else 0) ≤
      2 * (g * max (u - k) 0) + 2 * (q * if k < u then 1 else 0) -
        2 * lam * ∑ i, (if k < u then Du i else 0) ^ 2 := by
  by_cases hk : k < u
  · obtain ⟨h1, h2⟩ := h hk
    have e : ∑ i, y i * (2 * Du i) = 2 * ∑ i, y i * Du i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := mul_le_mul_of_nonneg_right h2 (le_max_right (u - k) 0)
    simp only [ite_eq_left hk, e]
    linarith
  · simp [ite_eq_right hk, max_eq_right (by linarith : u - k ≤ 0)]

/-- the bound for the time derivative of `∫ ((w - k)⁺)²` on a time slice -/
private lemma rate (D : C2Domain d) (hd : d = 2 ∨ d = 3) {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f q g : ℝ → E d → ℝ) (k t : ℝ),
      H1 D (w t) (fun i => Dw i t) → (∀ i, MemLp (Y i t) 2 (om D)) → MemLp (f t) 2 (om D) →
      MemLp (q t) 2 (om D) → n2 (om D) (q t) ≤ B → MemLp (g t) 2 (om D) →
      n2 (om D) (g t) ≤ B → MemLp (chi w k t) 2 (om D) →
      (∀ᵐ x ∂om D, k < w t x →
        lam * ∑ i, Dw i t x ^ 2 - q t x ≤ ∑ i, Y i t x * Dw i t x ∧ f t x ≤ g t x) →
      CR D w Dw Y f (fun _ => 1) (fun a => 2 * max (a - k) 0) (fun a => if k < a then 2 else 0) t ≤
        lam * n2 (om D) (pos w k t) ^ 2 - lam * ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2 +
          C * n2 (om D) (chi w k t) := by
  obtain ⟨Cm, hCm, hm⟩ := mul_est D hd
  refine ⟨B ^ 2 * (Cm * (2 + 2 * d)) / lam + 2 * B, by positivity, ?_⟩
  intro w Dw Y f q g k t hw hY hf hq hqB hg hgB hχ h
  have hV : H1 D (pos w k t) fun i => dpos w Dw k i t := h1_pos_part hw k
  have hV2 := hV.mem
  have hdV (i : Fin d) : MemLp (dpos w Dw k i t) 2 (om D) := hV.memD i
  set n := n2 (om D) (pos w k t) with hn
  set s := n2 (om D) (chi w k t) with hs
  set P := ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2 with hP
  have hn0 : 0 ≤ n := n2_nonneg _
  have hs0 : 0 ≤ s := n2_nonneg _
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg _
  have i1 : Integrable (fun x => f t x * (2 * pos w k t x)) (om D) := imul hf (hV2.const_mul 2)
  have i2 (i : Fin d) : Integrable (fun x => Y i t x * (2 * dpos w Dw k i t x)) (om D) :=
    imul (hY i) ((hdV i).const_mul 2)
  have i3 : Integrable (fun x => 2 * (g t x * pos w k t x)) (om D) := (imul hg hV2).const_mul 2
  have i4 : Integrable (fun x => 2 * (q t x * chi w k t x)) (om D) := (imul hq hχ).const_mul 2
  have i5 : Integrable (fun x => 2 * lam * ∑ i, dpos w Dw k i t x ^ 2) (om D) :=
    (integrable_finsetSum _ fun i _ => (hdV i).integrable_sq).const_mul _
  have e1 : CR D w Dw Y f (fun _ => 1) (fun a => 2 * max (a - k) 0)
      (fun a => if k < a then 2 else 0) t =
        ∫ x, (f t x * (2 * pos w k t x) - ∑ i, Y i t x * (2 * dpos w Dw k i t x)) ∂om D := by
    rw [integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i),
      integral_finsetSum _ fun i _ => i2 i, CR]
    congr 1
    · simp only [one_mul, pos]
    · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
      simp only [dpos, partialDeriv, fderiv_fun_const, Pi.zero_apply]
      split_ifs <;> simp
  have e2 : ∫ x, (2 * (g t x * pos w k t x) + 2 * (q t x * chi w k t x) -
      2 * lam * ∑ i, dpos w Dw k i t x ^ 2) ∂om D =
        2 * (∫ x, g t x * pos w k t x ∂om D) + 2 * (∫ x, q t x * chi w k t x ∂om D) -
          2 * lam * P := by
    have i34 : Integrable (fun x => 2 * (g t x * pos w k t x) + 2 * (q t x * chi w k t x))
      (om D) := i3.add i4
    rw [integral_sub i34 i5, integral_add i3 i4, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun i _ => (hdV i).integrable_sq, hP]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (n2_sq (hdV i)).symm
  have h1 : CR D w Dw Y f (fun _ => 1) (fun a => 2 * max (a - k) 0)
      (fun a => if k < a then 2 else 0) t ≤ _ := e1.le.trans ((integral_mono_ae
        (i1.sub (integrable_finsetSum _ fun i _ => i2 i)) ((i3.add i4).sub i5)
          (h.mono fun x hx => rate_pt hx)).trans e2.le)
  have h2 : ∫ x, g t x * pos w k t x ∂om D ≤ B * n :=
    (le_abs_self _).trans ((abs_integral_mul_le hg hV2).trans (mul_le_mul_of_nonneg_right hgB hn0))
  have h3 : ∫ x, q t x * chi w k t x ∂om D ≤ B * s :=
    (le_abs_self _).trans ((abs_integral_mul_le hq hχ).trans (mul_le_mul_of_nonneg_right hqB hs0))
  obtain ⟨m1, m2⟩ := hm _ _ _ _ hV hV
  set N := nH D (pos w k t) fun i => dpos w Dw k i t with hN
  have hN0 : 0 ≤ N := nH_nonneg D _ _
  have hnN : n ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => n2_nonneg _)
  have h4 : n2 (om D) (fun x => pos w k t x * pos w k t x) ≤ Cm * N ^ 2 := by
    refine m2.trans ?_
    rw [pow_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.sqrt_le_iff.mpr ⟨hN0, by rw [pow_two]; exact mul_le_mul_of_nonneg_right hnN hN0⟩
  have h5 : n ^ 2 ≤ Cm * (2 + 2 * d) * s * (n ^ 2 + P) := by
    have e3 : n ^ 2 = ∫ x, pos w k t x * pos w k t x * chi w k t x ∂om D := by
      rw [hn, n2_sq hV2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [pos, chi]
      split_ifs with hk
      · ring
      · simp [max_eq_right (by linarith : w t x - k ≤ 0)]
    calc n ^ 2 ≤ Cm * N ^ 2 * s := e3.le.trans ((le_abs_self _).trans
          ((abs_integral_mul_le m1 hχ).trans (mul_le_mul_of_nonneg_right h4 hs0)))
      _ ≤ Cm * ((2 + 2 * d) * (n ^ 2 + P)) * s := by
          gcongr
          exact nH_sq D _ _
      _ = _ := by ring
  have h6 := young (B := B) hs0 (add_nonneg (sq_nonneg n) hP0) (by positivity) hlam h5
  linarith

/-- the quantity of the iteration: the time integral of `|{w(t) > k}| ^ (1 / 2)` -/
private noncomputable def lev (D : C2Domain d) (T : ℝ) (w : ℝ → E d → ℝ) (k : ℝ) : ℝ :=
  ∫ t in Ioo 0 T, n2 (om D) (chi w k t)

private lemma lev_nonneg (D : C2Domain d) (T : ℝ) (w : ℝ → E d → ℝ) (k : ℝ) : 0 ≤ lev D T w k :=
  integral_nonneg fun _ => n2_nonneg _

private lemma Ioc_le {t : ℝ} (ht : t ≤ T) : volume.restrict (Ioc 0 t) ≤ tm T := by
  rw [tm, restrict_Ioo_eq_restrict_Ioc]
  exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)

/-- the structure conditions of `sup_bound` -/
private structure Hyp (D : C2Domain d) (T lam B k₀ : ℝ) (w : ℝ → E d → ℝ)
    (Dw Y : Fin d → ℝ → E d → ℝ)
    (f q g : ℝ → E d → ℝ) : Prop where
  par : Par D T w Dw Y f
  init : ∀ᵐ x ∂om D, w 0 x ≤ k₀
  src : ∀ᵐ t ∂tm T, MemLp (q t) 2 (om D) ∧ n2 (om D) (q t) ≤ B ∧ MemLp (g t) 2 (om D) ∧
    n2 (om D) (g t) ≤ B
  str : ∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, k₀ < w t x →
    lam * ∑ i, Dw i t x ^ 2 - q t x ≤ ∑ i, Y i t x * Dw i t x ∧ f t x ≤ g t x

/-- the energy inequality before Gronwall's lemma -/
private lemma energy0 (D : C2Domain d) (hd : d = 2 ∨ d = 3) (T : ℝ) {lam B : ℝ} (hlam : 0 < lam)
    (hB : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f q g : ℝ → E d → ℝ) (k₀ k : ℝ), Hyp D T lam B k₀ w Dw Y f q g → k₀ ≤ k →
      ∀ t ∈ Icc 0 T, n2 (om D) (pos w k t) ^ 2 +
        lam * ∫ r in Ioc 0 t, ∑ i, n2 (om D) (dpos w Dw k i r) ^ 2 ≤
          C * lev D T w k + lam * ∫ r in Ioc 0 t, n2 (om D) (pos w k r) ^ 2 := by
  obtain ⟨C, hC, hr⟩ := rate D hd hlam hB
  refine ⟨C, hC, fun w Dw Y f q g k₀ k h hk t ht => ?_⟩
  have hw := h.par.hw
  have hle := Ioc_le (T := T) ht.2
  have iy := n2_sq_integrable (pos_memLp hw k)
  have iP : Integrable (fun r => ∑ i, n2 (om D) (dpos w Dw k i r) ^ 2) (tm T) :=
    integrable_finsetSum _ fun i _ => n2_sq_integrable (dpos_memLp hw h.par.hDw k i)
  have is : Integrable (fun r => n2 (om D) (chi w k r)) (tm T) :=
    (n2_slice_memLp (chi_memLp hw k)).integrable one_le_two
  obtain ⟨c1, -, -, c4⟩ := h.par.chain_pos k (η := fun _ => 1) contDiff_const le_rfl ht.1 ht.2
  have e1 : ∫ x, 1 * max (w t x - k) 0 ^ 2 ∂om D = n2 (om D) (pos w k t) ^ 2 := by
    have hm : MemLp (pos w k t) 2 (om D) := ((h.par.sl t ht).sub (memLp_const k)).pos_part
    rw [n2_sq hm]
    simp only [one_mul, pos]
  have e2 : ∫ x, 1 * max (w 0 x - k) 0 ^ 2 ∂om D = 0 := by
    refine integral_eq_zero_of_ae (h.init.mono fun x hx => ?_)
    simp [max_eq_right (by linarith : w 0 x - k ≤ 0)]
  rw [e1, e2, sub_zero] at c4
  have hrate : ∀ᵐ r ∂tm T, CR D w Dw Y f (fun _ => 1) (fun a => 2 * max (a - k) 0)
      (fun a => if k < a then 2 else 0) r ≤ lam * n2 (om D) (pos w k r) ^ 2 -
        lam * ∑ i, n2 (om D) (dpos w Dw k i r) ^ 2 + C * n2 (om D) (chi w k r) := by
    filter_upwards [h.par.h1, ae_all_iff.mpr fun i => slice_memLp (h.par.hY i),
      slice_memLp h.par.hf, h.src, slice_memLp (chi_memLp hw k), h.str] with r r1 r2 r3 r4 r5 r6
    exact hr w Dw Y f q g k r r1 r2 r3 r4.1 r4.2.1 r4.2.2.1 r4.2.2.2 r5
      (r6.mono fun x hx hkx => hx (hk.trans_lt hkx))
  have iy' := (iy.mono_measure hle).const_mul lam
  have iP' := (iP.mono_measure hle).const_mul lam
  have is' := (is.mono_measure hle).const_mul C
  have iyP : Integrable (fun r => lam * n2 (om D) (pos w k r) ^ 2 -
      lam * ∑ i, n2 (om D) (dpos w Dw k i r) ^ 2) (volume.restrict (Ioc 0 t)) := iy'.sub iP'
  have h1 := integral_mono_ae c1 (iyP.add is') (ae_mono hle hrate)
  have e3 := integral_add iyP is'
  rw [integral_sub iy' iP', integral_const_mul, integral_const_mul, integral_const_mul] at e3
  have h2 : ∫ r in Ioc 0 t, n2 (om D) (chi w k r) ≤ lev D T w k :=
    integral_mono_measure hle (.of_forall fun r => n2_nonneg _) is
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  have h4 := h1.trans e3.le
  linarith

/-- the energy inequality for truncations above the initial level -/
private lemma energy (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T lam B : ℝ} (hT : 0 < T)
    (hlam : 0 < lam)
    (hB : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f q g : ℝ → E d → ℝ) (k₀ k : ℝ), Hyp D T lam B k₀ w Dw Y f q g → k₀ ≤ k →
      (∀ᵐ t ∂tm T, n2 (om D) (pos w k t) ^ 2 ≤ C * lev D T w k) ∧
      ∫ t in Ioo 0 T, (n2 (om D) (pos w k t) ^ 2 + ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2) ≤
        C * lev D T w k := by
  obtain ⟨C, hC, he⟩ := energy0 D hd T hlam hB
  have hex : 0 < Real.exp (lam * T) := Real.exp_pos _
  refine ⟨C * Real.exp (lam * T) * (1 + 2 * T) + C / lam, by positivity, ?_⟩
  intro w Dw Y f q g k₀ k h hk
  have hw := h.par.hw
  have hX := lev_nonneg D T w k
  set X := lev D T w k
  have h0 := he w Dw Y f q g k₀ k h hk
  have iy := n2_sq_integrable (pos_memLp hw k)
  have iP : Integrable (fun r => ∑ i, n2 (om D) (dpos w Dw k i r) ^ 2) (tm T) :=
    integrable_finsetSum _ fun i _ => n2_sq_integrable (dpos_memLp hw h.par.hDw k i)
  have h1 : ∀ᵐ t ∂tm T, n2 (om D) (pos w k t) ^ 2 ≤ C * X * Real.exp (lam * T) := by
    refine gronwall_ae iy (.of_forall fun t => sq_nonneg _) (mul_nonneg hC hX) hlam.le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine le_trans (le_add_of_nonneg_right (mul_nonneg hlam.le ?_)) (h0 t ⟨ht.1.le, ht.2.le⟩)
    exact integral_nonneg fun r => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : ∫ t in Ioo 0 T, n2 (om D) (pos w k t) ^ 2 ≤ T * (C * X * Real.exp (lam * T)) := by
    refine (integral_mono_ae iy (integrable_const _) h1).trans (le_of_eq ?_)
    simp [measureReal_def, hT.le]
  have h3 := h0 T ⟨hT.le, le_rfl⟩
  rw [← restrict_Ioo_eq_restrict_Ioc] at h3
  have h4 : ∫ t in Ioo 0 T, ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2 ≤
      C * X / lam + ∫ t in Ioo 0 T, n2 (om D) (pos w k t) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hlam
    rw [mul_add, mul_div_cancel₀ _ hlam.ne']
    linarith [sq_nonneg (n2 (om D) (pos w k T))]
  have e : (C * Real.exp (lam * T) * (1 + 2 * T) + C / lam) * X =
      C * X * Real.exp (lam * T) + 2 * (T * (C * X * Real.exp (lam * T))) + C * X / lam := by ring
  have p1 : 0 ≤ C * X * Real.exp (lam * T) := by positivity
  have p2 : 0 ≤ T * (C * X * Real.exp (lam * T)) := by positivity
  have p3 : 0 ≤ C * X / lam := by positivity
  rw [e]
  refine ⟨h1.mono fun t ht => by linarith, ?_⟩
  rw [integral_add iy iP]
  linarith

/-- the numbers in the level-set inequality on a time slice -/
private lemma level_num {s m a b S N : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (h1 : m ^ 3 * s ≤ (a * S) ^ 3) (h2 : (m ^ 3) ^ 3 * s ≤ (b * N) ^ 3) :
    s * m ^ 7 ≤ a * S * (b * N) ^ 2 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  have h3 : ((m ^ 3) ^ 3 * s) ^ 2 ≤ ((b * N) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  calc (s * m ^ 7) ^ 3 = (m ^ 3 * s) * ((m ^ 3) ^ 3 * s) ^ 2 := by ring
    _ ≤ (a * S) ^ 3 * ((b * N) ^ 3) ^ 2 := mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = _ := by ring

private lemma le_cube {x : ℝ} (hx : 0 ≤ x) : x ≤ (1 + x) ^ 3 :=
  (by linarith : x ≤ 1 + x).trans (le_self_pow₀ (by linarith) (by norm_num))

/-- the superlinear level-set inequality -/
private lemma level (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T lam B : ℝ} (hT : 0 < T)
    (hlam : 0 < lam)
    (hB : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f q g : ℝ → E d → ℝ) (k₀ k : ℝ), Hyp D T lam B k₀ w Dw Y f q g → k₀ ≤ k →
      ∀ S, 0 ≤ S → ∀ m, 0 < m → lev D T w k ≤ S ^ 6 →
        lev D T w (k + m ^ 3) * m ^ 7 ≤ C * S ^ 7 := by
  obtain ⟨C, hC, he⟩ := energy D hd hT hlam hB
  obtain ⟨b, hb, hc⟩ := cube_est D hd
  refine ⟨(1 + √C) * (1 + b) ^ 2 * (2 + 2 * d) * C, by positivity, ?_⟩
  intro w Dw Y f q g k₀ k h hk S hS m hm hX
  have hw := h.par.hw
  obtain ⟨h1, h2⟩ := he w Dw Y f q g k₀ k h hk
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have hCX := mul_le_mul_of_nonneg_left hX hC
  have iZ : Integrable (fun t => n2 (om D) (pos w k t) ^ 2 +
      ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2) (tm T) :=
    (n2_sq_integrable (pos_memLp hw k)).add
      (integrable_finsetSum _ fun i _ => n2_sq_integrable (dpos_memLp hw h.par.hDw k i))
  have is : Integrable (fun r => n2 (om D) (chi w (k + m ^ 3) r)) (tm T) :=
    (n2_slice_memLp (chi_memLp hw _)).integrable one_le_two
  have hpt : ∀ᵐ t ∂tm T, n2 (om D) (chi w (k + m ^ 3) t) * m ^ 7 ≤
      (1 + √C) * S * (1 + b) ^ 2 * (2 + 2 * d) *
        (n2 (om D) (pos w k t) ^ 2 + ∑ i, n2 (om D) (dpos w Dw k i t) ^ 2) := by
    filter_upwards [h1, h.par.h1] with t t1 t2
    have hV : H1 D (pos w k t) fun i => dpos w Dw k i t := h1_pos_part t2 k
    obtain ⟨c1, c2⟩ := hc _ _ hV
    have hN0 := nH_nonneg D (pos w k t) fun i => dpos w Dw k i t
    have hsq := nH_sq D (pos w k t) fun i => dpos w Dw k i t
    set N := nH D (pos w k t) fun i => dpos w Dw k i t
    have a1 (x : E d) : m ^ 3 * chi w (k + m ^ 3) t x ≤ pos w k t x := by
      simp only [chi, pos]
      split_ifs with hx
      · exact le_max_of_le_left (by linarith)
      · simp
    have a0 (x : E d) : 0 ≤ chi w (k + m ^ 3) t x := by
      simp only [chi]
      split_ifs <;> simp
    have a3 (x : E d) : (m ^ 3) ^ 3 * chi w (k + m ^ 3) t x ≤ pos w k t x ^ 3 := by
      have e : (m ^ 3) ^ 3 * chi w (k + m ^ 3) t x = (m ^ 3 * chi w (k + m ^ 3) t x) ^ 3 := by
        rw [mul_pow]
        simp only [chi]
        split_ifs <;> simp
      rw [e]
      exact pow_le_pow_left₀ (mul_nonneg hm3.le (a0 x)) (a1 x) 3
    have b1 : m ^ 3 * n2 (om D) (chi w (k + m ^ 3) t) ≤ n2 (om D) (pos w k t) := by
      have := n2_le_of_ae (f := fun x => m ^ 3 * chi w (k + m ^ 3) t x) hV.mem
        (.of_forall fun x => abs_le_abs_of_nonneg (mul_nonneg hm3.le (a0 x)) (a1 x))
      rwa [n2_const_mul, abs_of_pos hm3] at this
    have b3 : (m ^ 3) ^ 3 * n2 (om D) (chi w (k + m ^ 3) t) ≤ b * N ^ 3 := by
      have hm9 : 0 < (m ^ 3) ^ 3 := pow_pos hm3 3
      have := n2_le_of_ae (f := fun x => (m ^ 3) ^ 3 * chi w (k + m ^ 3) t x) c1
        (.of_forall fun x => abs_le_abs_of_nonneg (mul_nonneg hm9.le (a0 x)) (a3 x))
      rw [n2_const_mul, abs_of_pos hm9] at this
      exact this.trans c2
    have d1 : n2 (om D) (pos w k t) ≤ √C * S ^ 3 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hC, ← pow_mul]
      exact t1.trans hCX
    have d2 := level_num (a := 1 + √C) (b := 1 + b) (S := S) (N := N) (n2_nonneg _) hm
      (by positivity) hS (b1.trans (d1.trans (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_cube (Real.sqrt_nonneg C)) (by positivity))))
      (b3.trans (by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_cube hb) (by positivity)))
    refine d2.trans ?_
    rw [mul_pow, ← mul_assoc, mul_assoc _ (2 + 2 * (d : ℝ))]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h3 := integral_mono_ae (is.mul_const (m ^ 7)) (iZ.const_mul _) hpt
  rw [integral_mul_const, integral_const_mul] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left (h2.trans hCX) (by positivity)).trans (le_of_eq ?_))
  ring

/-- the iteration quantity is monotone in the level -/
private lemma lev_anti (hw : MemLp (uncurry w) 2 (Qm D T)) : Antitone (lev D T w) := by
  intro k l hkl
  refine integral_mono_ae ((n2_slice_memLp (chi_memLp hw l)).integrable one_le_two)
    ((n2_slice_memLp (chi_memLp hw k)).integrable one_le_two) ?_
  filter_upwards [slice_memLp (chi_memLp hw k)] with t ht
  refine n2_le_of_ae ht (.of_forall fun x => ?_)
  simp only [chi]
  split_ifs with h1 h2 <;> first | linarith | simp

/-- a bound for the iteration quantity that depends only on the domain and on `T` -/
private lemma lev_le (hT : 0 < T) (hw : MemLp (uncurry w) 2 (Qm D T)) (k : ℝ) :
    lev D T w k ≤ T * √((om D).real univ) := by
  refine (integral_mono_ae ((n2_slice_memLp (chi_memLp hw k)).integrable one_le_two)
    (integrable_const (√((om D).real univ))) (.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · have := n2_le_of_abs_le (μ := om D) (f := chi w k t) zero_le_one (.of_forall fun x => by
      simp only [chi]
      split_ifs <;> simp)
    simpa using this
  · simp [measureReal_def, hT.le]

/-- if the iteration quantity vanishes at the level `k`, then `w ≤ k` -/
private lemma le_of_lev (hw : MemLp (uncurry w) 2 (Qm D T)) {k : ℝ} (h : lev D T w k = 0) :
    ∀ᵐ z ∂Qm D T, w z.1 z.2 ≤ k := by
  have hχ := chi_memLp hw k
  have h1 := (integral_eq_zero_iff_of_nonneg (fun t => n2_nonneg _)
    ((n2_slice_memLp hχ).integrable one_le_two)).mp h
  have h2 : n2 (Qm D T) (uncurry (chi w k)) = 0 := by
    have : ∫ t in Ioo 0 T, n2 (om D) (chi w k t) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (h1.mono fun t ht => ?_)
      simp only [Pi.zero_apply] at ht ⊢
      rw [ht]
      norm_num
    rw [← n2_sq_int hχ] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  filter_upwards [ae_eq_zero_of_n2 hχ h2] with z hz
  by_contra hk
  simp [uncurry, chi, not_le.mp hk] at hz

end Sup

/-- De Giorgi's global bound from above, for a source `q`, `g` in `L^∞(0, T; L²(Ω))` -/
private theorem sup_bound (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T : ℝ} (hT : 0 < T) {lam B k₀ : ℝ}
    (hlam : 0 < lam) : ∃ K : ℝ, ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f q g : ℝ → E d → ℝ), Par D T w Dw Y f → (∀ᵐ x ∂om D, w 0 x ≤ k₀) →
      (∀ᵐ t ∂tm T, MemLp (q t) 2 (om D) ∧ n2 (om D) (q t) ≤ B ∧ MemLp (g t) 2 (om D) ∧
        n2 (om D) (g t) ≤ B) →
      (∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, k₀ < w t x →
        lam * ∑ i, Dw i t x ^ 2 - q t x ≤ ∑ i, Y i t x * Dw i t x ∧ f t x ≤ g t x) →
      ∀ᵐ z ∂Qm D T, w z.1 z.2 ≤ K := by
  obtain ⟨C, hC, hl⟩ := Sup.level D hd hT hlam (abs_nonneg B)
  have hA : 0 ≤ T * √((om D).real univ) := by positivity
  obtain ⟨H, -, hH⟩ := Sup.fast hC (add_nonneg zero_le_one hA)
  refine ⟨k₀ + H, fun w Dw Y f q g hP h0 hs hstr => ?_⟩
  have h : Sup.Hyp D T lam |B| k₀ w Dw Y f q g := ⟨hP, h0, hs.mono fun t ht =>
    ⟨ht.1, ht.2.1.trans (le_abs_self B), ht.2.2.1, ht.2.2.2.trans (le_abs_self B)⟩, hstr⟩
  refine Sup.le_of_lev hP.hw (hH _ k₀ (Sup.lev_anti hP.hw) (Sup.lev_nonneg D T w) ?_
    fun k hk => hl w Dw Y f q g k₀ k h hk)
  refine (Sup.lev_le hT hP.hw k₀).trans ((by linarith : _ ≤ 1 + T * √((om D).real univ)).trans
    (le_self_pow₀ (by linarith) (by norm_num)))

end Reg

end

/-! ### The energy estimate -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (Model)

namespace En

/-- the diffusion term, up to a multiple of the square of the lower-order part of the flux -/
private lemma diff_le {c₀ K₀ α g b p Y : ℝ} (hc₀ : 0 < c₀) (hK : 0 ≤ K₀) (hα : c₀ ≤ α) (h1 : α ≤ g)
    (h2 : g ≤ α + K₀) (hb : |Y - α * p| ≤ b) :
    -(Y * (g * p)) ≤ (1 + K₀ / c₀) * b ^ 2 := by
  have hα0 : 0 < α := hc₀.trans_le hα
  have hg : 0 ≤ g := hα0.le.trans h1
  have hs : (Y - α * p) ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ht : -(Y * p) ≤ b ^ 2 / α := by
    rw [le_div_iff₀ hα0]
    nlinarith [sq_nonneg (2 * (α * p) + (Y - α * p)), sq_nonneg (Y - α * p)]
  have hκ : g ≤ (1 + K₀ / c₀) * α := by
    have h3 : K₀ ≤ K₀ / c₀ * α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      exact mul_le_mul_of_nonneg_left hα hK
    linarith
  calc -(Y * (g * p)) = g * -(Y * p) := by ring
    _ ≤ g * (b ^ 2 / α) := mul_le_mul_of_nonneg_left ht hg
    _ ≤ (1 + K₀ / c₀) * α * (b ^ 2 / α) := mul_le_mul_of_nonneg_right hκ (by positivity)
    _ = (1 + K₀ / c₀) * b ^ 2 := by field_simp

/-- the reaction terms of the two equations, tested with `m + l` and with `q` -/
private lemma react_le {P C q m l : ℝ} (hP : 0 ≤ P) (hPC : P ≤ C) :
    P * (q - m) * (m + l) - P * (q - m) * q ≤ C * l ^ 2 := by
  have h : P * (q - m) * (m + l) - P * (q - m) * q = P * (-(q - m) ^ 2 + (q - m) * l) := by ring
  rw [h]
  refine (mul_le_mul_of_nonneg_left ?_ hP).trans (mul_le_mul_of_nonneg_right hPC (sq_nonneg l))
  nlinarith [sq_nonneg (2 * (q - m) - l), sq_nonneg l]

/-- the bound of the lower-order part of the chemical potential -/
private lemma low_le {B C₂ a p cv k : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ C₂) (hcv : |cv| ≤ k) :
    (B * C₂ * p - B * a * p + B * cv) ^ 2 ≤ 2 * (B * C₂) ^ 2 * p ^ 2 + 2 * B ^ 2 * k ^ 2 := by
  have h1 : cv ^ 2 ≤ k ^ 2 := sq_le_sq' (abs_le.mp hcv).1 (abs_le.mp hcv).2
  have h2 : (C₂ - a) ^ 2 ≤ C₂ ^ 2 := by nlinarith
  have h3 : ((C₂ - a) * p + cv) ^ 2 ≤ 2 * (C₂ ^ 2 * p ^ 2) + 2 * k ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg p)
    nlinarith [sq_nonneg ((C₂ - a) * p - cv)]
  calc (B * C₂ * p - B * a * p + B * cv) ^ 2 = B ^ 2 * ((C₂ - a) * p + cv) ^ 2 := by ring
    _ ≤ B ^ 2 * (2 * (C₂ ^ 2 * p ^ 2) + 2 * k ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg B)
    _ = _ := by ring

/-- the source terms -/
private lemma source_le {A K₀ C₂ c₁ c₃ c₄ U h u v p q F F1 e : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K₀)
    (hC₂ : 0 ≤ C₂) (hU : 0 ≤ U) (h3 : 0 ≤ c₃) (hF : |F1| ≤ c₃ * F + c₄) (hh : |h| ≤ C₂)
    (hu : |u| ≤ U) (hv : |v| ≤ U) (he : A * (F + c₁) ≤ e) :
    -(h * u * (A * F1 + K₀ * p)) + v * q ≤
      C₂ * U * (c₃ * (e + A * |c₁|) + A * |c₄| + K₀ * (1 + p ^ 2)) + U * (1 + q ^ 2) := by
  have h1 : |A * F1 + K₀ * p| ≤ c₃ * (e + A * |c₁|) + A * |c₄| + K₀ * (1 + p ^ 2) := by
    have a1 : |A * F1| ≤ A * (c₃ * F + c₄) := by
      rw [abs_mul, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_left hF hA
    have a2 : |K₀ * p| ≤ K₀ * (1 + p ^ 2) := by
      rw [abs_mul, abs_of_nonneg hK]
      refine mul_le_mul_of_nonneg_left ?_ hK
      nlinarith [sq_nonneg (|p| - 1), sq_abs p, abs_nonneg p]
    have a3 : A * F ≤ e + A * |c₁| := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c₁) hA]
    have a4 := mul_le_mul_of_nonneg_left a3 h3
    have a5 := mul_le_mul_of_nonneg_left (le_abs_self c₄) hA
    calc |A * F1 + K₀ * p| ≤ |A * F1| + |K₀ * p| := abs_add_le _ _
      _ ≤ A * (c₃ * F + c₄) + K₀ * (1 + p ^ 2) := add_le_add a1 a2
      _ = c₃ * (A * F) + A * c₄ + K₀ * (1 + p ^ 2) := by ring
      _ ≤ _ := by linarith
  have h2 : |h * u| ≤ C₂ * U := by
    rw [abs_mul]
    exact mul_le_mul hh hu (abs_nonneg _) hC₂
  have h4 : -(h * u * (A * F1 + K₀ * p)) ≤ C₂ * U *
      (c₃ * (e + A * |c₁|) + A * |c₄| + K₀ * (1 + p ^ 2)) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) (mul_nonneg hC₂ hU)
  have h5 : v * q ≤ U * (1 + q ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hv ?_ (abs_nonneg _) hU
    nlinarith [sq_nonneg (|q| - 1), sq_abs q, abs_nonneg q]
  exact add_le_add h4 h5

/-- the energy density controls the squares of its arguments -/
private lemma dens_le {A K₀ c₁ c₂ p q F : ℝ} (hA : 0 < A) (hK : 0 ≤ K₀) (h2 : 0 < c₂)
    (hF : c₂ * p ^ 2 - c₁ ≤ F) :
    p ^ 2 ≤ 1 / (A * c₂) * (A * (F + c₁) + K₀ * p ^ 2 / 2 + q ^ 2 / 2) ∧
      q ^ 2 ≤ 2 * (A * (F + c₁) + K₀ * p ^ 2 / 2 + q ^ 2 / 2) ∧
      A * (F + c₁) ≤ A * (F + c₁) + K₀ * p ^ 2 / 2 + q ^ 2 / 2 ∧
      0 ≤ A * (F + c₁) + K₀ * p ^ 2 / 2 + q ^ 2 / 2 := by
  have h1 : A * (c₂ * p ^ 2) ≤ A * (F + c₁) := mul_le_mul_of_nonneg_left (by linarith) hA.le
  have h3 : 0 ≤ K₀ * p ^ 2 := by positivity
  have h4 : 0 ≤ A * (c₂ * p ^ 2) := by positivity
  have h5 := sq_nonneg q
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- the diffusion term in terms of a common bound `W` -/
private lemma num1 {κ C₁ cE p k W b : ℝ} (hκ : 0 ≤ κ) (hp : p ^ 2 ≤ cE * W) (hk : k ^ 2 ≤ W)
    (h : b ≤ κ * (C₁ * (|p| + k)) ^ 2) : b ≤ κ * (2 * C₁ ^ 2 * (cE + 1)) * W := by
  have hs : (|p| + k) ^ 2 ≤ 2 * (cE * W + W) := by
    rw [← sq_abs p] at hp
    nlinarith [sq_nonneg (|p| - k)]
  refine h.trans ?_
  calc κ * (C₁ * (|p| + k)) ^ 2 = κ * C₁ ^ 2 * (|p| + k) ^ 2 := by ring
    _ ≤ κ * C₁ ^ 2 * (2 * (cE * W + W)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- the reaction terms in terms of a common bound `W` -/
private lemma num2 {C₂ K₀ B cE p k W : ℝ} (hC₂ : 0 ≤ C₂) (hp : p ^ 2 ≤ cE * W) (hk : k ^ 2 ≤ W) :
    C₂ * (2 * K₀ ^ 2 * p ^ 2 + 2 * B ^ 2 * k ^ 2) ≤
      C₂ * (2 * K₀ ^ 2 * cE + 2 * B ^ 2) * W := by
  have b1 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * K₀ ^ 2)
  have b2 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * B ^ 2)
  calc _ ≤ C₂ * (2 * K₀ ^ 2 * (cE * W) + 2 * B ^ 2 * W) :=
        mul_le_mul_of_nonneg_left (add_le_add b1 b2) hC₂
    _ = _ := by ring

/-- the source terms in terms of a common bound `W` -/
private lemma num3 {C₂ U c₃ r s K₀ cE e p q W : ℝ} (hC₂ : 0 ≤ C₂) (hU : 0 ≤ U) (h3 : 0 ≤ c₃)
    (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hK : 0 ≤ K₀) (hW : 1 ≤ W) (he : e ≤ W) (hp : p ^ 2 ≤ cE * W)
    (hq : 1 + q ^ 2 ≤ 2 * W) :
    C₂ * U * (c₃ * (e + r) + s + K₀ * (1 + p ^ 2)) + U * (1 + q ^ 2) ≤
      (C₂ * U * (c₃ * (1 + r) + s + K₀ * (1 + cE)) + U * 2) * W := by
  have b1 : e + r ≤ (1 + r) * W := by linarith [mul_le_mul_of_nonneg_left hW hr]
  have b2 : s ≤ s * W := le_mul_of_one_le_right hs hW
  have b3 : 1 + p ^ 2 ≤ (1 + cE) * W := by linarith
  have b4 := mul_le_mul_of_nonneg_left b1 h3
  have b5 := mul_le_mul_of_nonneg_left b3 hK
  have b6 := mul_le_mul_of_nonneg_left hq hU
  calc _ ≤ C₂ * U * (c₃ * ((1 + r) * W) + s * W + K₀ * ((1 + cE) * W)) + U * (2 * W) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b4 b2) b5)
          (mul_nonneg hC₂ hU)) b6
    _ = _ := by ring

/-- the sum of the diffusion terms -/
private lemma sum_le (d : ℕ) {κ W g : ℝ} {X Y Z : Fin d → ℝ} (h : ∀ i, -(Y i * (g * X i)) ≤ κ * W) :
    -((∑ i, Y i * (g * X i)) + ∑ i, Z i * Z i) ≤ d * κ * W := by
  have hz : 0 ≤ ∑ i, Z i * Z i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hs
  linarith

/-- the pointwise bound of the integrand of the energy identity -/
private lemma pt (d : ℕ) {A B C₁ C₂ c₀ c₂ c₃ U : ℝ} (c₁ c₄ : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) (h2 : 0 < c₂) (h3 : 0 ≤ c₃) (hU : 0 ≤ U) :
    ∃ C, 0 ≤ C ∧ ∀ (p q m F F1 F2 a cv k P h u v : ℝ) (X Y Z : Fin d → ℝ),
      c₀ ≤ A * F2 + B * a → 0 ≤ a → a ≤ C₂ → 0 ≤ P → P ≤ C₂ → |h| ≤ C₂ → |u| ≤ U → |v| ≤ U →
      c₂ * p ^ 2 - c₁ ≤ F → |F1| ≤ c₃ * F + c₄ → m = A * F1 + B * a * p - B * cv → |cv| ≤ k →
      (∀ i, |Y i - (A * F2 + B * a) * X i| ≤ C₁ * (|p| + k)) →
      (P * (q - m) - h * u) * (A * F1 + B * C₂ * p) + (-(P * (q - m)) + v) * q -
          ((∑ i, Y i * ((A * F2 + B * C₂) * X i)) + ∑ i, Z i * Z i) ≤
        C * (1 + (A * (F + c₁) + B * C₂ * p ^ 2 / 2 + q ^ 2 / 2) + k ^ 2) := by
  have hK : 0 ≤ B * C₂ := mul_nonneg hB hC₂
  have hcE : 0 ≤ 1 / (A * c₂) := by positivity
  refine ⟨d * ((1 + B * C₂ / c₀) * (2 * C₁ ^ 2 * (1 / (A * c₂) + 1))) +
    C₂ * (2 * (B * C₂) ^ 2 * (1 / (A * c₂)) + 2 * B ^ 2) +
    (C₂ * U * (c₃ * (1 + A * |c₁|) + A * |c₄| + B * C₂ * (1 + 1 / (A * c₂))) + U * 2),
    by positivity, ?_⟩
  intro p q m F F1 F2 a cv k P h u v X Y Z hell ha0 ha hP hPC hh hu hv hF hF1 hm hcv hY
  obtain ⟨e1, e2, e3, e4⟩ := dens_le (q := q) hA hK h2 hF
  have d2 := (react_le (q := q) (m := m) (l := B * C₂ * p - B * a * p + B * cv) hP hPC).trans
    (mul_le_mul_of_nonneg_left (low_le (p := p) ha0 ha hcv) hC₂)
  have d3 := source_le (p := p) (q := q) hA.le hK hC₂ hU h3 hF1 hh hu hv e3
  have hg : m + (B * C₂ * p - B * a * p + B * cv) = A * F1 + B * C₂ * p := by rw [hm]; ring
  rw [hg] at d2
  have hBa : B * a ≤ B * C₂ := mul_le_mul_of_nonneg_left ha hB
  have hBa0 : 0 ≤ B * a := mul_nonneg hB ha0
  have d1 (i : Fin d) := diff_le hc₀ hK hell (add_le_add_right hBa (A * F2))
    (by linarith) (hY i)
  generalize A * (F + c₁) + B * C₂ * p ^ 2 / 2 + q ^ 2 / 2 = e at e1 e2 e3 e4 d3 ⊢
  generalize 1 / (A * c₂) = cE at hcE e1 ⊢
  have hk2 := sq_nonneg k
  have hW : 1 ≤ 1 + e + k ^ 2 := by linarith only [e4, hk2]
  have hpW : p ^ 2 ≤ cE * (1 + e + k ^ 2) :=
    e1.trans (mul_le_mul_of_nonneg_left (by linarith only [hk2]) hcE)
  have hkW : k ^ 2 ≤ 1 + e + k ^ 2 := by linarith only [e4]
  have heW : e ≤ 1 + e + k ^ 2 := by linarith only [hk2]
  have hqW : 1 + q ^ 2 ≤ 2 * (1 + e + k ^ 2) := by linarith only [e2, hk2]
  generalize 1 + e + k ^ 2 = W at hW hpW hkW heW hqW ⊢
  have f1 := sum_le d (Z := Z) fun i => num1 (by positivity) hpW hkW (d1 i)
  have f2 := d2.trans (num2 hC₂ hpW hkW)
  have f3 := d3.trans (num3 hC₂ hU h3 (by positivity) (by positivity) hK hW heW hpW hqW)
  rw [add_mul _ _ W, add_mul (_ * (_ * _)) _ W]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add f1 f2) f3)
  ring

/-- Grönwall's inequality for a function with a one-sided bound of its derivative -/
private lemma gron {T C a : ℝ} {y G : ℝ → ℝ} (hC : 0 ≤ C) (h0 : y 0 ≤ a) (ha : 0 ≤ a)
    (hy : ∀ t ∈ Icc 0 T, 0 ≤ y t) (hG : IntegrableOn G (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, y t - y 0 = ∫ r in Ioc 0 t, G r)
    (hb : ∀ᵐ r ∂tm T, G r ≤ C * (1 + y r)) :
    ∀ t ∈ Icc 0 T, y t ≤ (a + C * T) * Real.exp (C * T) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hcont : ContinuousOn y (Icc 0 T) :=
    ((intervalIntegral.continuousOn_primitive hG).add_const (y 0)).congr fun t ht => by
      have := he t ht
      linarith
  have hyI : IntegrableOn y (Icc 0 T) := hcont.integrableOn_compact isCompact_Icc
  rw [tm, restrict_Ioo_eq_restrict_Icc] at hb
  have key := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := y) (a := a + C * T)
    (T := T) hC hyI hy (fun t ht => by
      have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have hyt : IntegrableOn y (Ioc 0 t) := hyI.mono_set hsub
      have h1i : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) := by simp
      have h1 : ∫ r in Ioc 0 t, G r ≤ ∫ r in Ioc 0 t, C * (1 + y r) :=
        integral_mono_ae (hG.mono_set hsub) ((h1i.add hyt).const_mul C)
          (ae_restrict_of_ae_restrict_of_subset hsub hb)
      rw [integral_const_mul, integral_add h1i hyt, ← he t ht] at h1
      have h2 : ∫ _ in Ioc 0 t, (1 : ℝ) = t := by simp [ht.1]
      rw [h2] at h1
      rw [intervalIntegral.integral_of_le ht.1]
      have h3 := mul_le_mul_of_nonneg_left ht.2 hC
      linarith) t₀ ht₀
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_)
  · exact mul_le_mul_of_nonneg_left ht₀.2 hC
  · exact add_nonneg ha (mul_nonneg hC hT)

variable {D : C2Domain d}

/-- the density of the energy identity without a weight -/
private lemma CR_one (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f : ℝ → E d → ℝ)
    (Ψ1 Ψ2 : ℝ → ℝ)
    (r : ℝ) : CR D w Dw Y f (fun _ => 1) Ψ1 Ψ2 r = (∫ x, f r x * Ψ1 (w r x) ∂om D) -
      ∑ i, ∫ x, Y i r x * (Ψ2 (w r x) * Dw i r x) ∂om D := by
  have h (i : Fin d) (x : E d) : partialDeriv i (fun _ : E d => (1 : ℝ)) x = 0 := by
    simp [partialDeriv]
  simp only [CR, h, one_mul, zero_mul, zero_add]

/-- the integrated form of the pointwise bound -/
private lemma slice_le {k : E d → E d → ℝ} {Ck C cE : ℝ} (hk : Schur D k Ck) (hC : 0 ≤ C)
    (hcE : 0 ≤ cE)
    {p f1 f2 q g e : E d → ℝ} {X Y V Z : Fin d → E d → ℝ} (hp : MemLp p 2 (om D))
    (hf1 : MemLp f1 2 (om D)) (hf2 : MemLp f2 2 (om D)) (hq : MemLp q 2 (om D))
    (hg : MemLp g 2 (om D)) (hY : ∀ i, MemLp (Y i) 2 (om D)) (hX : ∀ i, MemLp (X i) 2 (om D))
    (hZ : ∀ i, MemLp (Z i) 2 (om D)) (hV : ∀ i, MemLp (V i) 2 (om D))
    (he : Integrable e (om D)) (he0 : ∀ x, 0 ≤ e x) (hpe : ∀ x, p x ^ 2 ≤ cE * e x)
    (h : ∀ᵐ x ∂om D, f1 x * g x + f2 x * q x - ((∑ i, Y i x * X i x) + ∑ i, Z i x * V i x) ≤
      C * (1 + e x + Kop D k p x ^ 2)) :
    ((∫ x, f1 x * g x ∂om D) - ∑ i, ∫ x, Y i x * X i x ∂om D) +
        ((∫ x, f2 x * q x ∂om D) - ∑ i, ∫ x, Z i x * V i x ∂om D) ≤
      C * ((om D).real univ + 1 + 2 * Ck ^ 2 * cE) * (1 + ∫ x, e x ∂om D) := by
  obtain ⟨hK, hKi⟩ := hk.two hp
  have i1 : Integrable (fun x => ∑ i, Y i x * X i x) (om D) :=
    integrable_finsetSum _ fun i _ => imul (hY i) (hX i)
  have i2 : Integrable (fun x => ∑ i, Z i x * V i x) (om D) :=
    integrable_finsetSum _ fun i _ => imul (hZ i) (hV i)
  have i3 : Integrable (fun _ : E d => (1 : ℝ)) (om D) := integrable_const _
  have h1 := integral_mono_ae (((imul hf1 hg).add (imul hf2 hq)).sub (i1.add i2))
    (((i3.add he).add hK.integrable_sq).const_mul C) h
  rw [integral_sub' ((imul hf1 hg).add (imul hf2 hq)) (i1.add i2),
    integral_add' (imul hf1 hg) (imul hf2 hq), integral_add' i1 i2,
    integral_finsetSum _ fun i _ => imul (hY i) (hX i),
    integral_finsetSum _ fun i _ => imul (hZ i) (hV i), integral_const_mul,
    integral_add' (i3.add he) hK.integrable_sq, integral_add' i3 he] at h1
  have h2 : ∫ x, p x ^ 2 ∂om D ≤ cE * ∫ x, e x ∂om D := by
    rw [← integral_const_mul]
    exact integral_mono hp.integrable_sq (he.const_mul cE) hpe
  have h3 : 0 ≤ ∫ x, e x ∂om D := integral_nonneg he0
  have h4 := hKi.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Ck ^ 2))
  have h5 : ∫ _, (1 : ℝ) ∂om D = (om D).real univ := by simp
  rw [h5] at h1
  have h6 : 0 ≤ (om D).real univ := measureReal_nonneg
  have h7 : (om D).real univ + (∫ x, e x ∂om D) + (∫ x, Kop D k p x ^ 2 ∂om D) ≤
      ((om D).real univ + 1 + 2 * Ck ^ 2 * cE) * (1 + ∫ x, e x ∂om D) := by
    have h8 : 0 ≤ 2 * Ck ^ 2 * cE := by positivity
    have h9 := mul_nonneg h6 h3
    linarith
  have h10 := mul_le_mul_of_nonneg_left h7 hC
  rw [mul_assoc]
  linarith

/-- a continuous function of a bounded function is bounded -/
private lemma comp_bdd {g : ℝ → ℝ} (hg : Continuous g) {p : E d → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂om D, |p x| ≤ M) : ∃ C, ∀ᵐ x ∂om D, |g (p x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, hM.mono fun x hx => hC _ (abs_le.mp hx)⟩

end En

/-- the energy estimate: the nutrient is bounded in `L^∞(0, T; L²(Ω))` by the data alone, for all
solutions whose phase variable is bounded (by a constant that may depend on the solution) -/
private theorem energy_bound (M : Model d) (D : C2Domain d) {c₀ C₂ C₁ Ck U Φ0 : ℝ}
    (hc : Co M D c₀ C₂)
    (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) :
    ∃ R : ℝ, ∀ (u v φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ),
      Sol M D k C₁ u v φ μ σ Dφ Dμ Dσ →
      (∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ U ∧ |v z.1 z.2| ≤ U) →
      (∀ᵐ x ∂om D, |φ 0 x| ≤ Φ0 ∧ |σ 0 x| ≤ Φ0) →
      (∃ M₁ : ℝ, ∀ᵐ z ∂Qm D M.T, |φ z.1 z.2| ≤ M₁) →
      ∀ t ∈ Icc 0 M.T, n2 (om D) (σ t) ≤ R := by
  have _ := hC₁
  obtain ⟨c₁, c₂, h2, hFl⟩ := hc.F_low
  obtain ⟨c₃, c₄, h3, -, hFu⟩ := hc.F_up
  have hC₂ : 0 ≤ C₂ := (hc.P_bdd 0).1.trans (hc.P_bdd 0).2
  have hK : 0 ≤ M.B * C₂ := mul_nonneg hc.B_pos.le hC₂
  obtain ⟨C, hC, hpt⟩ := En.pt d (C₁ := C₁) c₁ c₄ hc.A_pos hc.B_pos.le hC₂ hc.c₀_pos h2 h3
    (abs_nonneg U)
  have hF1 : Continuous (deriv M.F) := hc.F_C2.continuous_deriv (by norm_num)
  have hF2 : Continuous (iteratedDeriv 2 M.F) := hc.F_C2.continuous_iteratedDeriv 2 le_rfl
  have hd1 (s : ℝ) : HasDerivAt (fun s => M.A * (M.F s + c₁) + M.B * C₂ * s ^ 2 / 2)
      (M.A * deriv M.F s + M.B * C₂ * s) s := by
    have a1 := (hc.F_C2.differentiable (by norm_num) s).hasDerivAt
    refine (((a1.add_const c₁).const_mul M.A).add
      (((hasDerivAt_pow 2 s).const_mul (M.B * C₂)).div_const 2)).congr_deriv ?_
    push_cast
    ring
  have hd2 (s : ℝ) : HasDerivAt (fun s => M.A * deriv M.F s + M.B * C₂ * s)
      (M.A * iteratedDeriv 2 M.F s + M.B * C₂) s := by
    have a1 := (hc.F_C2.differentiable_iteratedDeriv 1 (by norm_num) s).hasDerivAt
    rw [iteratedDeriv_one] at a1
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((a1.const_mul M.A).add ((hasDerivAt_id s).const_mul (M.B * C₂))).congr_deriv (by simp)
  have hΨ : Continuous fun s => M.A * (M.F s + c₁) + M.B * C₂ * s ^ 2 / 2 :=
    continuous_iff_continuousAt.mpr fun s => (hd1 s).continuousAt
  have hg : Continuous fun s => M.A * deriv M.F s + M.B * C₂ * s :=
    continuous_iff_continuousAt.mpr fun s => (hd2 s).continuousAt
  have hg2 : Continuous fun s => M.A * iteratedDeriv 2 M.F s + M.B * C₂ := by fun_prop
  have hs1 (s : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by push_cast; ring)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := -Φ0) (b := Φ0)).exists_bound_of_continuousOn
    hΨ.continuousOn
  let V : ℝ := (om D).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  let cE : ℝ := 1 / (M.A * c₂)
  have hcE : 0 ≤ cE := div_nonneg zero_le_one (mul_pos hc.A_pos h2).le
  let C' : ℝ := C * (V + 1 + 2 * Ck ^ 2 * cE)
  have hC' : 0 ≤ C' := by positivity
  let a : ℝ := V * (|m| + Φ0 ^ 2 / 2)
  have ha : 0 ≤ a := by positivity
  refine ⟨√(2 * ((a + C' * M.T) * Real.exp (C' * M.T))), ?_⟩
  intro u v φ μ σ Dφ Dμ Dσ hS huv h0 ⟨M₁, hM₁⟩
  have hdens (p q : ℝ) := En.dens_le (q := q) hc.A_pos hK h2 (hFl p)
  have cφ (t : ℝ) (ht : t ∈ Icc 0 M.T) := hS.pφ.chain_bdd hM₁ hd1 hd2 hg2
    (η := fun _ => 1) contDiff_const le_rfl ht.1 ht.2
  have cσ (t : ℝ) (ht : t ∈ Icc 0 M.T) := hS.pσ.chain (Ψ := fun s => s ^ 2 / 2) (Ψ1 := fun s => s)
    (Ψ2 := fun _ => 1) hs1 (fun s => hasDerivAt_id s) continuous_const (K := 1) (by simp)
    (η := fun _ => 1) contDiff_const le_rfl ht.1 ht.2
  simp only [CI, one_mul] at cφ cσ
  have hT0 : (0 : ℝ) ∈ Icc 0 M.T := ⟨le_rfl, hc.T_pos.le⟩
  have hTT : M.T ∈ Icc 0 M.T := ⟨hc.T_pos.le, le_rfl⟩
  let e (t : ℝ) (x : E d) : ℝ :=
    M.A * (M.F (φ t x) + c₁) + M.B * C₂ * φ t x ^ 2 / 2 + σ t x ^ 2 / 2
  have hei (t : ℝ) (ht : t ∈ Icc 0 M.T) : Integrable (e t) (om D) :=
    (cφ t ht).2.2.1.add (cσ t ht).2.2.1
  have hee (t : ℝ) (ht : t ∈ Icc 0 M.T) : ∫ x, e t x ∂om D =
      (∫ x, (M.A * (M.F (φ t x) + c₁) + M.B * C₂ * φ t x ^ 2 / 2) ∂om D) +
        ∫ x, σ t x ^ 2 / 2 ∂om D := integral_add (cφ t ht).2.2.1 (cσ t ht).2.2.1
  have he0 (t : ℝ) (x : E d) : 0 ≤ e t x := (hdens _ _).2.2.2
  have hy0 : ∫ x, e 0 x ∂om D ≤ a := by
    have b1 := integral_mono_ae (hei 0 hT0) (integrable_const (|m| + Φ0 ^ 2 / 2)) (by
      filter_upwards [h0] with x hx
      have b2 := (le_abs_self _).trans ((hm _ (abs_le.mp hx.1)).trans (le_abs_self m))
      have b3 : σ 0 x ^ 2 ≤ Φ0 ^ 2 := sq_le_sq' (abs_le.mp hx.2).1 (abs_le.mp hx.2).2
      change _ + _ ≤ _
      exact add_le_add b2 (by linarith))
    rwa [integral_const, smul_eq_mul] at b1
  have hGi := (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
    ((cφ M.T hTT).1.add (cσ M.T hTT).1)
  have key := En.gron hC' hy0 ha (fun t _ => integral_nonneg (he0 t)) hGi (fun t ht => by
    rw [hee t ht, hee 0 hT0]
    refine Eq.trans ?_ (integral_add (cφ t ht).1 (cσ t ht).1).symm
    rw [← (cφ t ht).2.2.2, ← (cσ t ht).2.2.2]
    ring) (by
    filter_upwards [slice_memLp hS.pφ.hw, slice_memLp hS.pφ.hf, slice_memLp hS.pσ.hw,
      slice_memLp hS.pσ.hf, ae_all_iff.mpr fun i => slice_memLp (hS.pφ.hY i),
      ae_all_iff.mpr fun i => slice_memLp (hS.pφ.hDw i),
      ae_all_iff.mpr fun i => slice_memLp (hS.pσ.hDw i), ae_slice hM₁, ae_slice huv, hS.hμ,
      ae_restrict_mem measurableSet_Ioo] with r r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    obtain ⟨B1, hB1⟩ := En.comp_bdd hg r8
    obtain ⟨B2, hB2⟩ := En.comp_bdd hg2 r8
    rw [Pi.add_apply, En.CR_one, En.CR_one]
    refine En.slice_le hk hC hcE r1 r2 r4 r3
      (MemLp.of_bound (hg.comp_aestronglyMeasurable r1.aestronglyMeasurable) B1 hB1) r5
      (fun i => memLp_mul_bdd (hg2.comp_aestronglyMeasurable r1.aestronglyMeasurable) hB2 (r6 i))
      r7 (fun i => (r7 i).const_mul 1) (hei r (Ioo_subset_Icc_self r11)) (he0 r)
      (fun x => (hdens _ _).1) ?_
    filter_upwards [r9, r10, hc.ell] with x x1 x2 x3
    simp only [one_mul]
    exact hpt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x3.1 _) x3.2.1 x3.2.2 (hc.P_bdd _).1
      (hc.P_bdd _).2 (hc.h_bdd _) (x1.1.trans (le_abs_self U)) (x1.2.trans (le_abs_self U))
      (hFl _) (hFu _) x2.1 x2.2.1 x2.2.2)
  intro t ht
  have hσ := hS.pσ.sl t ht
  refine n2_le_of_sq_le hσ (Real.sqrt_nonneg _) ?_
  have b1 := (integral_nonneg (he0 t)).trans (key t ht)
  rw [Real.sq_sqrt (mul_nonneg zero_le_two b1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (key t ht) zero_le_two)
  rw [← integral_const_mul]
  exact integral_mono hσ.integrable_sq ((hei t ht).const_mul 2) fun x => (hdens _ _).2.1

end Reg

end

/-! ### Uniform bounds for weak solutions -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy (Model)

namespace Glob

/-- one coordinate of the coercivity estimate -/
private lemma coer1 {lam α y p b : ℝ} (hl : 0 < lam) (hα : lam ≤ α) (h : |y - α * p| ≤ b) :
    lam / 2 * p ^ 2 - b ^ 2 / (2 * lam) ≤ y * p := by
  have h0 : 0 ≤ b := (abs_nonneg _).trans h
  have h1 : -(b * |p|) ≤ (y - α * p) * p := by
    have := neg_abs_le ((y - α * p) * p)
    rw [abs_mul] at this
    exact (neg_le_neg (mul_le_mul_of_nonneg_right h (abs_nonneg p))).trans this
  have h2 : b * |p| ≤ lam / 2 * p ^ 2 + b ^ 2 / (2 * lam) := by
    have h3 : 0 ≤ (lam * |p| - b) ^ 2 / (2 * lam) := by positivity
    have h4 : (lam * |p| - b) ^ 2 / (2 * lam) =
        lam / 2 * p ^ 2 + b ^ 2 / (2 * lam) - b * |p| := by
      rw [← sq_abs p]; field_simp; ring
    linarith
  have h5 : lam * p ^ 2 ≤ α * p ^ 2 := mul_le_mul_of_nonneg_right hα (sq_nonneg p)
  linarith [show (y - α * p) * p = y * p - α * p ^ 2 by ring]

/-- the coercivity estimate for the flux -/
private lemma coer {lam C a b : ℝ} (hl : 0 < lam) {y p : Fin d → ℝ}
    (h : ∃ α, lam ≤ α ∧ ∀ i, |y i - α * p i| ≤ C * (a + b)) :
    lam / 2 * ∑ i, p i ^ 2 - d * C ^ 2 / lam * (a ^ 2 + b ^ 2) ≤ ∑ i, y i * p i := by
  obtain ⟨α, hα, h⟩ := h
  have h1 : (C * (a + b)) ^ 2 / (2 * lam) ≤ C ^ 2 / lam * (a ^ 2 + b ^ 2) := by
    have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by linarith [sq_nonneg (a - b)]
    calc (C * (a + b)) ^ 2 / (2 * lam) = C ^ 2 / (2 * lam) * (a + b) ^ 2 := by ring
      _ ≤ C ^ 2 / (2 * lam) * (2 * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C ^ 2 / lam * (a ^ 2 + b ^ 2) := by field_simp
  have h3 : ∑ i, (lam / 2 * p i ^ 2 - C ^ 2 / lam * (a ^ 2 + b ^ 2)) ≤ ∑ i, y i * p i :=
    Finset.sum_le_sum fun i _ => (sub_le_sub_left h1 _).trans (coer1 hl hα (h i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h3
  calc _ = lam / 2 * ∑ i, p i ^ 2 - d * (C ^ 2 / lam * (a ^ 2 + b ^ 2)) := by ring
    _ ≤ _ := h3

/-- squares of functions with an integrable fourth power -/
private lemma sq_mem {μ : Measure (E d)} {f : E d → ℝ} (hf : AEStronglyMeasurable f μ)
    (h4 : Integrable (fun x => f x ^ 4) μ) {R : ℝ} (hR : ∫ x, f x ^ 4 ∂μ ≤ R) :
    MemLp (fun x => f x ^ 2) 2 μ ∧ n2 μ (fun x => f x ^ 2) ≤ √R := by
  have h1 : MemLp (fun x => f x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hf.pow 2)).mpr (h4.congr (.of_forall fun x => by
      change f x ^ 4 = (f x ^ 2) ^ 2
      ring))
  refine ⟨h1, Real.le_sqrt_of_sq_le ?_⟩
  rw [n2_sq h1]
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) hR
  ring

/-- the `L²` norm is controlled by the fourth power -/
private lemma n2_four (D : C2Domain d) {f : E d → ℝ} (hf : MemLp f 2 (om D))
    (h4 : Integrable (fun x => f x ^ 4) (om D)) {R : ℝ} (hR : ∫ x, f x ^ 4 ∂om D ≤ R) :
    n2 (om D) f ≤ √((om D).real univ + R) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [n2_sq hf]
  have h1 : ∫ x, f x ^ 2 ∂om D ≤ ∫ x, (1 + f x ^ 4) ∂om D := by
    refine integral_mono hf.integrable_sq ((integrable_const _).add h4) fun x => ?_
    change f x ^ 2 ≤ 1 + f x ^ 4
    linarith [sq_nonneg (f x ^ 2 - 1), show (f x ^ 2 - 1) ^ 2 = f x ^ 4 - 2 * f x ^ 2 + 1 by ring,
      sq_nonneg (f x)]
  rw [integral_add (integrable_const _) h4] at h1
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- the bound in `L^∞` for solutions of an equation with a source in `L^∞(0, T; L²(Ω))` -/
private lemma w_sup (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T : ℝ} (hT : 0 < T) {lam C₁ S Φ0 Ck : ℝ}
    (hlam : 0 < lam) (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) :
    ∃ K : ℝ, ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f s : ℝ → E d → ℝ),
      Par D T w Dw Y f → (∀ᵐ t ∂tm T, MemLp (s t) 2 (om D) ∧ n2 (om D) (s t) ≤ S) →
      (∀ᵐ x ∂om D, |w 0 x| ≤ Φ0) →
      (∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, (∃ α, lam ≤ α ∧
          ∀ i, |Y i t x - α * Dw i t x| ≤ C₁ * (|w t x| + Kop D k (w t) x)) ∧
        f t x * w t x ≤ C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x) * |w t x|) →
      ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ K := by
  obtain ⟨R, hR0, hR⟩ := L4_bound D hd hT (S := S) (Φ0 := Φ0) hlam hC₁ hk
  let m : ℝ := (om D).real univ
  let c : ℝ := d * C₁ ^ 2 / lam
  let B₁ : ℝ := c * (√R + √(Ck ^ 4 * R))
  let B₂ : ℝ := C₁ * (√m + S + √(m + R) + √(m + Ck ^ 4 * R))
  obtain ⟨K, hK⟩ := sup_bound D hd hT (B := max B₁ B₂) (k₀ := max Φ0 0) (half_pos hlam)
  refine ⟨K, fun w Dw Y f s hP hs h0 hst => ?_⟩
  have hw4 := hR w Dw Y f s hP hs h0 hst
  let q : ℝ → E d → ℝ := fun t x => c * (w t x ^ 2 + Kop D k (w t) x ^ 2)
  let g : ℝ → E d → ℝ := fun t x => C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x)
  have hc : 0 ≤ c := by positivity
  have hq : ∀ᵐ t ∂tm T, MemLp (q t) 2 (om D) ∧ n2 (om D) (q t) ≤ max B₁ B₂ ∧
      MemLp (g t) 2 (om D) ∧ n2 (om D) (g t) ≤ max B₁ B₂ := by
    filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with t hs ht
    have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    obtain ⟨i4, h4⟩ := hw4 t ht'
    have hw2 := hP.sl t ht'
    have hK2 := (hk.two hw2).1
    obtain ⟨j4, h5⟩ := hk.four hw2 i4
    have h6 : ∫ x, Kop D k (w t) x ^ 4 ∂om D ≤ Ck ^ 4 * R :=
      h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    obtain ⟨a1, a2⟩ := sq_mem hw2.aestronglyMeasurable i4 h4
    obtain ⟨b1, b2⟩ := sq_mem hK2.aestronglyMeasurable j4 h6
    have e1 : MemLp (fun _ : E d => (1 : ℝ)) 2 (om D) := memLp_const _
    have e2 : MemLp (fun x => |s t x|) 2 (om D) := hs.1.abs
    have e3 : MemLp (fun x => |w t x|) 2 (om D) := hw2.abs
    have n1 : n2 (om D) (fun _ : E d => (1 : ℝ)) = √m := by simp [n2_const, m]
    have n2' : n2 (om D) (fun x => |s t x|) ≤ S :=
      (n2_le_of_ae hs.1 (.of_forall fun x => by simp)).trans hs.2
    have n3 : n2 (om D) (fun x => |w t x|) ≤ √(m + R) :=
      (n2_le_of_ae hw2 (.of_forall fun x => by simp)).trans (n2_four D hw2 i4 h4)
    have n4 : n2 (om D) (Kop D k (w t)) ≤ √(m + Ck ^ 4 * R) := n2_four D hK2 j4 h6
    refine ⟨(a1.add b1).const_mul c, ?_, (((e1.add e2).add e3).add hK2).const_mul C₁, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      change n2 (om D) (fun x => c * (w t x ^ 2 + Kop D k (w t) x ^ 2)) ≤ _
      rw [n2_const_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left ((n2_add_le a1 b1).trans (add_le_add a2 b2)) hc
    · refine le_trans ?_ (le_max_right _ _)
      change n2 (om D) (fun x => C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x)) ≤ _
      rw [n2_const_mul, abs_of_nonneg hC₁]
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      have m1 := n2_add_le e1 e2
      have m2 : n2 (om D) (fun x => 1 + |s t x| + |w t x|) ≤ _ := n2_add_le (e1.add e2) e3
      have m3 : n2 (om D) (fun x => 1 + |s t x| + |w t x| + Kop D k (w t) x) ≤ _ :=
        n2_add_le ((e1.add e2).add e3) hK2
      change _ ≤ n2 (om D) (fun x => 1 + |s t x|) + _ at m2
      change _ ≤ n2 (om D) (fun x => 1 + |s t x| + |w t x|) + _ at m3
      linarith
  have hup : ∀ᵐ z ∂Qm D T, w z.1 z.2 ≤ K := by
    refine hK w Dw Y f q g hP (h0.mono fun x hx => (le_abs_self _).trans
      (hx.trans (le_max_left _ _))) hq ?_
    filter_upwards [hst] with t ht
    filter_upwards [ht] with x hx hk0
    have hpos : 0 < w t x := (le_max_right _ _).trans_lt hk0
    refine ⟨?_, ?_⟩
    · have := coer hlam hx.1
      rwa [sq_abs] at this
    · have := hx.2
      rw [show |w t x| = w t x from abs_of_pos hpos] at this
      have h7 := le_of_mul_le_mul_right this hpos
      change f t x ≤ C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x)
      rwa [abs_of_pos hpos]
  have hlo : ∀ᵐ z ∂Qm D T, -1 * w z.1 z.2 + 0 ≤ K := by
    refine hK _ _ _ _ q g (hP.affine (-1) 0) (h0.mono fun x hx => ?_) hq ?_
    · have := (neg_abs_le (w 0 x))
      have := le_max_left Φ0 0
      linarith
    filter_upwards [hst] with t ht
    filter_upwards [ht] with x hx hk0
    have hneg : w t x < 0 := by
      have := (le_max_right Φ0 0).trans_lt hk0
      linarith
    refine ⟨?_, ?_⟩
    · have := coer hlam hx.1
      rw [sq_abs] at this
      have e1 : ∑ i, (-1 * Dw i t x) ^ 2 = ∑ i, Dw i t x ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, -1 * Y i t x * (-1 * Dw i t x) = ∑ i, Y i t x * Dw i t x :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2]
      exact this
    · have h7 := hx.2
      rw [show |w t x| = -w t x from abs_of_neg hneg] at h7
      have h8 : -1 * f t x * -w t x ≤ C₁ * (1 + |s t x| + -w t x + Kop D k (w t) x) * -w t x := by
        linarith
      have h9 := le_of_mul_le_mul_right h8 (by linarith)
      change -1 * f t x ≤ C₁ * (1 + |s t x| + |w t x| + Kop D k (w t) x)
      rwa [abs_of_neg hneg]
  filter_upwards [hup, hlo] with z h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- the derivative of a uniformly convex function is monotone -/
private lemma mono_mul {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {A b c₀ : ℝ} (hc : 0 < c₀)
    (h : ∀ s, c₀ ≤ A * iteratedDeriv 2 F s + b) (s : ℝ) :
    0 ≤ (A * deriv F s + b * s - A * deriv F 0) * s := by
  have h1 : ∀ s, HasDerivAt (deriv F) (iteratedDeriv 2 F s) s := fun s => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h2 : ContDiff ℝ 1 (deriv F) := by
      have h0 : ContDiff ℝ (1 + 1) F := by rw [one_add_one_eq_two]; exact hF
      exact (contDiff_succ_iff_deriv.mp h0).2.2
    exact (h2.differentiable one_ne_zero s).hasDerivAt
  have h2 : ∀ s, HasDerivAt (fun s => A * deriv F s + b * s) (A * iteratedDeriv 2 F s + b) s :=
    fun s => by
      have := ((h1 s).const_mul A).add ((hasDerivAt_id s).const_mul b)
      rw [mul_one] at this
      exact this
  have hm : Monotone (fun s => A * deriv F s + b * s) :=
    monotone_of_deriv_nonneg (fun s => (h2 s).differentiableAt) fun s => by
      rw [(h2 s).deriv]
      exact hc.le.trans (h s)
  rcases le_total 0 s with hs | hs
  · have := hm hs
    simp only [mul_zero, add_zero] at this
    exact mul_nonneg (by linarith) hs
  · have := hm hs
    simp only [mul_zero, add_zero] at this
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hs

/-- the sign of the reaction term -/
private lemma react {P s m h u p G a₀ B cv Kp C C₁ U : ℝ} (hP : 0 ≤ P ∧ P ≤ C) (hh : |h| ≤ C)
    (hu : |u| ≤ U) (hB : 0 ≤ B) (hm : m = G - B * cv) (hcv : |cv| ≤ Kp) (hC₁ : 0 ≤ C₁)
    (hG : 0 ≤ (G - a₀) * p) :
    (P * (s - m) - h * u) * p ≤
      (C₁ + C * (1 + |a₀| + B + U)) * (1 + |s| + |p| + Kp) * |p| := by
  have hC : 0 ≤ C := hP.1.trans hP.2
  have hK : 0 ≤ Kp := (abs_nonneg _).trans hcv
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  have hp := abs_nonneg p
  have hs := abs_nonneg s
  have ha := abs_nonneg a₀
  have e1 : (P * (s - m) - h * u) * p =
      (P * s - P * a₀ + P * (B * cv) - h * u) * p - P * ((G - a₀) * p) := by rw [hm]; ring
  have e2 : P * s - P * a₀ + P * (B * cv) - h * u ≤ C * |s| + C * |a₀| + C * (B * Kp) + C * U ∧
      -(C * |s| + C * |a₀| + C * (B * Kp) + C * U) ≤ P * s - P * a₀ + P * (B * cv) - h * u := by
    have f1 : |P * s| ≤ C * |s| := by
      rw [abs_mul, abs_of_nonneg hP.1]; exact mul_le_mul_of_nonneg_right hP.2 hs
    have f2 : |P * a₀| ≤ C * |a₀| := by
      rw [abs_mul, abs_of_nonneg hP.1]; exact mul_le_mul_of_nonneg_right hP.2 ha
    have f3 : |P * (B * cv)| ≤ C * (B * Kp) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP.1, abs_of_nonneg hB]
      exact mul_le_mul hP.2 (mul_le_mul_of_nonneg_left hcv hB) (by positivity) hC
    have f4 : |h * u| ≤ C * U := by
      rw [abs_mul]; exact mul_le_mul hh hu (abs_nonneg _) hC
    rw [abs_le] at f1 f2 f3 f4
    exact ⟨by linarith, by linarith⟩
  have e3 := (le_abs_self _).trans (abs_mul (P * s - P * a₀ + P * (B * cv) - h * u) p).le
  have e4 := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨e2.2, e2.1⟩) hp
  have e5 : 0 ≤ P * ((G - a₀) * p) := mul_nonneg hP.1 hG
  have e6 : C * |s| + C * |a₀| + C * (B * Kp) + C * U ≤
      (C₁ + C * (1 + |a₀| + B + U)) * (1 + |s| + |p| + Kp) := by
    have g1 : 0 ≤ C₁ * (1 + |s| + |p| + Kp) := by positivity
    have g2 : 0 ≤ C * (1 + |p| + Kp + (|a₀| + U) * (|s| + |p| + Kp) + B * (1 + |s| + |p|)) := by
      positivity
    linarith
  rw [e1]
  linarith [mul_le_mul_of_nonneg_right e6 hp]

/-- the structure of the phase equation on almost every time slice -/
private lemma sol_str {M : Model d} {D : C2Domain d} {c₀ C₂ C₁ U : ℝ} (hc : Co M D c₀ C₂)
    (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} {u v φ μ σ : ℝ → E d → ℝ}
    {Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ} (hS : Sol M D k C₁ u v φ μ σ Dφ Dμ Dσ)
    (hu : ∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ U ∧ |v z.1 z.2| ≤ U) (hU : 0 ≤ U) :
    ∀ᵐ t ∂tm M.T, ∀ᵐ x ∂om D, (∃ α, c₀ ≤ α ∧ ∀ i, |Dμ i t x - α * Dφ i t x| ≤
        (C₁ + C₂ * (1 + |M.A * deriv M.F 0| + M.B + U)) * (|φ t x| + Kop D k (φ t) x)) ∧
      (M.P (φ t x) * (σ t x - μ t x) - M.h (φ t x) * u t x) * φ t x ≤
        (C₁ + C₂ * (1 + |M.A * deriv M.F 0| + M.B + U)) *
          (1 + |σ t x| + |φ t x| + Kop D k (φ t) x) * |φ t x| := by
  filter_upwards [hS.hμ, ae_slice hu] with t h1 h2
  filter_upwards [h1, h2, hc.ell] with x h1 h2 h3
  obtain ⟨e1, e2, e3⟩ := h1
  have hC₂ : 0 ≤ C₂ := (hc.P_bdd 0).1.trans (hc.P_bdd 0).2
  have hB := hc.B_pos.le
  have hK : 0 ≤ Kop D k (φ t) x := (abs_nonneg _).trans e2
  refine ⟨⟨_, h3.1 (φ t x), fun i => (e3 i).trans ?_⟩, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ C₂ * (1 + |M.A * deriv M.F 0| + M.B + U) := by positivity
    linarith
  · exact react (hc.P_bdd _) (hc.h_bdd _) h2.1 hB e1 e2 hC₁
      (mono_mul hc.F_C2 hc.c₀_pos h3.1 (φ t x))

/-- a solution is bounded in `L²(Ω)`, uniformly in time -/
private lemma n2_bdd {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} (hP : Par D T w Dw Y f) : ∃ S, ∀ t ∈ Icc 0 T, n2 (om D) (w t) ≤ S := by
  have h : ContinuousOn (fun t => n2 (om D) (w t)) (Icc 0 T) := fun t ht => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (hP.ct t ht))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := hP.sl s hs
    have h2 := hP.sl t ht
    have h3 := n2_add_le (h1.sub h2) h2
    have h4 := n2_add_le (h2.sub h1) h1
    simp only [Pi.sub_apply, sub_add_cancel] at h3 h4
    have e1 : n2 (om D) (w s - w t) = n2 (om D) fun x => w s x - w t x := rfl
    have e2 : n2 (om D) (w t - w s) = n2 (om D) fun x => w s x - w t x :=
      n2_sub_comm (w t) (w s)
    rw [e1] at h3
    rw [e2] at h4
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.bddAbove_image h
  exact ⟨S, fun t ht => hS (mem_image_of_mem _ ht)⟩

/-- a property with a measurable set of values holds almost everywhere on the cylinder if it holds
almost everywhere on almost every slice -/
private lemma ae_of_slice {X : Type*} [MeasurableSpace X] {D : C2Domain d} {T : ℝ} {F : ℝ × E d → X}
    (hF : AEMeasurable F (Qm D T)) {S : Set X} (hS : MeasurableSet S)
    (h : ∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, F (t, x) ∈ S) : ∀ᵐ z ∂Qm D T, F z ∈ S := by
  have h1 : ∀ᵐ z ∂Qm D T, hF.mk F z ∈ S := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hF.measurable_mk hS)).mpr ?_
    filter_upwards [h, ae_slice hF.ae_eq_mk] with t h1 h2
    filter_upwards [h1, h2] with x h1 h2
    change hF.mk F (t, x) ∈ S
    rwa [← h2]
  filter_upwards [h1, hF.ae_eq_mk] with z h1 h2
  rwa [h2]

/-- the pairs `(y, p)` with `|y - α p| ≤ β` for some `α` in a compact interval form a closed set -/
private lemma closed_str (lam Lam β : ℝ) : IsClosed {q : (Fin d → ℝ) × (Fin d → ℝ) |
    ∃ α, lam ≤ α ∧ α ≤ Lam ∧ ∀ i, |q.1 i - α * q.2 i| ≤ β} := by
  let Z : Set (Icc lam Lam × ((Fin d → ℝ) × (Fin d → ℝ))) :=
    {z | ∀ i, |z.2.1 i - (z.1 : ℝ) * z.2.2 i| ≤ β}
  have hZ : IsClosed Z := by
    have : Z = ⋂ i, {z | |z.2.1 i - (z.1 : ℝ) * z.2.2 i| ≤ β} := by ext; simp [Z]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  convert isClosedMap_snd_of_compactSpace Z hZ using 1
  ext q
  constructor
  · rintro ⟨α, h1, h2, h3⟩
    exact ⟨(⟨α, h1, h2⟩, q), h3, rfl⟩
  · rintro ⟨⟨α, q'⟩, h3, rfl⟩
    exact ⟨α, α.2.1, α.2.2, h3⟩

/-- the bound of a product of coefficient and function -/
private lemma abs_mul_le' {a b A B : ℝ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

end Glob

/-- the phase variable is bounded in terms of the bound `S` of the nutrient in
`L^∞(0, T; L²(Ω))` -/
private theorem phi_sup (M : Model d) (D : C2Domain d) (hd : d = 2 ∨ d = 3) {c₀ C₂ C₁ Ck U Φ0 : ℝ}
    (hc : Co M D c₀ C₂) (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) (S : ℝ) :
    ∃ K : ℝ, ∀ (u v φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ),
      Sol M D k C₁ u v φ μ σ Dφ Dμ Dσ →
      (∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ U ∧ |v z.1 z.2| ≤ U) →
      (∀ᵐ x ∂om D, |φ 0 x| ≤ Φ0 ∧ |σ 0 x| ≤ Φ0) →
      (∀ t ∈ Icc 0 M.T, n2 (om D) (σ t) ≤ S) → ∀ᵐ z ∂Qm D M.T, |φ z.1 z.2| ≤ K := by
  have hC₂ : 0 ≤ C₂ := (hc.P_bdd 0).1.trans (hc.P_bdd 0).2
  have hB := hc.B_pos.le
  have hC : 0 ≤ C₁ + C₂ * (1 + |M.A * deriv M.F 0| + M.B + |U|) := by positivity
  obtain ⟨K, hK⟩ := Glob.w_sup D hd hc.T_pos (S := S) (Φ0 := Φ0) hc.c₀_pos hC hk
  refine ⟨K, fun u v φ μ σ Dφ Dμ Dσ hS hu h0 hσ => ?_⟩
  refine hK φ Dφ Dμ _ σ hS.pφ ?_ (h0.mono fun x hx => hx.1)
    (Glob.sol_str hc hC₁ hS (hu.mono fun z hz => ⟨hz.1.trans (le_abs_self U),
      hz.2.trans (le_abs_self U)⟩) (abs_nonneg U))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨hS.pσ.sl t (Ioo_subset_Icc_self ht), hσ t (Ioo_subset_Icc_self ht)⟩

namespace Glob

/-- a bound for the nutrient when the reaction term is bounded -/
private lemma sig_sup (D : C2Domain d) (hd : d = 2 ∨ d = 3) {T : ℝ} (hT : 0 < T) (Φ0 G : ℝ) :
    ∃ K : ℝ, ∀ (w : ℝ → E d → ℝ) (Dw : Fin d → ℝ → E d → ℝ) (f : ℝ → E d → ℝ),
      Par D T w Dw Dw f → (∀ᵐ x ∂om D, |w 0 x| ≤ Φ0) →
      (∀ᵐ t ∂tm T, ∀ᵐ x ∂om D, (0 < w t x → f t x ≤ G) ∧ (w t x < 0 → -G ≤ f t x)) →
      ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ K := by
  obtain ⟨K, hK⟩ := sup_bound D hd hT (B := |G| * √((om D).real univ)) (k₀ := max Φ0 0) one_pos
  refine ⟨K, fun w Dw f hP h0 hf => ?_⟩
  have hB : ∀ᵐ t ∂tm T, MemLp (fun _ : E d => (0 : ℝ)) 2 (om D) ∧
      n2 (om D) (fun _ : E d => (0 : ℝ)) ≤ |G| * √((om D).real univ) ∧
      MemLp (fun _ : E d => G) 2 (om D) ∧
      n2 (om D) (fun _ : E d => G) ≤ |G| * √((om D).real univ) := by
    refine .of_forall fun t => ⟨memLp_const _, ?_, memLp_const _, (n2_const G).le⟩
    rw [n2_zero]
    positivity
  have hup : ∀ᵐ z ∂Qm D T, w z.1 z.2 ≤ K := by
    refine hK w Dw Dw f _ _ hP (h0.mono fun x hx => (le_abs_self _).trans
      (hx.trans (le_max_left _ _))) hB ?_
    filter_upwards [hf] with t ht
    filter_upwards [ht] with x hx hk0
    refine ⟨le_of_eq ?_, hx.1 ((le_max_right _ _).trans_lt hk0)⟩
    rw [one_mul, sub_zero]
    exact Finset.sum_congr rfl fun i _ => sq _
  have hlo : ∀ᵐ z ∂Qm D T, -1 * w z.1 z.2 + 0 ≤ K := by
    refine hK _ _ _ _ _ _ (hP.affine (-1) 0) (h0.mono fun x hx => ?_) hB ?_
    · have := neg_abs_le (w 0 x)
      have := le_max_left Φ0 0
      linarith
    filter_upwards [hf] with t ht
    filter_upwards [ht] with x hx hk0
    refine ⟨le_of_eq ?_, ?_⟩
    · rw [one_mul, sub_zero]
      exact Finset.sum_congr rfl fun i _ => sq _
    · have h1 := hx.2 (by linarith [(le_max_right Φ0 0).trans_lt hk0])
      linarith
  filter_upwards [hup, hlo] with z h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- both unknowns are bounded by the data alone, and so is the chemical potential on almost every
time slice (`Sol` does not make `μ` jointly measurable, so there is no bound on the cylinder) -/
private theorem sol_bdd_slice (M : Model d) (D : C2Domain d) (hd : d = 2 ∨ d = 3)
    {c₀ C₂ C₁ Ck U Φ0 : ℝ} (hc : Co M D c₀ C₂) (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ}
    (hk : Schur D k Ck) :
    ∃ K : ℝ, ∀ (u v φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ),
      Sol M D k C₁ u v φ μ σ Dφ Dμ Dσ →
      (∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ U ∧ |v z.1 z.2| ≤ U) →
      (∀ᵐ x ∂om D, |φ 0 x| ≤ Φ0 ∧ |σ 0 x| ≤ Φ0) →
      (∀ᵐ z ∂Qm D M.T, |φ z.1 z.2| ≤ K ∧ |σ z.1 z.2| ≤ K) ∧
        ∀ᵐ t ∂tm M.T, ∀ᵐ x ∂om D, |μ t x| ≤ K := by
  have hC₂ : 0 ≤ C₂ := (hc.P_bdd 0).1.trans (hc.P_bdd 0).2
  have hB := hc.B_pos.le
  have hA := hc.A_pos.le
  obtain ⟨R, hR⟩ := energy_bound M D (U := U) (Φ0 := Φ0) hc hC₁ hk
  obtain ⟨Kf, hKf⟩ := phi_sup M D hd (U := U) (Φ0 := Φ0) hc hC₁ hk R
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -Kf) (b := Kf)).exists_bound_of_continuousOn
    (hc.F_C2.continuous_deriv one_le_two).continuousOn
  let Km : ℝ := M.A * Mf + M.B * C₂ * Kf + M.B * (Ck * Kf)
  obtain ⟨Ks, hKs⟩ := Glob.sig_sup D hd hc.T_pos Φ0 (C₂ * Km + U)
  refine ⟨max Kf (max Km Ks), fun u v φ μ σ Dφ Dμ Dσ hS hu h0 => ?_⟩
  obtain ⟨S, hSb⟩ := Glob.n2_bdd hS.pσ
  obtain ⟨M₁, hM₁⟩ := phi_sup M D hd (U := U) (Φ0 := Φ0) hc hC₁ hk S
  have hφ := hKf u v φ μ σ Dφ Dμ Dσ hS hu h0
    (hR u v φ μ σ Dφ Dμ Dσ hS hu h0 ⟨M₁, hM₁ u v φ μ σ Dφ Dμ Dσ hS hu h0 hSb⟩)
  have hμ : ∀ᵐ t ∂tm M.T, ∀ᵐ x ∂om D, |μ t x| ≤ Km := by
    filter_upwards [ae_slice hφ, hS.hμ, slice_memLp hS.pφ.hw] with t h1 h2 h3
    filter_upwards [h1, h2, hk.sup h3 h1, hc.ell] with x h1 h2 h4 h5
    have e1 : |M.A * deriv M.F (φ t x)| ≤ M.A * Mf :=
      Glob.abs_mul_le' (abs_of_nonneg hA).le (hMf _ (abs_le.mp h1))
    have e2 : |M.B * M.kernelMass x * φ t x| ≤ M.B * C₂ * Kf :=
      Glob.abs_mul_le' (Glob.abs_mul_le' (abs_of_nonneg hB).le
        ((abs_of_nonneg h5.2.1).trans_le h5.2.2)) h1
    have e3 : |M.B * M.convolve (φ t) x| ≤ M.B * (Ck * Kf) :=
      Glob.abs_mul_le' (abs_of_nonneg hB).le (h2.2.1.trans h4.2)
    rw [h2.1]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
  have hσ : ∀ᵐ z ∂Qm D M.T, |σ z.1 z.2| ≤ Ks := by
    refine hKs σ Dσ _ hS.pσ (h0.mono fun x hx => hx.2) ?_
    filter_upwards [hμ, ae_slice hu] with t h1 h2
    filter_upwards [h1, h2] with x h1 h2
    have hP := hc.P_bdd (φ t x)
    have e1 := abs_le.mp (Glob.abs_mul_le' ((abs_of_nonneg hP.1).trans_le hP.2) h1)
    have e2 := abs_le.mp h2.2
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have := mul_nonneg hP.1 hs.le
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hP.1 hs.le
      linarith
  refine ⟨?_, hμ.mono fun t ht => ht.mono fun x hx =>
    hx.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  filter_upwards [hφ, hσ] with z h1 h2
  exact ⟨h1.trans (le_max_left _ _), h2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end Glob

/-- both equations have the structure `Ell` with constants that depend on the data alone -/
private theorem sol_ell (M : Model d) (D : C2Domain d) (hd : d = 2 ∨ d = 3) {c₀ C₂ C₁ Ck U Φ0 : ℝ}
    (hc : Co M D c₀ C₂) (hC₁ : 0 ≤ C₁) {k : E d → E d → ℝ} (hk : Schur D k Ck) :
    ∃ K lam Lam β : ℝ, 0 < lam ∧ lam ≤ Lam ∧ 0 ≤ β ∧
      ∀ (u v φ μ σ : ℝ → E d → ℝ) (Dφ Dμ Dσ : Fin d → ℝ → E d → ℝ),
      Sol M D k C₁ u v φ μ σ Dφ Dμ Dσ →
      (∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ U ∧ |v z.1 z.2| ≤ U) →
      (∀ᵐ x ∂om D, |φ 0 x| ≤ Φ0 ∧ |σ 0 x| ≤ Φ0) →
      (∀ᵐ z ∂Qm D M.T, |φ z.1 z.2| ≤ K ∧ |σ z.1 z.2| ≤ K) ∧
      (∃ f, Ell D M.T φ Dφ Dμ f lam Lam β) ∧ ∃ f, Ell D M.T σ Dσ Dσ f lam Lam β := by
  have hC₂ : 0 ≤ C₂ := (hc.P_bdd 0).1.trans (hc.P_bdd 0).2
  have hB := hc.B_pos.le
  have hA := hc.A_pos.le
  obtain ⟨K, hK⟩ := Glob.sol_bdd_slice M D hd (U := U) (Φ0 := Φ0) hc hC₁ hk
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    (hc.F_C2.continuous_iteratedDeriv 2 le_rfl).continuousOn
  let Lam : ℝ := max 1 (M.A * Mf + M.B * C₂)
  let β₁ : ℝ := C₂ * (K + K) + C₂ * U
  let β₂ : ℝ := C₁ * (K + Ck * K)
  let β₃ : ℝ := C₂ * (K + K) + U
  let β : ℝ := max 0 (max β₁ (max β₂ β₃))
  have b0 : 0 ≤ β := le_max_left _ _
  have b1 : β₁ ≤ β := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have b3 : β₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K, min c₀ 1, Lam, β, lt_min hc.c₀_pos one_pos,
    (min_le_right _ _).trans (le_max_left _ _), b0, fun u v φ μ σ Dφ Dμ Dσ hS hu h0 => ?_⟩
  obtain ⟨h1, hμ⟩ := hK u v φ μ σ Dφ Dμ Dσ hS hu h0
  have hr : ∀ᵐ t ∂tm M.T, ∀ᵐ x ∂om D,
      |M.P (φ t x) * (σ t x - μ t x)| ≤ C₂ * (K + K) := by
    filter_upwards [ae_slice h1, hμ] with t h1 h2
    filter_upwards [h1, h2] with x h1 h2
    have hP := hc.P_bdd (φ t x)
    exact Glob.abs_mul_le' ((abs_of_nonneg hP.1).trans_le hP.2)
      ((abs_sub _ _).trans (add_le_add h1.2 h2))
  have hcl : MeasurableSet {y : ℝ | |y| ≤ β} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  refine ⟨h1, ⟨_, hS.pφ, ⟨K, h1.mono fun z hz => hz.1⟩, ?_⟩,
    ⟨_, hS.pσ, ⟨K, h1.mono fun z hz => hz.2⟩, ?_⟩⟩
  · refine (Glob.ae_of_slice hS.pφ.hf.aestronglyMeasurable.aemeasurable hcl ?_).and ?_
    · filter_upwards [hr, ae_slice hu] with t h2 h3
      filter_upwards [h2, h3] with x h2 h3
      exact ((abs_sub _ _).trans (add_le_add h2
        (Glob.abs_mul_le' (hc.h_bdd _) h3.1))).trans b1
    · refine Glob.ae_of_slice (F := fun z => ((fun i => Dμ i z.1 z.2), fun i => Dφ i z.1 z.2))
        (.prodMk (AEMeasurable.of_eval fun i => (hS.pφ.hY i).aestronglyMeasurable.aemeasurable)
          (AEMeasurable.of_eval fun i => (hS.pφ.hDw i).aestronglyMeasurable.aemeasurable))
        (Glob.closed_str (min c₀ 1) Lam β).measurableSet ?_
      filter_upwards [ae_slice h1, hS.hμ, slice_memLp hS.pφ.hw] with t h1 h2 h3
      filter_upwards [h1, h2, hk.sup h3 (h1.mono fun x hx => hx.1), hc.ell] with x h1 h2 h4 h5
      refine ⟨_, (min_le_left _ _).trans (h5.1 (φ t x)), ?_, fun i => ((h2.2.2 i).trans
        (mul_le_mul_of_nonneg_left (add_le_add h1.1 h4.2) hC₁)).trans b2⟩
      refine le_trans ?_ (le_max_right _ _)
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hMf _ (abs_le.mp h1.1))) hA) (mul_le_mul_of_nonneg_left h5.2.2 hB)
  · refine (Glob.ae_of_slice hS.pσ.hf.aestronglyMeasurable.aemeasurable hcl ?_).and
      (.of_forall fun z => ⟨1, min_le_right _ _, le_max_left _ _, fun i => ?_⟩)
    · filter_upwards [hr, ae_slice hu] with t h2 h3
      filter_upwards [h2, h3] with x h2 h3
      refine ((abs_add_le _ _).trans (add_le_add ?_ h3.2)).trans b3
      rwa [abs_neg]
    · rw [one_mul, sub_self, abs_zero]
      exact b0

end Reg

end

/-! ### Caccioppoli's inequality -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Cac1

/-- Young's inequality for one coordinate of the flux term -/
private lemma young_term {lam Lam a b e g G P1 P2 p β Q : ℝ} (hlam : 0 < lam) (ha : lam ≤ a)
    (haL : a ≤ Lam) (hb : |b| ≤ β) (he : 0 ≤ e ∧ e ≤ 1) (hg : |g| ≤ G) (hP : P1 ^ 2 ≤ P2)
    (hQ : β ^ 2 * P2 ≤ Q) :
    -((a * p + b) * (2 * e * g * P1 + e ^ 2 * (P2 * p))) + lam / 4 * (e ^ 2 * (P1 * p) ^ 2) ≤
      (4 * Lam ^ 2 / lam + 1 + 1 / lam) * (G ^ 2 + Q) := by
  have hP2 : 0 ≤ P2 := (sq_nonneg _).trans hP
  have hg2 : g ^ 2 ≤ G ^ 2 := sq_le_sq' (abs_le.mp hg).1 (abs_le.mp hg).2
  have hb2 : b ^ 2 ≤ β ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  have ha2 : a ^ 2 ≤ Lam ^ 2 := pow_le_pow_left₀ (hlam.le.trans ha) haL 2
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he.1 he.2
  have hbP : b ^ 2 * P2 ≤ Q := (mul_le_mul_of_nonneg_right hb2 hP2).trans hQ
  have hbP0 : 0 ≤ b ^ 2 * P2 := mul_nonneg (sq_nonneg _) hP2
  have hQ0 : 0 ≤ Q := hbP0.trans hbP
  have h1 : -(2 * (e * P1 * p) * (a * g)) ≤
      lam / 4 * (e * P1 * p) ^ 2 + 4 / lam * (a * g) ^ 2 := by
    have h : lam / 4 * (e * P1 * p) ^ 2 + 4 / lam * (a * g) ^ 2 + 2 * (e * P1 * p) * (a * g) =
        lam / 4 * (e * P1 * p + 4 / lam * (a * g)) ^ 2 := by
      field_simp
      ring
    have h' : 0 ≤ lam / 4 * (e * P1 * p + 4 / lam * (a * g)) ^ 2 := by positivity
    linarith
  have h1' : 4 / lam * (a * g) ^ 2 ≤ 4 * Lam ^ 2 / lam * G ^ 2 := by
    rw [mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
    gcongr
  have h2 : lam * (e ^ 2 * P2 * p ^ 2) ≤ a * (e ^ 2 * P2 * p ^ 2) :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have h2' : (e * P1 * p) ^ 2 ≤ e ^ 2 * P2 * p ^ 2 := by
    rw [mul_pow, mul_pow]
    gcongr
  have h3 : -(2 * (e * b * P1) * g) ≤ G ^ 2 + Q := by
    have h : (e * b * P1) ^ 2 ≤ Q := by
      calc (e * b * P1) ^ 2 = e ^ 2 * (b ^ 2 * P1 ^ 2) := by ring
        _ ≤ 1 * (b ^ 2 * P2) := by gcongr
        _ ≤ Q := by rwa [one_mul]
    nlinarith [sq_nonneg (e * b * P1 + g)]
  have h4 : -(b * (e ^ 2 * (P2 * p))) ≤ lam / 4 * (e ^ 2 * P2 * p ^ 2) + 1 / lam * Q := by
    have h : lam / 4 * (e ^ 2 * P2 * p ^ 2) + 1 / lam * (e ^ 2 * (b ^ 2 * P2)) +
        b * (e ^ 2 * (P2 * p)) = lam / 4 * (e ^ 2 * P2 * (p + 2 / lam * b) ^ 2) := by
      field_simp
      ring
    have h' : 0 ≤ lam / 4 * (e ^ 2 * P2 * (p + 2 / lam * b) ^ 2) := by positivity
    have h'' : 1 / lam * (e ^ 2 * (b ^ 2 * P2)) ≤ 1 / lam * Q := by
      gcongr
      exact (mul_le_of_le_one_left hbP0 he2).trans hbP
    linarith
  have h5 : 0 ≤ 4 * Lam ^ 2 / lam * Q := by positivity
  have h6 : 0 ≤ 1 / lam * G ^ 2 := by positivity
  have h7 : 0 ≤ lam * (e ^ 2 * P2 * p ^ 2 - (e * P1 * p) ^ 2) :=
    mul_nonneg hlam.le (sub_nonneg.mpr h2')
  have h8 : 0 ≤ lam * (e ^ 2 * P2 * p ^ 2) := by positivity
  linear_combination h1 + h1' + h2 + 1 / 2 * h7 + 1 / 4 * h8 + h3 + h4 + h5 + h6

/-- the pointwise inequality behind `cac1` -/
private lemma young_sum {ι : Type*} [Fintype ι] {lam Lam a e G P1 P2 F β Q : ℝ} {g p Y : ι → ℝ}
    (hlam : 0 < lam) (ha : lam ≤ a) (haL : a ≤ Lam) (hb : ∀ i, |Y i - a * p i| ≤ β)
    (he : 0 ≤ e ∧ e ≤ 1) (hg : ∀ i, |g i| ≤ G) (hP : P1 ^ 2 ≤ P2) (hQ : β ^ 2 * P2 ≤ Q)
    (hQ1 : β * |P1| ≤ Q) (hF : |F| ≤ β) :
    F * (e ^ 2 * P1) - ∑ i, Y i * (2 * e * g i * P1 + e ^ 2 * (P2 * p i)) +
        lam / 4 * (e ^ 2 * ∑ i, (P1 * p i) ^ 2) ≤
      (Fintype.card ι * (4 * Lam ^ 2 / lam + 1 + 1 / lam) + 1) * (G ^ 2 + Q) := by
  have h1 : F * (e ^ 2 * P1) ≤ Q := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]
    refine (mul_le_mul hF (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ he.1 he.2))
      (by positivity) ((abs_nonneg _).trans hF)).trans hQ1
  have h2 : ∑ i, (-(Y i * (2 * e * g i * P1 + e ^ 2 * (P2 * p i))) +
      lam / 4 * (e ^ 2 * (P1 * p i) ^ 2)) ≤
      ∑ _i : ι, (4 * Lam ^ 2 / lam + 1 + 1 / lam) * (G ^ 2 + Q) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := young_term (p := p i) hlam ha haL (hb i) he (hg i) hP hQ
    rwa [add_sub_cancel] at h
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 := sq_nonneg G
  linarith

/-- a continuous function of an a.e. bounded function is a.e. bounded -/
private lemma comp_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ} {M : ℝ}
    (h : ∀ᵐ x ∂μ, |v x| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C, ∀ᵐ x ∂μ, |g (v x)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨C, h.mono fun x hx => hC _ (abs_le.mp hx)⟩

/-- the partial derivatives of a square -/
private lemma pd_sq {η : E d → ℝ} (hη : ContDiff ℝ 1 η) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => η y ^ 2) x = 2 * η x * partialDeriv i η x := by
  have h := ((hη.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
  simp only [partialDeriv, h]
  simp

/-- the estimate on one time slice -/
private lemma slice {D : C2Domain d} {lam Lam β Q G M : ℝ} (hlam : 0 < lam) {w f : E d → ℝ}
    {p Y : Fin d → E d → ℝ} (hw : AEStronglyMeasurable w (om D))
    (hM : ∀ᵐ x ∂om D, |w x| ≤ M) (hp : ∀ i, MemLp (p i) 2 (om D))
    (hY : ∀ i, MemLp (Y i) 2 (om D)) (hf : MemLp f 2 (om D))
    (hs : ∀ᵐ x ∂om D, |f x| ≤ β ∧ ∃ α, lam ≤ α ∧ α ≤ Lam ∧ ∀ i, |Y i x - α * p i x| ≤ β)
    {Φ Φ1 Φ2 : ℝ → ℝ} (hΦ : LogLike Φ Φ1 Φ2 β Q) {η : E d → ℝ} {U : Set (E d)}
    (hη : ContDiff ℝ 1 η) (hU : MeasurableSet U) (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (h0 : ∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0)
    (hG : ∀ i x, |partialDeriv i η x| ≤ G) (hwU : ∀ᵐ x ∂om D, x ∈ U → 0 ≤ w x ∧ w x ≤ 1) :
    (∫ x, f x * (η x ^ 2 * Φ1 (w x)) ∂om D) -
        ∑ i, ∫ x, Y i x * (partialDeriv i (fun y => η y ^ 2) x * Φ1 (w x) +
          η x ^ 2 * (Φ2 (w x) * p i x)) ∂om D +
        lam / 4 * ∫ x, η x ^ 2 * ∑ i, (Φ1 (w x) * p i x) ^ 2 ∂om D ≤
      (d * (4 * Lam ^ 2 / lam + 1 + 1 / lam) + 1) * (G ^ 2 + Q) * (om D).real U := by
  have c1 : Continuous Φ1 := continuous_iff_continuousAt.mpr fun s => (hΦ.d2 s).continuousAt
  obtain ⟨C1, hC1⟩ := comp_bdd hM c1
  obtain ⟨C2, hC2⟩ := comp_bdd hM hΦ.c2
  have m1 : AEStronglyMeasurable (fun x => Φ1 (w x)) (om D) := c1.comp_aestronglyMeasurable hw
  have m2 : AEStronglyMeasurable (fun x => Φ2 (w x)) (om D) :=
    hΦ.c2.comp_aestronglyMeasurable hw
  have hη2 : ContDiff ℝ 1 fun y => η y ^ 2 := hη.pow 2
  have me : AEStronglyMeasurable (fun x => η x ^ 2) (om D) :=
    hη2.continuous.aestronglyMeasurable
  have be : ∀ᵐ x ∂om D, |η x ^ 2| ≤ 1 := .of_forall fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (h01 x).1 (h01 x).2
  have l1 : MemLp (fun x => Φ1 (w x)) 2 (om D) := MemLp.of_bound m1 C1 hC1
  have i1 : Integrable (fun x => f x * (η x ^ 2 * Φ1 (w x))) (om D) :=
    imul hf (memLp_mul_bdd me be l1)
  have i2 : ∀ i, Integrable (fun x => Y i x * (partialDeriv i (fun y => η y ^ 2) x * Φ1 (w x) +
      η x ^ 2 * (Φ2 (w x) * p i x))) (om D) := by
    intro i
    obtain ⟨C3, -, hC3⟩ := cont_bdd D (pd_cont hη2 i)
    exact imul (hY i) ((memLp_mul_bdd (pd_cont hη2 i).aestronglyMeasurable hC3 l1).add
      (memLp_mul_bdd me be (memLp_mul_bdd m2 hC2 (hp i))))
  have i3 : Integrable (fun x => η x ^ 2 * ∑ i, (Φ1 (w x) * p i x) ^ 2) (om D) :=
    (integrable_finsetSum _ fun i _ =>
      (memLp_mul_bdd m1 hC1 (hp i)).integrable_sq).bdd_mul me be
  have i4 : Integrable (fun x => f x * (η x ^ 2 * Φ1 (w x)) -
      ∑ i, Y i x * (partialDeriv i (fun y => η y ^ 2) x * Φ1 (w x) +
        η x ^ 2 * (Φ2 (w x) * p i x))) (om D) :=
    i1.sub (integrable_finsetSum _ fun i _ => i2 i)
  rw [← integral_finsetSum _ fun i _ => i2 i, ← integral_const_mul,
    ← integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i),
    ← integral_add i4 (i3.const_mul _)]
  refine (integral_mono_ae (i4.add (i3.const_mul _)) ((integrable_const _).indicator hU)
    ?_).trans_eq ((integral_indicator_const
      ((d * (4 * Lam ^ 2 / lam + 1 + 1 / lam) + 1) * (G ^ 2 + Q)) hU).trans (mul_comm _ _))
  filter_upwards [hs, hwU] with x ⟨h1, a, ha, haL, h2⟩ h3
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    have h := young_sum (g := fun i => partialDeriv i η x) hlam ha haL h2 (h01 x)
      (fun i => hG i x) (hΦ.sq _ (h3 hx)) (hΦ.q2 _ (h3 hx)) (hΦ.q1 _ (h3 hx)) h1
    simpa only [Pi.add_apply, Pi.sub_apply, pd_sq hη, Fintype.card_fin] using h
  · rw [indicator_of_notMem hx]
    simp [pd_sq hη, (h0 x hx).1]

end Cac1

/-- Caccioppoli's inequality for `Φ(w)`, where `Φ` behaves like a logarithm -/
private theorem cac1 (D : C2Domain d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ (Φ Φ1 Φ2 : ℝ → ℝ) (Q : ℝ), 0 ≤ Q → LogLike Φ Φ1 Φ2 β Q →
      ∀ (η : E d → ℝ) (G : ℝ) (U : Set (E d)), ContDiff ℝ 1 η → 0 ≤ G → MeasurableSet U →
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) →
        (∀ i x, |partialDeriv i η x| ≤ G) →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
        (∀ᵐ z ∂Qm D T, z.1 ∈ Ioo s t → z.2 ∈ U → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
        IntegrableOn (fun r => ∫ x, η x ^ 2 * ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2 ∂om D) (Ioc s t) ∧
        (∫ x, η x ^ 2 * Φ (w t x) ∂om D) +
            c * ∫ r in Ioc s t, ∫ x, η x ^ 2 * ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2 ∂om D ≤
          (∫ x, η x ^ 2 * Φ (w s x) ∂om D) + C * (G ^ 2 + Q) * (t - s) * (om D).real U := by
  have hL : 0 ≤ 4 * Lam ^ 2 / lam :=
    div_nonneg (mul_nonneg zero_le_four (pow_nonneg (hlam.le.trans hLam) 2)) hlam.le
  refine ⟨lam / 4, d * (4 * Lam ^ 2 / lam + 1 + 1 / lam) + 1, by positivity, by positivity, ?_⟩
  intro T w Dw Y f β hE _ Φ Φ1 Φ2 Q _ hΦ η G U hη _ hU h01 h0 hG s t hs hst ht hwU
  have hP := hE.par
  obtain ⟨M, hM⟩ := hE.bdd
  have hr : volume.restrict (Ioc s t) = (tm T).restrict (Ioo s t) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo hs ht)]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have c1 : Continuous Φ1 := continuous_iff_continuousAt.mpr fun a => (hΦ.d2 a).continuousAt
  have hJ : IntegrableOn (fun r => ∫ x, η x ^ 2 * ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2 ∂om D)
      (Ioc s t) := by
    obtain ⟨C1, hC1⟩ := Cac1.comp_bdd hM c1
    have h : Integrable (fun z : ℝ × E d => η z.2 ^ 2 *
        ∑ i, (Φ1 (w z.1 z.2) * Dw i z.1 z.2) ^ 2) (Qm D T) := by
      refine (integrable_finsetSum _ fun i _ => (memLp_mul_bdd
        (c1.comp_aestronglyMeasurable hP.hw.aestronglyMeasurable) hC1
        (hP.hDw i)).integrable_sq).bdd_mul (c := 1)
        ((hη.continuous.comp continuous_snd).pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (h01 _).1 (h01 _).2
    rw [IntegrableOn, hr]
    exact h.integral_prod_left.restrict
  refine ⟨hJ, ?_⟩
  obtain ⟨hC, -, -, hI⟩ := hP.chain_bdd hM hΦ.d1 hΦ.d2 hΦ.c2 (hη.pow 2) hs hst.le ht
  have key : ∀ᵐ r ∂volume.restrict (Ioc s t),
      CR D w Dw Y f (fun y => η y ^ 2) Φ1 Φ2 r +
        lam / 4 * ∫ x, η x ^ 2 * ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2 ∂om D ≤
      (d * (4 * Lam ^ 2 / lam + 1 + 1 / lam) + 1) * (G ^ 2 + Q) * (om D).real U := by
    rw [hr]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (slice_memLp hP.hw),
      ae_restrict_of_ae (ae_slice hM),
      ae_restrict_of_ae (ae_all_iff.mpr fun i => slice_memLp (hP.hDw i)),
      ae_restrict_of_ae (ae_all_iff.mpr fun i => slice_memLp (hP.hY i)),
      ae_restrict_of_ae (slice_memLp hP.hf), ae_restrict_of_ae (ae_slice hE.str),
      ae_restrict_of_ae (ae_slice hwU)] with r h1 h2 h3 h4 h5 h6 h7 h8
    exact Cac1.slice hlam h2.aestronglyMeasurable h3 h4 h5 h6 h7 hΦ hη hU h01 h0 hG
      (h8.mono fun x hx => hx h1)
  have h := integral_mono_ae (hC.add (hJ.const_mul (lam / 4))) (integrable_const _) key
  rw [integral_const, integral_add' hC (hJ.const_mul _), integral_const_mul, ← hI, smul_eq_mul,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hst.le] at h
  linear_combination h

end Reg

end

/-! ### Caccioppoli's inequality for truncations -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Cac3

/-- the derivative of a power of the positive part -/
private lemma hasDerivAt_pos_pow (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max y 0 ^ (n + 1)) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [max_eq_right h.le, zero_pow n.succ_ne_zero, mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with a ha
    simp [max_eq_right (mem_Iio.mp ha).le]
  · subst h
    rw [max_self, zero_pow n.succ_ne_zero, mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr (fun a ha => ?_) (by simp)
      have ha' : a ≤ 0 := ha
      simp [max_eq_right ha']
    · have h1 := (hasDerivAt_pow (n + 2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      simp only [Nat.add_one_sub_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero] at h1
      refine h1.congr (fun a ha => ?_) (by simp)
      have ha' : 0 ≤ a := ha
      simp [max_eq_left ha']
  · rw [max_eq_left h.le]
    refine (hasDerivAt_pow (n + 2) y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with a ha
    simp [max_eq_left (mem_Ioi.mp ha).le]

/-- the cube of the truncation has the expected first derivative -/
private lemma cube_d1 {Φ Φ1 : ℝ → ℝ} (h : ∀ s, HasDerivAt Φ (Φ1 s) s) (k s : ℝ) :
    HasDerivAt (fun a => max (Φ a - k) 0 ^ 3) (3 * max (Φ s - k) 0 ^ 2 * Φ1 s) s := by
  have h1 := (hasDerivAt_pos_pow 1 (Φ s - k)).comp s ((h s).sub_const k)
  norm_num at h1
  exact h1

/-- the second derivative of the cube of the truncation -/
private lemma cube_d2 {Φ Φ1 Φ2 : ℝ → ℝ} (h : ∀ s, HasDerivAt Φ (Φ1 s) s)
    (h' : ∀ s, HasDerivAt Φ1 (Φ2 s) s) (k s : ℝ) :
    HasDerivAt (fun a => 3 * max (Φ a - k) 0 ^ 2 * Φ1 a)
      (6 * max (Φ s - k) 0 * Φ1 s ^ 2 + 3 * max (Φ s - k) 0 ^ 2 * Φ2 s) s := by
  have h1 := (hasDerivAt_pos_pow 0 (Φ s - k)).comp s ((h s).sub_const k)
  norm_num at h1
  refine ((h1.const_mul 3).mul (h' s)).congr_deriv ?_
  simp only [comp_apply]
  ring

/-- Young's inequality for one component of the flux -/
private lemma young {lam Lam α β Q G η z p e a a' y : ℝ} (hlam : 0 < lam) (h1 : lam ≤ α)
    (h2 : α ≤ Lam)
    (hy : |y - α * p| ≤ β) (hη : 0 ≤ η) (hη' : η ≤ 1) (hz : 0 ≤ z) (he : |e| ≤ G)
    (hs : a ^ 2 ≤ a') (hq : β ^ 2 * a' ≤ Q) :
    -(y * (2 * (η * e) * (3 * z ^ 2 * a) + η ^ 2 * ((6 * z * a ^ 2 + 3 * z ^ 2 * a') * p))) ≤
      -(2 * lam) * (η ^ 2 * (z * (a * p) ^ 2)) +
        (9 * Lam ^ 2 / lam + 3 + 3 / lam) * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
  obtain ⟨b, rfl⟩ : ∃ b, y = α * p + b := ⟨y - α * p, by ring⟩
  have hb : b ^ 2 ≤ β ^ 2 := by
    rw [add_sub_cancel_left] at hy
    exact sq_le_sq' (neg_le_of_abs_le hy) (le_of_abs_le hy)
  have ha' : 0 ≤ a' := (sq_nonneg a).trans hs
  have heG : e ^ 2 ≤ G ^ 2 := sq_le_sq' (neg_le_of_abs_le he) (le_of_abs_le he)
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη hη'
  have hα : α ^ 2 ≤ Lam ^ 2 := pow_le_pow_left₀ (hlam.le.trans h1) h2 2
  have hQ : 0 ≤ Q := (mul_nonneg (sq_nonneg β) ha').trans hq
  have hba : b ^ 2 * a' ≤ Q := (mul_le_mul_of_nonneg_right hb ha').trans hq
  have hba2 : (b * a) ^ 2 ≤ Q := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg b)).trans hba
  have hli : 0 < 1 / lam := by positivity
  have hl1 : lam * (1 / lam) = 1 := by field_simp
  set l := 1 / lam with hl
  have T1 : -(α * p * (2 * (η * e) * (3 * z ^ 2 * a))) ≤
      lam * (η ^ 2 * (z * (a * p) ^ 2)) + 9 * Lam ^ 2 * l * G ^ 2 * z ^ 3 := by
    have e1 : lam * (η ^ 2 * (z * (a * p) ^ 2)) + 9 * α ^ 2 * l * e ^ 2 * z ^ 3 +
        α * p * (2 * (η * e) * (3 * z ^ 2 * a)) =
        z * l * (lam * (η * a * p) + 3 * α * e * z) ^ 2 + (1 - lam * l) *
          (lam * (η ^ 2 * (z * (a * p) ^ 2)) + α * p * (2 * (η * e) * (3 * z ^ 2 * a))) := by ring
    rw [hl1, sub_self, zero_mul, add_zero] at e1
    have e2 : 0 ≤ z * l * (lam * (η * a * p) + 3 * α * e * z) ^ 2 := by positivity
    have e3 : 9 * α ^ 2 * l * e ^ 2 * z ^ 3 ≤ 9 * Lam ^ 2 * l * G ^ 2 * z ^ 3 := by gcongr
    linarith
  have T2 : -(b * (2 * (η * e) * (3 * z ^ 2 * a))) ≤ 3 * z ^ 2 * (G ^ 2 + Q) := by
    have e1 : -(2 * (b * a) * (η * e)) ≤ G ^ 2 + Q := by
      have e2 : (η * e) ^ 2 ≤ G ^ 2 := by
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg e) hη2).trans heG
      nlinarith [sq_nonneg (b * a + η * e)]
    calc _ = 3 * z ^ 2 * -(2 * (b * a) * (η * e)) := by ring
      _ ≤ _ := by gcongr
  have T3 : -((α * p + b) * p) ≤ -(lam / 2) * p ^ 2 + b ^ 2 * l / 2 := by
    have e1 : lam / 2 * p ^ 2 + b ^ 2 * l / 2 + b * p =
        l / 2 * (lam * p + b) ^ 2 + (1 - lam * l) * (lam * p ^ 2 / 2 + b * p) := by ring
    rw [hl1, sub_self, zero_mul, add_zero] at e1
    have e2 : 0 ≤ l / 2 * (lam * p + b) ^ 2 := by positivity
    have e3 : lam * p ^ 2 ≤ α * p ^ 2 := by gcongr
    nlinarith
  have T4 : -((α * p + b) * (η ^ 2 * ((6 * z * a ^ 2 + 3 * z ^ 2 * a') * p))) ≤
      -(3 * lam) * (η ^ 2 * (z * (a * p) ^ 2)) + 3 * l * Q * (z ^ 2 + z) := by
    have hH : 0 ≤ η ^ 2 * (6 * z * a ^ 2 + 3 * z ^ 2 * a') := by positivity
    have e1 := mul_le_mul_of_nonneg_left T3 hH
    have e2 : 0 ≤ η ^ 2 * (3 * z ^ 2 * a') * (lam / 2 * p ^ 2) := by positivity
    have e3 : η ^ 2 * (6 * z * a ^ 2 + 3 * z ^ 2 * a') * (b ^ 2 * l / 2) ≤
        3 * l * Q * (z ^ 2 + z) := by
      calc _ = η ^ 2 * (l * (3 * z * (b * a) ^ 2 + 3 / 2 * z ^ 2 * (b ^ 2 * a'))) := by ring
        _ ≤ 1 * (l * (3 * z * Q + 3 * z ^ 2 * Q)) := by gcongr; norm_num
        _ = _ := by ring
    linarith
  have hGQ : 0 ≤ G ^ 2 + Q := by positivity
  have h9 : 9 * Lam ^ 2 * l * G ^ 2 * z ^ 3 ≤
      9 * Lam ^ 2 * l * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
    gcongr
    · linarith
    · nlinarith [sq_nonneg z]
  have h10 : 3 * z ^ 2 * (G ^ 2 + Q) ≤ 3 * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
    have : z ^ 2 ≤ z ^ 3 + z ^ 2 + z := by linarith [pow_nonneg hz 3]
    linarith [mul_le_mul_of_nonneg_left this hGQ]
  have h11 : 3 * l * Q * (z ^ 2 + z) ≤ 3 * l * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
    gcongr
    · linarith [sq_nonneg G]
    · linarith [pow_nonneg hz 3]
  have hC : (9 * Lam ^ 2 / lam + 3 + 3 / lam) * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) =
      9 * Lam ^ 2 * l * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) +
        3 * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) +
        3 * l * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
    rw [hl]; ring
  rw [hC]
  linarith

/-- the bound for the source term -/
private lemma source {β Q G η z a g : ℝ} (hg : |g| ≤ β) (hη : 0 ≤ η) (hη' : η ≤ 1) (hz : 0 ≤ z)
    (hq : β * |a| ≤ Q) :
    g * (η ^ 2 * (3 * z ^ 2 * a)) ≤ 3 * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
  have hga : g * a ≤ Q := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hg (abs_nonneg a)).trans hq
  have hQ : 0 ≤ Q := (mul_nonneg ((abs_nonneg g).trans hg) (abs_nonneg a)).trans hq
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη hη'
  calc _ = η ^ 2 * (3 * z ^ 2) * (g * a) := by ring
    _ ≤ η ^ 2 * (3 * z ^ 2) * Q := by gcongr
    _ ≤ 1 * (3 * z ^ 2) * Q := by gcongr
    _ = 3 * Q * z ^ 2 := by ring
    _ ≤ 3 * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
      gcongr
      · linarith [sq_nonneg G]
      · linarith [pow_nonneg hz 3]

/-- the pointwise inequality behind Caccioppoli's inequality -/
private lemma pointwise {lam Lam α β Q G η z a a' g : ℝ} {p e y : Fin d → ℝ} (hlam : 0 < lam)
    (h1 : lam ≤ α) (h2 : α ≤ Lam) (hy : ∀ i, |y i - α * p i| ≤ β) (hg : |g| ≤ β) (hη : 0 ≤ η)
    (hη' : η ≤ 1) (hz : 0 ≤ z) (he : ∀ i, |e i| ≤ G) (hs : a ^ 2 ≤ a') (hq : β ^ 2 * a' ≤ Q)
    (hq' : β * |a| ≤ Q) :
    g * (η ^ 2 * (3 * z ^ 2 * a)) - ∑ i, y i * (2 * (η * e i) * (3 * z ^ 2 * a) +
        η ^ 2 * ((6 * z * a ^ 2 + 3 * z ^ 2 * a') * p i)) ≤
      -(2 * lam) * (η ^ 2 * (z * ∑ i, (a * p i) ^ 2)) +
        (3 + d * (9 * Lam ^ 2 / lam + 3 + 3 / lam)) * (G ^ 2 + Q) * (z ^ 3 + z ^ 2 + z) := by
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    young hlam h1 h2 (hy i) hη hη' hz (he i) hs hq
  have h4 := source (G := G) hg hη hη' hz hq'
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

/-- a continuous function of a bounded function is bounded and measurable -/
private lemma comp_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ} {M : ℝ}
    (hw : AEStronglyMeasurable w μ) (hM : ∀ᵐ z ∂μ, |w z| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun z => g (w z)) μ ∧ ∃ C, ∀ᵐ z ∂μ, |g (w z)| ≤ C := by
  refine ⟨hg.comp_aestronglyMeasurable hw, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨C, hM.mono fun z hz => hC _ (abs_le.mp hz)⟩

/-- integrals over slices of an integrable function are integrable in time -/
private lemma slice_int {D : C2Domain d} {s t T : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) {F : ℝ × E d → ℝ}
    (hF : Integrable F (Qm D T)) :
    IntegrableOn (fun r => ∫ x, F (r, x) ∂om D) (Ioc s t) :=
  hF.integral_prod_left.mono_measure (Chain.ae_Ioc hs ht)

/-- integration in space of a pointwise inequality -/
private lemma slice_le {D : C2Domain d} {F1 A B : E d → ℝ} {F2 : Fin d → E d → ℝ} {U : Set (E d)}
    (hU : MeasurableSet U) {a b : ℝ} (h1 : Integrable F1 (om D))
    (h2 : ∀ i, Integrable (F2 i) (om D)) (hA : Integrable A (om D))
    (hB : Integrable (U.indicator B) (om D))
    (h : ∀ᵐ x ∂om D, F1 x - ∑ i, F2 i x ≤ -a * A x + b * U.indicator B x) :
    (∫ x, F1 x ∂om D) - ∑ i, ∫ x, F2 i x ∂om D ≤
      -a * ∫ x, A x ∂om D + b * ∫ x in U, B x ∂om D := by
  rw [← integral_indicator hU, ← integral_finsetSum _ fun i _ => h2 i,
    ← integral_sub h1 (integrable_finsetSum _ fun i _ => h2 i), ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hA.const_mul _) (hB.const_mul _)]
  exact integral_mono_ae (h1.sub (integrable_finsetSum _ fun i _ => h2 i))
    ((hA.const_mul _).add (hB.const_mul _)) h

/-- the partial derivatives of a square -/
private lemma pd_sq {η : E d → ℝ} (hη : ContDiff ℝ 1 η) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => η y ^ 2) x = 2 * (η x * partialDeriv i η x) := by
  have h := pd_mul hη hη i x
  simp only [← sq] at h
  rw [h]
  ring

/-- the space-time functions in Caccioppoli's inequality are integrable -/
private lemma integrable_terms {D : C2Domain d} {T M G k : ℝ} {w : ℝ → E d → ℝ}
    {Dw Y : Fin d → ℝ → E d → ℝ} {f : ℝ → E d → ℝ} (hP : Par D T w Dw Y f)
    (hM : ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M) {Φ Φ1 Φ2 : ℝ → ℝ} (c0 : Continuous Φ)
    (c1 : Continuous Φ1) (c2 : Continuous Φ2) {η : E d → ℝ} (hη : ContDiff ℝ 1 η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hG : ∀ i x, |partialDeriv i η x| ≤ G) {U : Set (E d)}
    (hU : MeasurableSet U) :
    Integrable (fun z : ℝ × E d => f z.1 z.2 * (η z.2 ^ 2 *
      (3 * max (Φ (w z.1 z.2) - k) 0 ^ 2 * Φ1 (w z.1 z.2)))) (Qm D T) ∧
    (∀ i, Integrable (fun z : ℝ × E d => Y i z.1 z.2 *
      (2 * (η z.2 * partialDeriv i η z.2) *
        (3 * max (Φ (w z.1 z.2) - k) 0 ^ 2 * Φ1 (w z.1 z.2)) +
        η z.2 ^ 2 * ((6 * max (Φ (w z.1 z.2) - k) 0 * Φ1 (w z.1 z.2) ^ 2 +
          3 * max (Φ (w z.1 z.2) - k) 0 ^ 2 * Φ2 (w z.1 z.2)) * Dw i z.1 z.2))) (Qm D T)) ∧
    Integrable (fun z : ℝ × E d => η z.2 ^ 2 * (max (Φ (w z.1 z.2) - k) 0 *
      ∑ i, (Φ1 (w z.1 z.2) * Dw i z.1 z.2) ^ 2)) (Qm D T) ∧
    Integrable (fun z : ℝ × E d => U.indicator (fun x => max (Φ (w z.1 x) - k) 0 ^ 3 +
      max (Φ (w z.1 x) - k) 0 ^ 2 + max (Φ (w z.1 x) - k) 0) z.2) (Qm D T) := by
  have hwm := hP.hw.aestronglyMeasurable
  have hc {g : ℝ → ℝ} (hg : Continuous g) := comp_bdd hwm hM hg
  have hη2 : AEStronglyMeasurable (fun z : ℝ × E d => η z.2 ^ 2) (Qm D T) :=
    ((hη.continuous.comp continuous_snd).pow 2).aestronglyMeasurable
  have hη3 : ∀ᵐ z ∂Qm D T, |η z.2 ^ 2| ≤ 1 := .of_forall fun z => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη1 _).1 (hη1 _).2
  obtain ⟨m1, K1, b1⟩ := hc (g := fun a => 3 * max (Φ a - k) 0 ^ 2 * Φ1 a) (by fun_prop)
  obtain ⟨m2, K2, b2⟩ := hc (g := fun a => 6 * max (Φ a - k) 0 * Φ1 a ^ 2 +
    3 * max (Φ a - k) 0 ^ 2 * Φ2 a) (by fun_prop)
  obtain ⟨m3, K3, b3⟩ := hc c1
  obtain ⟨m4, K4, b4⟩ := hc (g := fun a => max (Φ a - k) 0) (by fun_prop)
  obtain ⟨m5, K5, b5⟩ := hc (g := fun a => max (Φ a - k) 0 ^ 3 + max (Φ a - k) 0 ^ 2 +
    max (Φ a - k) 0) (by fun_prop)
  have l1 : MemLp (fun z : ℝ × E d =>
      3 * max (Φ (w z.1 z.2) - k) 0 ^ 2 * Φ1 (w z.1 z.2)) 2 (Qm D T) :=
    MemLp.of_bound m1 K1 b1
  refine ⟨imul hP.hf (memLp_mul_bdd hη2 hη3 l1), fun i => imul (hP.hY i) (.add ?_ ?_), ?_, ?_⟩
  · refine memLp_mul_bdd (C := 2 * G) ?_ (.of_forall fun z => ?_) l1
    · exact (continuous_const.mul ((hη.continuous.comp continuous_snd).mul
        ((pd_cont hη i).comp continuous_snd))).aestronglyMeasurable
    · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (hη1 z.2).1]
      have := mul_le_mul (hη1 z.2).2 (hG i z.2) (abs_nonneg _) zero_le_one
      linarith
  · exact memLp_mul_bdd hη2 hη3 (memLp_mul_bdd m2 b2 (hP.hDw i))
  · refine Integrable.bdd_mul (c := 1) ?_ hη2 hη3
    refine Integrable.bdd_mul (c := K4) ?_ m4 b4
    exact integrable_finsetSum _ fun i _ => (memLp_mul_bdd m3 b3 (hP.hDw i)).integrable_sq
  · exact (Integrable.of_bound m5 K5 b5).indicator (measurable_snd hU)

end Cac3

/-- Caccioppoli's inequality for the cube of the truncation `(Φ(w) - k)⁺` -/
private theorem cac3 (D : C2Domain d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ (Φ Φ1 Φ2 : ℝ → ℝ) (Q : ℝ), 0 ≤ Q → LogLike Φ Φ1 Φ2 β Q →
      ∀ (η : E d → ℝ) (G : ℝ) (U : Set (E d)), ContDiff ℝ 1 η → 0 ≤ G → MeasurableSet U →
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) →
        (∀ i x, |partialDeriv i η x| ≤ G) →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
        (∀ᵐ z ∂Qm D T, z.1 ∈ Ioo s t → z.2 ∈ U → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
        ∀ k : ℝ,
        IntegrableOn (fun r => ∫ x, η x ^ 2 * (max (Φ (w r x) - k) 0 *
          ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D) (Ioc s t) ∧
        IntegrableOn (fun r => ∫ x in U, (max (Φ (w r x) - k) 0 ^ 3 + max (Φ (w r x) - k) 0 ^ 2 +
          max (Φ (w r x) - k) 0) ∂om D) (Ioc s t) ∧
        (∫ x, η x ^ 2 * max (Φ (w t x) - k) 0 ^ 3 ∂om D) +
            c * ∫ r in Ioc s t, ∫ x, η x ^ 2 * (max (Φ (w r x) - k) 0 *
              ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D ≤
          (∫ x, η x ^ 2 * max (Φ (w s x) - k) 0 ^ 3 ∂om D) + C * (G ^ 2 + Q) *
            ∫ r in Ioc s t, ∫ x in U, (max (Φ (w r x) - k) 0 ^ 3 + max (Φ (w r x) - k) 0 ^ 2 +
              max (Φ (w r x) - k) 0) ∂om D := by
  refine ⟨2 * lam, 3 + d * (9 * Lam ^ 2 / lam + 3 + 3 / lam), by positivity, ?_, ?_⟩
  · have := hlam.trans_le hLam
    positivity
  intro T w Dw Y f β hE hβ Φ Φ1 Φ2 Q hQ hL η G U hη hG hU hη1 hη0 hηG s t hs hst ht hw k
  obtain ⟨M, hM⟩ := hE.bdd
  have c0 : Continuous Φ := continuous_iff_continuousAt.mpr fun a => (hL.d1 a).continuousAt
  have c1 : Continuous Φ1 := continuous_iff_continuousAt.mpr fun a => (hL.d2 a).continuousAt
  obtain ⟨i1, i2, i3, i4⟩ := Cac3.integrable_terms (k := k) hE.par hM c0 c1 hL.c2 hη hη1 hηG hU
  have j3 := Cac3.slice_int hs ht i3
  have j4 := Cac3.slice_int hs ht i4
  simp only [integral_indicator hU] at j4
  refine ⟨j3, j4, ?_⟩
  obtain ⟨q1, -, -, q4⟩ := hE.par.chain_bdd hM (Cac3.cube_d1 hL.d1 k)
    (Cac3.cube_d2 hL.d1 hL.d2 k) (by have := hL.c2; fun_prop) (hη.pow 2) hs hst.le ht
  have key : ∫ r in Ioc s t, CR D w Dw Y f (fun x => η x ^ 2)
      (fun a => 3 * max (Φ a - k) 0 ^ 2 * Φ1 a)
      (fun a => 6 * max (Φ a - k) 0 * Φ1 a ^ 2 + 3 * max (Φ a - k) 0 ^ 2 * Φ2 a) r ≤
      ∫ r in Ioc s t, (-(2 * lam) * (∫ x, η x ^ 2 * (max (Φ (w r x) - k) 0 *
          ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D) +
        (3 + d * (9 * Lam ^ 2 / lam + 3 + 3 / lam)) * (G ^ 2 + Q) *
          ∫ x in U, (max (Φ (w r x) - k) 0 ^ 3 + max (Φ (w r x) - k) 0 ^ 2 +
            max (Φ (w r x) - k) 0) ∂om D) := by
    refine integral_mono_ae q1 ((j3.const_mul _).add (j4.const_mul _)) ?_
    have hT : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Ioo s t := by
      rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := s) (b := t))]
      exact ae_restrict_mem measurableSet_Ioo
    have hle := ae_mono (Chain.ae_Ioc (T := T) hs ht)
    filter_upwards [hT, hle i1.prod_right_ae, hle (ae_all_iff.mpr fun i => (i2 i).prod_right_ae),
      hle i3.prod_right_ae, hle i4.prod_right_ae, hle (ae_slice hw), hle (ae_slice hE.str)]
      with r hr k1 k2 k3 k4 k5 k6
    simp only [CR, Cac3.pd_sq hη]
    refine Cac3.slice_le hU k1 k2 k3 k4 ?_
    filter_upwards [k5, k6] with x hx hy
    by_cases hxU : x ∈ U
    · have hx' : w r x ∈ Icc (0 : ℝ) 1 := hx hr hxU
      obtain ⟨hf, α, hα, hα', hY⟩ := hy
      rw [indicator_of_mem hxU]
      exact Cac3.pointwise hlam hα hα' hY hf (hη1 x).1 (hη1 x).2 (le_max_right _ _)
        (fun i => hηG i x) (hL.sq _ hx') (hL.q2 _ hx') (hL.q1 _ hx')
    · rw [indicator_of_notMem hxU]
      simp [(hη0 x hxU).1]
  rw [← q4, integral_add (j3.const_mul _) (j4.const_mul _), integral_const_mul,
    integral_const_mul] at key
  linarith

end Reg

end

/-! ### One step of De Giorgi's iteration -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace LS1

/-- the real power `y ^ (3 / 2)` vanishes for negative `y` -/
private lemma rpow_sq (y : ℝ) : (y ^ (3 / 2 : ℝ)) ^ 2 = max y 0 ^ 3 := by
  rcases le_or_gt 0 y with h | h
  · rw [max_eq_left h, ← Real.rpow_natCast, ← Real.rpow_mul h, ← Real.rpow_natCast]
    norm_num
  · rw [max_eq_right h.le, Real.rpow_def_of_neg h,
      show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]
    simp

/-- the derivative of `(Φ - k) ^ (3 / 2)` -/
private lemma hasDeriv_G {Φ Φ1 : ℝ → ℝ} (h : ∀ s, HasDerivAt Φ (Φ1 s) s) (k s : ℝ) :
    HasDerivAt (fun s => (Φ s - k) ^ (3 / 2 : ℝ)) (3 / 2 * √(Φ s - k) * Φ1 s) s := by
  have h1 := (Real.hasDerivAt_rpow_const (x := Φ s - k) (p := 3 / 2)
    (Or.inr (by norm_num))).comp s ((h s).sub_const k)
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
  exact h1

/-- bounded functions composed with continuous functions are integrable -/
private lemma int_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |u x| ≤ M) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable (fun x => g (u x)) μ := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (hg.comp_aestronglyMeasurable hu) K
    (hM.mono fun x hx => hK _ (abs_le.mp hx))

private lemma int_mul_comp (D : C2Domain d) {u : E d → ℝ} (hu : AEStronglyMeasurable u (om D))
    {M : ℝ}
    (hM : ∀ᵐ x ∂om D, |u x| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) {a : E d → ℝ}
    (ha : Continuous a) : Integrable (fun x => a x * g (u x)) (om D) := by
  obtain ⟨C, _, hC⟩ := cont_bdd D ha
  exact (int_comp hu hM hg).bdd_mul ha.aestronglyMeasurable hC

/-- integrability in time of the integral over a part of the domain -/
private lemma time_int {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ}
    (hw : AEStronglyMeasurable (uncurry w) (Qm D T)) {M : ℝ}
    (hM : ∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M) {g : ℝ → ℝ} (hg : Continuous g) {U : Set (E d)}
    (hU : MeasurableSet U) : Integrable (fun τ => ∫ x in U, g (w τ x) ∂om D) (tm T) := by
  have h1 : Integrable (fun z : ℝ × E d => g (w z.1 z.2)) (Qm D T) := int_comp hw hM hg
  have h2 := (h1.indicator (measurable_snd hU)).integral_prod_left
  refine h2.congr (ae_of_all _ fun τ => ?_)
  change _ = ∫ x in U, g (w τ x) ∂om D
  rw [← integral_indicator hU]
  rfl

/-- the truncation of `Φ`, cubed, is continuous -/
private lemma cont_cube {Φ Φ1 : ℝ → ℝ} (h : ∀ s, HasDerivAt Φ (Φ1 s) s) (k : ℝ) (m : ℕ) :
    Continuous fun s => max (Φ s - k) 0 ^ m := by
  have : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  fun_prop

private lemma grad_sq (p v e s P D' : ℝ) : (p * v + e * (3 / 2 * s * P * D')) ^ 2 ≤
    2 * (p ^ 2 * v ^ 2) + 9 / 2 * (e ^ 2 * (s ^ 2 * (P * D') ^ 2)) := by
  nlinarith [sq_nonneg (p * v - e * (3 / 2 * s * P * D'))]

/-- the gain of integrability on one time slice -/
private lemma slice (D : C2Domain d) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF : ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d), MeasurableSet S →
      (∀ᵐ x ∂om D, x ∉ S → u x = 0) →
      ∫ x, u x ^ 2 ∂om D ≤ CF * (om D).real S ^ (2 / (d : ℝ)) *
        ((∫ x, u x ^ 2 ∂om D) + ∑ i, ∫ x, Du i x ^ 2 ∂om D))
    {u : E d → ℝ} {Du : Fin d → E d → ℝ} (h : H1 D u Du) {M : ℝ} (hM : ∀ᵐ x ∂om D, |u x| ≤ M)
    {Φ Φ1 Φ2 : ℝ → ℝ} {β Q : ℝ} (hΦ : LogLike Φ Φ1 Φ2 β Q) {x₀ : E d} {ρ' ρ₁ ρ : ℝ}
    (h2 : ρ₁ < ρ) {η₁ η : E d → ℝ} (cη₁ : Continuous η₁)
    (hη₁ : ∀ x ∈ ball x₀ ρ₁, η₁ x = 1) (cη : ContDiff ℝ 1 η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη1 : ∀ x ∈ ball x₀ ρ', η x = 1)
    (hη0 : ∀ x, x ∉ ball x₀ ρ₁ → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) {G : ℝ}
    (hG : ∀ i x, |partialDeriv i η x| ≤ G) {k k₁ k' En : ℝ} (hk : k ≤ k') (hk₁ : k₁ < k')
    (hE : ∫ x, η₁ x ^ 2 * max (Φ (u x) - k₁) 0 ^ 3 ∂om D ≤ En) :
    ∫ x in ball x₀ ρ', max (Φ (u x) - k') 0 ^ 3 ∂om D ≤
      CF * (((k' - k₁) ^ 3)⁻¹ * En) ^ (2 / (d : ℝ)) *
        ((1 + 2 * d * G ^ 2) * (∫ x in ball x₀ ρ, max (Φ (u x) - k) 0 ^ 3 ∂om D) +
          9 / 2 * ∫ x, η x ^ 2 * (max (Φ (u x) - k') 0 *
            ∑ i, (Φ1 (u x) * Du i x) ^ 2) ∂om D) := by
  have hu := h.mem.aestronglyMeasurable
  have hδ : 0 < (k' - k₁) ^ 3 := pow_pos (sub_pos.mpr hk₁) 3
  have cΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun s => (hΦ.d1 s).continuousAt
  have cΦ1 : Continuous Φ1 := continuous_iff_continuousAt.mpr fun s => (hΦ.d2 s).continuousAt
  have hv0 := h1_comp_bdd h (hasDeriv_G hΦ.d1 k') (by fun_prop) hM
  have hv := hv0.mul_C1 cη
  set A : Set (E d) := {x | (k' - k₁) ^ 3 ≤ η₁ x ^ 2 * max (Φ (u x) - k₁) 0 ^ 3} with hA
  have hSm : (om D).real (toMeasurable (om D) A) ≤ ((k' - k₁) ^ 3)⁻¹ * En := by
    have i1 : Integrable (fun x => η₁ x ^ 2 * max (Φ (u x) - k₁) 0 ^ 3) (om D) :=
      int_mul_comp D hu hM (cont_cube hΦ.d1 k₁ 3) (cη₁.pow 2)
    have h3 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => by positivity) i1 ((k' - k₁) ^ 3)
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def, ← div_eq_inv_mul, le_div_iff₀ hδ,
      mul_comm]
    exact h3.trans hE
  have hS0 : ∀ᵐ x ∂om D, x ∉ toMeasurable (om D) A →
      η x * (Φ (u x) - k') ^ (3 / 2 : ℝ) = 0 := by
    refine ae_of_all _ fun x hx => ?_
    by_cases hb : x ∈ ball x₀ ρ₁
    · have h3 : x ∉ A := fun h4 => hx (subset_toMeasurable _ _ h4)
      have h5 : Φ (u x) ≤ k' := by
        by_contra! h6
        refine h3 ?_
        change (k' - k₁) ^ 3 ≤ η₁ x ^ 2 * max (Φ (u x) - k₁) 0 ^ 3
        rw [hη₁ x hb, one_pow, one_mul]
        exact pow_le_pow_left₀ (sub_pos.mpr hk₁).le ((by linarith : k' - k₁ ≤ Φ (u x) - k₁).trans
          (le_max_left _ _)) 3
      have h6 := rpow_sq (Φ (u x) - k')
      rw [max_eq_right (by linarith)] at h6
      have h7 : (Φ (u x) - k') ^ (3 / 2 : ℝ) = 0 := by simpa using h6
      rw [h7, mul_zero]
    · rw [(hη0 x hb).1, zero_mul]
  have hfk := hF _ _ hv _ (measurableSet_toMeasurable _ _) hS0
  have iZ : Integrable (fun x => max (Φ (u x) - k) 0 ^ 3) (om D) :=
    int_comp hu hM (cont_cube hΦ.d1 k 3)
  have iV : Integrable (fun x => (η x * (Φ (u x) - k') ^ (3 / 2 : ℝ)) ^ 2) (om D) :=
    hv.mem.integrable_sq
  have eV (x : E d) : (η x * (Φ (u x) - k') ^ (3 / 2 : ℝ)) ^ 2 =
      η x ^ 2 * max (Φ (u x) - k') 0 ^ 3 := by rw [mul_pow, rpow_sq]
  have hzz (x : E d) : max (Φ (u x) - k') 0 ^ 3 ≤ max (Φ (u x) - k) 0 ^ 3 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 3
  have hbb : ball x₀ ρ₁ ⊆ ball x₀ ρ := ball_subset_ball h2.le
  have l1 : ∫ x in ball x₀ ρ', max (Φ (u x) - k') 0 ^ 3 ∂om D ≤
      ∫ x, (η x * (Φ (u x) - k') ^ (3 / 2 : ℝ)) ^ 2 ∂om D := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg
      (fun y _ => by positivity) x) iV (ae_of_all _ fun x => ?_)
    by_cases hb : x ∈ ball x₀ ρ'
    · simp only [indicator_of_mem hb, hη1 x hb, one_mul, rpow_sq, le_refl]
    · simp only [indicator_of_notMem hb]
      positivity
  have l2 : ∫ x, (η x * (Φ (u x) - k') ^ (3 / 2 : ℝ)) ^ 2 ∂om D ≤
      ∫ x in ball x₀ ρ, max (Φ (u x) - k) 0 ^ 3 ∂om D := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono iV (iZ.indicator measurableSet_ball) fun x => ?_
    by_cases hb : x ∈ ball x₀ ρ
    · simp only [indicator_of_mem hb, eV]
      calc _ ≤ 1 * max (Φ (u x) - k') 0 ^ 3 := by
            gcongr
            exact pow_le_one₀ (hη01 x).1 (hη01 x).2
        _ ≤ _ := by rw [one_mul]; exact hzz x
    · simp only [indicator_of_notMem hb, (hη0 x fun h => hb (hbb h)).1]
      norm_num
  have iD (i : Fin d) : Integrable (fun x => η x ^ 2 * (max (Φ (u x) - k') 0 *
      (Φ1 (u x) * Du i x) ^ 2)) (om D) := by
    have h3 := ((hv0.memD i).integrable_sq).const_mul (4 / 9)
    obtain ⟨C, _, hC⟩ := cont_bdd D (cη.continuous.pow 2)
    refine (h3.bdd_mul (cη.continuous.pow 2).aestronglyMeasurable hC).congr
      (ae_of_all _ fun x => ?_)
    have h4 : √(Φ (u x) - k') ^ 2 = max (Φ (u x) - k') 0 := Real.sq_sqrt'
    simp only [← h4, Pi.pow_apply]
    ring
  have l3 (i : Fin d) : ∫ x, (partialDeriv i η x * (Φ (u x) - k') ^ (3 / 2 : ℝ) +
      η x * (3 / 2 * √(Φ (u x) - k') * Φ1 (u x) * Du i x)) ^ 2 ∂om D ≤
      2 * G ^ 2 * (∫ x in ball x₀ ρ, max (Φ (u x) - k) 0 ^ 3 ∂om D) +
        9 / 2 * ∫ x, η x ^ 2 * (max (Φ (u x) - k') 0 * (Φ1 (u x) * Du i x) ^ 2) ∂om D := by
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((iZ.indicator measurableSet_ball).const_mul _) ((iD i).const_mul _)]
    refine integral_mono (hv.memD i).integrable_sq
      (((iZ.indicator measurableSet_ball).const_mul _).add ((iD i).const_mul _)) fun x => ?_
    refine (grad_sq _ _ _ _ _ _).trans ?_
    rw [rpow_sq, Real.sq_sqrt']
    refine add_le_add_left ?_ _
    by_cases hb : x ∈ ball x₀ ρ
    · simp only [indicator_of_mem hb]
      rw [mul_assoc]
      have h3 : partialDeriv i η x ^ 2 ≤ G ^ 2 := sq_le_sq' (abs_le.mp (hG i x)).1
        (abs_le.mp (hG i x)).2
      exact mul_le_mul_of_nonneg_left (mul_le_mul h3 (hzz x) (by positivity) (by positivity))
        (by norm_num)
    · simp only [indicator_of_notMem hb, (hη0 x fun h => hb (hbb h)).2 i]
      norm_num
  have l4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => l3 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← integral_finsetSum _ fun i _ => iD i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at l4
  simp only [Finset.mul_sum] at l4 ⊢
  refine l1.trans (hfk.trans ?_)
  have h7 : (om D).real (toMeasurable (om D) A) ^ (2 / (d : ℝ)) ≤
      (((k' - k₁) ^ 3)⁻¹ * En) ^ (2 / (d : ℝ)) :=
    Real.rpow_le_rpow measureReal_nonneg hSm (by positivity)
  have hEn : 0 ≤ En := (integral_nonneg fun x => by positivity).trans hE
  refine mul_le_mul (mul_le_mul_of_nonneg_left h7 hCF) ?_ (by positivity) (by positivity)
  linarith

/-- lower powers of the truncation at `κ` are controlled by the cube of the truncation at `k` -/
private lemma cube_sum {y k κ n : ℝ} (hn : 1 ≤ n) (h : 1 ≤ 2 * n * (κ - k)) :
    max (y - κ) 0 ^ 3 + max (y - κ) 0 ^ 2 + max (y - κ) 0 ≤ 7 * n ^ 2 * max (y - k) 0 ^ 3 := by
  rcases le_or_gt y κ with h1 | h1
  · rw [max_eq_right (sub_nonpos.mpr h1)]
    have : 0 ≤ max (y - k) 0 := le_max_right _ _
    norm_num
    positivity
  · have h2 : 0 < κ - k := by
      by_contra! h3
      nlinarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    have h3 : y - κ ≤ y - k := by linarith
    have h4 : 1 ≤ 2 * n * (y - k) := h.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h0 : 0 < y - k := by linarith
    have h5 : 0 ≤ y - κ := by linarith
    generalize y - k = z at *
    generalize y - κ = m at *
    have e1 : m ^ 3 ≤ z ^ 3 := by gcongr
    have e2 : m ^ 2 ≤ z ^ 2 := by gcongr
    have e3 : z ^ 2 * 1 ≤ z ^ 2 * (2 * n * z) := by gcongr
    have e4 : z * 1 ^ 2 ≤ z * (2 * n * z) ^ 2 := by gcongr
    have e5 : 1 * z ^ 3 ≤ n ^ 2 * z ^ 3 := by
      gcongr
      exact one_le_pow₀ hn
    have e6 : n * z ^ 3 ≤ n ^ 2 * z ^ 3 := by
      gcongr
      nlinarith
    nlinarith

private lemma real_en {n q Y₀ C₃ Cc G Zs J : ℝ} (hn : 1 ≤ n) (hq : 0 < q) (hY : 0 ≤ Y₀)
    (hC : 0 ≤ C₃)
    (hG : G ^ 2 = 4 * Cc ^ 2 * n ^ 2 * q) (hZ : Zs ≤ 2 * n * (q * Y₀)) (hJ : J ≤ 7 * n ^ 2 * Y₀) :
    Zs + C₃ * (G ^ 2 + q) * J ≤ (2 + 7 * C₃ * (4 * Cc ^ 2 + 1)) * n ^ 4 * (q * Y₀) := by
  have h1 : C₃ * (G ^ 2 + q) * J ≤ C₃ * (G ^ 2 + q) * (7 * n ^ 2 * Y₀) := by gcongr
  have h2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h3 : n * (q * Y₀) ≤ n ^ 4 * (q * Y₀) := by
    gcongr
    exact le_self_pow₀ hn (by norm_num)
  have h4 : C₃ * (q * Y₀) * (n ^ 2 * 1) ≤ C₃ * (q * Y₀) * (n ^ 2 * n ^ 2) := by gcongr
  rw [hG] at h1 ⊢
  linarith

private lemma real_fin {n q Y₀ Cc G CA c IZ IB e : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hY : 0 ≤ Y₀)
    (he : 0 ≤ e) (hc : 0 < c) (hG : G ^ 2 = 4 * Cc ^ 2 * n ^ 2 * q) (hZ : IZ ≤ Y₀)
    (hB : c * IB ≤ CA * n ^ 4 * (q * Y₀)) :
    (1 + 2 * e * G ^ 2) * IZ + 9 / 2 * IB ≤
      (1 + 8 * e * Cc ^ 2 + 9 / 2 * (CA / c)) * n ^ 4 * (q * Y₀) := by
  have h0 : IB ≤ CA / c * n ^ 4 * (q * Y₀) := by
    rw [show CA / c * n ^ 4 * (q * Y₀) = CA * n ^ 4 * (q * Y₀) / c by ring, le_div_iff₀ hc]
    linarith
  have h1 : (1 + 2 * e * G ^ 2) * IZ ≤ (1 + 2 * e * G ^ 2) * Y₀ := by gcongr
  have h2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h3 : 1 * 1 * Y₀ ≤ n ^ 4 * q * Y₀ := by
    gcongr
    exact one_le_pow₀ hn
  have h4 : e * Cc ^ 2 * (q * Y₀) * (n ^ 2 * 1) ≤ e * Cc ^ 2 * (q * Y₀) * (n ^ 2 * n ^ 2) := by
    gcongr
  rw [hG] at h1 ⊢
  linarith

private lemma real_pow {n W CA δ R p : ℝ} (hn : 1 ≤ n) (hCA : 0 ≤ CA) (hR : 0 ≤ R)
    (hW : W = (δ ^ 3)⁻¹ * R) (hδ : 0 < δ) (hp : p ≤ 2) :
    (((δ / 2) ^ 3)⁻¹ * (CA * n ^ 4 * R)) ^ p ≤ (8 * CA) ^ p * n ^ 8 * W ^ p := by
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have e1 : ((δ / 2) ^ 3)⁻¹ * (CA * n ^ 4 * R) = 8 * CA * n ^ 4 * W := by
    rw [hW]
    field_simp
    ring
  rw [e1, Real.mul_rpow (by positivity) hW0, Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  calc (n ^ 4) ^ p ≤ (n ^ 4) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hn) hp
    _ = n ^ 8 := by
        rw [Real.rpow_ofNat]
        ring

/-- a good time at which a nonnegative function is at most its average -/
private lemma good_time {Z : ℝ → ℝ} {a b : ℝ} (hab : a < b) (iZ : IntegrableOn Z (Ioc a b))
    {p : ℝ → Prop}
    (hp : ∀ᵐ τ ∂volume.restrict (Ioc a b), p τ) {Y₀ : ℝ} (h : ∫ τ in Ioc a b, Z τ ≤ Y₀) :
    ∃ s ∈ Ioo a b, p s ∧ Z s ≤ (b - a)⁻¹ * Y₀ := by
  have e := Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := a) (b := b))
  rw [IntegrableOn, ← e] at iZ
  rw [← e] at hp h
  have h0 : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨s, hs, hs'⟩ := exists_notMem_null_le_average h0 iZ
    (ae_iff.mp ((ae_restrict_mem measurableSet_Ioo).and hp))
  rw [setAverage_eq, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at hs'
  have h1 := not_not.mp hs
  exact ⟨s, h1.1, h1.2, hs'.trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (by linarith)))⟩

end LS1

open LS1 in
/-- one step of De Giorgi's iteration, from the level `k` on the cylinder `(a, t₂) × B(x₀, ρ)` to
the level `k'` on the cylinder `(a', t₂) × B(x₀, ρ')` -/
private theorem ls_step (D : C2Domain d) (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ (x₀ : E d) (r t₂ a a' ρ ρ' k k' n : ℝ), 0 < r → r ≤ 1 → 0 ≤ a → a < a' → a' < t₂ →
      t₂ ≤ T → 0 < ρ' → ρ' < ρ → 0 ≤ k → k < k' → 1 ≤ n → r ≤ n * (ρ - ρ') →
      r ^ 2 ≤ n * (a' - a) → 1 ≤ n * (k' - k) →
      ∀ Φ Φ1 Φ2 : ℝ → ℝ, LogLike Φ Φ1 Φ2 β (r ^ 2)⁻¹ →
      (∀ᵐ z ∂Qm D T, z ∈ Cy a t₂ x₀ ρ → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
      ∀ Y₀ : ℝ, ∫ τ in Ioc a t₂, ∫ x in ball x₀ ρ, max (Φ (w τ x) - k) 0 ^ 3 ∂om D ≤ Y₀ →
        ∫ τ in Ioc a' t₂, ∫ x in ball x₀ ρ', max (Φ (w τ x) - k') 0 ^ 3 ∂om D ≤
          C * n ^ 12 * (((k' - k) ^ 3)⁻¹ * ((r ^ 2)⁻¹ * Y₀)) ^ (2 / (d : ℝ)) *
            ((r ^ 2)⁻¹ * Y₀) := by
  obtain ⟨c, C₃, hc, hC₃, H3⟩ := cac3 D hlam hLam
  obtain ⟨Cc, hCc, Hc⟩ := cutoff d
  obtain ⟨CF, hCF, HF⟩ := faber_krahn D hd
  obtain ⟨CA, hCA⟩ : ∃ CA, CA = 2 + 7 * C₃ * (4 * Cc ^ 2 + 1) := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  refine ⟨CF * (8 * CA) ^ (2 / (d : ℝ)) * (1 + 8 * d * Cc ^ 2 + 9 / 2 * (CA / c)),
    by positivity, ?_⟩
  intro T w Dw Y f β hE hβ x₀ r t₂ a a' ρ ρ' k k' n hr hr1 ha haa' ha't ht hρ' hρ hk hkk' hn hrn
    htn hkn Φ Φ1 Φ2 hΦ h01 Y₀ hY
  obtain ⟨M, hM⟩ := hE.bdd
  have hwm := hE.par.hw.aestronglyMeasurable
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun τ => ∫ x in ball x₀ ρ, max (Φ (w τ x) - k) 0 ^ 3 ∂om D :=
    ⟨_, rfl⟩
  have hZ0 (τ : ℝ) : 0 ≤ Z τ := by
    rw [hZ]
    exact integral_nonneg fun x => by positivity
  have iZT : Integrable Z (tm T) := by
    rw [hZ]
    exact time_int hwm hM (cont_cube hΦ.d1 k 3) measurableSet_ball
  have iZ {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : IntegrableOn Z (Ioc s t) :=
    iZT.mono_measure (Chain.ae_Ioc hs ht)
  have hYZ : ∫ τ in Ioc a t₂, Z τ ≤ Y₀ := by rw [hZ]; exact hY
  have hZsub {s t : ℝ} (hs : a ≤ s) (ht' : t ≤ t₂) : ∫ τ in Ioc s t, Z τ ≤ Y₀ :=
    (setIntegral_mono_set (iZ ha ht) (ae_of_all _ hZ0)
      (ae_of_all _ fun _ h => Ioc_subset_Ioc hs ht' h)).trans hYZ
  have hY0 : 0 ≤ Y₀ := (integral_nonneg hZ0).trans hYZ
  have good : ∀ᵐ τ ∂tm T, H1 D (w τ) (fun i => Dw i τ) ∧ ∀ᵐ x ∂om D, |w τ x| ≤ M :=
    hE.par.h1.and (ae_slice hM)
  have hq1 : 1 ≤ (r ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hr.le hr1)
  obtain ⟨s, hs, hsg, hsZ⟩ := good_time (a := a) (b := (a + a') / 2) (by linarith)
    (iZ ha (by linarith)) (ae_mono (Chain.ae_Ioc ha (by linarith)) good)
    (hZsub le_rfl (by linarith))
  have hsZ' : Z s ≤ 2 * n * ((r ^ 2)⁻¹ * Y₀) := by
    refine hsZ.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hY0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by linarith)]
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = Cc * (2 * n / r) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hG2 : G ^ 2 = 4 * Cc ^ 2 * n ^ 2 * (r ^ 2)⁻¹ := by
    rw [hG]
    field_simp
    norm_num
  have hGc {ρ₁ ρ₂ : ℝ} (h : ρ₂ - ρ₁ = (ρ - ρ') / 2) : Cc / (ρ₂ - ρ₁) ≤ G := by
    rw [hG, h, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hCc
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    linarith
  -- the energy inequality from the time `s` on
  have key (η : E d → ℝ) (κ t : ℝ) (cη : ContDiff ℝ 1 η) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
      (hη0 : ∀ x, x ∉ ball x₀ ρ → η x = 0 ∧ ∀ i, partialDeriv i η x = 0)
      (hηG : ∀ i x, |partialDeriv i η x| ≤ G) (hκ : (k + k') / 2 ≤ κ) (hst : s < t)
      (htt : t ≤ t₂) : IntegrableOn (fun r => ∫ x, η x ^ 2 * (max (Φ (w r x) - κ) 0 *
          ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D) (Ioc s t) ∧
      (∫ x, η x ^ 2 * max (Φ (w t x) - κ) 0 ^ 3 ∂om D) +
        c * ∫ r in Ioc s t, ∫ x, η x ^ 2 * (max (Φ (w r x) - κ) 0 *
          ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D ≤ CA * n ^ 4 * ((r ^ 2)⁻¹ * Y₀) := by
    have hs0 : 0 ≤ s := ha.trans hs.1.le
    obtain ⟨i1, i2, h⟩ := H3 T w Dw Y f β hE hβ Φ Φ1 Φ2 (r ^ 2)⁻¹ (by positivity) hΦ η G
      (ball x₀ ρ) cη hG0 measurableSet_ball hη hη0 hηG s t hs0 hst (htt.trans ht)
      (h01.mono fun z hz h1 h2 => hz ⟨⟨hs.1.trans h1.1, h1.2.trans_le htt⟩, h2⟩) κ
    refine ⟨i1, h.trans ?_⟩
    have b1 : ∫ x, η x ^ 2 * max (Φ (w s x) - κ) 0 ^ 3 ∂om D ≤ Z s := by
      simp only [hZ]
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
        ((int_comp hsg.1.mem.aestronglyMeasurable hsg.2 (cont_cube hΦ.d1 k 3)).indicator
          measurableSet_ball) (ae_of_all _ fun x => ?_)
      by_cases hb : x ∈ ball x₀ ρ
      · simp only [indicator_of_mem hb]
        calc _ ≤ 1 * max (Φ (w s x) - k) 0 ^ 3 := by
              gcongr
              · exact pow_le_one₀ (hη x).1 (hη x).2
              · linarith
          _ = _ := one_mul _
      · simp only [indicator_of_notMem hb, (hη0 x hb).1]
        norm_num
    have b2 : ∫ τ in Ioc s t, ∫ x in ball x₀ ρ, (max (Φ (w τ x) - κ) 0 ^ 3 +
        max (Φ (w τ x) - κ) 0 ^ 2 + max (Φ (w τ x) - κ) 0) ∂om D ≤ 7 * n ^ 2 * Y₀ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hZsub hs.1.le htt) (by positivity))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun τ => integral_nonneg fun x => by positivity)
        ((iZ hs0 (htt.trans ht)).const_mul _) ?_
      filter_upwards [ae_mono (Chain.ae_Ioc hs0 (htt.trans ht)) good] with τ hτ
      simp only [hZ]
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
        ((int_comp hτ.1.mem.aestronglyMeasurable hτ.2
          (cont_cube hΦ.d1 k 3)).integrableOn.const_mul _) (ae_of_all _ fun x => ?_)
      refine cube_sum hn (hkn.trans ?_)
      nlinarith
    rw [hCA]
    exact real_en hn (by positivity) hY0 hC₃ hG2 (b1.trans hsZ') b2 |>.trans' (by gcongr)
  obtain ⟨η₁, cη₁, hη₁, hη₁1, hη₁0, hη₁G⟩ := Hc x₀ ((ρ + ρ') / 2) ρ (by linarith) (by linarith)
  obtain ⟨η, cη, hη, hη1, hη0, hηG⟩ := Hc x₀ ρ' ((ρ + ρ') / 2) hρ' (by linarith)
  have hbb : ball x₀ ((ρ + ρ') / 2) ⊆ ball x₀ ρ := ball_subset_ball (by linarith)
  have K1 := fun t => key η₁ ((k + k') / 2) t cη₁ hη₁ hη₁0
    (fun i x => (hη₁G i x).trans (hGc (by ring))) le_rfl
  obtain ⟨iB, K2⟩ := key η k' t₂ cη hη (fun x hx => hη0 x fun h => hx (hbb h))
    (fun i x => (hηG i x).trans (hGc (by ring))) (by linarith) (by linarith [hs.2]) le_rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun r => ∫ x, η x ^ 2 * (max (Φ (w r x) - k') 0 *
    ∑ i, (Φ1 (w r x) * Dw i r x) ^ 2) ∂om D := ⟨_, rfl⟩
  rw [← hB] at iB K2
  have hB0 (τ : ℝ) : 0 ≤ B τ := by
    rw [hB]
    exact integral_nonneg fun x => by positivity
  have hsa : s < a' := by linarith [hs.2]
  have iB' : IntegrableOn B (Ioc a' t₂) := iB.mono_set (Ioc_subset_Ioc_left hsa.le)
  have hB2 : c * ∫ τ in Ioc a' t₂, B τ ≤ CA * n ^ 4 * ((r ^ 2)⁻¹ * Y₀) := by
    have h1 : ∫ τ in Ioc a' t₂, B τ ≤ ∫ τ in Ioc s t₂, B τ :=
      setIntegral_mono_set iB (ae_of_all _ hB0)
        (ae_of_all _ fun _ h => Ioc_subset_Ioc_left hsa.le h)
    have h2 : 0 ≤ ∫ x, η x ^ 2 * max (Φ (w t₂ x) - k') 0 ^ 3 ∂om D :=
      integral_nonneg fun x => by positivity
    nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = (((k' - (k + k') / 2) ^ 3)⁻¹ * (CA * n ^ 4 * ((r ^ 2)⁻¹ * Y₀))) ^
    (2 / (d : ℝ)) := ⟨_, rfl⟩
  have hδ : k' - (k + k') / 2 = (k' - k) / 2 := by ring
  have hP0 : 0 ≤ P := by
    rw [hP, hδ]
    have : 0 < k' - k := by linarith
    positivity
  have ha0 : 0 ≤ a' := by linarith
  have main : ∫ τ in Ioc a' t₂, ∫ x in ball x₀ ρ', max (Φ (w τ x) - k') 0 ^ 3 ∂om D ≤
      ∫ τ in Ioc a' t₂, CF * P * ((1 + 2 * d * G ^ 2) * Z τ + 9 / 2 * B τ) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun τ => integral_nonneg fun x => by positivity)
      ((((iZ ha0 ht).const_mul _).add (iB'.const_mul _)).const_mul _) ?_
    filter_upwards [ae_mono (Chain.ae_Ioc ha0 ht) good, ae_restrict_mem measurableSet_Ioc]
      with τ hτ hτ'
    have h1 : ∫ x, η₁ x ^ 2 * max (Φ (w τ x) - (k + k') / 2) 0 ^ 3 ∂om D ≤
        CA * n ^ 4 * ((r ^ 2)⁻¹ * Y₀) := by
      refine le_trans (le_add_of_nonneg_right (mul_nonneg hc.le ?_))
        (K1 τ (hsa.trans hτ'.1) hτ'.2).2
      exact integral_nonneg fun r => integral_nonneg fun x => by positivity
    rw [hP, hZ, hB]
    exact slice D hCF HF hτ.1 hτ.2 hΦ (by linarith) cη₁.continuous hη₁1 cη hη hη1 hη0
      (fun i x => (hηG i x).trans (hGc (by ring))) hkk'.le (by linarith) h1
  rw [integral_const_mul, integral_add ((iZ ha0 ht).const_mul _) (iB'.const_mul _),
    integral_const_mul, integral_const_mul] at main
  have f1 := real_fin (e := d) hn hq1 hY0 (by positivity) hc hG2 (hZsub haa'.le le_rfl) hB2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have f2 : P ≤ (8 * CA) ^ (2 / (d : ℝ)) * n ^ 8 *
      (((k' - k) ^ 3)⁻¹ * ((r ^ 2)⁻¹ * Y₀)) ^ (2 / (d : ℝ)) := by
    rw [hP, hδ]
    exact real_pow hn hCA0 (by positivity) rfl (by linarith)
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  refine main.trans ((mul_le_mul_of_nonneg_left f1 (by positivity)).trans ?_)
  have f3 := mul_le_mul_of_nonneg_left f2 (show 0 ≤ CF * ((1 + 8 * d * Cc ^ 2 + 9 / 2 * (CA / c)) *
    n ^ 4 * ((r ^ 2)⁻¹ * Y₀)) by positivity)
  refine le_trans (le_of_eq (by ring)) (f3.trans (le_of_eq (by ring)))

end Reg

end

/-! ### The local bound -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace LS

/-- fast geometric convergence: a superlinear recursion with a small start decays -/
private theorem fast_geom {A b α : ℝ} (hA : 0 ≤ A) (hb : 1 < b) (hα : 0 < α) :
    ∃ c₁ q : ℝ, 0 < c₁ ∧ 0 < q ∧ q < 1 ∧ ∀ y : ℕ → ℝ, (∀ n, 0 ≤ y n) → y 0 ≤ c₁ →
      (∀ n, y (n + 1) ≤ A * b ^ n * (y n ^ α * y n)) → ∀ n, y n ≤ c₁ * q ^ n := by
  have hb0 : 0 < b := one_pos.trans hb
  obtain ⟨q, hq⟩ : ∃ q, q = b ^ (-(1 / α)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos hb0 _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (by simpa using hα)
  have hqa : b * q ^ α = 1 := by
    rw [hq, ← Real.rpow_mul hb0.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ hb0.ne']
  have hx0 : 0 < q / (A + 1) := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (q / (A + 1)) ^ (1 / α) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.rpow_pos_of_pos hx0 _
  have hca : c ^ α = q / (A + 1) := by
    rw [hc, ← Real.rpow_mul hx0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hAc : A * c ^ α ≤ q := by
    rw [hca, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨c, q, hc0, hq0, hq1, fun y hy h0 hs n => ?_⟩
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hqn : 0 < q ^ n := pow_pos hq0 n
    have h1 : y n ^ α ≤ c ^ α * (q ^ α) ^ n := by
      refine (Real.rpow_le_rpow (hy n) ih hα.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow hc0.le hqn.le, ← Real.rpow_natCast q n, ← Real.rpow_mul hq0.le,
        mul_comm (n : ℝ) α, Real.rpow_mul hq0.le, Real.rpow_natCast]
    have hca0 : 0 ≤ c ^ α := (Real.rpow_pos_of_pos hc0 _).le
    have hqa0 : 0 ≤ (q ^ α) ^ n := pow_nonneg (Real.rpow_pos_of_pos hq0 _).le n
    calc y (n + 1) ≤ A * b ^ n * (y n ^ α * y n) := hs n
      _ ≤ A * b ^ n * (c ^ α * (q ^ α) ^ n * (c * q ^ n)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul h1 ih (hy n) (by positivity)
      _ = (A * c ^ α) * (b * q ^ α) ^ n * (c * q ^ n) := by rw [mul_pow]; ring
      _ = (A * c ^ α) * (c * q ^ n) := by rw [hqa, one_pow, mul_one]
      _ ≤ q * (c * q ^ n) := mul_le_mul_of_nonneg_right hAc (by positivity)
      _ = c * q ^ (n + 1) := by ring

/-- the normalised form of one step: `N` is the factor of the step, `H / N` the level gain -/
private theorem normalise {d : ℕ} (hd : 0 < d) {C H r N y I : ℝ} (hC : 0 ≤ C) (hH : 0 < H)
    (hr : 0 < r) (hN : 1 ≤ N) (hy : 0 ≤ y)
    (hI : I ≤ C * N ^ 12 * (((H / N) ^ 3)⁻¹ * ((r ^ 2)⁻¹ * (y * (H ^ 3 * r ^ (d + 2))))) ^
      (2 / (d : ℝ)) * ((r ^ 2)⁻¹ * (y * (H ^ 3 * r ^ (d + 2))))) :
    I / (H ^ 3 * r ^ (d + 2)) ≤ C * N ^ 18 * (y ^ (2 / (d : ℝ)) * y) := by
  have hN0 : 0 < N := one_pos.trans_le hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e1 : (r ^ 2)⁻¹ * (y * (H ^ 3 * r ^ (d + 2))) = y * H ^ 3 * r ^ d := by
    field_simp
    ring
  have e2 : ((H / N) ^ 3)⁻¹ * (y * H ^ 3 * r ^ d) = N ^ 3 * (y * r ^ d) := by
    field_simp
  have e3 : (N ^ 3 * (y * r ^ d)) ^ (2 / (d : ℝ)) =
      N ^ (6 / (d : ℝ)) * (y ^ (2 / (d : ℝ)) * r ^ 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hy (by positivity),
      ← Real.rpow_natCast N 3, ← Real.rpow_natCast r d, ← Real.rpow_mul hN0.le,
      ← Real.rpow_mul hr.le, mul_div_cancel₀ _ hd0.ne', ← Real.rpow_natCast r 2]
    congr 2
    push_cast
    ring
  have e4 : N ^ (6 / (d : ℝ)) ≤ N ^ 6 := by
    rw [← Real.rpow_natCast N 6]
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    push_cast
    exact div_le_self (by norm_num) hd1
  have hya : 0 ≤ y ^ (2 / (d : ℝ)) := Real.rpow_nonneg hy _
  rw [e1, e2, e3] at hI
  rw [div_le_iff₀ (by positivity)]
  calc I ≤ _ := hI
    _ = (C * N ^ 12 * (y ^ (2 / (d : ℝ)) * y * (H ^ 3 * r ^ (d + 2)))) *
        N ^ (6 / (d : ℝ)) := by ring
    _ ≤ (C * N ^ 12 * (y ^ (2 / (d : ℝ)) * y * (H ^ 3 * r ^ (d + 2)))) * N ^ 6 :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = _ := by ring

/-- the measure on a cylinder inside `(0, T) × Ω` is a product measure -/
private theorem Qm_restrict (D : C2Domain d) {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (x₀ : E d)
    (ρ : ℝ) :
    (Qm D T).restrict (Cy a b x₀ ρ) =
      (volume.restrict (Ioc a b)).prod ((om D).restrict (ball x₀ ρ)) := by
  have h : Ioo a b ∩ Ioo 0 T = Ioo a b :=
    inter_eq_left.2 fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  rw [Cy, Qm, tm, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo, h,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- iterated integrals over a cylinder -/
private theorem iter_eq (D : C2Domain d) {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (x₀ : E d) (ρ : ℝ)
    {g : ℝ × E d → ℝ} (hg : IntegrableOn g (Cy a b x₀ ρ) (Qm D T)) :
    ∫ τ in Ioc a b, ∫ x in ball x₀ ρ, g (τ, x) ∂om D = ∫ z in Cy a b x₀ ρ, g z ∂Qm D T := by
  rw [IntegrableOn, Qm_restrict D ha hb] at hg
  rw [Qm_restrict D ha hb, integral_prod _ hg]

/-- cylinders are measurable -/
private theorem measurableSet_Cy (a b : ℝ) (x₀ : E d) (ρ : ℝ) : MeasurableSet (Cy a b x₀ ρ) :=
  measurableSet_Ioo.prod measurableSet_ball

/-- a continuous function of `w` is integrable on a cylinder on which `0 ≤ w ≤ 1` -/
private theorem integrableOn_comp (D : C2Domain d) {T : ℝ} {w : ℝ → E d → ℝ}
    (hw : AEStronglyMeasurable (uncurry w) (Qm D T)) {S : Set (ℝ × E d)} (hS : MeasurableSet S)
    (hS' : ∀ᵐ z ∂Qm D T, z ∈ S → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1)
    {G : ℝ → ℝ} (hG : Continuous G) :
    IntegrableOn (fun z : ℝ × E d => G (w z.1 z.2)) S (Qm D T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  refine Integrable.of_bound (hG.comp_aestronglyMeasurable hw).restrict M ?_
  rw [ae_restrict_iff' hS]
  filter_upwards [hS'] with z hz hzS
  exact hM _ (hz hzS)

end LS

/-- the local bound of `Φ(w)` by its `L³` mean, by De Giorgi's iteration -/
private theorem local_sup (D : C2Domain d) (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) : ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ (x₀ : E d) (r t₂ : ℝ), 0 < r → r ≤ 1 → 0 ≤ t₂ - 2 * r ^ 2 → t₂ ≤ T →
      ∀ Φ Φ1 Φ2 : ℝ → ℝ, LogLike Φ Φ1 Φ2 β (r ^ 2)⁻¹ →
      (∀ᵐ z ∂Qm D T, z ∈ Cy (t₂ - 2 * r ^ 2) t₂ x₀ (2 * r) → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
      ∀ H : ℝ, 1 ≤ H →
        ∫ τ in Ioc (t₂ - 2 * r ^ 2) t₂, ∫ x in ball x₀ (2 * r), Φ (w τ x) ^ 3 ∂om D ≤
          c₁ * H ^ 3 * r ^ (d + 2) →
        ∀ᵐ z ∂Qm D T, z ∈ Cy (t₂ - r ^ 2) t₂ x₀ r → Φ (w z.1 z.2) ≤ H := by
  obtain ⟨C, hC, hstep⟩ := ls_step D hd hlam hLam
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c₁, q, hc₁, hq0, hq1, hgeom⟩ := LS.fast_geom (A := C * 2 ^ 18) (b := 2 ^ 18)
    (α := 2 / (d : ℝ)) (by positivity) (by norm_num) (by positivity)
  refine ⟨c₁, hc₁, ?_⟩
  intro T w Dw Y f β hE hβ x₀ r t₂ hr hr1 ht0 htT Φ Φ1 Φ2 hΦ hw01 H hH hI0
  have hH0 : 0 < H := one_pos.trans_le hH
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦ.d1 s).continuousAt
  have hG : ∀ k, Continuous fun s => max (Φ s - k) 0 ^ 3 := fun k => by fun_prop
  have hwm : AEStronglyMeasurable (uncurry w) (Qm D T) := hE.par.hw.aestronglyMeasurable
  -- the cylinders
  have hsub : ∀ θ : ℝ, θ ≤ 1 →
      Cy (t₂ - r ^ 2 * (1 + θ)) t₂ x₀ (r * (1 + θ)) ⊆ Cy (t₂ - 2 * r ^ 2) t₂ x₀ (2 * r) := by
    intro θ hθ
    refine prod_mono (Ioo_subset_Ioo_left ?_) (ball_subset_ball ?_) <;> nlinarith
  have hint : ∀ (θ : ℝ) (G : ℝ → ℝ), θ ≤ 1 → Continuous G →
      IntegrableOn (fun z : ℝ × E d => G (w z.1 z.2))
        (Cy (t₂ - r ^ 2 * (1 + θ)) t₂ x₀ (r * (1 + θ))) (Qm D T) := fun θ G hθ hGc =>
    (LS.integrableOn_comp D hwm (LS.measurableSet_Cy _ _ _ _) hw01 hGc).mono_set (hsub θ hθ)
  have ha : ∀ θ : ℝ, θ ≤ 1 → 0 ≤ t₂ - r ^ 2 * (1 + θ) := fun θ hθ => by nlinarith
  have hiter : ∀ (θ : ℝ) (G : ℝ → ℝ), θ ≤ 1 → Continuous G →
      ∫ τ in Ioc (t₂ - r ^ 2 * (1 + θ)) t₂, ∫ x in ball x₀ (r * (1 + θ)), G (w τ x) ∂om D =
        ∫ z in Cy (t₂ - r ^ 2 * (1 + θ)) t₂ x₀ (r * (1 + θ)), G (w z.1 z.2) ∂Qm D T :=
    fun θ G hθ hGc => LS.iter_eq D (ha θ hθ) htT x₀ _ (hint θ G hθ hGc)
  -- the iterated quantities
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ → ℝ, ∀ θ k, J θ k =
      ∫ τ in Ioc (t₂ - r ^ 2 * (1 + θ)) t₂, ∫ x in ball x₀ (r * (1 + θ)),
        max (Φ (w τ x) - k) 0 ^ 3 ∂om D := ⟨_, fun _ _ => rfl⟩
  have hJ0 : ∀ θ k, 0 ≤ J θ k := fun θ k => by
    rw [hJ]
    exact integral_nonneg fun τ => integral_nonneg fun x => pow_nonneg (le_max_right _ _) 3
  have hθ1 : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  have hθ0 : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ n := fun n => by positivity
  have hK : 0 < H ^ 3 * r ^ (d + 2) := by positivity
  have hdec := hgeom (fun n => J ((1 / 2) ^ n) (H * (1 - (1 / 2) ^ n)) / (H ^ 3 * r ^ (d + 2)))
    (fun n => div_nonneg (hJ0 _ _) hK.le) ?_ ?_
  · -- the final cylinder
    have hle : ∀ n : ℕ, J 0 H ≤ c₁ * q ^ n * (H ^ 3 * r ^ (d + 2)) := by
      intro n
      refine le_trans ?_ ((div_le_iff₀ hK).1 (hdec n))
      rw [hJ, hJ, hiter 0 _ zero_le_one (hG _), hiter _ _ (hθ1 n) (hG _)]
      have hs : Cy (t₂ - r ^ 2 * (1 + 0)) t₂ x₀ (r * (1 + 0)) ⊆
          Cy (t₂ - r ^ 2 * (1 + (1 / 2) ^ n)) t₂ x₀ (r * (1 + (1 / 2) ^ n)) := by
        refine prod_mono (Ioo_subset_Ioo_left ?_) (ball_subset_ball ?_) <;>
          nlinarith [hθ0 n]
      refine (integral_mono (hint 0 _ zero_le_one (hG H))
        ((hint _ _ (hθ1 n) (hG (H * (1 - (1 / 2) ^ n)))).mono_set hs) fun z => ?_).trans
        (setIntegral_mono_set (hint _ _ (hθ1 n) (hG _))
          (ae_of_all _ fun z => pow_nonneg (le_max_right _ _) 3)
          (eventuallySubset_iff.2 (ae_of_all _ fun _ hz => hs hz)))
      refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 3
      nlinarith [mul_pos hH0 (hθ0 n)]
    have hlim : Tendsto (fun n : ℕ => c₁ * q ^ n * (H ^ 3 * r ^ (d + 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul c₁).mul_const
        (H ^ 3 * r ^ (d + 2))
    have hz : J 0 H = 0 := le_antisymm (ge_of_tendsto' hlim hle) (hJ0 _ _)
    rw [hJ, hiter 0 _ zero_le_one (hG H), setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun z => pow_nonneg (le_max_right _ _) 3) (hint 0 _ zero_le_one (hG H)),
      EventuallyEq, ae_restrict_iff' (LS.measurableSet_Cy _ _ _ _)] at hz
    filter_upwards [hz] with z hz hzS
    have h1 := hz (by simpa using hzS)
    have h2 : max (Φ (w z.1 z.2) - H) 0 = 0 := by simpa using h1
    linarith [le_max_left (Φ (w z.1 z.2) - H) 0]
  · -- the start
    rw [div_le_iff₀ hK, ← mul_assoc]
    refine le_trans (le_of_eq ?_) hI0
    have e1 : t₂ - 2 * r ^ 2 = t₂ - r ^ 2 * (1 + 1) := by ring
    have e2 : 2 * r = r * (1 + 1) := by ring
    simp only [pow_zero, sub_self, mul_zero]
    rw [hJ, hiter 1 _ le_rfl (hG 0), e1, e2, hiter 1 (fun s => Φ s ^ 3) le_rfl (by fun_prop)]
    refine setIntegral_congr_ae (LS.measurableSet_Cy _ _ _ _) ?_
    filter_upwards [hw01] with z hz hzS
    rw [sub_zero, max_eq_left (hΦ.nonneg _ (hz (hsub 1 le_rfl hzS)))]
  · -- the step
    intro n
    have hθn := hθ0 n
    have hN : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hNθ : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ n = 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    have hsucc : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    have hdiv : H * (1 - (1 / 2) ^ (n + 1)) - H * (1 - (1 / 2) ^ n) = H / 2 ^ (n + 1) := by
      rw [eq_div_iff (by positivity), hsucc]
      linear_combination (H / 2) * hNθ
    have key := hstep T w Dw Y f β hE hβ x₀ r t₂ (t₂ - r ^ 2 * (1 + (1 / 2) ^ n))
      (t₂ - r ^ 2 * (1 + (1 / 2) ^ (n + 1))) (r * (1 + (1 / 2) ^ n))
      (r * (1 + (1 / 2) ^ (n + 1))) (H * (1 - (1 / 2) ^ n)) (H * (1 - (1 / 2) ^ (n + 1)))
      (2 ^ (n + 1)) hr hr1 (ha _ (hθ1 n)) (by rw [hsucc]; nlinarith) (by nlinarith [hθ0 (n + 1)])
      htT (mul_pos hr (by linarith [hθ0 (n + 1)])) (by rw [hsucc]; nlinarith)
      (mul_nonneg hH0.le (by linarith [hθ1 n])) (by rw [hsucc]; nlinarith) hN
      (le_of_eq (by rw [hsucc]; linear_combination (-r / 2) * hNθ))
      (le_of_eq (by rw [hsucc]; linear_combination (-r ^ 2 / 2) * hNθ))
      (by rw [hdiv, mul_div_cancel₀ _ (by positivity)]; exact hH) Φ Φ1 Φ2 hΦ
      (hw01.mono fun z hz hzS => hz (hsub _ (hθ1 n) hzS))
      (J ((1 / 2) ^ n) (H * (1 - (1 / 2) ^ n))) (hJ _ _).ge
    rw [← hJ, hdiv, ← div_mul_cancel₀ (J ((1 / 2) ^ n) (H * (1 - (1 / 2) ^ n))) hK.ne'] at key
    refine (LS.normalise hd hC hH0 hr hN (div_nonneg (hJ0 _ _) hK.le) key).trans (le_of_eq ?_)
    have e : ((2 : ℝ) ^ (n + 1)) ^ 18 = 2 ^ 18 * (2 ^ 18) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e, ← mul_assoc C]

end Reg

end

/-! ### Spreading of positivity -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Spread

/-- bounds on a cylinder hold on every time slice -/
private lemma slice_mem {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} (hP : Par D T w Dw Y f) {U : Set (E d)} (hU : MeasurableSet U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (h : ∀ᵐ z ∂Qm D T, z.1 ∈ Ioo a b → z.2 ∈ U → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂om D, x ∈ U → 0 ≤ w t x ∧ w t x ≤ 1 := by
  intro t ht
  have h1 := hP.le_slice hU (M := 1) ha hab hb
    (by filter_upwards [h] with z hz h1 h2 using (hz h1 h2).2) t ht
  have h2 := (hP.affine (-1) 0).le_slice hU (M := 0) ha hab hb
    (by filter_upwards [h] with z hz h1 h2; linarith [(hz h1 h2).1]) t ht
  filter_upwards [h1, h2] with x h1 h2 hx
  exact ⟨by linarith [h2 hx], h1 hx⟩

/-- a set of space-time that fills half of a cylinder fills half of the ball at some time -/
private lemma good_time {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ}
    (hw : AEStronglyMeasurable (uncurry w) (Qm D T)) {x₀ : E d} {r t₁ ρ m : ℝ} (hρ : 0 < ρ)
    (h0 : 0 ≤ t₁) (h1 : t₁ + ρ ≤ T)
    (h : m * ρ ≤ (Qm D T).real (Cy t₁ (t₁ + ρ) x₀ r ∩ {z | 1 / 2 ≤ w z.1 z.2})) :
    ∃ s ∈ Ioo t₁ (t₁ + ρ), m ≤ (om D).real (ball x₀ r ∩ {x | 1 / 2 ≤ w s x}) := by
  set S := Cy t₁ (t₁ + ρ) x₀ r ∩ {z | 1 / 2 ≤ w z.1 z.2} with hS
  set F : ℝ → ℝ≥0∞ := fun t => om D (ball x₀ r ∩ {x | 1 / 2 ≤ w t x}) with hF
  have hSm : NullMeasurableSet S (Qm D T) :=
    (measurableSet_Ioo.prod measurableSet_ball).nullMeasurableSet.inter
      (nullMeasurableSet_le aemeasurable_const hw.aemeasurable)
  have hQ : Qm D T S = ∫⁻ t in Ioo t₁ (t₁ + ρ), F t ∂tm T := by
    rw [Measure.prod_apply₀ hSm, ← lintegral_indicator (μ := tm T) measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo t₁ (t₁ + ρ)
    · rw [indicator_of_mem ht]
      congr 1
      ext x
      simp only [hS, Cy, mem_preimage, mem_inter_iff, mem_prod, ht, true_and]
      rfl
    · rw [indicator_of_notMem ht]
      convert measure_empty (μ := om D)
      ext x
      simp only [hS, Cy, mem_preimage, mem_inter_iff, mem_prod, ht, false_and, mem_empty_iff_false]
  have hI : tm T (Ioo t₁ (t₁ + ρ)) = ENNReal.ofReal ρ := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo h0 h1),
      Real.volume_Ioo, add_sub_cancel_left]
  obtain ⟨s, hs, hle⟩ := exists_setLAverage_le (μ := tm T) (s := Ioo t₁ (t₁ + ρ)) (f := F)
    (by rw [hI]; simpa using hρ) measurableSet_Ioo.nullMeasurableSet
    (by rw [← hQ]; exact measure_ne_top _ _)
  refine ⟨s, hs, ?_⟩
  rw [setLAverage_eq, ← hQ, hI] at hle
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hρ.le] at h2
  exact ((le_div_iff₀ hρ).2 h).trans h2

/-- integrability of a cut-off times a continuous function of a function with values in `[0, 1]` -/
private lemma integrable_cut {μ : Measure (E d)} [IsFiniteMeasure μ] {v η : E d → ℝ} {B : Set (E d)}
    {Φ : ℝ → ℝ} (hv : AEStronglyMeasurable v μ) (hη : Continuous η)
    (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hB : ∀ x, x ∉ B → η x = 0) (hΦ : Continuous Φ)
    (hvB : ∀ᵐ x ∂μ, x ∈ B → 0 ≤ v x ∧ v x ≤ 1) :
    Integrable (fun x => η x ^ 2 * Φ (v x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hΦ.continuousOn
  refine Integrable.of_bound ((hη.pow 2).aestronglyMeasurable.mul
    (hΦ.comp_aestronglyMeasurable hv)) C ?_
  filter_upwards [hvB] with x hx
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  by_cases h : x ∈ B
  · rw [norm_mul, norm_pow, Real.norm_of_nonneg (h01 x).1]
    calc η x ^ 2 * ‖Φ (v x)‖ ≤ 1 * C :=
          mul_le_mul (pow_le_one₀ (h01 x).1 (h01 x).2) (hC _ (hx h)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · simpa [hB x h] using hC0

/-- the upper bound for the logarithmic integral at the good time -/
private lemma upper {μ : Measure (E d)} [IsFiniteMeasure μ] {v η : E d → ℝ} {B : Set (E d)}
    {Φ : ℝ → ℝ} {l : ℝ} (hv : AEStronglyMeasurable v μ) (hη : Continuous η)
    (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hB : ∀ x, x ∉ B → η x = 0) (hΦ : Continuous Φ)
    (hvB : ∀ᵐ x ∂μ, x ∈ B → 0 ≤ v x ∧ v x ≤ 1) (hBm : MeasurableSet B) (hl : 0 ≤ l)
    (h0 : ∀ s, 1 / 2 ≤ s → Φ s = 0) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, Φ s ≤ l)
    (hh : 1 / 2 * μ.real B ≤ μ.real (B ∩ {x | 1 / 2 ≤ v x})) :
    ∫ x, η x ^ 2 * Φ (v x) ∂μ ≤ 1 / 2 * μ.real B * l := by
  have hm : NullMeasurableSet {x | 1 / 2 ≤ v x} μ :=
    nullMeasurableSet_le aemeasurable_const hv.aemeasurable
  have hN : NullMeasurableSet (B \ {x | 1 / 2 ≤ v x}) μ := hBm.nullMeasurableSet.diff hm
  have hi : ∫ x, (B \ {x | 1 / 2 ≤ v x}).indicator (fun _ => l) x ∂μ =
      μ.real (B \ {x | 1 / 2 ≤ v x}) * l := by
    rw [integral_indicator₀ hN, setIntegral_const, smul_eq_mul]
  have hd : μ.real (B ∩ {x | 1 / 2 ≤ v x}) + μ.real (B \ {x | 1 / 2 ≤ v x}) = μ.real B :=
    measureReal_inter_add_sdiff₀ hm
  calc ∫ x, η x ^ 2 * Φ (v x) ∂μ
      ≤ ∫ x, (B \ {x | 1 / 2 ≤ v x}).indicator (fun _ => l) x ∂μ := by
        refine integral_mono_ae (integrable_cut hv hη h01 hB hΦ hvB)
          ((integrable_indicator_iff₀ hN).2 (integrable_const l).integrableOn) ?_
        filter_upwards [hvB] with x hx
        by_cases hxB : x ∈ B
        · by_cases hx2 : 1 / 2 ≤ v x
          · rw [h0 _ hx2, mul_zero]
            exact indicator_nonneg (fun _ _ => hl) x
          · rw [indicator_of_mem (show x ∈ B \ {x | 1 / 2 ≤ v x} from ⟨hxB, hx2⟩)]
            have h3 := h1 _ (hx hxB)
            have h4 : η x ^ 2 ≤ 1 := pow_le_one₀ (h01 x).1 (h01 x).2
            nlinarith [sq_nonneg (η x)]
        · rw [hB x hxB]
          simpa using indicator_nonneg (fun _ _ => hl) x
    _ = μ.real (B \ {x | 1 / 2 ≤ v x}) * l := hi
    _ ≤ 1 / 2 * μ.real B * l := mul_le_mul_of_nonneg_right (by linarith) hl

/-- the lower bound for the logarithmic integral in terms of the set where `v` is small -/
private lemma lower {μ : Measure (E d)} [IsFiniteMeasure μ] {v η : E d → ℝ} {B B' : Set (E d)}
    {Φ : ℝ → ℝ} {l e : ℝ} (hv : AEStronglyMeasurable v μ) (hη : Continuous η)
    (h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hB : ∀ x, x ∉ B → η x = 0) (hΦ : Continuous Φ)
    (hvB : ∀ᵐ x ∂μ, x ∈ B → 0 ≤ v x ∧ v x ≤ 1) (hBm : MeasurableSet B') (hBB : B' ⊆ B)
    (h1' : ∀ x ∈ B', η x = 1)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Φ s) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, s < e → l ≤ Φ s) :
    μ.real (B' ∩ {x | v x < e}) * l ≤ ∫ x, η x ^ 2 * Φ (v x) ∂μ := by
  have hN : NullMeasurableSet (B' ∩ {x | v x < e}) μ := hBm.nullMeasurableSet.inter
    (nullMeasurableSet_lt hv.aemeasurable aemeasurable_const)
  have hi : ∫ x, (B' ∩ {x | v x < e}).indicator (fun _ => l) x ∂μ =
      μ.real (B' ∩ {x | v x < e}) * l := by
    rw [integral_indicator₀ hN, setIntegral_const, smul_eq_mul]
  rw [← hi]
  refine integral_mono_ae ((integrable_indicator_iff₀ hN).2 (integrable_const l).integrableOn)
    (integrable_cut hv hη h01 hB hΦ hvB) ?_
  filter_upwards [hvB] with x hx
  by_cases hxB : x ∈ B' ∩ {x | v x < e}
  · rw [indicator_of_mem hxB, h1' x hxB.1, one_pow, one_mul]
    exact h1 _ (hx (hBB hxB.1)) hxB.2
  · rw [indicator_of_notMem hxB]
    by_cases hB2 : x ∈ B
    · exact mul_nonneg (sq_nonneg _) (h0 _ (hx hB2))
    · simp [hB x hB2]

/-- a radius ratio near `1` -/
private lemma ratio (d : ℕ) {V c : ℝ} (hV : 0 < V) (hc : 0 < c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, V * (1 - θ ^ d) ≤ c / 8 := by
  have hp : 0 < 8 * V * (d + 1) + 2 * c := by positivity
  set δ := c / (8 * V * (d + 1) + 2 * c) with hδ
  have hδ0 : 0 < δ := div_pos hc hp
  have hδe : δ * (8 * V * (d + 1) + 2 * c) = c := div_mul_cancel₀ _ hp.ne'
  have h1 : 0 ≤ δ * (8 * V * (d + 1)) := by positivity
  have h2 : δ ≤ 1 / 2 := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) hc
    nlinarith
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
  have h3 := one_add_mul_le_pow (a := -δ) (by linarith) d
  have h4 : 1 - (1 - δ) ^ d ≤ d * δ := by
    rw [sub_eq_add_neg 1 δ]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hV.le
  have h6 : 0 ≤ V * δ := by positivity
  have h7 : 0 ≤ δ * c := by positivity
  linarith

/-- the choice of the regularized logarithm with prescribed maximum -/
private lemma log_const {l : ℝ} (hl0 : 0 < l) : ∃ (e : ℝ) (Φ Φ1 Φ2 : ℝ → ℝ), 0 < e ∧ e < 1 / 2 ∧
    (∀ β r : ℝ, 0 ≤ β → 0 < r → r ≤ 1 → β * r ≤ e → LogLike Φ Φ1 Φ2 β (9 / r ^ 2)) ∧
    (∀ s, 1 / 2 ≤ s → Φ s = 0) ∧ (∀ s ∈ Icc (0 : ℝ) 1, Φ s ≤ l) ∧ Continuous Φ ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s < e → l - 2 ≤ Φ s := by
  set e : ℝ := Real.exp (-l) / 2 with he
  have he0 : 0 < e := by positivity
  have he2 : e < 1 / 2 := by
    have : Real.exp (-l) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hle : Real.log (1 / 2 / e) = l := by
    rw [he, div_div_div_cancel_right₀ two_ne_zero, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨Φ, Φ1, Φ2, hΦL, hΦ0, hΦ⟩ := logLike_exists he0 he2 (by norm_num)
  have hLL : ∀ β r : ℝ, 0 ≤ β → 0 < r → r ≤ 1 → β * r ≤ e → LogLike Φ Φ1 Φ2 β (9 / r ^ 2) := by
    intro β r hβ hr hr1 hβr
    have hr2 : 0 < r ^ 2 := by positivity
    refine hΦL β _ hβ ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
      have := pow_le_pow_left₀ (by positivity) hβr 2
      linarith [mul_pow β r 2]
    · rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
      have h1 : β * r * r ≤ e * 1 := mul_le_mul hβr hr1 hr.le he0.le
      nlinarith
  refine ⟨e, Φ, Φ1, Φ2, he0, he2, hLL, hΦ0, fun s hs => hle ▸ (hΦ s hs).2,
    continuous_iff_continuousAt.2 fun s =>
      ((hLL 0 1 le_rfl one_pos le_rfl (by simpa using he0.le)).d1 s).continuousAt, ?_⟩
  intro s hs hse
  refine le_trans ?_ (hΦ s hs).1
  have h1 : Real.log (1 / 2 / (2 * e)) ≤ Real.log (1 / 2 / (s + e)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by linarith [hs.1]) (by linarith))
  have h2 : Real.log (1 / 2 / (2 * e)) = l - Real.log 2 := by
    rw [← hle, ← Real.log_div (by positivity) two_ne_zero]
    congr 1
    field_simp
  linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]

/-- the error term in Caccioppoli's inequality is bounded by a constant -/
private lemma err {C C₀ θ r τ : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (h2 : τ ≤ 4 * r ^ 2) :
    C * ((C₀ / (r - θ * r)) ^ 2 + 9 / r ^ 2) * τ ≤ C * ((C₀ / (1 - θ)) ^ 2 + 9) * 4 := by
  have h1 : (C₀ / (r - θ * r)) ^ 2 + 9 / r ^ 2 = ((C₀ / (1 - θ)) ^ 2 + 9) / r ^ 2 := by
    have : r - θ * r = (1 - θ) * r := by ring
    rw [this, add_div, ← div_div, div_pow]
  calc C * ((C₀ / (r - θ * r)) ^ 2 + 9 / r ^ 2) * τ
      ≤ C * ((C₀ / (r - θ * r)) ^ 2 + 9 / r ^ 2) * (4 * r ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ((C₀ / (1 - θ)) ^ 2 + 9) * 4 := by rw [h1]; field_simp

/-- the final count of volumes -/
private lemma count {a b b' g K I J I₂ R V c₁ c₂ p q : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hc₂ : 0 < c₂)
    (hI₂ : 0 ≤ I₂) (hR : R ≤ K) (hp : 0 ≤ p)
    (hmain : I + c₂ * I₂ ≤ J + R * b) (hup : J ≤ 1 / 2 * b * (8 * K + 10))
    (hlo : a * (8 * K + 10 - 2) ≤ I) (hcov : b' ≤ a + g) (hsh : b ≤ b' + V * q * p)
    (hq : V * q ≤ c₁ / 8) (hlb : c₁ * p ≤ b) : c₁ / 4 * p ≤ g := by
  have h1 := mul_le_mul_of_nonneg_right hR hb
  have h2 := mul_nonneg hc₂.le hI₂
  have h3 := mul_le_mul_of_nonneg_right hq hp
  have h4 : a * (8 * K + 8) ≤ 5 / 8 * b * (8 * K + 8) := by linarith
  have h5 : a ≤ 5 / 8 * b := le_of_mul_le_mul_right h4 (by linarith)
  linarith

end Spread

/-- Kružkov's first step: if `w ≥ 1/2` on half of a cylinder, then at all later times `w` has a
positive lower bound on a fixed portion of the ball -/
private theorem spread (D : C2Domain d) (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) : ∃ h c r₀ : ℝ, 0 < h ∧ h < 1 / 2 ∧ 0 < c ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ x₀ ∈ closure D.carrier, ∀ r t₁ : ℝ, 0 < r → r ≤ r₀ → 0 ≤ t₁ → t₁ + 4 * r ^ 2 ≤ T →
      β * r ≤ h →
      (∀ᵐ z ∂Qm D T, z ∈ Cy t₁ (t₁ + 4 * r ^ 2) x₀ r → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
      1 / 2 * (r ^ 2 * (om D).real (ball x₀ r)) ≤
        (Qm D T).real (Cy t₁ (t₁ + r ^ 2) x₀ r ∩ {z | 1 / 2 ≤ w z.1 z.2}) →
      ∀ t ∈ Icc (t₁ + r ^ 2) (t₁ + 4 * r ^ 2),
        c * r ^ d ≤ (om D).real (ball x₀ r ∩ {x | h ≤ w t x}) := by
  have _ := hd
  obtain ⟨c₁, r₀, hc₁, hr₀, hr₀1, hvl⟩ := vol_lower D
  obtain ⟨V, hV, hvu⟩ := vol_upper D
  obtain ⟨θ, hθ, hθV⟩ := Spread.ratio d hV hc₁
  obtain ⟨C₀, hC₀, hcut⟩ := cutoff d
  obtain ⟨c₂, C, hc₂, hC, hcac⟩ := cac1 D hlam hLam
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  -- the constants
  set K : ℝ := C * ((C₀ / (1 - θ)) ^ 2 + 9) * 4 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨e, Φ, Φ1, Φ2, he0, he2, hΦL, hΦ0, hΦ, hΦl, hlow⟩ := Spread.log_const
    (l := 8 * K + 10) (by linarith)
  refine ⟨e, c₁ / 4, r₀, he0, he2, by positivity, hr₀, hr₀1, ?_⟩
  intro T w Dw Y f β hE hβ x₀ hx₀ r t₁ hr hrr ht₁ hT hβr hw hhalf t ht
  have hr2 : 0 < r ^ 2 := by positivity
  have hLL := hΦL β r hβ hr (hrr.trans hr₀1) hβr
  -- the bounds on the slices
  have hw' : ∀ᵐ z ∂Qm D T, z.1 ∈ Ioo t₁ (t₁ + 4 * r ^ 2) → z.2 ∈ ball x₀ r →
      0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1 := by
    filter_upwards [hw] with z hz h1 h2 using hz ⟨h1, h2⟩
  have hsl := Spread.slice_mem hE.par measurableSet_ball ht₁ (by linarith) hT hw'
  -- the good time
  obtain ⟨s, hs, hgood⟩ := Spread.good_time (m := 1 / 2 * (om D).real (ball x₀ r))
    hE.par.hw.aestronglyMeasurable hr2 ht₁ (by linarith)
    (by rw [mul_assoc, mul_comm _ (r ^ 2)]; exact hhalf)
  -- the cut-off
  obtain ⟨η, hη, hη01, hη1, hη0, hηG⟩ := hcut x₀ (θ * r) r (mul_pos hθ.1 hr)
    (by nlinarith [hθ.2])
  have hst : s < t := hs.2.trans_le ht.1
  have hm : ∀ τ ∈ Icc t₁ (t₁ + 4 * r ^ 2), AEStronglyMeasurable (w τ) (om D) := fun τ hτ =>
    (hE.par.sl τ ⟨ht₁.trans hτ.1, hτ.2.trans hT⟩).aestronglyMeasurable
  have hsI : s ∈ Icc t₁ (t₁ + 4 * r ^ 2) := ⟨hs.1.le, by linarith [hs.2]⟩
  have htI : t ∈ Icc t₁ (t₁ + 4 * r ^ 2) := ⟨by linarith [ht.1], ht.2⟩
  have hmain := (hcac T w Dw Y f β hE hβ Φ Φ1 Φ2 (9 / r ^ 2) (by positivity) hLL η
    (C₀ / (r - θ * r)) (ball x₀ r) hη
    (div_nonneg hC₀ (by nlinarith [hθ.2])) measurableSet_ball hη01 hη0 hηG s t
    (ht₁.trans hs.1.le) hst (ht.2.trans hT) (by
      filter_upwards [hw'] with z hz h1 h2
      exact hz ⟨hs.1.trans h1.1, h1.2.trans_le ht.2⟩ h2)).2
  have hdiss : 0 ≤ ∫ ρ in Ioc s t, ∫ x, η x ^ 2 * ∑ i, (Φ1 (w ρ x) * Dw i ρ x) ^ 2 ∂om D :=
    integral_nonneg fun ρ => integral_nonneg fun x =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hup := Spread.upper (hm s hsI) hη.continuous hη01 (fun x hx => (hη0 x hx).1) hΦl
    (hsl s hsI) measurableSet_ball (by linarith) hΦ0 hΦ hgood
  have hlo := Spread.lower (hm t htI) hη.continuous hη01 (fun x hx => (hη0 x hx).1) hΦl
    (hsl t htI) measurableSet_ball (ball_subset_ball (by nlinarith [hθ.2])) hη1 hLL.nonneg hlow
  have hcov : (om D).real (ball x₀ (θ * r)) ≤
      (om D).real (ball x₀ (θ * r) ∩ {x | w t x < e}) +
        (om D).real (ball x₀ r ∩ {x | e ≤ w t x}) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    by_cases h : w t x < e
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨ball_subset_ball (by nlinarith [hθ.2]) hx, not_lt.1 h⟩
  exact Spread.count hK0 measureReal_nonneg hc₂ hdiss
    (Spread.err hC hr (by linarith [hs.1, ht.2])) (pow_nonneg hr.le d) hmain hup hlo hcov
    ((hvu x₀ r hr).2 θ hθ) hθV (hvl x₀ hx₀ r hr hrr)

end Reg

end

/-! ### Reduction of the oscillation -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Osc

/-- the structure conditions are preserved by affine changes of the solution -/
private lemma ell_affine {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} {lam Lam β : ℝ} (h : Ell D T w Dw Y f lam Lam β) (c e : ℝ) :
    Ell D T (fun t x => c * w t x + e) (fun i t x => c * Dw i t x) (fun i t x => c * Y i t x)
      (fun t x => c * f t x) lam Lam (|c| * β) where
  par := h.par.affine c e
  bdd := by
    obtain ⟨M, hM⟩ := h.bdd
    refine ⟨|c| * M + |e|, hM.mono fun z hz => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul]
    gcongr
  str := by
    filter_upwards [h.str] with z hz
    obtain ⟨h1, α, h2, h3, h4⟩ := hz
    refine ⟨by rw [abs_mul]; gcongr, α, h2, h3, fun i => ?_⟩
    rw [show c * Y i z.1 z.2 - α * (c * Dw i z.1 z.2) =
      c * (Y i z.1 z.2 - α * Dw i z.1 z.2) by ring, abs_mul]
    gcongr
    exact h4 i

/-- two-sided bounds on a cylinder hold on every time slice -/
private lemma slice01 {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} (hP : Par D T w Dw Y f) {U : Set (E d)} (hU : MeasurableSet U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (h : ∀ᵐ z ∂Qm D T, z.1 ∈ Ioo a b → z.2 ∈ U → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂om D, x ∈ U → w t x ∈ Icc (0 : ℝ) 1 := by
  intro t ht
  have h1 := hP.le_slice hU ha hab hb (h.mono fun z hz h1 h2 => (hz h1 h2).2) t ht
  have h2 := (hP.affine (-1) 0).le_slice hU ha hab hb (M := 0)
    (h.mono fun z hz h1 h2 => by have := (hz h1 h2).1; linarith) t ht
  filter_upwards [h1, h2] with x h3 h4 hx
  exact ⟨by linarith [h4 hx], h3 hx⟩

/-- the energy of `Φ(w)` on a cylinder, by Caccioppoli's inequality -/
private lemma energy {D : C2Domain d} {w : ℝ → E d → ℝ} {Φ Φ1 Φ2 : ℝ → ℝ} {β Q ℓ : ℝ}
    (hL : LogLike Φ Φ1 Φ2 β Q) (hℓ : ∀ s ∈ Icc (0 : ℝ) 1, Φ s ≤ ℓ)
    {η : E d → ℝ} {U : Set (E d)} (hU : MeasurableSet U) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη0 : ∀ x, x ∉ U → η x = 0) {s t I R c : ℝ}
    (hs : ∀ᵐ x ∂om D, x ∈ U → w s x ∈ Icc (0 : ℝ) 1)
    (ht : ∀ᵐ x ∂om D, x ∈ U → w t x ∈ Icc (0 : ℝ) 1)
    (h : (∫ x, η x ^ 2 * Φ (w t x) ∂om D) + c * I ≤ (∫ x, η x ^ 2 * Φ (w s x) ∂om D) + R) :
    c * I ≤ ℓ * (om D).real U + R := by
  have hnn : ∀ τ, (∀ᵐ x ∂om D, x ∈ U → w τ x ∈ Icc (0 : ℝ) 1) →
      ∀ᵐ x ∂om D, 0 ≤ η x ^ 2 * Φ (w τ x) := fun τ h => h.mono fun x hx => by
    by_cases hxU : x ∈ U
    · exact mul_nonneg (sq_nonneg _) (hL.nonneg _ (hx hxU))
    · simp [hη0 x hxU]
  have h1 : 0 ≤ ∫ x, η x ^ 2 * Φ (w t x) ∂om D := integral_nonneg_of_ae (hnn t ht)
  have h2 : ∫ x, η x ^ 2 * Φ (w s x) ∂om D ≤ ∫ x, U.indicator (fun _ => ℓ) x ∂om D := by
    refine integral_mono_of_nonneg (hnn s hs) ((integrable_const ℓ).indicator hU) ?_
    filter_upwards [hs] with x hx
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      exact (mul_le_of_le_one_left (hL.nonneg _ (hx hxU))
        (pow_le_one₀ (hη x).1 (hη x).2)).trans (hℓ _ (hx hxU))
    · simp [hη0 x hxU, hxU]
  rw [integral_indicator_const _ hU, smul_eq_mul] at h2
  linarith

/-- Poincaré's inequality for `Φ(u)` on one time slice -/
private lemma slice_step {D : C2Domain d} {x₀ : E d} {r κ c₁ C h ℓ β Q : ℝ}
    (hp : ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d), MeasurableSet S →
        S ⊆ ball x₀ r → c₁ * r ^ d ≤ (om D).real S → (∀ᵐ x ∂om D, x ∈ S → u x = 0) →
        ∫ x in ball x₀ r, u x ^ 2 ∂om D ≤
          C * r ^ 2 * ∑ i, ∫ x in ball x₀ (κ * r), Du i x ^ 2 ∂om D)
    (hC : 0 ≤ C) {Φ Φ1 Φ2 : ℝ → ℝ} (hL : LogLike Φ Φ1 Φ2 β Q) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ s ∈ Icc (0 : ℝ) 1, Φ s ≤ ℓ) (hh : ∀ s, h ≤ s → Φ s = 0) {η : E d → ℝ}
    (hηc : Continuous η) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη1 : ∀ x ∈ ball x₀ (κ * r), η x = 1)
    {u : E d → ℝ} {Du : Fin d → E d → ℝ} (hu : H1 D u Du) {M : ℝ}
    (hM : ∀ᵐ x ∂om D, |u x| ≤ M) (h01 : ∀ᵐ x ∂om D, x ∈ ball x₀ r → u x ∈ Icc (0 : ℝ) 1)
    (hS : c₁ * r ^ d ≤ (om D).real (ball x₀ r ∩ {x | h ≤ u x})) :
    0 ≤ ∫ x in ball x₀ r, Φ (u x) ^ 3 ∂om D ∧
    ∫ x in ball x₀ r, Φ (u x) ^ 3 ∂om D ≤
      ℓ * C * r ^ 2 * ∫ x, η x ^ 2 * ∑ i, (Φ1 (u x) * Du i x) ^ 2 ∂om D := by
  have hc1 : Continuous Φ1 := continuous_iff_continuousAt.mpr fun s => (hL.d2 s).continuousAt
  have hH := h1_comp_bdd hu hL.d1 hc1 hM
  have hum := hu.mem.aestronglyMeasurable
  have hb01 : ∀ᵐ x ∂(om D).restrict (ball x₀ r), u x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_iff' measurableSet_ball).mpr h01
  have hae : (ball x₀ r ∩ {x | h ≤ hum.mk u x} : Set (E d)) =ᵐ[om D]
      (ball x₀ r ∩ {x | h ≤ u x} : Set (E d)) := by
    filter_upwards [hum.ae_eq_mk] with x hx
    refine and_congr_right fun _ => ?_
    change h ≤ hum.mk u x ↔ h ≤ u x
    rw [hx]
  have hP := hp _ _ hH (ball x₀ r ∩ {x | h ≤ hum.mk u x})
    (measurableSet_ball.inter
      (measurableSet_le measurable_const hum.stronglyMeasurable_mk.measurable))
    inter_subset_left (by rwa [measureReal_congr hae]) (by
      filter_upwards [hum.ae_eq_mk] with x hx hxS
      exact hh _ (by rw [hx]; exact hxS.2))
  have hint : Integrable (fun x => ∑ i, (Φ1 (u x) * Du i x) ^ 2) (om D) :=
    integrable_finsetSum _ fun i _ => (hH.memD i).integrable_sq
  have hint2 : Integrable (fun x => η x ^ 2 * ∑ i, (Φ1 (u x) * Du i x) ^ 2) (om D) := by
    refine hint.bdd_mul (c := 1) (hηc.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hη x).1 (hη x).2
  have h1 : ∑ i, ∫ x in ball x₀ (κ * r), (Φ1 (u x) * Du i x) ^ 2 ∂om D ≤
      ∫ x, η x ^ 2 * ∑ i, (Φ1 (u x) * Du i x) ^ 2 ∂om D := by
    rw [← integral_finsetSum _ fun i _ => (hH.memD i).integrable_sq.integrableOn]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun x hx => ?_))
      (setIntegral_le_integral (s := ball x₀ (κ * r)) hint2 (.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)))
    simp [hη1 x hx]
  have h2 : ∫ x in ball x₀ r, Φ (u x) ^ 3 ∂om D ≤ ∫ x in ball x₀ r, ℓ * Φ (u x) ^ 2 ∂om D := by
    refine integral_mono_of_nonneg (hb01.mono fun x hx => pow_nonneg (hL.nonneg _ hx) 3)
      (hH.mem.integrable_sq.integrableOn.const_mul ℓ) (hb01.mono fun x hx => ?_)
    change Φ (u x) ^ 3 ≤ ℓ * Φ (u x) ^ 2
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hℓ _ hx) (sq_nonneg _)
  refine ⟨integral_nonneg_of_ae (hb01.mono fun x hx => pow_nonneg (hL.nonneg _ hx) 3),
    h2.trans ?_⟩
  rw [integral_const_mul]
  calc ℓ * ∫ x in ball x₀ r, Φ (u x) ^ 2 ∂om D
      ≤ ℓ * (C * r ^ 2 * ∫ x, η x ^ 2 * ∑ i, (Φ1 (u x) * Du i x) ^ 2 ∂om D) :=
        mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hℓ0
    _ = _ := by ring

/-- the choice of the level in `local_sup` -/
private lemma real_choice {c C Cη Cp V κ c₁ A B I U ℓ r t : ℝ} (d : ℕ) (hc : 0 < c) (hC : 0 ≤ C)
    (hCp : 0 ≤ Cp) (hV : 0 < V) (hκ : 1 ≤ κ) (hc₁ : 0 < c₁) (hr : 0 < r)
    (hA : A = 3 * C * (Cη ^ 2 / κ ^ 2 + 4))
    (hB : B = (1 + A) * Cp * (V * (2 * κ) ^ d) / c * 2 ^ (d + 2) / c₁) (hℓ : ℓ = 3 + 16 * B)
    (hU : U ≤ V * (2 * κ * r) ^ d)
    (h : c * I ≤ ℓ * U + C * ((Cη / (2 * κ * r - κ * r)) ^ 2 + ((r / 2) ^ 2)⁻¹) *
      (t - (t - 3 * r ^ 2)) * U) :
    ℓ * Cp * r ^ 2 * I ≤ c₁ * (1 + 16 * B) ^ 3 * (r / 2) ^ (d + 2) := by
  have hκ0 : 0 < κ := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have e1 : C * ((Cη / (2 * κ * r - κ * r)) ^ 2 + ((r / 2) ^ 2)⁻¹) *
      (t - (t - 3 * r ^ 2)) = A := by
    rw [hA, show 2 * κ * r - κ * r = κ * r by ring]
    field_simp
    ring
  rw [e1] at h
  have h1 : c * I ≤ (1 + ℓ) * (1 + A) * (V * (2 * κ * r) ^ d) := by
    calc c * I ≤ (ℓ + A) * U := by linarith
      _ ≤ (ℓ + A) * (V * (2 * κ * r) ^ d) := by gcongr
      _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg hℓ0 hA0]
  have h2 : I ≤ (1 + ℓ) * (1 + A) * (V * (2 * κ * r) ^ d) / c := by
    rw [le_div_iff₀ hc]
    linarith
  have h3 : B * (1 + ℓ) ^ 2 ≤ (1 + 16 * B) ^ 3 := by
    rw [hℓ]
    nlinarith [mul_nonneg hB0 hB0, mul_nonneg (mul_nonneg hB0 hB0) hB0]
  calc ℓ * Cp * r ^ 2 * I
      ≤ ℓ * Cp * r ^ 2 * ((1 + ℓ) * (1 + A) * (V * (2 * κ * r) ^ d) / c) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (1 + ℓ) * Cp * r ^ 2 * ((1 + ℓ) * (1 + A) * (V * (2 * κ * r) ^ d) / c) := by
        gcongr
        linarith
    _ = c₁ * (B * (1 + ℓ) ^ 2) * (r / 2) ^ (d + 2) := by
        rw [hB, mul_pow (2 * κ) r d, div_pow]
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- the pointwise lower bound that follows from the bound of the logarithm -/
private lemma real_exp {h e H s : ℝ} (hh : 0 < h) (he : e = h * Real.exp (-(H + 2))) (hs : 0 ≤ s)
    (hl : Real.log (h / (s + e)) - 1 ≤ H) : e ≤ s := by
  have he0 : 0 < e := by rw [he]; positivity
  have h1 : h / (s + e) ≤ Real.exp (H + 1) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    linarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : h = e * Real.exp 1 * Real.exp (H + 1) := by
    rw [he, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  have h3 : e * Real.exp 1 ≤ s + e := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (H + 1))
    linarith
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

/-- the smallness of `β` that `logLike_exists` needs -/
private lemma real_scale {β r e : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 < e)
    (h : β * r ≤ e / 2) :
    9 * β ^ 2 ≤ ((r / 2) ^ 2)⁻¹ * e ^ 2 ∧ 3 * β ≤ ((r / 2) ^ 2)⁻¹ * e := by
  have h1 := mul_self_le_mul_self (mul_nonneg hβ hr.le) h
  have h2 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hβ hr.le)
  constructor
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [sq_nonneg e]
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith

/-- integration in time of a bound that holds on almost every time slice -/
private lemma time_step {F g : ℝ → ℝ} {K s s' t : ℝ} (hs : s ≤ s') (hK : 0 ≤ K)
    (hgi : IntegrableOn g (Ioc s t)) (hg : ∀ r, 0 ≤ g r)
    (h : ∀ᵐ r ∂volume.restrict (Ioc s' t), 0 ≤ F r ∧ F r ≤ K * g r) :
    ∫ r in Ioc s' t, F r ≤ K * ∫ r in Ioc s t, g r := by
  have hss : Ioc s' t ⊆ Ioc s t := Ioc_subset_Ioc_left hs
  have hgi' : IntegrableOn (fun r => K * g r) (Ioc s t) := hgi.const_mul K
  rw [← integral_const_mul]
  exact (integral_mono_of_nonneg (h.mono fun t ht => ht.1) (hgi'.mono_set hss)
    (h.mono fun t ht => ht.2)).trans (setIntegral_mono_set hgi'
      (.of_forall fun r => mul_nonneg hK (hg r)) (.of_forall hss))

/-- the space-time integral of `Φ(w) ^ 3` is bounded by the energy of `Φ(w)` -/
private lemma cube_bound {D : C2Domain d} {T : ℝ} {w : ℝ → E d → ℝ} {Dw Y : Fin d → ℝ → E d → ℝ}
    {f : ℝ → E d → ℝ} {lam Lam β : ℝ} (hw : Ell D T w Dw Y f lam Lam β)
    {x₀ : E d} {r t₀ κ c₁ C h ℓ Q : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t₀ - 4 * r ^ 2) (htT : t₀ ≤ T)
    (hp : ∀ (u : E d → ℝ) (Du : Fin d → E d → ℝ), H1 D u Du → ∀ S : Set (E d), MeasurableSet S →
        S ⊆ ball x₀ r → c₁ * r ^ d ≤ (om D).real S → (∀ᵐ x ∂om D, x ∈ S → u x = 0) →
        ∫ x in ball x₀ r, u x ^ 2 ∂om D ≤
          C * r ^ 2 * ∑ i, ∫ x in ball x₀ (κ * r), Du i x ^ 2 ∂om D)
    (hC : 0 ≤ C) {Φ Φ1 Φ2 : ℝ → ℝ} (hL : LogLike Φ Φ1 Φ2 β Q) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ s ∈ Icc (0 : ℝ) 1, Φ s ≤ ℓ) (hh : ∀ s, h ≤ s → Φ s = 0) {η : E d → ℝ}
    (hηc : Continuous η) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hη1 : ∀ x ∈ ball x₀ (κ * r), η x = 1)
    (h01 : ∀ t ∈ Icc (t₀ - 4 * r ^ 2) t₀, ∀ᵐ x ∂om D, x ∈ ball x₀ r → w t x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ t ∈ Icc (t₀ - 3 * r ^ 2) t₀,
      c₁ * r ^ d ≤ (om D).real (ball x₀ r ∩ {x | h ≤ w t x}))
    (hg : IntegrableOn (fun t => ∫ x, η x ^ 2 * ∑ i, (Φ1 (w t x) * Dw i t x) ^ 2 ∂om D)
      (Ioc (t₀ - 3 * r ^ 2) t₀)) :
    ∫ τ in Ioc (t₀ - 2 * (r / 2) ^ 2) t₀, ∫ x in ball x₀ (2 * (r / 2)), Φ (w τ x) ^ 3 ∂om D ≤
      ℓ * C * r ^ 2 * ∫ t in Ioc (t₀ - 3 * r ^ 2) t₀,
        ∫ x, η x ^ 2 * ∑ i, (Φ1 (w t x) * Dw i t x) ^ 2 ∂om D := by
  have hr2p : 0 < r ^ 2 := by positivity
  rw [show 2 * (r / 2) = r by ring]
  obtain ⟨M, hM⟩ := hw.bdd
  refine time_step (by linarith) (by positivity) hg (fun t => integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)) ?_
  have hsub := Chain.ae_Ioc (s := t₀ - 2 * (r / 2) ^ 2) (by linarith) htT
  filter_upwards [ae_mono hsub hw.par.h1, ae_mono hsub (ae_slice hM),
    ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3
  have h3' : t₀ - 3 * r ^ 2 ≤ t := by linarith [h3.1]
  exact slice_step hp hC hL hℓ0 hℓ hh hηc hη hη1 h1 h2 (h01 t ⟨by linarith, h3.2⟩)
    (hS t ⟨h3', h3.2⟩)

/-- a positive lower bound on the small cylinder for solutions with values in `[0, 1]` that are at
least `1/2` on half of the first cylinder -/
private lemma lower (D : C2Domain d) (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) : ∃ e K r₀ : ℝ, 0 < e ∧ e < 1 ∧ 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ x₀ ∈ closure D.carrier, ∀ r t₀ : ℝ, 0 < r → r ≤ r₀ → 0 ≤ t₀ - 4 * r ^ 2 → t₀ ≤ T →
      β * r ≤ e / 2 →
      (∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - 4 * r ^ 2) t₀ x₀ (K * r) → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1) →
      1 / 2 * (r ^ 2 * (om D).real (ball x₀ r)) ≤ (Qm D T).real
        (Cy (t₀ - 4 * r ^ 2) (t₀ - 4 * r ^ 2 + r ^ 2) x₀ r ∩ {z | 1 / 2 ≤ w z.1 z.2}) →
      ∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - r ^ 2 / 4) t₀ x₀ (r / 2) → e ≤ w z.1 z.2 := by
  obtain ⟨h, cs, r1, hh0, hh1, hcs, hr1, hr1', hspread⟩ := spread D hd hlam hLam
  obtain ⟨c₁, hc₁, hls⟩ := local_sup D hd hlam hLam
  obtain ⟨κ, r2, hκ, hr2, hr2', hpoi⟩ := poinc_part D
  obtain ⟨Cp, hCp, hpoi⟩ := hpoi cs hcs
  obtain ⟨c, C, hc, hC, hcac⟩ := cac1 D hlam hLam
  obtain ⟨Cη, hCη, hcut⟩ := cutoff d
  obtain ⟨V, hV, hvol⟩ := vol_upper D
  obtain ⟨A, hA⟩ : ∃ A, A = 3 * C * (Cη ^ 2 / κ ^ 2 + 4) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (1 + A) * Cp * (V * (2 * κ) ^ d) / c * 2 ^ (d + 2) / c₁ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = 3 + 16 * B := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = h * Real.exp (-(1 + 16 * B + 2)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have he0 : 0 < e := by rw [he]; positivity
  have heh : e < h := by
    rw [he]
    exact mul_lt_of_lt_one_right hh0 (Real.exp_lt_one_iff.mpr (by linarith))
  have hle : Real.log (h / e) = ℓ := by
    rw [he, div_mul_cancel_left₀ hh0.ne', ← Real.exp_neg, Real.log_exp, hℓ]
    ring
  obtain ⟨Φ, Φ1, Φ2, hΦ, hΦh, hΦb⟩ := logLike_exists he0 heh (by linarith)
  rw [hle] at hΦb
  refine ⟨e, 2 * κ, min r1 r2, he0, by linarith, by linarith, lt_min hr1 hr2,
    (min_le_left _ _).trans hr1', ?_⟩
  intro T w Dw Y f β hw hβ x₀ hx₀ r t₀ hr hrr ht0 htT hβr h01 hhalf
  have hr2p : 0 < r ^ 2 := by positivity
  have hr22 : 2 * (r / 2) = r := by ring
  have hr4 : t₀ - 4 * r ^ 2 + 4 * r ^ 2 = t₀ := by ring
  have hrle : r ≤ 1 := hrr.trans ((min_le_left _ _).trans hr1')
  have hκr : r ≤ 2 * κ * r := le_mul_of_one_le_left hr.le (by linarith)
  have hκr' : κ * r < 2 * κ * r := by linarith [mul_pos hκ0 hr]
  have hL : LogLike Φ Φ1 Φ2 β ((r / 2) ^ 2)⁻¹ :=
    hΦ _ _ hβ (real_scale hβ hr hrle he0 hβr).1 (real_scale hβ hr hrle he0 hβr).2
  have h01' : ∀ a ρ, t₀ - 4 * r ^ 2 ≤ a → ρ ≤ 2 * κ * r → ∀ᵐ z ∂Qm D T,
      z.1 ∈ Ioo a t₀ → z.2 ∈ ball x₀ ρ → 0 ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ 1 := fun a ρ ha hρ =>
    h01.mono fun z hz h1 h2 => hz ⟨Ioo_subset_Ioo_left ha h1, ball_subset_ball hρ h2⟩
  have hsl := slice01 hw.par measurableSet_ball ht0 (by linarith) htT (h01' _ _ le_rfl le_rfl)
  have hsp := hspread T w Dw Y f β hw hβ x₀ hx₀ r (t₀ - 4 * r ^ 2) hr
    (hrr.trans (min_le_left _ _)) ht0 (by linarith) (by linarith)
    ((h01' _ _ le_rfl hκr).mono fun z hz hzc =>
      hz ⟨hzc.1.1, hzc.1.2.trans_eq hr4⟩ hzc.2) hhalf
  obtain ⟨η, hηd, hη, hη1, hη0, hηG⟩ := hcut x₀ (κ * r) (2 * κ * r) (by positivity) hκr'
  obtain ⟨hgi, hen⟩ := hcac T w Dw Y f β hw hβ Φ Φ1 Φ2 _ (by positivity) hL η _
    (ball x₀ (2 * κ * r)) hηd (div_nonneg hCη (by linarith)) measurableSet_ball hη hη0 hηG
    (t₀ - 3 * r ^ 2) t₀ (by linarith) (by linarith) htT (h01' _ _ (by linarith) le_rfl)
  have hen := energy hL (fun s hs => (hΦb s hs).2) measurableSet_ball hη
    (fun x hx => (hη0 x hx).1) (hsl (t₀ - 3 * r ^ 2) ⟨by linarith, by linarith⟩)
    (hsl t₀ ⟨by linarith, le_rfl⟩) hen
  have hfin := real_choice d hc hC hCp hV hκ hc₁ hr hA hB hℓ
    (hvol x₀ (2 * κ * r) (by positivity)).1 hen
  have hsup := hls T w Dw Y f β hw hβ x₀ (r / 2) t₀ (by positivity) (by linarith)
    (by linarith) htT Φ Φ1 Φ2 hL
    ((h01' (t₀ - 4 * r ^ 2) r le_rfl hκr).mono fun z hz hzc => hz
      ⟨by linarith [hzc.1.1], hzc.1.2⟩ (by rw [← hr22]; exact hzc.2))
    (1 + 16 * B) (by linarith) ?_
  · filter_upwards [hsup, h01' (t₀ - 4 * r ^ 2) r le_rfl hκr] with z h1 h2 hz
    have hz1 : z.1 ∈ Ioo (t₀ - 4 * r ^ 2) t₀ := ⟨by linarith [hz.1.1], hz.1.2⟩
    have h3 := h2 hz1 (ball_subset_ball (by linarith) hz.2)
    exact real_exp hh0 he h3.1
      ((hΦb _ h3).1.trans (h1 ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩))
  · exact (cube_bound hw hr ht0 htT (hpoi x₀ hx₀ r hr (hrr.trans (min_le_right _ _))) hCp hL
      hℓ0.le (fun s hs => (hΦb s hs).2) hΦh hηd.continuous hη hη1
      (fun t ht => (hsl t ht).mono fun x hx hxb => hx (ball_subset_ball hκr hxb))
      (fun t ht => hsp t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hgi).trans hfin

/-- one of two sets that cover a cylinder fills at least half of it -/
private lemma half_cases {D : C2Domain d} {T a r : ℝ} {x₀ : E d} (ha : 0 ≤ a) (hb : a + r ^ 2 ≤ T)
    {P P' : Set (ℝ × E d)} (h : ∀ z, z ∈ P ∨ z ∈ P') :
    1 / 2 * (r ^ 2 * (om D).real (ball x₀ r)) ≤ (Qm D T).real (Cy a (a + r ^ 2) x₀ r ∩ P) ∨
      1 / 2 * (r ^ 2 * (om D).real (ball x₀ r)) ≤
        (Qm D T).real (Cy a (a + r ^ 2) x₀ r ∩ P') := by
  have h1 : (Qm D T).real (Cy a (a + r ^ 2) x₀ r) = r ^ 2 * (om D).real (ball x₀ r) := by
    rw [Cy, measureReal_prod_prod, measureReal_restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_real_Ioo_of_le (by nlinarith)]
    ring
  have h2 : (Qm D T).real (Cy a (a + r ^ 2) x₀ r) ≤
      (Qm D T).real (Cy a (a + r ^ 2) x₀ r ∩ P) + (Qm D T).real (Cy a (a + r ^ 2) x₀ r ∩ P') := by
    refine (measureReal_mono fun z hz => ?_).trans (measureReal_union_le _ _)
    exact (h z).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  linarith [hcon.1, hcon.2]

end Osc

/-- the oscillation of `w` decreases by a fixed factor on a smaller cylinder -/
private theorem osc (D : C2Domain d) (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) : ∃ γ C₀ K r₀ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C₀ ∧ 1 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (T : ℝ) (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ)
      (f : ℝ → E d → ℝ) (β : ℝ), Ell D T w Dw Y f lam Lam β → 0 ≤ β →
      ∀ x₀ ∈ closure D.carrier, ∀ r t₀ : ℝ, 0 < r → r ≤ r₀ → 0 ≤ t₀ - 4 * r ^ 2 → t₀ ≤ T →
      ∀ m W : ℝ, 0 < W → C₀ * β * r ≤ W →
      (∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - 4 * r ^ 2) t₀ x₀ (K * r) →
        m ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ m + W) →
      ∃ m' : ℝ, ∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - r ^ 2 / 4) t₀ x₀ (r / 2) →
        m' ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ m' + (1 - γ) * W := by
  obtain ⟨e, K, r₀, he0, he1, hK, hr0, hr1, hlow⟩ := Osc.lower D hd hlam hLam
  refine ⟨e, 2 / e, K, r₀, he0, he1, by positivity, hK, hr0, hr1, ?_⟩
  intro T w Dw Y f β hw hβ x₀ hx₀ r t₀ hr hrr ht0 htT m W hW hβW hb
  have hr2p : 0 < r ^ 2 := by positivity
  have hβ' : |W⁻¹| * β * r ≤ e / 2 := by
    rw [abs_of_pos (inv_pos.mpr hW), mul_assoc, inv_mul_le_iff₀ hW]
    calc β * r = e / 2 * (2 / e * β * r) := by field_simp
      _ ≤ e / 2 * W := by gcongr
      _ = _ := by ring
  have hβ'' : |-W⁻¹| * β * r ≤ e / 2 := by rwa [abs_neg]
  have hsmall : ∀ z : ℝ × E d, z ∈ Cy (t₀ - r ^ 2 / 4) t₀ x₀ (r / 2) →
      z ∈ Cy (t₀ - 4 * r ^ 2) t₀ x₀ (K * r) := fun z hz =>
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, ball_subset_ball (by nlinarith) hz.2⟩
  have hpt1 : ∀ s, W⁻¹ * s + -(W⁻¹ * m) = (s - m) / W := fun s => by ring
  have hpt2 : ∀ s, -W⁻¹ * s + W⁻¹ * (m + W) = (m + W - s) / W := fun s => by ring
  have h1 := hlow T _ _ _ _ _ (Osc.ell_affine hw W⁻¹ (-(W⁻¹ * m))) (by positivity) x₀ hx₀ r t₀
    hr hrr ht0 htT hβ' (hb.mono fun z hz hzc => by
      rw [hpt1, le_div_iff₀ hW, div_le_iff₀ hW]
      constructor <;> linarith [(hz hzc).1, (hz hzc).2])
  have h2 := hlow T _ _ _ _ _ (Osc.ell_affine hw (-W⁻¹) (W⁻¹ * (m + W))) (by positivity) x₀ hx₀
    r t₀ hr hrr ht0 htT hβ'' (hb.mono fun z hz hzc => by
      rw [hpt2, le_div_iff₀ hW, div_le_iff₀ hW]
      constructor <;> linarith [(hz hzc).1, (hz hzc).2])
  simp only [hpt1] at h1
  simp only [hpt2] at h2
  have hcov : ∀ z : ℝ × E d, z ∈ {z : ℝ × E d | 1 / 2 ≤ (w z.1 z.2 - m) / W} ∨
      z ∈ {z : ℝ × E d | 1 / 2 ≤ (m + W - w z.1 z.2) / W} := fun z => by
    simp only [mem_ofPred_eq, le_div_iff₀ hW]
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    linarith [hcon.1, hcon.2]
  rcases Osc.half_cases (D := D) (T := T) (x₀ := x₀) (r := r) ht0 (by linarith)
    hcov with h | h
  · refine ⟨m + e * W, ?_⟩
    filter_upwards [h1 h, hb] with z h3 h4 hz
    have h5 := h3 hz
    rw [le_div_iff₀ hW] at h5
    exact ⟨by linarith, by linarith [(h4 (hsmall z hz)).2]⟩
  · refine ⟨m, ?_⟩
    filter_upwards [h2 h, hb] with z h3 h4 hz
    have h5 := h3 hz
    rw [le_div_iff₀ hW] at h5
    exact ⟨(h4 (hsmall z hz)).1, by linarith⟩

end Reg

end

/-! ### Decay of the oscillation -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Dec

/-- a geometric decay `θ ^ n` at the scales `R * q ^ n` is a power of the scale -/
private lemma exists_exponent {q θ R W : ℝ} (hq : 0 < q) (hqθ : q < θ) (hθ : θ < 1) (hR : 0 < R)
    (hW : 0 ≤ W) : ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ e < 1 ∧ ∀ ρ : ℝ, 0 < ρ →
      (R ≤ ρ → W ≤ C * ρ ^ e) ∧
      (ρ < R → ∃ n : ℕ, ρ ≤ R * q ^ n ∧ W * θ ^ n ≤ C * ρ ^ e) := by
  have hθ0 : 0 < θ := hq.trans hqθ
  have hq1 : q < 1 := hqθ.trans hθ
  have hlq : Real.log q < 0 := Real.log_neg hq hq1
  have hlθ : Real.log θ < 0 := Real.log_neg hθ0 hθ
  have he : 0 < Real.log θ / Real.log q := div_pos_of_neg_of_neg hlθ hlq
  have he1 : Real.log θ / Real.log q < 1 := by
    rw [div_lt_one_of_neg hlq]
    exact Real.log_lt_log hq hqθ
  have hqe : q ^ (Real.log θ / Real.log q) = θ := by
    rw [Real.rpow_def_of_pos hq, mul_div_cancel₀ _ hlq.ne, Real.exp_log hθ0]
  generalize Real.log θ / Real.log q = e at he he1 hqe
  have hkey : ∀ ρ : ℝ, 0 < ρ → W / (θ * R ^ e) * ρ ^ e = W * ((ρ / R) ^ e / θ) := by
    intro ρ hρ
    rw [Real.div_rpow hρ.le hR.le]
    have := (Real.rpow_pos_of_pos hR e).ne'
    field_simp
  refine ⟨W / (θ * R ^ e), e, by positivity, he, he1, fun ρ hρ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hkey ρ hρ]
    refine le_mul_of_one_le_right hW ?_
    rw [one_le_div hθ0]
    exact hθ.le.trans (Real.one_le_rpow ((one_le_div hR).2 h) he.le)
  · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hR)
      ((div_le_one hR).2 h.le) hq hq1
    refine ⟨n, ?_, ?_⟩
    · rw [div_le_iff₀ hR] at h2
      linarith
    · rw [hkey ρ hρ]
      refine mul_le_mul_of_nonneg_left ?_ hW
      rw [le_div_iff₀ hθ0, ← pow_succ]
      have h3 : (q ^ (n + 1)) ^ e = θ ^ (n + 1) := by
        rw [← hqe, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
          ← Real.rpow_mul hq.le, mul_comm]
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) h1.le he.le

/-- monotonicity of the space-time sets `Cy` -/
private lemma Cy_subset {a a' b ρ ρ' : ℝ} {x₀ : E d} (ha : a' ≤ a) (hρ : ρ ≤ ρ') :
    Cy a b x₀ ρ ⊆ Cy a' b x₀ ρ' :=
  Set.prod_mono (Ioo_subset_Ioo_left ha) (ball_subset_ball hρ)

/-- a starting radius which is admissible for all centres with `δ ≤ t₀` -/
private lemma exists_radius {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ r₀ ∧ 4 * R ^ 2 ≤ δ := by
  refine ⟨min r₀ (√δ / 2), lt_min hr₀ (by positivity), min_le_left _ _, ?_⟩
  have h1 : min r₀ (√δ / 2) ≤ √δ / 2 := min_le_right _ _
  have h2 : 0 ≤ min r₀ (√δ / 2) := le_min hr₀.le (by positivity)
  calc 4 * min r₀ (√δ / 2) ^ 2 ≤ 4 * (√δ / 2) ^ 2 := by gcongr
    _ = √δ ^ 2 := by ring
    _ ≤ δ := (Real.sq_sqrt hδ.le).le

end Dec

/-- decay of the oscillation on all cylinders with top centre in `[δ, T] × Ω̄` -/
private theorem osc_decay (D : C2Domain d) (hd : 0 < d) {T δ lam Lam β M : ℝ} (hδ : 0 < δ)
    (hδT : δ < T)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hβ : 0 ≤ β) : ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ e < 1 ∧
      ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f : ℝ → E d → ℝ),
      Ell D T w Dw Y f lam Lam β → (∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M) →
      ∀ t₀ ∈ Icc δ T, ∀ x₀ ∈ closure D.carrier, ∀ ρ : ℝ, 0 < ρ →
        ∃ a : ℝ, ∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - ρ ^ 2) t₀ x₀ ρ →
          a ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ a + C * ρ ^ e := by
  have _hT : 0 < T := hδ.trans hδT
  obtain ⟨γ, C₀, K, r₀, hγ, hγ1, hC₀, hK, hr₀, -, H⟩ := osc D hd hlam hLam
  obtain ⟨R, hR, hRr, hRδ⟩ := Dec.exists_radius hr₀ hδ
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨q, hq, hqK, hq4⟩ : ∃ q : ℝ, 0 < q ∧ K * q = 1 / 4 ∧ q ≤ 1 / 4 := by
    refine ⟨1 / (4 * K), by positivity, by field_simp, ?_⟩
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨θ, hqθ, hγθ, hθ1⟩ : ∃ θ : ℝ, q < θ ∧ 1 - γ ≤ θ ∧ θ < 1 :=
    ⟨max (1 - γ) (1 / 2), lt_max_of_lt_right (by linarith), le_max_left _ _,
      max_lt (by linarith) (by norm_num)⟩
  have hθ0 : 0 < θ := hq.trans hqθ
  obtain ⟨W, hW, hWM, hWR⟩ : ∃ W : ℝ, 0 < W ∧ 2 * |M| ≤ W ∧ C₀ * β * R ≤ W := by
    have h1 : 0 ≤ C₀ * β * R := by positivity
    have h2 := abs_nonneg M
    exact ⟨2 * |M| + C₀ * β * R + 1, by linarith, by linarith, by linarith⟩
  obtain ⟨C, e, hC, he, he1, hCe⟩ := Dec.exists_exponent hq hqθ hθ1 hR hW.le
  refine ⟨C, e, hC, he, he1, fun w Dw Y f hE hM t₀ ht₀ x₀ hx₀ ρ hρ => ?_⟩
  have hbase : ∀ᵐ z ∂Qm D T, -|M| ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ -|M| + W := by
    filter_upwards [hM] with z hz
    have h1 := abs_le.1 (hz.trans (le_abs_self M))
    exact ⟨h1.1, by linarith [h1.2]⟩
  have hstep : ∀ n : ℕ, ∃ m : ℝ, ∀ᵐ z ∂Qm D T,
      z ∈ Cy (t₀ - 4 * (R * q ^ n) ^ 2) t₀ x₀ (K * (R * q ^ n)) →
        m ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ m + W * θ ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨-|M|, ?_⟩
      filter_upwards [hbase] with z hz _
      simpa using hz
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      have hr : 0 < R * q ^ n := by positivity
      have hrR : R * q ^ n ≤ R :=
        mul_le_of_le_one_right hR.le (pow_le_one₀ hq.le (by linarith))
      have hr2 : 4 * (R * q ^ n) ^ 2 ≤ δ := le_trans (by gcongr) hRδ
      have hqn : q ^ n ≤ θ ^ n := by gcongr
      have hsm : C₀ * β * (R * q ^ n) ≤ W * θ ^ n := by
        rw [← mul_assoc]
        exact mul_le_mul hWR hqn (by positivity) hW.le
      obtain ⟨m', hm'⟩ := H T w Dw Y f β hE hβ x₀ hx₀ (R * q ^ n) t₀ hr (hrR.trans hRr)
        (by linarith [ht₀.1]) ht₀.2 m (W * θ ^ n) (by positivity) hsm hm
      have hsub : Cy (t₀ - 4 * (R * q ^ (n + 1)) ^ 2) t₀ x₀ (K * (R * q ^ (n + 1))) ⊆
          Cy (t₀ - (R * q ^ n) ^ 2 / 4) t₀ x₀ (R * q ^ n / 2) := by
        have h1 : R * q ^ (n + 1) = q * (R * q ^ n) := by ring
        rw [h1]
        generalize R * q ^ n = r at hr
        refine Dec.Cy_subset ?_ ?_
        · have h2 : q * r ≤ 1 / 4 * r := by gcongr
          have h3 : (q * r) ^ 2 ≤ (1 / 4 * r) ^ 2 := by gcongr
          linarith
        · rw [← mul_assoc, hqK]
          linarith
      refine ⟨m', ?_⟩
      filter_upwards [hm'] with z hz hzC
      obtain ⟨h1, h2⟩ := hz (hsub hzC)
      refine ⟨h1, h2.trans ?_⟩
      have h3 : (1 - γ) * (W * θ ^ n) ≤ θ * (W * θ ^ n) := by gcongr
      have h4 : W * θ ^ (n + 1) = θ * (W * θ ^ n) := by ring
      linarith
  rcases le_or_gt R ρ with h | h
  · refine ⟨-|M|, ?_⟩
    filter_upwards [hbase] with z hz _
    exact ⟨hz.1, by linarith [hz.2, (hCe ρ hρ).1 h]⟩
  · obtain ⟨n, hn, hnC⟩ := (hCe ρ hρ).2 h
    obtain ⟨m, hm⟩ := hstep n
    refine ⟨m, ?_⟩
    have hsub : Cy (t₀ - ρ ^ 2) t₀ x₀ ρ ⊆
        Cy (t₀ - 4 * (R * q ^ n) ^ 2) t₀ x₀ (K * (R * q ^ n)) := by
      refine Dec.Cy_subset ?_ (hn.trans (le_mul_of_one_le_left (by positivity) hK))
      have h2 : ρ ^ 2 ≤ (R * q ^ n) ^ 2 := by gcongr
      linarith [sq_nonneg (R * q ^ n)]
    filter_upwards [hm] with z hz hzC
    obtain ⟨h1, h2⟩ := hz (hsub hzC)
    exact ⟨h1, by linarith⟩

end Reg

end

/-! ### Hölder continuous representatives -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

namespace Camp

/-- almost every point of `(0, T) × Ω` lies in `(0, T) × Ω` -/
private theorem ae_mem (D : C2Domain d) (T : ℝ) :
    ∀ᵐ z ∂Qm D T, z ∈ Ioo 0 T ×ˢ D.carrier := by
  have hD : IsOpen D.carrier := by
    rw [D.carrier_eq]
    exact isOpen_lt D.contDiff_ρ.continuous continuous_const
  rw [Qm, tm, om, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet)

/-- a property that holds almost everywhere holds at some point of each cylinder whose top centre
lies in `(0, T] × Ω̄` -/
private theorem exists_mem (D : C2Domain d) {T t₀ ρ : ℝ} {x₀ : E d} (h0 : 0 < t₀) (hT : t₀ ≤ T)
    (hx : x₀ ∈ closure D.carrier) (hρ : 0 < ρ) {p : ℝ × E d → Prop} (hp : ∀ᵐ z ∂Qm D T, p z) :
    ∃ z ∈ Cy (t₀ - ρ ^ 2) t₀ x₀ ρ, p z := by
  have hD : IsOpen D.carrier := by
    rw [D.carrier_eq]
    exact isOpen_lt D.contDiff_ρ.continuous continuous_const
  obtain ⟨x, hxD, hxd⟩ := Metric.mem_closure_iff.1 hx ρ hρ
  obtain ⟨τ, h1, h2⟩ := exists_between
    (show max (t₀ - ρ ^ 2) 0 < t₀ from max_lt (by linarith [pow_pos hρ 2]) h0)
  have ho : IsOpen (Cy (t₀ - ρ ^ 2) t₀ x₀ ρ ∩ Ioo 0 T ×ˢ D.carrier) :=
    (isOpen_Ioo.prod isOpen_ball).inter (isOpen_Ioo.prod hD)
  have hn : (Cy (t₀ - ρ ^ 2) t₀ x₀ ρ ∩ Ioo 0 T ×ˢ D.carrier).Nonempty :=
    ⟨(τ, x), ⟨⟨(le_max_left _ _).trans_lt h1, h2⟩, by rw [mem_ball']; exact hxd⟩,
      ⟨(le_max_right _ _).trans_lt h1, h2.trans_le hT⟩, hxD⟩
  rw [Qm, tm, om, Measure.prod_restrict,
    ae_restrict_iff' (measurableSet_Ioo.prod hD.measurableSet)] at hp
  by_contra hc
  push Not at hc
  refine (ho.measure_pos ((volume : Measure ℝ).prod (volume : Measure (E d))) hn).ne' ?_
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hp)
  exact fun h => hc z hz.1 (h hz.2)

/-- pairwise intersecting intervals `[a ρ, a ρ + g ρ]` have a common point -/
private theorem exists_common {a g : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → ∀ ρ', 0 < ρ' → a ρ ≤ a ρ' + g ρ') :
    ∃ b, ∀ ρ, 0 < ρ → a ρ ≤ b ∧ b ≤ a ρ + g ρ := by
  have hb : BddAbove (a '' Ioi 0) := by
    refine ⟨a 1 + g 1, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ 1 one_pos
  refine ⟨sSup (a '' Ioi 0), fun ρ hρ => ⟨le_csSup hb ⟨ρ, hρ, rfl⟩, ?_⟩⟩
  refine csSup_le ⟨a 1, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨ρ', hρ', rfl⟩
  exact h ρ' hρ' ρ hρ

/-- the intervals of two cylinders with the same top centre intersect -/
private theorem nested (D : C2Domain d) {T t₀ : ℝ} {x₀ : E d} (h0 : 0 < t₀) (hT : t₀ ≤ T)
    (hx : x₀ ∈ closure D.carrier) {w : ℝ → E d → ℝ} {a g : ℝ → ℝ}
    (h : ∀ ρ, 0 < ρ → ∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - ρ ^ 2) t₀ x₀ ρ →
      a ρ ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ a ρ + g ρ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    a ρ ≤ a ρ' + g ρ' := by
  obtain ⟨z, hz, h1, h2⟩ := exists_mem D h0 hT hx (lt_min hρ hρ') ((h ρ hρ).and (h ρ' hρ'))
  have hm : ∀ r, 0 < r → min ρ ρ' ≤ r → z ∈ Cy (t₀ - r ^ 2) t₀ x₀ r := fun r _ hle =>
    ⟨⟨by linarith [hz.1.1, pow_le_pow_left₀ (lt_min hρ hρ').le hle 2], hz.1.2⟩,
      ball_subset_ball hle hz.2⟩
  exact (h1 (hm ρ hρ (min_le_left _ _))).1.trans (h2 (hm ρ' hρ' (min_le_right _ _))).2

/-- the values attached to two centres differ by at most a power of their distance -/
private theorem compare (D : C2Domain d) {T δ C e : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {w b : ℝ → E d → ℝ} {a : ℝ → E d → ℝ → ℝ}
    (h : ∀ t ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ ρ, 0 < ρ →
      (∀ᵐ z ∂Qm D T, z ∈ Cy (t - ρ ^ 2) t x ρ →
        a t x ρ ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ a t x ρ + C * ρ ^ e) ∧
      a t x ρ ≤ b t x ∧ b t x ≤ a t x ρ + C * ρ ^ e)
    {t s : ℝ} (ht : t ∈ Icc δ T) (hs : s ∈ Icc δ T) (hts : t ≤ s) {x y : E d}
    (hx : x ∈ closure D.carrier) (hy : y ∈ closure D.carrier) :
    |b t x - b s y| ≤ C * (1 + 2 ^ e) * (‖x - y‖ ^ e + |t - s| ^ (e / 2)) := by
  have hR : 0 ≤ ‖x - y‖ ^ e + |t - s| ^ (e / 2) := by positivity
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = max ‖x - y‖ √|t - s| := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ (norm_nonneg _).trans (le_max_left _ _)
  have hxr : ‖x - y‖ ≤ r := hr ▸ le_max_left _ _
  have htr : √|t - s| ≤ r := hr ▸ le_max_right _ _
  have htr2 : |t - s| ≤ r ^ 2 := by
    rw [← Real.sq_sqrt (abs_nonneg (t - s))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htr 2
  have hre : r ^ e ≤ ‖x - y‖ ^ e + |t - s| ^ (e / 2) := by
    have h1 : √|t - s| ^ e = |t - s| ^ (e / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rcases max_choice ‖x - y‖ √|t - s| with hm | hm
    · rw [hr, hm]
      exact le_add_of_nonneg_right (by positivity)
    · rw [hr, hm, h1]
      exact le_add_of_nonneg_left (by positivity)
  rcases hr0.eq_or_lt with h0 | h0
  · have hxy : x = y := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      exact hxr.trans h0.symm.le
    have hst : t = s := by
      rw [← sub_eq_zero, ← abs_nonpos_iff]
      exact htr2.trans (by rw [← h0]; norm_num)
    rw [hxy, hst, sub_self, abs_zero, ← hxy, ← hst] at *
    positivity
  · obtain ⟨hp, hp1, hp2⟩ := h t ht x hx r h0
    obtain ⟨hq, hq1, hq2⟩ := h s hs y hy (2 * r) (by linarith)
    obtain ⟨z, hz, h1, h2⟩ := exists_mem D (hδ.trans_le ht.1) ht.2 hx h0 (hp.and hq)
    obtain ⟨h3, h4⟩ := h1 hz
    have hz' : z ∈ Cy (s - (2 * r) ^ 2) s y (2 * r) := by
      refine ⟨⟨?_, hz.1.2.trans_le hts⟩, ?_⟩
      · have := abs_le.1 htr2
        nlinarith [hz.1.1]
      · have h5 := mem_ball.1 hz.2
        rw [mem_ball]
        have h6 := dist_triangle z.2 x y
        rw [dist_eq_norm x y] at h6
        linarith
    obtain ⟨h5, h6⟩ := h2 hz'
    rw [Real.mul_rpow zero_le_two hr0] at hq2 h6
    have h7 : |b t x - b s y| ≤ C * r ^ e + C * (2 ^ e * r ^ e) := by
      rw [abs_le]
      constructor <;> linarith
    calc |b t x - b s y| ≤ C * r ^ e + C * (2 ^ e * r ^ e) := h7
      _ = C * (1 + 2 ^ e) * r ^ e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hre (by positivity)

/-- the values attached to the centres agree with the function almost everywhere -/
private theorem ae_eq (D : C2Domain d) {T δ C C' e : ℝ} (he : 0 < e)
    {w b : ℝ → E d → ℝ} {a : ℝ → E d → ℝ → ℝ}
    (h : ∀ t ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ ρ, 0 < ρ →
      (∀ᵐ z ∂Qm D T, z ∈ Cy (t - ρ ^ 2) t x ρ →
        a t x ρ ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ a t x ρ + C * ρ ^ e) ∧
      a t x ρ ≤ b t x ∧ b t x ≤ a t x ρ + C * ρ ^ e) (hC' : 0 ≤ C')
    (hb : ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ y ∈ closure D.carrier,
      |b t x - b s y| ≤ C' * (‖x - y‖ ^ e + |t - s| ^ (e / 2))) :
    ∀ᵐ z ∂Qm D T, δ ≤ z.1 → b z.1 z.2 = w z.1 z.2 := by
  have hD : IsOpen D.carrier := by
    rw [D.carrier_eq]
    exact isOpen_lt D.contDiff_ρ.continuous continuous_const
  have hm : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => Nat.one_div_pos_of_nat
  have hall : ∀ᵐ z ∂Qm D T, ∀ (q : ℚ) (n m : ℕ), (q : ℝ) ∈ Icc δ T →
      TopologicalSpace.denseSeq (E d) n ∈ closure D.carrier →
      z ∈ Cy ((q : ℝ) - (1 / ((m : ℝ) + 1)) ^ 2) q (TopologicalSpace.denseSeq (E d) n)
        (1 / ((m : ℝ) + 1)) →
      |b q (TopologicalSpace.denseSeq (E d) n) - w z.1 z.2| ≤ C * (1 / ((m : ℝ) + 1)) ^ e := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hq : (q : ℝ) ∈ Icc δ T
    · by_cases hn : TopologicalSpace.denseSeq (E d) n ∈ closure D.carrier
      · obtain ⟨h1, h2, h3⟩ := h q hq _ hn _ (hm m)
        filter_upwards [h1] with z hz _ _ hzc
        obtain ⟨h4, h5⟩ := hz hzc
        rw [abs_le]
        constructor <;> linarith
      · exact Eventually.of_forall fun z _ h' => absurd h' hn
    · exact Eventually.of_forall fun z h' => absurd h' hq
  filter_upwards [hall, ae_mem D T] with z hz hzm hδz
  have hzD : z.2 ∈ closure D.carrier := subset_closure hzm.2
  have hlim : Tendsto (fun m : ℕ => (C' * 2 + C) * (1 / ((m : ℝ) + 1)) ^ e) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := e) (Or.inr he.le)
    rw [Real.zero_rpow he.ne'] at h1
    simpa using h1.const_mul (C' * 2 + C)
  have hle : |b z.1 z.2 - w z.1 z.2| ≤ 0 := by
    refine ge_of_tendsto' hlim fun m => ?_
    obtain ⟨r, hr⟩ : ∃ r, r = 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ hm m
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show z.1 < min (z.1 + r ^ 2) T from lt_min (by linarith [pow_pos hr0 2]) hzm.1.2)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (E d)).exists_mem_open
      (hD.inter isOpen_ball) ⟨z.2, hzm.2, mem_ball_self hr0⟩
    have hqI : (q : ℝ) ∈ Icc δ T := ⟨hδz.trans hq1.le, hq2.le.trans (min_le_right _ _)⟩
    have hqr : (q : ℝ) < z.1 + r ^ 2 := hq2.trans_le (min_le_left _ _)
    have h1 := hz q n m hqI (subset_closure hn.1)
    rw [← hr] at h1 ⊢
    have h2 := h1 ⟨⟨by linarith, hq1⟩, mem_ball_comm.1 hn.2⟩
    have h3 := hb z.1 ⟨hδz, hzm.1.2.le⟩ q hqI z.2 hzD _ (subset_closure hn.1)
    have h4 : ‖z.2 - TopologicalSpace.denseSeq (E d) n‖ ^ e ≤ r ^ e := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ he.le
      rw [← dist_eq_norm]
      exact (mem_ball'.1 hn.2).le
    have h5 : |z.1 - q| ^ (e / 2) ≤ r ^ e := by
      have h6 : |z.1 - q| ≤ r ^ 2 := by
        rw [abs_le]
        constructor <;> linarith [pow_pos hr0 2]
      refine (Real.rpow_le_rpow (abs_nonneg _) h6 (by linarith)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    have h7 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add h4 h5) hC')
    calc |b z.1 z.2 - w z.1 z.2| ≤ _ := abs_sub_le _ (b q (TopologicalSpace.denseSeq (E d) n)) _
      _ ≤ C' * (r ^ e + r ^ e) + C * r ^ e := add_le_add h7 h2
      _ = (C' * 2 + C) * r ^ e := by ring
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)

end Camp

/-- a function whose oscillation on all cylinders with top centre in `[δ, T] × Ω̄` is bounded by a
power of the radius agrees almost everywhere with a function that is Hölder continuous there -/
private theorem campanato (D : C2Domain d) {T δ C e : ℝ} (hδ : 0 < δ) (hδT : δ < T) (hC : 0 ≤ C)
    (he : 0 < e) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : ℝ → E d → ℝ,
      (∀ t₀ ∈ Icc δ T, ∀ x₀ ∈ closure D.carrier, ∀ ρ : ℝ, 0 < ρ →
        ∃ a : ℝ, ∀ᵐ z ∂Qm D T, z ∈ Cy (t₀ - ρ ^ 2) t₀ x₀ ρ →
          a ≤ w z.1 z.2 ∧ w z.1 z.2 ≤ a + C * ρ ^ e) →
      ∃ w' : ℝ → E d → ℝ, (∀ᵐ z ∂Qm D T, w' z.1 z.2 = w z.1 z.2) ∧
        ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ y ∈ closure D.carrier,
          |w' t x - w' s y| ≤ C' * (‖x - y‖ ^ e + |t - s| ^ (e / 2)) := by
  have _ := hδT
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  refine ⟨C * (1 + 2 ^ e), by positivity, fun w hw => ?_⟩
  choose! a ha using hw
  have hex : ∀ t x, ∃ b, t ∈ Icc δ T → x ∈ closure D.carrier → ∀ ρ, 0 < ρ →
      a t x ρ ≤ b ∧ b ≤ a t x ρ + C * ρ ^ e := by
    intro t x
    by_cases h : t ∈ Icc δ T ∧ x ∈ closure D.carrier
    · obtain ⟨b, hb⟩ := Camp.exists_common (a := a t x) (g := fun ρ => C * ρ ^ e)
        fun ρ hρ ρ' hρ' => Camp.nested D (hδ.trans_le h.1.1) h.1.2 h.2 (ha t h.1 x h.2) hρ hρ'
      exact ⟨b, fun _ _ => hb⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose b hb using hex
  have hab := fun t ht x hx ρ hρ => And.intro (ha t ht x hx ρ hρ) (hb t x ht hx ρ hρ)
  have hcmp : ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ y ∈ closure D.carrier,
      |b t x - b s y| ≤ C * (1 + 2 ^ e) * (‖x - y‖ ^ e + |t - s| ^ (e / 2)) := by
    intro t ht s hs x hx y hy
    rcases le_total t s with hts | hts
    · exact Camp.compare D hδ hC hab ht hs hts hx hy
    · rw [abs_sub_comm, norm_sub_rev, abs_sub_comm t s]
      exact Camp.compare D hδ hC hab hs ht hts hy hx
  classical
  refine ⟨fun t x => if δ ≤ t then b t x else w t x, ?_, ?_⟩
  · filter_upwards [Camp.ae_eq D he hab (by positivity) hcmp] with z hz
    by_cases h : δ ≤ z.1
    · rw [ite_eq_left h, hz h]
    · rw [ite_eq_right h]
  · intro t ht s hs x hx y hy
    beta_reduce
    rw [ite_eq_left ht.1, ite_eq_left hs.1]
    exact hcmp t ht s hs x hx y hy

end Reg

end

/-! ### Interior and boundary Hölder continuity -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

/-- Hölder continuity away from the initial time, with uniform constants -/
private theorem holder (D : C2Domain d) (hd : 0 < d) {T δ lam Lam β M : ℝ} (hδ : 0 < δ)
    (hδT : δ < T)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hβ : 0 ≤ β) : ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ e < 1 ∧
      ∀ (w : ℝ → E d → ℝ) (Dw Y : Fin d → ℝ → E d → ℝ) (f : ℝ → E d → ℝ),
      Ell D T w Dw Y f lam Lam β → (∀ᵐ z ∂Qm D T, |w z.1 z.2| ≤ M) →
      ∃ w' : ℝ → E d → ℝ, (∀ᵐ z ∂Qm D T, w' z.1 z.2 = w z.1 z.2) ∧
        ∀ t ∈ Icc δ T, ∀ s ∈ Icc δ T, ∀ x ∈ closure D.carrier, ∀ y ∈ closure D.carrier,
          |w' t x - w' s y| ≤ C * (‖x - y‖ ^ e + |t - s| ^ (e / 2)) := by
  obtain ⟨C, e, hC, he, he1, h⟩ := osc_decay D hd (M := M) hδ hδT hlam hLam hβ
  obtain ⟨C', hC', h'⟩ := campanato D hδ hδT hC he
  exact ⟨C', e, hC', he, he1, fun w Dw Y f hw hM => h' w (h w Dw Y f hw hM)⟩

end Reg

end

/-! ### Proof of the main theorem -/

section

open MeasureTheory Set Filter Function Metric
open scoped Topology ENNReal NNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob

namespace Reg

variable {d : ℕ}

open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

/-- an essentially bounded function is bounded almost everywhere -/
private theorem ae_bdd_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f ⊤ μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, |f x| ≤ C := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ?_⟩
  have h := ae_le_eLpNormEssSup (f := f) (μ := μ)
  filter_upwards [h] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable,
    ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
  exact hx

end Reg

end

/-! ### The main theorem -/

section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open Domains.Biology.CancerGenomics.LactateDamageControl (C2Domain)
open Sob Reg

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-- **Boundedness and Hölder continuity of weak solutions** (Fornoni, Propositions 4.1, 4.4 and
4.5). Assume `N ∈ {2, 3}`, `Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`,
hypotheses A1–A7, B7 (`P` bounded), no chemotaxis (`χ = 0`), controls `u, v ∈ L^∞(Q_T)` and
initial data `φ₀, σ₀ ∈ L^∞(Ω)` (so A8 and A9 hold). Then there is `C₀` with `|φ| ≤ C₀` and
`|σ| ≤ C₀` a.e. on `Q_T` for every weak solution `(φ, μ, σ)` on `(0, T)`
(`Model.IsWeakSolution`); and for every `δ ∈ (0, T)` there are `C` and `β ∈ (0, 1)` such that
every weak solution agrees a.e. on `Q_T` with functions `φ', σ'` satisfying
`|φ'(t, x) - φ'(s, y)| + |σ'(t, x) - σ'(s, y)| ≤ C (‖x - y‖^β + |t - s|^{β/2})` for all
`t, s ∈ [δ, T]` and `x, y ∈ Ω̄`. The Hölder estimate is stated away from `t = 0`, since
`L^∞` initial data need not be continuous.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Propositions 4.1, 4.4 and 4.5. -/
public theorem weak_solution_bounded_holder (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB7 : M.B7) (hχ : M.χ = 0) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ₀ σ₀ : (ℝ^N) → ℝ} (hφ₀ : MemLp φ₀ ⊤ (volume.restrict M.Ω))
    (hσ₀ : MemLp σ₀ ⊤ (volume.restrict M.Ω)) :
    (∃ C₀ : ℝ, ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ →
      ∀ᵐ z ∂(cylinder M.Ω M.T), |φ z.1 z.2| ≤ C₀ ∧ |σ z.1 z.2| ≤ C₀) ∧
    ∀ δ : ℝ, 0 < δ → δ < M.T → ∃ C β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (φ μ σ : ℝ → (ℝ^N) → ℝ) (Dφ Dμ Dσ : ℝ → (ℝ^N) → ℝ^N),
      M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ →
      ∃ φ' σ' : ℝ → (ℝ^N) → ℝ,
        (∀ᵐ z ∂(cylinder M.Ω M.T), φ' z.1 z.2 = φ z.1 z.2 ∧ σ' z.1 z.2 = σ z.1 z.2) ∧
        ∀ t ∈ Icc δ M.T, ∀ s ∈ Icc δ M.T, ∀ x ∈ closure M.Ω, ∀ y ∈ closure M.Ω,
          |φ' t x - φ' s y| + |σ' t x - σ' s y| ≤ C * (‖x - y‖ ^ β + |t - s| ^ (β / 2)) := by
  let D : C2Domain N := ⟨M.Ω, ρΩ, hΩ.2.2.1, hΩ.2.2.2.1, hΩ.2.1, hΩ.1, hΩ.2.2.2.2⟩
  have hD : M.Ω = D.carrier := rfl
  have hN0 : 0 < N := by omega
  have hfin : IsFiniteMeasure (volume.restrict M.Ω) := om_finite D
  obtain ⟨c₀, C₂, hc⟩ := co_of_hyp M D hD hT hM hB7 hχ
  obtain ⟨k, Ck, C₁, -, hC₁, hk, hsol⟩ := sol_of_weak M D hD hT hM hB7 hχ
  obtain ⟨Uu, hUu⟩ := ae_bdd_of_memLp_top hu
  obtain ⟨Uv, hUv⟩ := ae_bdd_of_memLp_top hv
  obtain ⟨Bφ, hBφ⟩ := ae_bdd_of_memLp_top hφ₀
  obtain ⟨Bσ, hBσ⟩ := ae_bdd_of_memLp_top hσ₀
  have hUV : ∀ᵐ z ∂Qm D M.T, |u z.1 z.2| ≤ max Uu Uv ∧ |v z.1 z.2| ≤ max Uu Uv := by
    filter_upwards [hUu, hUv] with z h1 h2
    exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_right _ _)⟩
  obtain ⟨K, lam, Lam, β, hlam, hLam, hβ, hell⟩ :=
    sol_ell M D hN (U := max Uu Uv) (Φ0 := max Bφ Bσ) hc hC₁ hk
  have key (φ μ σ : ℝ → (EuclideanSpace ℝ (Fin N)) → ℝ)
      (Dφ Dμ Dσ : ℝ → (EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N))
      (h : M.IsWeakSolution u v φ₀ σ₀ φ μ σ Dφ Dμ Dσ) :
      (∀ᵐ z ∂Qm D M.T, |φ z.1 z.2| ≤ K ∧ |σ z.1 z.2| ≤ K) ∧
      (∃ f, Ell D M.T φ (fun i t x => Dφ t x i) (fun i t x => Dμ t x i) f lam Lam β) ∧
      ∃ f, Ell D M.T σ (fun i t x => Dσ t x i) (fun i t x => Dσ t x i) f lam Lam β := by
    obtain ⟨hS, hφ0, hσ0⟩ := hsol u v hu hv φ₀ σ₀ (hφ₀.mono_exponent le_top)
      (hσ₀.mono_exponent le_top) φ μ σ Dφ Dμ Dσ h
    refine hell u v φ μ σ _ _ _ hS hUV ?_
    filter_upwards [hφ0, hσ0, hBφ, hBσ] with x h1 h2 h3 h4
    rw [h1, h2]
    exact ⟨h3.trans (le_max_left _ _), h4.trans (le_max_right _ _)⟩
  refine ⟨⟨K, fun φ μ σ Dφ Dμ Dσ h => (key φ μ σ Dφ Dμ Dσ h).1⟩, fun δ hδ hδT => ?_⟩
  obtain ⟨C, e, hC, he, he1, hH⟩ := holder D hN0 (M := K) hδ hδT hlam hLam hβ
  refine ⟨2 * C, e, he, he1, fun φ μ σ Dφ Dμ Dσ h => ?_⟩
  obtain ⟨hb, ⟨f, hf⟩, g, hg⟩ := key φ μ σ Dφ Dμ Dσ h
  obtain ⟨φ', h1, h2⟩ := hH φ _ _ f hf (hb.mono fun z hz => hz.1)
  obtain ⟨σ', h3, h4⟩ := hH σ _ _ g hg (hb.mono fun z hz => hz.2)
  refine ⟨φ', σ', ?_, fun t ht s hs x hx y hy => ?_⟩
  · filter_upwards [h1, h3] with z hz hz'
    exact ⟨hz, hz'⟩
  · have := h2 t ht s hs x hx y hy
    have := h4 t ht s hs x hx y hy
    linarith

end

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
