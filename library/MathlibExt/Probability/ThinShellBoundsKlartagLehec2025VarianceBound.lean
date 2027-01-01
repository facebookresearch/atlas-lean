/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellCubeBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.ThinShellBoundsUniformCubeIsotropicVariance
public import MathlibExt.Probability.ThinShellBoundsKlartag2007aWidthBound

import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.Distributions.GaussianDensity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dimension-free bound on the thin-shell variance

`MathlibExt.Probability.ThinShell.klartagLehec2025_variance_bound` bounds the normalized radius
variance of every isotropic log-concave probability measure on `ℝⁿ`, `n ≥ 1`, by a universal
constant.

The proof works with the measures `μ_{s, y}` with density proportional to
`exp (⟨y, x⟩ - s ‖x‖ ^ 2 / 2)` relative to an isotropic log-concave law `μ` with bounded support.
Write `A` for the covariance matrix of `μ_{s, y}`, and `E_s` for the average over the perturbed
point `y = s x + √s g` (conditionally Gaussian given `x`), where `x` has law `μ` and `g` is an
independent standard Gaussian vector.

* The potential `Tr (A ^ 2 * (A * (1 + √s A)⁻¹) ^ 48)` satisfies a differential inequality along
  `E_s`, so its average is at most a constant times `n` for `0 < s ≤ 1`. The second derivative of
  the function `λ ^ 2 * (λ / (1 + √s λ)) ^ 48` is increasing in `λ`, so the third moments in the
  drift are bounded one eigenvalue of `A` at a time. For each eigenvalue this uses an improved
  Lichnerowicz inequality for the image of `μ_{s, y}` under a linear map which contracts the
  eigenvectors with larger eigenvalues. That inequality is proved by Bochner's formula and the
  density of the range of the generator.
* It follows that `E_s Tr ((A - 1) ^ 2)` is at most a constant times `n √s` for `0 < s ≤ 1`.
* For a vector field `φ` with `C¹` components whose components and first partial derivatives have
  polynomial growth, the average of `∑ i, Cov (φ i, x i)` changes in `s` through the trace of the
  product of the matrix `Cov (φ i, x k)` with `A`. The two previous points and the Poincaré
  inequality for `μ_{s, y}` bound `(∑ i, ∫ x i * φ i x ∂μ) ^ 2` by a constant times
  `n * ∑ i, ∑ j, ∫ (∂ j (φ i)) ^ 2 ∂μ`.
* For the gradient `φ` of a test function `u`, Bochner's formula and the density of the range of
  the generator turn this into the bound on the variance of `‖x‖ ^ 2`, first for laws with bounded
  support. The general case follows by truncation to balls, an affine renormalisation and Fatou's
  lemma.

## Main results

* `MathlibExt.Probability.ThinShell.klartagLehec2025_variance_bound`: there is a real `C > 0` such
  that for every `n ≥ 1` and every isotropic log-concave measure `μ` on `ℝⁿ` the normalized radius
  variance of `μ` is at most `C`.

## References

* B. Klartag and J. Lehec, *Thin-shell bounds via parallel coupling*, arXiv:2507.15495v1 (2025),
  Theorem 1.1. The constant is not optimized or made explicit.
* Klartag, Ars Inveniendi Analytica (2023), Paper 4, for the improved Lichnerowicz inequality.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.ThinShell

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)
local notation "Mt" n => Matrix (Fin n) (Fin n) ℝ

/-! ### Second-order data of functions of time and space -/

section

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- the `i`-th coordinate vector -/
private noncomputable abbrev ee {n : ℕ} (i : Fin n) : 𝔼 n := EuclideanSpace.single i (1 : ℝ)

/-- polynomial growth in the space variable, locally uniform in time, with spatial continuity -/
private def PG {n : ℕ} (I : Set ℝ) (f : ℝ → (𝔼 n) → ℝ) : Prop :=
  (∀ s ∈ I, Continuous (f s)) ∧ ∀ a b, Icc a b ⊆ I → ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ s ∈ Icc a b, ∀ y, |f s y| ≤ C * (1 + ‖y‖) ^ k

section PG

variable {n : ℕ} {I : Set ℝ} {f g : ℝ → (𝔼 n) → ℝ}

private theorem PG.add (hf : PG I f) (hg : PG I g) : PG I (fun s y => f s y + g s y) := by
  refine ⟨fun s hs => (hf.1 s hs).add (hg.1 s hs), fun a b hab => ?_⟩
  obtain ⟨C, k, hC, h⟩ := hf.2 a b hab
  obtain ⟨D, l, hD, h'⟩ := hg.2 a b hab
  refine ⟨C + D, k + l, by positivity, fun s hs y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have e1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + l) := pow_le_pow_right₀ h1 (by omega)
  have e2 : (1 + ‖y‖) ^ l ≤ (1 + ‖y‖) ^ (k + l) := pow_le_pow_right₀ h1 (by omega)
  calc |f s y + g s y| ≤ |f s y| + |g s y| := abs_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ (k + l) + D * (1 + ‖y‖) ^ (k + l) :=
      add_le_add ((h s hs y).trans (mul_le_mul_of_nonneg_left e1 hC))
        ((h' s hs y).trans (mul_le_mul_of_nonneg_left e2 hD))
    _ = _ := by ring

private theorem PG.mul (hf : PG I f) (hg : PG I g) : PG I (fun s y => f s y * g s y) := by
  refine ⟨fun s hs => (hf.1 s hs).mul (hg.1 s hs), fun a b hab => ?_⟩
  obtain ⟨C, k, hC, h⟩ := hf.2 a b hab
  obtain ⟨D, l, hD, h'⟩ := hg.2 a b hab
  refine ⟨C * D, k + l, by positivity, fun s hs y => ?_⟩
  rw [abs_mul]
  calc |f s y| * |g s y| ≤ (C * (1 + ‖y‖) ^ k) * (D * (1 + ‖y‖) ^ l) :=
      mul_le_mul (h s hs y) (h' s hs y) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem PG.const (c : ℝ) : PG I (fun _ (_ : 𝔼 n) => c) :=
  ⟨fun _ _ => continuous_const, fun _ _ _ => ⟨|c|, 0, abs_nonneg _, fun s _ y => by simp⟩⟩

private theorem PG.time : PG I (fun s (_ : 𝔼 n) => s) :=
  ⟨fun _ _ => continuous_const, fun a b _ => ⟨|a| + |b|, 0, by positivity, fun s hs y => by
    simp only [pow_zero, mul_one]
    exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, hs.1],
      by linarith [le_abs_self b, abs_nonneg a, hs.2]⟩⟩⟩

private theorem PG.const_mul (c : ℝ) (hf : PG I f) : PG I (fun s y => c * f s y) :=
    (PG.const c).mul hf

private theorem PG.sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → (𝔼 n) → ℝ} (h : ∀ i, PG I (f i)) :
    PG I (fun s y => ∑ i ∈ S, f i s y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using PG.const (n := n) (I := I) 0
  | insert a S ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

private theorem PG.of_bdd (hc : ∀ s ∈ I, Continuous (f s)) (C : ℝ) (h : ∀ s ∈ I, ∀ y, |f s y| ≤ C) :
    PG I f :=
  ⟨hc, fun a b hab => ⟨|C|, 0, abs_nonneg _, fun s hs y => by
    simpa using (h s (hab hs) y).trans (le_abs_self C)⟩⟩

private theorem PG.of_le (hc : ∀ s ∈ I, Continuous (f s)) (hg : PG I g)
    (h : ∀ s ∈ I, ∀ y, |f s y| ≤ |g s y|) : PG I f :=
  ⟨hc, fun a b hab => by
    obtain ⟨D, l, hD, h'⟩ := hg.2 a b hab
    exact ⟨D, l, hD, fun s hs y => (h s (hab hs) y).trans (h' s hs y)⟩⟩

private theorem PG.congr (hf : PG I f) (h : ∀ s ∈ I, ∀ y, g s y = f s y) : PG I g :=
  .of_le (fun s hs => by rw [funext (h s hs)]; exact hf.1 s hs) hf (fun s hs y => by rw [h s hs y])

private theorem PG.mono {J : Set ℝ} (hf : PG I f) (h : J ⊆ I) : PG J f :=
  ⟨fun s hs => hf.1 s (h hs), fun a b hab => hf.2 a b (hab.trans h)⟩

end PG

/-- second-order data of a function of time and space -/
private structure Jet (n : ℕ) where
  F : ℝ → (𝔼 n) → ℝ
  Ft : ℝ → (𝔼 n) → ℝ
  F1 : Fin n → ℝ → (𝔼 n) → ℝ
  F2 : Fin n → ℝ → (𝔼 n) → ℝ

/-- chain rule along all curves -/
private def CurveD {n : ℕ} (I : Set ℝ) (F Ft : ℝ → (𝔼 n) → ℝ) (F1 : Fin n → ℝ → (𝔼 n) → ℝ) : Prop :=
  ∀ (σ : ℝ → ℝ) (c : ℝ → 𝔼 n) (σ' : ℝ) (c' : 𝔼 n) (τ : ℝ), σ τ ∈ I →
    HasDerivAt σ σ' τ → HasDerivAt c c' τ →
    HasDerivAt (fun t => F (σ t) (c t)) (σ' * Ft (σ τ) (c τ) + ∑ i, c' i * F1 i (σ τ) (c τ)) τ

private structure Jet.Good {n : ℕ} (I : Set ℝ) (a : Jet n) : Prop where
  d : CurveD I a.F a.Ft a.F1
  dd : ∀ i, ∀ s ∈ I, ∀ y, HasDerivAt (fun t : ℝ => a.F1 i s (y + t • ee i)) (a.F2 i s y) 0
  pF : PG I a.F
  pt : PG I a.Ft
  p1 : ∀ i, PG I (a.F1 i)
  p2 : ∀ i, PG I (a.F2 i)

private theorem CurveD.line {n : ℕ} {I : Set ℝ} {F Ft : ℝ → (𝔼 n) → ℝ} {F1 : Fin n → ℝ → (𝔼 n) → ℝ}
    (h : CurveD I F Ft F1) (i : Fin n) {s : ℝ} (hs : s ∈ I) (y : 𝔼 n) :
    HasDerivAt (fun t : ℝ => F s (y + t • ee i)) (F1 i s y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • ee i) (ee i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ee i)).const_add y
  have := h (fun _ => s) _ 0 (ee i) 0 hs (hasDerivAt_const _ _) h1
  convert this using 1
  simp

namespace Jet

variable {n : ℕ} {I : Set ℝ}

private def add (a b : Jet n) : Jet n :=
  ⟨fun s y => a.F s y + b.F s y, fun s y => a.Ft s y + b.Ft s y,
    fun i s y => a.F1 i s y + b.F1 i s y, fun i s y => a.F2 i s y + b.F2 i s y⟩

private def mul (a b : Jet n) : Jet n :=
  ⟨fun s y => a.F s y * b.F s y, fun s y => a.Ft s y * b.F s y + a.F s y * b.Ft s y,
    fun i s y => a.F1 i s y * b.F s y + a.F s y * b.F1 i s y,
    fun i s y => a.F2 i s y * b.F s y + 2 * (a.F1 i s y * b.F1 i s y) + a.F s y * b.F2 i s y⟩

private def const (c : ℝ) : Jet n := ⟨fun _ _ => c, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

private def time : Jet n := ⟨fun s _ => s, fun _ _ => 1, fun _ _ _ => 0, fun _ _ _ => 0⟩

private def comp (g g1 g2 : ℝ → ℝ) (a : Jet n) : Jet n :=
  ⟨fun s y => g (a.F s y), fun s y => g1 (a.F s y) * a.Ft s y,
    fun i s y => g1 (a.F s y) * a.F1 i s y,
    fun i s y => g2 (a.F s y) * a.F1 i s y ^ 2 + g1 (a.F s y) * a.F2 i s y⟩

private theorem Good.add {a b : Jet n} (ha : a.Good I) (hb : b.Good I) : (a.add b).Good I where
  d := fun σ c σ' c' τ hI h1 h2 => by
    refine ((ha.d σ c σ' c' τ hI h1 h2).add (hb.d σ c σ' c' τ hI h1 h2)).congr_deriv ?_
    simp only [Jet.add, mul_add, Finset.sum_add_distrib]; ring
  dd := fun i s hs y => (ha.dd i s hs y).add (hb.dd i s hs y)
  pF := ha.pF.add hb.pF
  pt := ha.pt.add hb.pt
  p1 := fun i => (ha.p1 i).add (hb.p1 i)
  p2 := fun i => (ha.p2 i).add (hb.p2 i)

private theorem Good.mul {a b : Jet n} (ha : a.Good I) (hb : b.Good I) : (a.mul b).Good I where
  d := fun σ c σ' c' τ hI h1 h2 => by
    refine ((ha.d σ c σ' c' τ hI h1 h2).mul (hb.d σ c σ' c' τ hI h1 h2)).congr_deriv ?_
    simp only [Jet.mul, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
    have e1 : ∀ i, c' i * (a.F1 i (σ τ) (c τ) * b.F (σ τ) (c τ)) =
      c' i * a.F1 i (σ τ) (c τ) * b.F (σ τ) (c τ) := fun i => by ring
    have e2 : ∀ i, c' i * (a.F (σ τ) (c τ) * b.F1 i (σ τ) (c τ)) =
      a.F (σ τ) (c τ) * (c' i * b.F1 i (σ τ) (c τ)) := fun i => by ring
    simp only [e1, e2]; ring
  dd := fun i s hs y => by
    refine (((ha.dd i s hs y).mul (hb.d.line i hs y)).add
      ((ha.d.line i hs y).mul (hb.dd i s hs y))).congr_deriv ?_
    simp only [Jet.mul, zero_smul, add_zero]; ring
  pF := ha.pF.mul hb.pF
  pt := (ha.pt.mul hb.pF).add (ha.pF.mul hb.pt)
  p1 := fun i => ((ha.p1 i).mul hb.pF).add (ha.pF.mul (hb.p1 i))
  p2 := fun i => (((ha.p2 i).mul hb.pF).add (((ha.p1 i).mul (hb.p1 i)).const_mul 2)).add
    (ha.pF.mul (hb.p2 i))

private theorem Good.const (c : ℝ) : (Jet.const c : Jet n).Good I where
  d := fun σ c' σ' c'' τ hI h1 h2 => by simpa [Jet.const] using hasDerivAt_const τ c
  dd := fun i s hs y => by simpa [Jet.const] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  pF := .const c
  pt := .const 0
  p1 := fun i => .const 0
  p2 := fun i => .const 0

private theorem Good.time : (Jet.time : Jet n).Good I where
  d := fun σ c' σ' c'' τ hI h1 h2 => by simpa [Jet.time] using h1
  dd := fun i s hs y => by simpa [Jet.time] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  pF := .time
  pt := .const 1
  p1 := fun i => .const 0
  p2 := fun i => .const 0

private theorem Good.comp {a : Jet n} (ha : a.Good I) (g g1 g2 : ℝ → ℝ)
    (h1 : ∀ s ∈ I, ∀ y, HasDerivAt g (g1 (a.F s y)) (a.F s y))
    (h2 : ∀ s ∈ I, ∀ y, HasDerivAt g1 (g2 (a.F s y)) (a.F s y))
    (p0 : PG I (fun s y => g (a.F s y))) (p1 : PG I (fun s y => g1 (a.F s y)))
    (p2 : PG I (fun s y => g2 (a.F s y))) : (a.comp g g1 g2).Good I where
  d := fun σ c σ' c' τ hI e1 e2 => by
    refine (HasDerivAt.comp τ (h1 _ hI _) (ha.d σ c σ' c' τ hI e1 e2)).congr_deriv ?_
    simp only [Jet.comp, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  dd := fun i s hs y => by
    have hz : a.F s (y + (0 : ℝ) • ee i) = a.F s y := by simp
    have k1 : HasDerivAt (fun t : ℝ => g1 (a.F s (y + t • ee i)))
        (g2 (a.F s y) * a.F1 i s y) 0 :=
      HasDerivAt.comp (0 : ℝ) (by rw [hz]; exact h2 s hs y) (ha.d.line i hs y)
    refine (k1.mul (ha.dd i s hs y)).congr_deriv ?_
    simp only [Jet.comp, zero_smul, add_zero]; ring
  pF := p0
  pt := p1.mul ha.pt
  p1 := fun i => p1.mul (ha.p1 i)
  p2 := fun i => ((p2.mul ((ha.p1 i).mul (ha.p1 i))).congr (fun s _ y => by ring)).add
    (p1.mul (ha.p2 i))

private theorem Good.mono {J : Set ℝ} {a : Jet n} (ha : a.Good I) (h : J ⊆ I) : a.Good J where
  d := fun σ c σ' c' τ hI => ha.d σ c σ' c' τ (h hI)
  dd := fun i s hs => ha.dd i s (h hs)
  pF := ha.pF.mono h
  pt := ha.pt.mono h
  p1 := fun i => (ha.p1 i).mono h
  p2 := fun i => (ha.p2 i).mono h

/-- carré du champ -/
private def Γ (a b : Jet n) (s : ℝ) (y : 𝔼 n) : ℝ := ∑ i, a.F1 i s y * b.F1 i s y

/-- generator with drift `b` -/
private noncomputable def L (b : Fin n → ℝ → (𝔼 n) → ℝ) (a : Jet n) (s : ℝ) (y : 𝔼 n) : ℝ :=
  a.Ft s y + (1 / 2) * ∑ i, a.F2 i s y + ∑ i, b i s y * a.F1 i s y

variable (b : Fin n → ℝ → (𝔼 n) → ℝ)

private theorem L_add (a c : Jet n) (s y) : (a.add c).L b s y = a.L b s y + c.L b s y := by
  simp only [L, Jet.add, Finset.sum_add_distrib, mul_add]; ring

private theorem L_mul (a c : Jet n) (s y) :
    (a.mul c).L b s y = a.F s y * c.L b s y + c.F s y * a.L b s y + Γ a c s y := by
  simp only [L, Γ, Jet.mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have e1 : ∀ i, b i s y * (a.F1 i s y * c.F s y) = c.F s y * (b i s y * a.F1 i s y) :=
    fun i => by ring
  have e2 : ∀ i, b i s y * (a.F s y * c.F1 i s y) = a.F s y * (b i s y * c.F1 i s y) :=
    fun i => by ring
  have e3 : ∀ i, 1 / 2 * (a.F2 i s y * c.F s y) = c.F s y * (1 / 2 * a.F2 i s y) :=
    fun i => by ring
  have e4 : ∀ i, 1 / 2 * (a.F s y * c.F2 i s y) = a.F s y * (1 / 2 * c.F2 i s y) :=
    fun i => by ring
  have e5 : ∀ i, 1 / 2 * (2 * (a.F1 i s y * c.F1 i s y)) = a.F1 i s y * c.F1 i s y :=
    fun i => by ring
  simp only [e1, e2, e3, e4, e5]; ring

private theorem L_const (c : ℝ) (s y) : (Jet.const c : Jet n).L b s y = 0 := by simp [L, Jet.const]

private theorem Good.pL {a : Jet n} (ha : a.Good I) (hb : ∀ i, PG I (b i)) : PG I (a.L b) :=
  (ha.pt.add ((PG.sum _ ha.p2).const_mul _)).add (PG.sum _ fun i => (hb i).mul (ha.p1 i))

end Jet

end

/-! ### Gaussian calculus and the time derivative along the localisation process -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

variable {n : ℕ}

/-- standard Gaussian -/
private noncomputable abbrev gs (n : ℕ) : Measure (𝔼 n) := stdGaussian (𝔼 n)

private noncomputable abbrev ρg (g : 𝔼 n) : ℝ := MetaMathlibExt.stdGaussianPDFReal g

private theorem gint (h : (𝔼 n) → ℝ) : ∫ g, h g ∂(gs n) = ∫ g, ρg g * h g := by
  rw [gs, MetaMathlibExt.stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul₀]
  · simp [ENNReal.toReal_ofReal (MetaMathlibExt.stdGaussianPDFReal_nonneg _)]
  · exact MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal.aemeasurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem gintble (h : (𝔼 n) → ℝ) : Integrable h (gs n) ↔ Integrable (fun g => ρg g * h g) :=
    by
  rw [gs, MetaMathlibExt.stdGaussian_eq_withDensity,
    integrable_withDensity_iff_integrable_smul']
  · simp [ENNReal.toReal_ofReal (MetaMathlibExt.stdGaussianPDFReal_nonneg _)]
  · exact MetaMathlibExt.measurable_stdGaussianPDFReal.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem ρg_shift (g v : 𝔼 n) :
    ρg (g - v) = ρg g * Real.exp (inner ℝ g v - ‖v‖ ^ 2 / 2) := by
  simp only [ρg, MetaMathlibExt.stdGaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [norm_sub_sq_real]; ring

private theorem gshift (G : (𝔼 n) → ℝ) (v : 𝔼 n) :
    ∫ g, G (g + v) ∂(gs n) = ∫ g, G g * Real.exp (inner ℝ g v - ‖v‖ ^ 2 / 2) ∂(gs n) := by
  rw [gint, gint, ← integral_sub_right_eq_self _ v]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [sub_add_cancel, ρg_shift]; ring

private theorem gshift_int {G : (𝔼 n) → ℝ} {v : 𝔼 n} (h : Integrable (fun g => G (g + v)) (gs n)) :
    Integrable (fun g => G g * Real.exp (inner ℝ g v - ‖v‖ ^ 2 / 2)) (gs n) := by
  rw [gintble] at h ⊢
  refine (h.comp_sub_right v).congr (ae_of_all _ fun g => ?_)
  simp only [sub_add_cancel, ρg_shift]; ring

private theorem gpow (k : ℕ) : Integrable (fun g : 𝔼 n => (1 + ‖g‖) ^ k) (gs n) := by
  have h : MemLp (fun g : 𝔼 n => 1 + ‖g‖) k (gs n) :=
    (memLp_const 1).add (IsGaussian.memLp_id (gs n) k (by simp)).norm
  have := h.integrable_norm_pow'
  refine this.congr (ae_of_all _ fun g => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

private theorem gint_of_bd {f : (𝔼 n) → ℝ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (h : ∀ g, |f g| ≤ C * (1 + ‖g‖) ^ k) : Integrable f (gs n) :=
  ((gpow k).const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

private theorem ρg_line (g : 𝔼 n) (i : Fin n) :
    HasLineDerivAt ℝ (ρg : (𝔼 n) → ℝ) (-(g i) * ρg g) g (ee i) := by
  unfold HasLineDerivAt
  simp only [ρg, MetaMathlibExt.stdGaussianPDFReal]
  have h1 : HasDerivAt (fun t : ℝ => ‖g + t • ee i‖ ^ 2) (2 * g i) 0 := by
    have e : ∀ t : ℝ, ‖g + t • ee i‖ ^ 2 = ‖g‖ ^ 2 + 2 * (t * g i) + t ^ 2 := fun t => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul]
      simp [EuclideanSpace.inner_single_right]
    simp only [e]
    refine (((((hasDerivAt_id' (0 : ℝ)).mul_const (g i)).const_mul 2).const_add (‖g‖ ^ 2)).add
      ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)).congr_deriv ?_
    simp
  have h2 := ((h1.fun_neg.div_const 2).exp).const_mul (((√(2 * Real.pi)) ^ Fintype.card (Fin n))⁻¹)
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

/-- Gaussian integration by parts in one coordinate -/
private theorem stein {u u' : (𝔼 n) → ℝ} (i : Fin n) (hu : Continuous u) (hu' : Continuous u')
    {C : ℝ} {k : ℕ} (h : ∀ g, |u g| ≤ C * (1 + ‖g‖) ^ k) (h' : ∀ g, |u' g| ≤ C * (1 + ‖g‖) ^ k)
    (hd : ∀ g, HasDerivAt (fun t : ℝ => u (g + t • ee i)) (u' g) 0) :
    ∫ g, g i * u g ∂(gs n) = ∫ g, u' g ∂(gs n) := by
  have i1 : Integrable (fun g : 𝔼 n => g i * u g) (gs n) := by
    refine gint_of_bd (C := C) (k := k + 1) (by fun_prop) fun g => ?_
    rw [abs_mul, pow_succ]
    have h2 : |g i| ≤ 1 + ‖g‖ := by
      have := PiLp.norm_apply_le g i
      rw [Real.norm_eq_abs] at this; linarith
    calc |g i| * |u g| ≤ (1 + ‖g‖) * (C * (1 + ‖g‖) ^ k) :=
        mul_le_mul h2 (h g) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have i2 := gint_of_bd hu' h'
  have i3 := gint_of_bd hu h
  rw [gint, gint]
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (𝔼 n))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := u) (f' := u') (g := ρg) (g' := fun g => -(g i) * ρg g) (v := ee i)
    (by simpa [mul_comm] using (gintble _).1 i2)
    (by
      refine ((gintble _).1 i1).neg.congr (ae_of_all _ fun g => ?_)
      simp only [Pi.neg_apply, ContinuousLinearMap.mul_apply']; ring)
    (by simpa [mul_comm] using (gintble _).1 i3)
    (fun g _ => hd g) (fun g _ => ρg_line g i)
  simp only [ContinuousLinearMap.mul_apply'] at key
  have e1 : ∫ g, ρg g * (g i * u g) = - ∫ g, u g * (-(g i) * ρg g) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun g => by ring)
  rw [e1, key, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun g => by ring)

private noncomputable def wt (s : ℝ) (y x : 𝔼 n) : ℝ := Real.exp (inner ℝ y x - s * ‖x‖ ^ 2 / 2)

private noncomputable def Zt (μ : Measure (𝔼 n)) (φ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) : ℝ :=
  ∫ x, φ x * wt s y x ∂μ

private noncomputable def mt (μ : Measure (𝔼 n)) (φ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) : ℝ :=
  Zt μ φ s y / Zt μ (fun _ => 1) s y

/-- measurable and essentially bounded -/
private def Bd (μ : Measure (𝔼 n)) (φ : (𝔼 n) → ℝ) : Prop :=
  Measurable φ ∧ ∃ C, ∀ᵐ x ∂μ, |φ x| ≤ C

/-- expectation along the localisation process -/
private noncomputable def Ev (μ : Measure (𝔼 n)) (f : ℝ → (𝔼 n) → ℝ) (s : ℝ) : ℝ :=
  ∫ p : (𝔼 n) × (𝔼 n), f s (s • p.1 + √s • p.2) ∂(μ.prod (gs n))

section

variable {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem ae_fst (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) : ∀ᵐ p ∂(μ.prod (gs n)), ‖p.1‖ ≤ R :=
  Measure.quasiMeasurePreserving_fst.ae hR

private theorem prod_int {f : (𝔼 n) × (𝔼 n) → ℝ} (hf : AEStronglyMeasurable f (μ.prod (gs n)))
    {C : ℝ} {k : ℕ} (h : ∀ᵐ p ∂(μ.prod (gs n)), |f p| ≤ C * (1 + ‖p.2‖) ^ k) :
    Integrable f (μ.prod (gs n)) :=
  (((gpow k).comp_snd μ).const_mul C).mono' hf h

private theorem growth_shift {s R C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hR0 : 0 ≤ R) (hs : 0 ≤ s) {x g : 𝔼 n}
    (hx : ‖x‖ ≤ R) :
    C * (1 + ‖s • x + √s • g‖) ^ k ≤ C * ((1 + s * R + √s) ^ k) * (1 + ‖g‖) ^ k := by
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
  have h1 : ‖s • x + √s • g‖ ≤ s * R + √s * ‖g‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hs]; exact mul_le_mul_of_nonneg_left hx hs
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [norm_nonneg g, Real.sqrt_nonneg s, mul_nonneg (mul_nonneg hs hR0) (norm_nonneg g)]

private theorem ev_intg (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {f : (𝔼 n) → ℝ} (hf : Continuous f)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (h : ∀ y, |f y| ≤ C * (1 + ‖y‖) ^ k) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p : (𝔼 n) × (𝔼 n) => f (s • p.1 + √s • p.2)) (μ.prod (gs n)) := by
  refine prod_int (C := C * (1 + s * R + √s) ^ k) (k := k)
    (by fun_prop) ?_
  filter_upwards [ae_fst hR] with p hp
  exact (h _).trans (growth_shift hC hR0 hs hp)

omit [IsProbabilityMeasure μ] in
private theorem Bd.mul {φ ψ : (𝔼 n) → ℝ} (h1 : Bd μ φ) (h2 : Bd μ ψ) : Bd μ (fun x => φ x * ψ x) :=
    by
  obtain ⟨m1, C, hC⟩ := h1
  obtain ⟨m2, D, hD⟩ := h2
  refine ⟨m1.mul m2, |C| * |D|, ?_⟩
  filter_upwards [hC, hD] with x h1 h2
  rw [abs_mul]
  exact mul_le_mul (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _)) (abs_nonneg _)
    (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
private theorem Bd.const (c : ℝ) : Bd μ (fun _ => c) := ⟨measurable_const, |c|, ae_of_all _ fun
    _ => le_rfl⟩

omit [IsProbabilityMeasure μ] in
private theorem Bd.coord (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (i : Fin n) : Bd μ (fun x => x i) := by
  refine ⟨by fun_prop, R, ?_⟩
  filter_upwards [hR] with x hx
  have := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at this; linarith

omit [IsProbabilityMeasure μ] in
private theorem Bd.nsq (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) : Bd μ (fun x => ‖x‖ ^ 2) := by
  refine ⟨by fun_prop, R ^ 2, ?_⟩
  filter_upwards [hR] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private theorem Bd.integrable {φ : (𝔼 n) → ℝ} (h : Bd μ φ) : Integrable φ μ := by
  obtain ⟨m, C, hC⟩ := h
  exact Integrable.of_bound m.aestronglyMeasurable C hC

private theorem wt_le (_ : 0 ≤ R) {s : ℝ} {y x : 𝔼 n} (hx : ‖x‖ ≤ R) :
    wt s y x ≤ Real.exp (‖y‖ * R + |s| * R ^ 2 / 2) := by
  unfold wt
  apply Real.exp_le_exp.2
  have h1 : inner ℝ y x ≤ ‖y‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h2 : -(s * ‖x‖ ^ 2) ≤ |s| * R ^ 2 := by
    calc -(s * ‖x‖ ^ 2) = (-s) * ‖x‖ ^ 2 := by ring
      _ ≤ |s| * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (neg_le_abs s) (by positivity)
      _ ≤ |s| * R ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
          (abs_nonneg _)
  linarith

private theorem wt_pos (s : ℝ) (y x : 𝔼 n) : 0 < wt s y x := Real.exp_pos _

omit [IsProbabilityMeasure μ] in
private theorem wt_bd (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) : Bd μ (wt s y) := by
  refine ⟨by unfold wt; fun_prop, Real.exp (‖y‖ * R + |s| * R ^ 2 / 2), ?_⟩
  filter_upwards [hR] with x hx
  rw [abs_of_pos (wt_pos _ _ _)]; exact wt_le hR0 hx

private theorem Z1_pos (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    0 < Zt μ (fun _ => 1) s y := by
  unfold Zt
  simp only [one_mul]
  rw [integral_pos_iff_support_of_nonneg (fun x => (wt_pos _ _ _).le) (wt_bd hR0 hR s y).integrable]
  have : Function.support (wt s y) = univ := by
    ext x; simp [(wt_pos s y x).ne']
  rw [this]; simp

private theorem mt_abs_le (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, |φ x| ≤ C) (s : ℝ) (y : 𝔼 n) : |mt μ φ s y| ≤ C := by
  have hZ := Z1_pos hR0 hR s y
  unfold mt
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  unfold Zt
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((Bd.const 1).mul (wt_bd hR0 hR s y)).integrable.const_mul C) ?_
  filter_upwards [hC] with x hx
  simp only [one_mul, abs_mul, abs_of_pos (wt_pos s y x)]
  exact mul_le_mul_of_nonneg_right hx (wt_pos _ _ _).le

/-- Bayes formula: conditioning on the process -/
private theorem tower_aux (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {ψ : (𝔼 n) → ℝ} (hψ : Bd μ ψ)
    {H : (𝔼 n) → ℝ} (hH : Continuous H) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hHb : ∀ y, |H y| ≤ C * (1 + ‖y‖) ^ k) {s : ℝ} (hs : 0 ≤ s) :
    ∫ p : (𝔼 n) × (𝔼 n), ψ p.1 * H (s • p.1 + √s • p.2) ∂(μ.prod (gs n)) =
      ∫ g, H (√s • g) * Zt μ ψ s (√s • g) ∂(gs n) := by
  have hi : Integrable (fun p : (𝔼 n) × (𝔼 n) => ψ p.1 * H (s • p.1 + √s • p.2))
      (μ.prod (gs n)) := by
    obtain ⟨m, D, hD⟩ := hψ
    refine (ev_intg hR0 hR hH hC hHb hs).bdd_mul (c := D) (f := fun p : (𝔼 n) × (𝔼 n) => ψ p.1)
      (m.comp measurable_fst).aestronglyMeasurable ?_
    exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := gs n)).ae hD
  have e0 : ∀ x g : 𝔼 n, s • x + √s • g = √s • (g + √s • x) := fun x g => by
    rw [smul_add, smul_smul, Real.mul_self_sqrt hs, add_comm]
  have e1 : ∀ x g : 𝔼 n, Real.exp (inner ℝ g (√s • x) - ‖√s • x‖ ^ 2 / 2) = wt s (√s • g) x := by
    intro x g
    unfold wt
    rw [inner_smul_right, inner_smul_left, norm_smul, mul_pow, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    simp
  have hslice : ∀ x, ∫ g, ψ x * H (s • x + √s • g) ∂(gs n) =
      ∫ g, ψ x * (H (√s • g) * wt s (√s • g) x) ∂(gs n) := by
    intro x
    rw [integral_const_mul, integral_const_mul]
    congr 1
    simp only [e0, ← e1]
    exact gshift (fun g => H (√s • g)) (√s • x)
  have hm : AEStronglyMeasurable (fun p : (𝔼 n) × (𝔼 n) =>
      ψ p.1 * (H (√s • p.2) * wt s (√s • p.2) p.1)) (μ.prod (gs n)) := by
    have := hψ.1
    refine Measurable.aestronglyMeasurable ?_
    unfold wt; fun_prop
  have hi2 : Integrable (fun p : (𝔼 n) × (𝔼 n) =>
      ψ p.1 * (H (√s • p.2) * wt s (√s • p.2) p.1)) (μ.prod (gs n)) := by
    rw [integrable_prod_iff hm]
    have hi' := (integrable_prod_iff hi.aestronglyMeasurable).1 hi
    constructor
    · refine ae_of_all _ fun x => ?_
      have hj : Integrable (fun g => H (√s • g) * wt s (√s • g) x) (gs n) := by
        simp only [← e1]
        refine gshift_int (G := fun g => H (√s • g)) ?_
        simp only [← e0]
        refine gint_of_bd (C := C * (1 + s * ‖x‖ + √s) ^ k) (k := k) (by fun_prop) fun g => ?_
        exact (hHb _).trans (growth_shift hC (norm_nonneg x) hs le_rfl)
      exact hj.const_mul (ψ x)
    · refine hi'.2.congr (ae_of_all _ fun x => ?_)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (wt_pos _ _ _)]
      rw [integral_const_mul, integral_const_mul]
      congr 1
      simp only [e0, ← e1]
      exact gshift (fun g => |H (√s • g)|) (√s • x)
  rw [integral_prod _ hi]
  simp only [hslice]
  rw [← integral_prod (fun p : (𝔼 n) × (𝔼 n) => ψ p.1 * (H (√s • p.2) * wt s (√s • p.2) p.1)) hi2,
    integral_prod_symm _ hi2]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  unfold Zt
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem Zt_eq (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (ψ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) :
    Zt μ ψ s y = mt μ ψ s y * Zt μ (fun _ => 1) s y := by
  unfold mt; rw [div_mul_cancel₀ _ (Z1_pos hR0 hR s y).ne']

private theorem tower (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {ψ : (𝔼 n) → ℝ} (hψ : Bd μ ψ)
    {H : (𝔼 n) → ℝ} (hH : Continuous H) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hHb : ∀ y, |H y| ≤ C * (1 + ‖y‖) ^ k) {s : ℝ} (hs : 0 ≤ s) (hm : Continuous (mt μ ψ s)) :
    ∫ p : (𝔼 n) × (𝔼 n), ψ p.1 * H (s • p.1 + √s • p.2) ∂(μ.prod (gs n)) =
      ∫ p : (𝔼 n) × (𝔼 n), mt μ ψ s (s • p.1 + √s • p.2) * H (s • p.1 + √s • p.2)
        ∂(μ.prod (gs n)) := by
  obtain ⟨D, hD⟩ := hψ.2
  have h2 := tower_aux (μ := μ) hR0 hR (Bd.const 1) (H := fun y => mt μ ψ s y * H y) (hm.mul hH)
    (C := |D| * C) (k := k) (by positivity) (fun y => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul ((mt_abs_le hR0 hR hD s y).trans (le_abs_self _)) (hHb y) (abs_nonneg _)
        (abs_nonneg _)) hs
  simp only [one_mul] at h2
  rw [tower_aux hR0 hR hψ hH hC hHb hs, h2]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [Zt_eq hR0 hR ψ]; ring

private theorem PG.at {I : Set ℝ} {f : ℝ → (𝔼 n) → ℝ} (h : PG I f) {s : ℝ} (hs : s ∈ I) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ y, |f s y| ≤ C * (1 + ‖y‖) ^ k := by
  obtain ⟨C, k, hC, hb⟩ := h.2 s s (by simpa using hs)
  exact ⟨C, k, hC, hb s ⟨le_rfl, le_rfl⟩⟩

private theorem PG.Ev_int (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {I : Set ℝ} {f : ℝ → (𝔼 n) → ℝ}
    (h : PG I f) {s : ℝ} (hs : s ∈ I) (hs0 : 0 ≤ s) :
    Integrable (fun p : (𝔼 n) × (𝔼 n) => f s (s • p.1 + √s • p.2)) (μ.prod (gs n)) := by
  obtain ⟨C, k, hC, hb⟩ := h.at hs
  exact ev_intg hR0 hR (h.1 s hs) hC hb hs0

/-- conditional means of the coordinates -/
private noncomputable abbrev bt (μ : Measure (𝔼 n)) (i : Fin n) : ℝ → (𝔼 n) → ℝ := mt μ (fun x =>
    x i)

/-- the time derivative of expectations along the localisation process -/
private theorem Ev_deriv (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hb : ∀ i, PG univ (bt μ i))
    {a : Jet n} (ha : a.Good (Ioi 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Ev μ a.F) (Ev μ (a.L (bt μ)) s) s := by
  -- the raw derivative
  let D : ℝ → (𝔼 n) × (𝔼 n) → ℝ := fun r p => a.Ft r (r • p.1 + √r • p.2) +
    ∑ i, (p.1 i + p.2 i / (2 * √r)) * a.F1 i r (r • p.1 + √r • p.2)
  have hsub : Icc (s / 2) (2 * s) ⊆ Ioi 0 := fun r hr => by
    have := hr.1; change 0 < r; linarith
  have hcurve : ∀ r ∈ Ioi (0 : ℝ), ∀ p : (𝔼 n) × (𝔼 n),
      HasDerivAt (fun t : ℝ => a.F t (t • p.1 + √t • p.2)) (D r p) r := by
    intro r hr p
    have h1 : HasDerivAt (fun t : ℝ => t • p.1 + √t • p.2) (p.1 + (1 / (2 * √r)) • p.2) r := by
      refine HasDerivAt.add ?_ ?_
      · simpa using (hasDerivAt_id r).smul_const p.1
      · exact (Real.hasDerivAt_sqrt (ne_of_gt hr)).smul_const p.2
    refine (ha.d id _ 1 _ r hr (hasDerivAt_id r) h1).congr_deriv ?_
    simp only [D, one_mul, id]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- bounds
  obtain ⟨C0, k0, hC0, hB0⟩ := ha.pt.2 _ _ hsub
  have h1' : ∀ i, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ s_1 ∈ Icc (s / 2) (2 * s), ∀ y, |a.F1 i s_1 y| ≤ C * (1 + ‖y‖) ^ k :=
    fun i => (ha.p1 i).2 _ _ hsub
  choose C1 k1 hC1 hB1 using h1'
  let M : ℝ := 1 + 2 * s * R + √(2 * s)
  have hM : 0 ≤ M := by positivity
  let bound : (𝔼 n) × (𝔼 n) → ℝ := fun p => C0 * M ^ k0 * (1 + ‖p.2‖) ^ k0 +
    ∑ i, (R + 1 / (2 * √(s / 2))) * (C1 i * M ^ k1 i) * (1 + ‖p.2‖) ^ (k1 i + 1)
  have hbi : Integrable bound (μ.prod (gs n)) := by
    refine (((gpow k0).comp_snd μ).const_mul _).add (integrable_finsetSum _ fun i _ => ?_)
    exact ((gpow (k1 i + 1)).comp_snd μ).const_mul _
  have hgr : ∀ r ∈ Icc (s / 2) (2 * s), ∀ p : (𝔼 n) × (𝔼 n), ‖p.1‖ ≤ R → ∀ C : ℝ, 0 ≤ C → ∀ k : ℕ,
      C * (1 + ‖r • p.1 + √r • p.2‖) ^ k ≤ C * M ^ k * (1 + ‖p.2‖) ^ k := by
    intro r hr p hp C hC k
    have hr0 : 0 ≤ r := (hsub hr).le
    refine (growth_shift hC hR0 hr0 hp).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ k) hC) (by positivity)
    have h1 : r * R ≤ 2 * s * R := mul_le_mul_of_nonneg_right hr.2 hR0
    have h2 : √r ≤ √(2 * s) := Real.sqrt_le_sqrt hr.2
    simp only [M]; linarith
  have hDb : ∀ᵐ p ∂(μ.prod (gs n)), ∀ r ∈ Icc (s / 2) (2 * s), ‖D r p‖ ≤ bound p := by
    filter_upwards [ae_fst hR] with p hp r hr
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((hB0 r hr _).trans (hgr r hr p hp _ hC0 _)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have hr0 : 0 < r := hsub hr
    have h1 : |p.1 i + p.2 i / (2 * √r)| ≤ (R + 1 / (2 * √(s / 2))) * (1 + ‖p.2‖) := by
      have c1 := PiLp.norm_apply_le p.1 i
      have c2 := PiLp.norm_apply_le p.2 i
      rw [Real.norm_eq_abs] at c1 c2
      have c3 : √(s / 2) ≤ √r := Real.sqrt_le_sqrt hr.1
      have c4 : 0 < √(s / 2) := Real.sqrt_pos.2 (by linarith)
      have c5 : |p.2 i / (2 * √r)| ≤ 1 / (2 * √(s / 2)) * ‖p.2‖ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √r), div_mul_eq_mul_div, one_mul]
        exact div_le_div₀ (norm_nonneg _) c2 (by positivity) (by linarith)
      have c6 : 0 ≤ 1 / (2 * √(s / 2)) := by positivity
      refine (abs_add_le _ _).trans ?_
      nlinarith [norm_nonneg p.2, mul_nonneg hR0 (norm_nonneg p.2)]
    have h2 := (hB1 i r hr _).trans (hgr r hr p hp _ (hC1 i) (k1 i))
    calc |p.1 i + p.2 i / (2 * √r)| * |a.F1 i r (r • p.1 + √r • p.2)|
        ≤ ((R + 1 / (2 * √(s / 2))) * (1 + ‖p.2‖)) * (C1 i * M ^ k1 i * (1 + ‖p.2‖) ^ k1 i) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hcF1 : ∀ i, Continuous (a.F1 i s) := fun i => (ha.p1 i).1 s hs
  have hcFt : Continuous (a.Ft s) := ha.pt.1 s hs
  have hDcont : Continuous (D s) := by
    simp only [D]
    refine (hcFt.comp (by fun_prop)).add (continuous_finsetSum _ fun i _ => ?_)
    exact (by fun_prop : Continuous fun p : (𝔼 n) × (𝔼 n) => p.1 i + p.2 i / (2 * √s)).mul
      ((hcF1 i).comp (by fun_prop))
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.prod (gs n))
    (F := fun t p => a.F t (t • p.1 + √t • p.2)) (F' := D) (bound := bound) (x₀ := s)
    (s := Icc (s / 2) (2 * s)) (Icc_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      have := ha.pF.1 r hr
      exact Continuous.aestronglyMeasurable (by fun_prop))
    (ha.pF.Ev_int hR0 hR hs hs.le)
    hDcont.aestronglyMeasurable hDb hbi
    (ae_of_all _ fun p r hr => hcurve r (hsub hr) p)
  refine main.2.congr_deriv ?_
  -- rewriting of the derivative
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have iFt := ha.pt.Ev_int hR0 hR (Set.mem_Ioi.2 hs) hs.le
  have iF2 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => a.F2 i s (s • p.1 + √s • p.2))
      (μ.prod (gs n)) := fun i => (ha.p2 i).Ev_int hR0 hR (Set.mem_Ioi.2 hs) hs.le
  have iF1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => a.F1 i s (s • p.1 + √s • p.2))
      (μ.prod (gs n)) := fun i => (ha.p1 i).Ev_int hR0 hR (Set.mem_Ioi.2 hs) hs.le
  have ibF1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => bt μ i s (s • p.1 + √s • p.2) *
      a.F1 i s (s • p.1 + √s • p.2)) (μ.prod (gs n)) := fun i =>
    (((hb i).mono (subset_univ (Ioi 0))).mul (ha.p1 i)).Ev_int hR0 hR (Set.mem_Ioi.2 hs) hs.le
  have ixF1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => p.1 i *
      a.F1 i s (s • p.1 + √s • p.2)) (μ.prod (gs n)) := fun i => by
    obtain ⟨m, D', hD'⟩ := Bd.coord (μ := μ) hR i
    refine (iF1 i).bdd_mul (c := D') (f := fun p : (𝔼 n) × (𝔼 n) => p.1 i)
      (m.comp measurable_fst).aestronglyMeasurable ?_
    exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := gs n)).ae hD'
  have hsF : ∀ i, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ (∀ y, |a.F1 i s y| ≤ C * (1 + ‖y‖) ^ k) ∧
      ∀ y, |a.F2 i s y| ≤ C * (1 + ‖y‖) ^ k := fun i => by
    obtain ⟨C, k, hC, h⟩ := (ha.p1 i).at (Set.mem_Ioi.2 hs)
    obtain ⟨C', k', hC', h'⟩ := (ha.p2 i).at (Set.mem_Ioi.2 hs)
    have aux : ∀ y : 𝔼 n, (1 : ℝ) ≤ 1 + ‖y‖ := fun y => by linarith [norm_nonneg y]
    refine ⟨C + C', k + k', by positivity, fun y => (h y).trans ?_, fun y => (h' y).trans ?_⟩
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (aux y) (by omega)) (by positivity)
        (by positivity)
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (aux y) (by omega)) (by positivity)
        (by positivity)
  have igF1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => p.2 i *
      a.F1 i s (s • p.1 + √s • p.2)) (μ.prod (gs n)) := fun i => by
    obtain ⟨C, k, hC, h, -⟩ := hsF i
    refine prod_int (C := C * (1 + s * R + √s) ^ k) (k := k + 1)
      (Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop)
        ((hcF1 i).comp (by fun_prop)))) ?_
    filter_upwards [ae_fst hR] with p hp
    have c2 := PiLp.norm_apply_le p.2 i
    rw [Real.norm_eq_abs] at c2
    rw [abs_mul]
    calc |p.2 i| * |a.F1 i s (s • p.1 + √s • p.2)|
        ≤ (1 + ‖p.2‖) * (C * (1 + s * R + √s) ^ k * (1 + ‖p.2‖) ^ k) :=
          mul_le_mul (by linarith) ((h _).trans (growth_shift hC hR0 hs.le hp)) (abs_nonneg _)
            (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hstein : ∀ i, ∫ p : (𝔼 n) × (𝔼 n), p.2 i * a.F1 i s (s • p.1 + √s • p.2)
      ∂(μ.prod (gs n)) = √s * ∫ p : (𝔼 n) × (𝔼 n), a.F2 i s (s • p.1 + √s • p.2)
      ∂(μ.prod (gs n)) := by
    intro i
    obtain ⟨C, k, hC, h, h'⟩ := hsF i
    rw [integral_prod _ (igF1 i), ← integral_const_mul,
      integral_prod _ ((iF2 i).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hc2 : Continuous (a.F2 i s) := (ha.p2 i).1 s hs
    have gsh := fun g : 𝔼 n => growth_shift (k := k) hC (norm_nonneg x) hs.le (g := g) (le_refl ‖x‖)
    have hC'' : 0 ≤ C * (1 + s * ‖x‖ + √s) ^ k := by positivity
    refine stein (u := fun g => a.F1 i s (s • x + √s • g))
      (u' := fun g => √s * a.F2 i s (s • x + √s • g)) i ((hcF1 i).comp (by fun_prop))
      (continuous_const.mul (hc2.comp (by fun_prop)))
      (C := (1 + √s) * (C * (1 + s * ‖x‖ + √s) ^ k)) (k := k) (fun g => ?_) (fun g => ?_) ?_
    · refine ((h _).trans (gsh g)).trans ?_
      rw [mul_assoc (1 + √s)]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · rw [abs_mul, abs_of_pos hsq, mul_assoc (1 + √s)]
      exact mul_le_mul (by linarith) ((h' _).trans (gsh g)) (abs_nonneg _) (by positivity)
    · intro g
      have := (ha.dd i s hs (s • x + √s • g))
      have h3 : HasDerivAt (fun t : ℝ => √s * t) (√s) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (√s)
      have h4 := HasDerivAt.comp (0 : ℝ) (h₂ := fun t : ℝ => a.F1 i s ((s • x + √s • g) + t • ee i))
        (h := fun t : ℝ => √s * t) (by simpa using this) h3
      refine (h4.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp]
      congr 1
      rw [smul_add, smul_smul, add_assoc]
  have htow : ∀ i, ∫ p : (𝔼 n) × (𝔼 n), p.1 i * a.F1 i s (s • p.1 + √s • p.2)
      ∂(μ.prod (gs n)) = ∫ p : (𝔼 n) × (𝔼 n), bt μ i s (s • p.1 + √s • p.2) *
        a.F1 i s (s • p.1 + √s • p.2) ∂(μ.prod (gs n)) := by
    intro i
    obtain ⟨C, k, hC, h, -⟩ := hsF i
    exact tower hR0 hR (Bd.coord hR i) (hcF1 i) hC h hs.le ((hb i).1 s (mem_univ _))
  have hDeq : ∀ p, D s p = a.Ft s (s • p.1 + √s • p.2) +
      ∑ i, (p.1 i * a.F1 i s (s • p.1 + √s • p.2) +
        1 / (2 * √s) * (p.2 i * a.F1 i s (s • p.1 + √s • p.2))) := by
    intro p
    simp only [D]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLeq : ∀ p : (𝔼 n) × (𝔼 n), a.L (bt μ) s (s • p.1 + √s • p.2) =
      a.Ft s (s • p.1 + √s • p.2) + ∑ i, (bt μ i s (s • p.1 + √s • p.2) *
        a.F1 i s (s • p.1 + √s • p.2) + 1 / 2 * a.F2 i s (s • p.1 + √s • p.2)) := by
    intro p
    simp only [Jet.L, Finset.sum_add_distrib, Finset.mul_sum]; ring
  have j1 : ∀ i ∈ Finset.univ, Integrable (fun p : (𝔼 n) × (𝔼 n) =>
      p.1 i * a.F1 i s (s • p.1 + √s • p.2) +
        1 / (2 * √s) * (p.2 i * a.F1 i s (s • p.1 + √s • p.2))) (μ.prod (gs n)) :=
    fun i _ => (ixF1 i).add ((igF1 i).const_mul _)
  have j2 : ∀ i ∈ Finset.univ, Integrable (fun p : (𝔼 n) × (𝔼 n) =>
      bt μ i s (s • p.1 + √s • p.2) * a.F1 i s (s • p.1 + √s • p.2) +
        1 / 2 * a.F2 i s (s • p.1 + √s • p.2)) (μ.prod (gs n)) :=
    fun i _ => (ibF1 i).add ((iF2 i).const_mul _)
  unfold Ev
  simp only [hDeq, hLeq]
  rw [integral_add iFt (integrable_finsetSum _ j1), integral_add iFt (integrable_finsetSum _ j2),
    integral_finsetSum _ j1, integral_finsetSum _ j2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (ixF1 i) ((igF1 i).const_mul _), integral_add (ibF1 i) ((iF2 i).const_mul _),
    integral_const_mul, integral_const_mul, htow i, hstein i]
  congr 1
  field_simp

end

end

/-! ### Tilted measures and their conditional means -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

private noncomputable abbrev nsq : (𝔼 n) → ℝ := fun x => ‖x‖ ^ 2

private theorem Zt_add {φ ψ : (𝔼 n) → ℝ} (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (s : ℝ) (y : 𝔼 n) :
    Zt μ (fun x => φ x + ψ x) s y = Zt μ φ s y + Zt μ ψ s y := by
  unfold Zt
  rw [← integral_add (hφ.mul (wt_bd hR0 hR s y)).integrable
    (hψ.mul (wt_bd hR0 hR s y)).integrable]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

omit [IsProbabilityMeasure μ] in
private theorem Zt_smul {φ : (𝔼 n) → ℝ} (c : ℝ) (s : ℝ) (y : 𝔼 n) :
    Zt μ (fun x => c * φ x) s y = c * Zt μ φ s y := by
  unfold Zt
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem Zt_sum {ι : Type*} (S : Finset ι) {φ : ι → (𝔼 n) → ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hφ : ∀ i, Bd μ (φ i)) (s : ℝ) (y : 𝔼 n) :
    Zt μ (fun x => ∑ i ∈ S, φ i x) s y = ∑ i ∈ S, Zt μ (φ i) s y := by
  unfold Zt
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => ((hφ i).mul (wt_bd hR0 hR s y)).integrable

private theorem mt_add {φ ψ : (𝔼 n) → ℝ} (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun x => φ x + ψ x) s y = mt μ φ s y + mt μ ψ s y := by
  unfold mt; rw [Zt_add hR0 hR hφ hψ, add_div]

omit [IsProbabilityMeasure μ] in
private theorem mt_smul {φ : (𝔼 n) → ℝ} (c : ℝ) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun x => c * φ x) s y = c * mt μ φ s y := by
  unfold mt; rw [Zt_smul, mul_div_assoc]

private theorem mt_sum {ι : Type*} (S : Finset ι) {φ : ι → (𝔼 n) → ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hφ : ∀ i, Bd μ (φ i)) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun x => ∑ i ∈ S, φ i x) s y = ∑ i ∈ S, mt μ (φ i) s y := by
  unfold mt; rw [Zt_sum S hR0 hR hφ, Finset.sum_div]

private theorem mt_one (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun _ => 1) s y = 1 := div_self (Z1_pos hR0 hR s y).ne'

/-- derivative of the partition functions -/
private theorem Zt_fd (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ)
    (q0 : ℝ × (𝔼 n)) : ∃ L : (ℝ × (𝔼 n)) →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × (𝔼 n) => Zt μ φ q.1 q.2) L q0 ∧
      ∀ (σ' : ℝ) (c' : 𝔼 n), L (σ', c') = σ' * (-(1 / 2) * Zt μ (fun x => φ x * nsq x) q0.1 q0.2) +
        ∑ i, c' i * Zt μ (fun x => φ x * x i) q0.1 q0.2 := by
  let F' : ℝ × (𝔼 n) → (𝔼 n) → (ℝ × (𝔼 n)) →L[ℝ] ℝ := fun q x =>
    (φ x * wt q.1 q.2 x) • ((innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)) -
      (‖x‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n))
  have hd : ∀ x, ∀ q : ℝ × (𝔼 n), HasFDerivAt (fun q : ℝ × (𝔼 n) => φ x *
      wt q.1 q.2 x) (F' q x) q := by
    intro x q
    have h1 : HasFDerivAt (fun q : ℝ × (𝔼 n) => inner ℝ q.2 x - q.1 * ‖x‖ ^ 2 / 2)
        ((innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)) -
          (‖x‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n)) q := by
      refine HasFDerivAt.sub ?_ ?_
      · have := ((innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))).hasFDerivAt (x := q)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        change inner ℝ p.2 x = inner ℝ x p.2
        exact real_inner_comm _ _
      · have := ((‖x‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).hasFDerivAt (x := q)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        change p.1 * ‖x‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 * p.1
        ring
    have h2 := (h1.exp).const_mul (φ x)
    refine h2.congr_fderiv ?_
    simp only [F', wt, smul_smul]
  obtain ⟨m, C, hC⟩ := hφ
  have hC' : ∀ᵐ x ∂μ, |φ x| ≤ |C| := hC.mono fun x hx => hx.trans (le_abs_self _)
  let B : ℝ := |C| * Real.exp ((‖q0.2‖ + 1) * R + (|q0.1| + 1) * R ^ 2 / 2) * (R + R ^ 2 / 2)
  have hFm : ∀ q, AEStronglyMeasurable (F' q) μ := by
    intro q
    have h1 : Measurable fun x : 𝔼 n => φ x * wt q.1 q.2 x := m.mul (by unfold wt; fun_prop)
    have h2 : Measurable fun x : 𝔼 n => (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)) -
      (‖x‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n) := by
      refine Continuous.measurable ?_
      fun_prop
    exact (h1.smul h2).aestronglyMeasurable
  have hFb : ∀ᵐ x ∂μ, ∀ q ∈ Metric.ball q0 1, ‖F' q x‖ ≤ B := by
    filter_upwards [hR, hC'] with x hx hφx q hq
    have hq' : dist q q0 < 1 := hq
    rw [Prod.dist_eq, max_lt_iff] at hq'
    have q1 : |q.1| ≤ |q0.1| + 1 := by
      have : |q.1 - q0.1| < 1 := hq'.1
      have := abs_sub_abs_le_abs_sub q.1 q0.1; linarith
    have q2 : ‖q.2‖ ≤ ‖q0.2‖ + 1 := by
      have h0 : ‖q.2 - q0.2‖ < 1 := by rw [← dist_eq_norm]; exact hq'.2
      have := norm_sub_norm_le q.2 q0.2; linarith
    simp only [F', norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _ _), B]
    have e1 : wt q.1 q.2 x ≤ Real.exp ((‖q0.2‖ + 1) * R + (|q0.1| + 1) * R ^ 2 / 2) := by
      refine (wt_le hR0 hx).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_right q2 hR0
      have := mul_le_mul_of_nonneg_right q1 (sq_nonneg R)
      linarith
    have e2 : ‖(innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)) -
        (‖x‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n)‖ ≤ R + R ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [innerSL_apply_norm]
        calc ‖x‖ * ‖ContinuousLinearMap.snd ℝ ℝ (𝔼 n)‖ ≤ R * 1 :=
              mul_le_mul hx (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) hR0
          _ = R := mul_one R
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ‖x‖ ^ 2 / 2 * ‖ContinuousLinearMap.fst ℝ ℝ (𝔼 n)‖ ≤ R ^ 2 / 2 * 1 := by
              refine mul_le_mul ?_ (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)
                (by positivity)
              have := pow_le_pow_left₀ (norm_nonneg _) hx 2; linarith
          _ = R ^ 2 / 2 := mul_one _
    exact mul_le_mul (mul_le_mul hφx e1 (wt_pos _ _ _).le (abs_nonneg _)) e2 (norm_nonneg _)
      (by positivity)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ)
    (F := fun (q : ℝ × (𝔼 n)) x => φ x * wt q.1 q.2 x) (F' := F') (x₀ := q0) (bound := fun _ => B)
    (Metric.ball_mem_nhds q0 one_pos)
    (Eventually.of_forall fun q => (m.mul (by unfold wt; fun_prop)).aestronglyMeasurable)
    (Bd.mul ⟨m, C, hC⟩ (wt_bd hR0 hR _ _)).integrable (hFm q0) hFb (integrable_const B)
    (ae_of_all _ fun x q _ => hd x q)
  refine ⟨_, key, fun σ' c' => ?_⟩
  have hFi : Integrable (F' q0) μ := by
    refine Integrable.of_bound (hFm q0) B ?_
    filter_upwards [hFb] with x hx using hx q0 (Metric.mem_ball_self one_pos)
  rw [ContinuousLinearMap.integral_apply hFi]
  have hφB : Bd μ φ := ⟨m, C, hC⟩
  have hw := wt_bd hR0 hR q0.1 q0.2
  have e : ∀ x, F' q0 x (σ', c') = σ' * (-(1 / 2)) * (φ x * nsq x * wt q0.1 q0.2 x) +
      ∑ i, c' i * (φ x * x i * wt q0.1 q0.2 x) := by
    intro x
    simp only [F', _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      innerSL_apply_apply, smul_eq_mul, nsq]
    rw [PiLp.inner_apply, mul_sub, Finset.mul_sum, sub_eq_add_neg, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp; ring
  simp only [e]
  rw [integral_add (((hφB.mul (Bd.nsq hR)).mul hw).integrable.const_mul _)
    (integrable_finsetSum _ fun i _ => ((hφB.mul (Bd.coord hR i)).mul hw).integrable.const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ =>
      ((hφB.mul (Bd.coord hR i)).mul hw).integrable.const_mul _]
  simp only [integral_const_mul, Zt]
  ring

private theorem Zt_curve (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) :
    CurveD univ (Zt μ φ) (fun s y => -(1 / 2) * Zt μ (fun x => φ x * nsq x) s y)
      (fun i => Zt μ (fun x => φ x * x i)) := by
  intro σ c σ' c' τ _ hσ hc
  obtain ⟨L, hL, hL'⟩ := Zt_fd hR0 hR hφ (σ τ, c τ)
  have hcurve : HasDerivAt (fun t => (σ t, c t)) (σ', c') τ := hσ.prodMk hc
  exact (hL.comp_hasDerivAt τ hcurve).congr_deriv (hL' σ' c')

/-- partition functions are smooth in space -/
private theorem Zt_smooth (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (k : ℕ) :
    ∀ φ : (𝔼 n) → ℝ, Bd μ φ → ContDiff ℝ k (Zt μ φ s) := by
  have hfd : ∀ φ : (𝔼 n) → ℝ, Bd μ φ → ∀ y, HasFDerivAt (Zt μ φ s)
      (∑ i, Zt μ (fun x => φ x * x i) s y • (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ)) y := by
    intro φ hφ y
    obtain ⟨L, hL, hL'⟩ := Zt_fd hR0 hR hφ (s, y)
    have h1 : HasFDerivAt (fun y : 𝔼 n => ((s, y) : ℝ × (𝔼 n)))
        (ContinuousLinearMap.inr ℝ ℝ (𝔼 n)) y := hasFDerivAt_prodMk_right s y
    have h2 : HasFDerivAt (fun y => Zt μ φ s y) (L.comp (ContinuousLinearMap.inr ℝ ℝ (𝔼 n))) y :=
      hL.comp y h1
    refine h2.congr_fderiv ?_
    ext v
    have h3 := hL' 0 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h3]
    simp [mul_comm]
  induction k with
  | zero =>
    intro φ hφ
    have : Continuous (Zt μ φ s) := continuous_iff_continuousAt.2 fun y => (hfd φ hφ y).continuousAt
    simpa using (contDiff_zero (𝕜 := ℝ)).2 this
  | succ k ih =>
    intro φ hφ
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∑ i, Zt μ (fun x => φ x * x i) s y •
      (EuclideanSpace.proj i : (𝔼 n) →L[ℝ] ℝ), ?_, hfd φ hφ⟩
    exact ContDiff.sum fun i _ => (ih _ (hφ.mul (Bd.coord hR i))).smul contDiff_const

/-- conditional covariance -/
private noncomputable def cv (μ : Measure (𝔼 n)) (φ ψ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) : ℝ :=
  mt μ (fun x => φ x * ψ x) s y - mt μ φ s y * mt μ ψ s y

private theorem mt_curve (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) :
    CurveD univ (mt μ φ) (fun s y => -(1 / 2) * cv μ φ nsq s y)
      (fun i => cv μ φ (fun x => x i)) := by
  intro σ c σ' c' τ hI hσ hc
  have h1 := Zt_curve hR0 hR hφ σ c σ' c' τ hI hσ hc
  have h2 := Zt_curve hR0 hR (Bd.const 1) σ c σ' c' τ hI hσ hc
  have hZ := Z1_pos hR0 hR (σ τ) (c τ)
  refine (h1.div h2 hZ.ne').congr_deriv ?_
  simp only [cv, mt, one_mul]
  set Z := Zt μ (fun _ => 1) (σ τ) (c τ)
  have e1 : ∀ i, c' i * (Zt μ (fun x => φ x * x i) (σ τ) (c τ) / Z -
      Zt μ φ (σ τ) (c τ) / Z * (Zt μ (fun x => x i) (σ τ) (c τ) / Z)) =
      (c' i * Zt μ (fun x => φ x * x i) (σ τ) (c τ)) * (1 / Z) -
      (c' i * Zt μ (fun x => x i) (σ τ) (c τ)) * (Zt μ φ (σ τ) (c τ) / Z ^ 2) := by
    intro i; field_simp
  simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

private theorem mt_cont (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) :
    Continuous (fun q : ℝ × (𝔼 n) => mt μ φ q.1 q.2) := by
  have hZ : ∀ ψ, Bd μ ψ → Continuous (fun q : ℝ × (𝔼 n) => Zt μ ψ q.1 q.2) := by
    intro ψ hψ
    rw [continuous_iff_continuousAt]
    intro q0
    obtain ⟨m, C, hC⟩ := hψ
    refine continuousAt_of_dominated (F := fun (q : ℝ × (𝔼 n)) x => ψ x * wt q.1 q.2 x)
      (bound := fun _ => |C| * Real.exp ((‖q0.2‖ + 1) * R + (|q0.1| + 1) * R ^ 2 / 2))
      (Eventually.of_forall fun q => (m.mul (by unfold wt; fun_prop)).aestronglyMeasurable) ?_
      (integrable_const _) (ae_of_all _ fun x => by unfold wt; fun_prop)
    filter_upwards [Metric.ball_mem_nhds q0 one_pos] with q hq
    filter_upwards [hR, hC] with x hx hφx
    have hq' : dist q q0 < 1 := hq
    rw [Prod.dist_eq, max_lt_iff] at hq'
    have q1 : |q.1| ≤ |q0.1| + 1 := by
      have : |q.1 - q0.1| < 1 := hq'.1
      have := abs_sub_abs_le_abs_sub q.1 q0.1; linarith
    have q2 : ‖q.2‖ ≤ ‖q0.2‖ + 1 := by
      have h0 : ‖q.2 - q0.2‖ < 1 := by rw [← dist_eq_norm]; exact hq'.2
      have := norm_sub_norm_le q.2 q0.2; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _ _)]
    refine mul_le_mul (hφx.trans (le_abs_self _)) ?_ (wt_pos _ _ _).le (abs_nonneg _)
    refine (wt_le hR0 hx).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right q2 hR0
    have := mul_le_mul_of_nonneg_right q1 (sq_nonneg R)
    linarith
  exact (hZ φ hφ).div (hZ _ (Bd.const 1)) fun q => (Z1_pos hR0 hR q.1 q.2).ne'

private theorem mt_PG (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) (I : Set ℝ) :
    PG I (mt μ φ) := by
  obtain ⟨C, hC⟩ := hφ.2
  have hc : ∀ s ∈ I, Continuous (mt μ φ s) := fun s _ => by
    have h1 : Continuous fun y : 𝔼 n => ((s, y) : ℝ × (𝔼 n)) := by fun_prop
    have h2 := (mt_cont hR0 hR hφ).comp h1
    have h3 : (fun q : ℝ × (𝔼 n) => mt μ φ q.1 q.2) ∘ (fun y : 𝔼 n => ((s, y) : ℝ × (𝔼 n))) =
        fun y => mt μ φ s y := by
      ext y; simp only [Function.comp]
    rw [h3] at h2
    exact h2
  exact PG.of_bdd hc C fun s _ y => mt_abs_le hR0 hR hC s y

private theorem cv_PG (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ ψ : (𝔼 n) → ℝ} (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (I : Set ℝ) : PG I (cv μ φ ψ) := by
  have := (mt_PG hR0 hR (hφ.mul hψ) I).add
    (((mt_PG hR0 hR hφ I).mul (mt_PG hR0 hR hψ I)).const_mul (-1))
  exact this.congr fun s _ y => by unfold cv; ring

/-- the jet of a conditional mean -/
private noncomputable def mJ (μ : Measure (𝔼 n)) (φ : (𝔼 n) → ℝ) : Jet n where
  F := mt μ φ
  Ft := fun s y => -(1 / 2) * cv μ φ nsq s y
  F1 := fun i => cv μ φ (fun x => x i)
  F2 := fun i s y => cv μ (fun x => φ x * x i) (fun x => x i) s y -
    (cv μ φ (fun x => x i) s y * bt μ i s y +
      mt μ φ s y * cv μ (fun x => x i) (fun x => x i) s y)

private theorem mJ_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) (I : Set ℝ) :
    (mJ μ φ).Good I := by
  refine Jet.Good.mono (I := univ) ?_ (subset_univ _)
  have hx := fun i => Bd.coord (μ := μ) hR i
  refine ⟨mt_curve hR0 hR hφ, fun i s _ y => ?_, mt_PG hR0 hR hφ _,
    (cv_PG hR0 hR hφ (Bd.nsq hR) _).const_mul _, fun i => cv_PG hR0 hR hφ (hx i) _, fun i => ?_⟩
  · have h1 := (mt_curve hR0 hR (hφ.mul (hx i))).line i (mem_univ s) y
    have h2 := (mt_curve hR0 hR hφ).line i (mem_univ s) y
    have h3 := (mt_curve hR0 hR (hx i)).line i (mem_univ s) y
    refine (h1.sub (h2.mul h3)).congr_deriv ?_
    simp [mJ]
  · have := (cv_PG hR0 hR (hφ.mul (hx i)) (hx i) univ).add
      (((cv_PG hR0 hR hφ (hx i) univ).mul (mt_PG hR0 hR (hx i) univ)).add
        ((mt_PG hR0 hR hφ univ).mul (cv_PG hR0 hR (hx i) (hx i) univ)) |>.const_mul (-1))
    exact this.congr fun s _ y => by simp only [mJ]; ring

/-- conditional means are martingales -/
private theorem mJ_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) (s : ℝ)
    (y : 𝔼 n) : (mJ μ φ).L (bt μ) s y = 0 := by
  have hx := fun i => Bd.coord (μ := μ) hR i
  have e1 : mt μ (fun x => φ x * nsq x) s y = ∑ i, mt μ (fun x => φ x * x i * x i) s y := by
    rw [← mt_sum _ hR0 hR fun i => (hφ.mul (hx i)).mul (hx i)]
    congr 1; ext x
    simp only [nsq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : mt μ nsq s y = ∑ i, mt μ (fun x : 𝔼 n => x i * x i) s y := by
    rw [← mt_sum _ hR0 hR fun i => (hx i).mul (hx i)]
    congr 1; ext x
    simp only [nsq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Jet.L, mJ, cv, e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring

end

/-! ### Log-concavity: covariance and Laplace bounds for tilts -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- log-concave density -/
private def LCD (μ : Measure (𝔼 n)) : Prop :=
  ∃ f : (𝔼 n) → ℝ, IsLogConcaveDensity f ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- Prékopa–Leindler relative to a log-concave measure -/
private theorem PLμ (hμ : LCD μ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {g1 g2 g3 : (𝔼 n) → ℝ}
    (h1 : Bd μ g1) (h2 : Bd μ g2) (h3 : Bd μ g3) (p1 : ∀ x, 0 ≤ g1 x) (p2 : ∀ x, 0 ≤ g2 x)
    (p3 : ∀ x, 0 ≤ g3 x)
    (h : ∀ x y, g1 x ^ (1 - t) * g2 y ^ t ≤ g3 ((1 - t) • x + t • y)) :
    (∫ x, g1 x ∂μ) ^ (1 - t) * (∫ x, g2 x ∂μ) ^ t ≤ ∫ x, g3 x ∂μ := by
  obtain ⟨f, ⟨hf, hf0, hfc⟩, hμf⟩ := hμ
  have ht' : 0 < 1 - t := by linarith
  have key : ∀ g : (𝔼 n) → ℝ, Bd μ g → (∀ x, 0 ≤ g x) →
      ENNReal.ofReal (∫ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x * g x) := by
    intro g hg pg
    rw [ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ pg)]
    conv_lhs => rw [hμf]
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg.1.ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf0 x)]
  have PL := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler (n := n)
    ht ht1 (f := fun x => ENNReal.ofReal (f x * g1 x)) (g := fun x => ENNReal.ofReal (f x * g2 x))
    (h := fun x => ENNReal.ofReal (f x * g3 x)) (hf.mul h1.1).ennreal_ofReal
    (hf.mul h2.1).ennreal_ofReal (hf.mul h3.1).ennreal_ofReal (by
      intro x y
      simp only [ENNReal.rpow_eq_pow]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hf0 x) (p1 x)) ht'.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hf0 y) (p2 y)) ht.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hf0 x) (p1 x)) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (hf0 x) (p1 x), Real.mul_rpow (hf0 y) (p2 y)]
      calc f x ^ (1 - t) * g1 x ^ (1 - t) * (f y ^ t * g2 y ^ t)
          = (f x ^ (1 - t) * f y ^ t) * (g1 x ^ (1 - t) * g2 y ^ t) := by ring
        _ ≤ f ((1 - t) • x + t • y) * g3 ((1 - t) • x + t • y) :=
          mul_le_mul (hfc x y t ht ht1) (h x y)
            (mul_nonneg (Real.rpow_nonneg (p1 x) _) (Real.rpow_nonneg (p2 y) _)) (hf0 _))
  simp only [ENNReal.rpow_eq_pow] at PL
  rw [← key g1 h1 p1, ← key g2 h2 p2, ← key g3 h3 p3] at PL
  have i1 : 0 ≤ ∫ x, g1 x ∂μ := integral_nonneg p1
  have i2 : 0 ≤ ∫ x, g2 x ∂μ := integral_nonneg p2
  have i3 : 0 ≤ ∫ x, g3 x ∂μ := integral_nonneg p3
  rw [ENNReal.ofReal_rpow_of_nonneg i1 ht'.le, ENNReal.ofReal_rpow_of_nonneg i2 ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg i1 _)] at PL
  exact (ENNReal.ofReal_le_ofReal_iff i3).1 PL

/-- linear functionals -/
private noncomputable abbrev lin (θ : 𝔼 n) : (𝔼 n) → ℝ := fun x => inner ℝ θ x

omit [IsProbabilityMeasure μ] in
private theorem Bd.linB (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (θ : 𝔼 n) : Bd μ (lin θ) := by
  refine ⟨by unfold lin; fun_prop, ‖θ‖ * R, ?_⟩
  filter_upwards [hR] with x hx
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

private theorem lin_eq (θ x : 𝔼 n) : lin θ x = ∑ i, θ i * x i := by
  simp only [lin, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private theorem cv_lin (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) (θ : 𝔼 n)
    (s : ℝ) (y : 𝔼 n) : cv μ φ (lin θ) s y = ∑ i, θ i * cv μ φ (fun x => x i) s y := by
  have hx := fun i => Bd.coord (μ := μ) hR i
  have e1 : mt μ (fun x => φ x * lin θ x) s y = ∑ i, θ i * mt μ (fun x => φ x * x i) s y := by
    simp only [← mt_smul]
    rw [← mt_sum _ hR0 hR fun i => (Bd.const (θ i)).mul (hφ.mul (hx i))]
    congr 1; ext x; rw [lin_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : mt μ (lin θ) s y = ∑ i, θ i * mt μ (fun x => x i) s y := by
    simp only [← mt_smul]
    rw [← mt_sum _ hR0 hR fun i => (Bd.const (θ i)).mul (hx i)]
    congr 1; ext x; rw [lin_eq]
  simp only [cv]
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [IsProbabilityMeasure μ] in
private theorem cv_comm (φ ψ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) : cv μ φ ψ s y = cv μ ψ φ s y := by
  unfold cv; rw [mul_comm (mt μ φ s y)]; congr 2; ext x; ring

private theorem line_curve (y θ : 𝔼 n) (τ : ℝ) : HasDerivAt (fun t : ℝ => y + t • θ) θ τ := by
  simpa using ((hasDerivAt_id τ).smul_const θ).const_add y

private theorem mt_line (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) (θ : 𝔼 n)
    (s : ℝ) (y : 𝔼 n) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => mt μ φ s (y + t • θ)) (cv μ φ (lin θ) s (y + τ • θ)) τ := by
  refine (mt_curve hR0 hR hφ (fun _ => s) _ 0 θ τ (mem_univ _) (hasDerivAt_const _ _)
    (line_curve y θ τ)).congr_deriv ?_
  rw [cv_lin hR0 hR hφ]; simp

private theorem logZ_line (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤
    R) (θ : 𝔼 n) (s : ℝ) (y : 𝔼 n) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (Zt μ (fun _ => 1) s (y + t • θ)))
      (mt μ (lin θ) s (y + τ • θ)) τ := by
  have h := Zt_curve hR0 hR (Bd.const 1) (fun _ => s) _ 0 θ τ (mem_univ _) (hasDerivAt_const _ _)
    (line_curve y θ τ)
  refine (h.log (Z1_pos hR0 hR _ _).ne').congr_deriv ?_
  have hx := fun i => Bd.coord (μ := μ) hR i
  unfold mt
  congr 1
  have : Zt μ (lin θ) s (y + τ • θ) = ∑ i, θ i * Zt μ (fun x => x i) s (y + τ • θ) := by
    simp only [← Zt_smul]
    rw [← Zt_sum _ hR0 hR fun i => (Bd.const (θ i)).mul (hx i)]
    congr 1; ext x; rw [lin_eq]
  rw [this]; simp

private theorem Zmid (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤
    R) {s : ℝ} (hs : 0 < s) (y θ : 𝔼 n) :
    Real.log (Zt μ (fun _ => 1) s (y + θ)) + Real.log (Zt μ (fun _ => 1) s (y - θ)) ≤
      2 * Real.log (Zt μ (fun _ => 1) s y) + ‖θ‖ ^ 2 / s := by
  have hw := fun y => wt_bd (μ := μ) hR0 hR s y
  have h := PLμ hμ (t := 1 / 2) (by norm_num) (by norm_num) (hw (y + θ)) (hw (y - θ))
    ((Bd.const (Real.exp (‖θ‖ ^ 2 / (2 * s)))).mul (hw y)) (fun x => (wt_pos _ _ _).le)
    (fun x => (wt_pos _ _ _).le) (fun x => mul_nonneg (Real.exp_pos _).le (wt_pos _ _ _).le) (by
      intro x x'
      unfold wt
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have e : (1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' = (1 / 2 : ℝ) • (x + x') := by
        rw [smul_add]; norm_num
      rw [e, inner_smul_right, norm_smul, inner_add_right, inner_add_left, inner_sub_left, mul_pow,
        norm_add_sq_real]
      have h0 : 0 ≤ ‖θ - (s / 2) • (x - x')‖ ^ 2 := by positivity
      rw [norm_sub_sq_real, inner_smul_right, inner_sub_right, norm_smul, mul_pow,
        norm_sub_sq_real] at h0
      simp only [Real.norm_eq_abs, sq_abs] at h0 ⊢
      have h1 : ‖θ‖ ^ 2 / (2 * s) = ‖θ‖ ^ 2 * (1 / (2 * s)) := by ring
      have h2 : 0 < 1 / (2 * s) := by positivity
      have h3 := mul_nonneg h2.le h0
      have h4 : 1 / (2 * s) * (‖θ‖ ^ 2 - 2 * (s / 2 * (inner ℝ θ x - inner ℝ θ x')) +
          (s / 2) ^ 2 * (‖x‖ ^ 2 - 2 * inner ℝ x x' + ‖x'‖ ^ 2)) =
          ‖θ‖ ^ 2 / (2 * s) - (inner ℝ θ x - inner ℝ θ x') / 2 +
          s / 8 * (‖x‖ ^ 2 - 2 * inner ℝ x x' + ‖x'‖ ^ 2) := by field_simp; ring
      rw [h4] at h3
      linarith)
  have e : ∀ y, Zt μ (fun _ => 1) s y = ∫ x, wt s y x ∂μ := fun y => by simp [Zt]
  rw [integral_const_mul, ← e, ← e, ← e] at h
  have p := fun y => Z1_pos (μ := μ) hR0 hR s y
  have h' := Real.log_le_log (by have := p (y + θ); have := p (y - θ); positivity) h
  rw [Real.log_mul (Real.rpow_pos_of_pos (p _) _).ne' (Real.rpow_pos_of_pos (p _) _).ne',
    Real.log_rpow (p _), Real.log_rpow (p _), Real.log_mul (Real.exp_pos _).ne' (p _).ne',
    Real.log_exp] at h'
  have h5 : ‖θ‖ ^ 2 / (2 * s) = ‖θ‖ ^ 2 / s / 2 := by field_simp
  rw [h5] at h'
  linarith

/-- the covariance of a tilt with quadratic term `s` is at most `1 / s` -/
private theorem cov_le (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (y θ : 𝔼 n) : cv μ (lin θ) (lin θ) s y ≤ ‖θ‖ ^ 2 / s := by
  by_contra hcon
  push Not at hcon
  let h : ℝ → ℝ := fun τ => Real.log (Zt μ (fun _ => 1) s (y + τ • θ)) +
    Real.log (Zt μ (fun _ => 1) s (y + τ • (-θ))) - 2 * Real.log (Zt μ (fun _ => 1) s y) -
    τ ^ 2 * (‖θ‖ ^ 2 / s)
  let h1 : ℝ → ℝ := fun τ => mt μ (lin θ) s (y + τ • θ) + mt μ (lin (-θ)) s (y + τ • (-θ)) -
    2 * τ * (‖θ‖ ^ 2 / s)
  have hd : ∀ τ, HasDerivAt h (h1 τ) τ := by
    intro τ
    have := (((logZ_line hR0 hR θ s y τ).add (logZ_line hR0 hR (-θ) s y τ)).sub_const
      (2 * Real.log (Zt μ (fun _ => 1) s y))).sub
        (((hasDerivAt_id' τ).fun_pow 2).mul_const (‖θ‖ ^ 2 / s))
    refine this.congr_deriv ?_
    simp only [h1]; norm_num
  have hneg : cv μ (lin (-θ)) (lin (-θ)) s y = cv μ (lin θ) (lin θ) s y := by
    unfold cv
    have e1 : (lin (-θ) : (𝔼 n) → ℝ) = fun x => (-1) * lin θ x := by ext x; simp [lin]
    rw [e1, mt_smul]
    have e2 : (fun x : 𝔼 n => -1 * lin θ x * (-1 * lin θ x)) = fun x => lin θ x * lin θ x := by
      ext x; ring
    rw [e2]; ring
  have hd1 : HasDerivAt h1 (2 * cv μ (lin θ) (lin θ) s y - 2 * (‖θ‖ ^ 2 / s)) 0 := by
    have := ((mt_line hR0 hR (Bd.linB hR θ) θ s y 0).add
      (mt_line hR0 hR (Bd.linB hR (-θ)) (-θ) s y 0)).sub
        (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (‖θ‖ ^ 2 / s))
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, hneg]; ring
  have hderiv : deriv h = h1 := funext fun τ => (hd τ).deriv
  have hh0 : h 0 = 0 := by simp only [h, zero_smul, add_zero]; ring
  have h10 : h1 0 = 0 := by
    simp only [h1, zero_smul, add_zero]
    have e1 : (lin (-θ) : (𝔼 n) → ℝ) = fun x => (-1) * lin θ x := by ext x; simp [lin]
    rw [e1, mt_smul]; ring
  have hmin := isLocalMin_of_deriv_deriv_pos (f := h) (x₀ := 0)
    (by rw [hderiv, hd1.deriv]; linarith) (by rw [hderiv, h10]) (hd 0).continuousAt
  have hle : ∀ τ, h τ ≤ 0 := by
    intro τ
    have := Zmid hμ hR0 hR hs y (τ • θ)
    simp only [h, smul_neg, ← sub_eq_add_neg]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc] at this
    linarith
  have hz : h =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hmin] with τ hτ
    rw [hh0] at hτ; exact le_antisymm (hle τ) hτ
  have hz1 : deriv h =ᶠ[𝓝 0] fun _ => 0 := by
    have := hz.deriv; simpa using this
  have hz2 : deriv (deriv h) 0 = 0 := by rw [hz1.deriv_eq]; simp
  rw [hderiv, hd1.deriv] at hz2
  linarith

omit [IsProbabilityMeasure μ] in
private theorem Bd.exp {w : (𝔼 n) → ℝ} (hw : Bd μ w) : Bd μ (fun x => Real.exp (w x)) := by
  obtain ⟨m, C, hC⟩ := hw
  refine ⟨m.exp, Real.exp C, ?_⟩
  filter_upwards [hC] with x hx
  rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 ((le_abs_self _).trans hx)

/-- gradient of a conditional mean -/
private noncomputable def dv (μ : Measure (𝔼 n)) (φ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) : 𝔼 n :=
  WithLp.toLp 2 fun i => cv μ φ (fun x => x i) s y

private theorem dv_inner (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) (θ : 𝔼 n)
    (s : ℝ) (y : 𝔼 n) : inner ℝ θ (dv μ φ s y) = cv μ φ (lin θ) s y := by
  rw [cv_lin hR0 hR hφ]; exact lin_eq θ _

omit [IsProbabilityMeasure μ] in
private theorem dv_norm_sq (φ : (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) :
    ‖dv μ φ s y‖ ^ 2 = ∑ i, cv μ φ (fun x => x i) s y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

private theorem mt_nonneg (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ}
    (h0 : ∀ x, 0 ≤ φ x) (s : ℝ) (y : 𝔼 n) : 0 ≤ mt μ φ s y :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (h0 x) (wt_pos _ _ _).le)
    (Z1_pos hR0 hR s y).le

end

/-! ### Centred linear functionals -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- centred linear functional -/
private noncomputable abbrev clin (μ : Measure (𝔼 n)) (s : ℝ) (y θ : 𝔼 n) : (𝔼 n) → ℝ :=
  fun x => lin θ x - mt μ (lin θ) s y

omit [IsProbabilityMeasure μ] in
private theorem Bd.sub {φ ψ : (𝔼 n) → ℝ} (h1 : Bd μ φ) (h2 : Bd μ ψ) : Bd μ (fun x => φ x - ψ x) :=
    by
  obtain ⟨m1, C1, h1⟩ := h1
  obtain ⟨m2, C2, h2⟩ := h2
  refine ⟨m1.sub m2, C1 + C2, ?_⟩
  filter_upwards [h1, h2] with x a b using (abs_sub _ _).trans (add_le_add a b)

omit [IsProbabilityMeasure μ] in
private theorem Bd.add {φ ψ : (𝔼 n) → ℝ} (h1 : Bd μ φ) (h2 : Bd μ ψ) : Bd μ (fun x => φ x + ψ x) :=
    by
  obtain ⟨m1, C1, h1⟩ := h1
  obtain ⟨m2, C2, h2⟩ := h2
  refine ⟨m1.add m2, C1 + C2, ?_⟩
  filter_upwards [h1, h2] with x a b using (abs_add_le _ _).trans (add_le_add a b)

omit [IsProbabilityMeasure μ] in
private theorem Bd.sum {ι : Type*} (S : Finset ι) {φ : ι → (𝔼 n) → ℝ} (h : ∀ i, Bd μ (φ i)) :
    Bd μ (fun x => ∑ i ∈ S, φ i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bd.const (μ := μ) 0
  | insert a S ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

omit [IsProbabilityMeasure μ] in
private theorem Bd.clin (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y θ : 𝔼 n) : Bd μ (clin μ s y θ) :=
  (Bd.linB hR θ).sub (Bd.const _)

private theorem mt_sub {φ ψ : (𝔼 n) → ℝ} (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun x => φ x - ψ x) s y = mt μ φ s y - mt μ ψ s y := by
  have h := mt_add hR0 hR hφ ((Bd.const (-1)).mul hψ) s y
  rw [mt_smul] at h
  have e : (fun x => φ x - ψ x) = fun x => φ x + -1 * ψ x := by ext x; ring
  rw [e, h]; ring

private theorem mt_const (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (c : ℝ) (s : ℝ) (y : 𝔼 n) :
    mt μ (fun _ => c) s y = c := by
  have h := mt_smul (μ := μ) (φ := fun _ => 1) c s y
  rw [mt_one hR0 hR] at h; simpa using h

/-- covariance as the mean of centred products -/
private theorem mt_mul_clin (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ)
    (s : ℝ) (y θ : 𝔼 n) : mt μ (fun x => φ x * clin μ s y θ x) s y = cv μ φ (lin θ) s y := by
  have h := mt_sub hR0 hR (hφ.mul (Bd.linB hR θ)) ((Bd.const (mt μ (lin θ) s y)).mul hφ) s y
  rw [mt_smul] at h
  have e : (fun x => φ x * clin μ s y θ x) =
      fun x => φ x * lin θ x - mt μ (lin θ) s y * φ x := by ext x; simp only [clin]; ring
  rw [e, h]; unfold cv; ring

private theorem mt_clin_mul (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y θ θ' : 𝔼 n) :
    mt μ (fun x => clin μ s y θ x * clin μ s y θ' x) s y = cv μ (lin θ) (lin θ') s y := by
  rw [mt_mul_clin hR0 hR (Bd.clin hR s y θ)]
  have h1 := mt_sub hR0 hR (Bd.linB hR θ) (Bd.const (μ := μ) (mt μ (lin θ) s y)) s y
  have h2 := mt_sub hR0 hR ((Bd.linB hR θ).mul (Bd.linB hR θ'))
    ((Bd.const (mt μ (lin θ) s y)).mul (Bd.linB hR θ')) s y
  rw [mt_const hR0 hR] at h1
  rw [mt_smul] at h2
  have e : (fun x => clin μ s y θ x * lin θ' x) =
      fun x => lin θ x * lin θ' x - mt μ (lin θ) s y * lin θ' x := by
    ext x; simp only [clin]; ring
  unfold cv
  rw [e, h2, h1]; ring

end

/-! ### The generator `Δ - ∇W·∇` and Bochner's formula -/

section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- partial derivative -/
private noncomputable def D (i : Fin n) (u : (𝔼 n) → ℝ) : (𝔼 n) → ℝ := fun x => fderiv ℝ u x (ee i)

/-- test functions -/
private def TF (u : (𝔼 n) → ℝ) : Prop := ContDiff ℝ ∞ u ∧ HasCompactSupport u

private theorem D_smooth {u : (𝔼 n) → ℝ} (h : ContDiff ℝ ∞ u) (i : Fin n) : ContDiff ℝ ∞ (D i u) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem D_supp {u : (𝔼 n) →
    ℝ} (h : HasCompactSupport u) (i : Fin n) : HasCompactSupport (D i u) :=
  h.fderiv_apply (𝕜 := ℝ) (ee i)

private theorem TF.D {u : (𝔼 n) → ℝ} (h : TF u) (i : Fin n) : TF (D i u) := ⟨D_smooth h.1 i,
    D_supp h.2 i⟩

private theorem sm_diff {u : (𝔼 n) → ℝ} (h : ContDiff ℝ ∞ u) : Differentiable ℝ u :=
  h.differentiable (by simp)

private theorem D_mul {u v : (𝔼 n) →
    ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin n) :
    D i (fun x => u x * v x) = fun x => D i u x * v x + u x * D i v x := by
  ext x; simp only [D]
  rw [fderiv_fun_mul (hu x) (hv x)]
  simp; ring

private theorem D_add {u v : (𝔼 n) →
    ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin n) :
    D i (fun x => u x + v x) = fun x => D i u x + D i v x := by
  ext x; simp only [D]
  rw [fderiv_fun_add (hu x) (hv x)]; simp

private theorem D_sub {u v : (𝔼 n) →
    ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin n) :
    D i (fun x => u x - v x) = fun x => D i u x - D i v x := by
  ext x; simp only [D]
  rw [fderiv_fun_sub (hu x) (hv x)]; simp

private theorem D_const_mul {u : (𝔼 n) → ℝ} (hu : Differentiable ℝ u) (c : ℝ) (i : Fin n) :
    D i (fun x => c * u x) = fun x => c * D i u x := by
  ext x; simp only [D]
  rw [fderiv_const_mul (hu x)]; simp

private theorem D_sum {ι : Type*} (S : Finset ι) {u : ι → (𝔼 n) → ℝ} (hu : ∀ j,
    Differentiable ℝ (u j))
    (i : Fin n) : D i (fun x => ∑ j ∈ S, u j x) = fun x => ∑ j ∈ S, D i (u j) x := by
  ext x; simp only [D]
  rw [fderiv_fun_sum fun j _ => hu j x]; simp

private theorem D_comm {u : (𝔼 n) → ℝ} (h : ContDiff ℝ ∞ u) (i j : Fin n) : D i (D j u) =
    D j (D i u) := by
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e : ∀ i j : Fin n, ∀ x, D i (D j u) x = fderiv ℝ (fderiv ℝ u) x (ee i) (ee j) := by
    intro i j x
    unfold D
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]; simp
  ext x
  rw [e, e]
  have hs : IsSymmSndFDerivAt ℝ u x :=
    h.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  exact hs.eq _ _

/-- the generator `Δ - ∇W·∇` -/
private noncomputable def LW (W u : (𝔼 n) → ℝ) : (𝔼 n) → ℝ := fun x => ∑ i,
    (D i (D i u) x - D i W x * D i u x)

private noncomputable abbrev ew (W : (𝔼 n) → ℝ) : (𝔼 n) → ℝ := fun x => Real.exp (-W x)

private theorem ew_smooth {W : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (ew W) := hW.neg.exp

private theorem D_ew {W : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) (i : Fin n) :
    D i (ew W) = fun x => -(D i W x) * ew W x := by
  ext x; simp only [D]
  have h := ((sm_diff hW x).hasFDerivAt.fun_neg.exp).fderiv
  rw [h]; simp; ring

private theorem cs_int {f : (𝔼 n) →
    ℝ} (h : Continuous f) (hc : HasCompactSupport f) : Integrable f :=
  h.integrable_of_hasCompactSupport hc

private theorem LW_smooth {W u : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (LW W u) :=
  ContDiff.sum fun i _ => (D_smooth (D_smooth hu i) i).sub ((D_smooth hW i).mul (D_smooth hu i))

private theorem LW_supp {W u : (𝔼 n) →
    ℝ} (hu : HasCompactSupport u) : HasCompactSupport (LW W u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu (fun x hx => ?_)
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ∀ v : (𝔼 n) → ℝ, x ∉ tsupport v → D i v x = 0 := fun v hv => by
    have : fderiv ℝ v x = 0 := by
      by_contra h0; exact hv (support_fderiv_subset ℝ h0)
    simp [D, this]
  have h2 : x ∉ tsupport (D i u) := fun h => hn (tsupport_fderiv_apply_subset ℝ (ee i) h)
  rw [h1 _ hn, h1 _ h2]; simp

/-- integration by parts for the generator, one coordinate -/
private theorem ibp1 {W φ v : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) (hφ : ContDiff ℝ 1 φ)
    (hv : TF v) (i : Fin n) :
    ∫ x, φ x * ((D i v x - D i W x * v x) * ew W x) = -∫ x, D i φ x * (v x * ew W x) := by
  have hg : ContDiff ℝ ∞ (fun x => v x * ew W x) := hv.1.mul (ew_smooth hW)
  have hgs : HasCompactSupport (fun x => v x * ew W x) := hv.2.mul_right
  have hφc : Continuous (D i φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (𝔼 n)))
    (f := φ) (g := fun x => v x * ew W x) (v := ee i)
    (cs_int (hφc.mul hg.continuous) hgs.mul_left)
    (cs_int (hφ.continuous.mul (D_smooth hg i).continuous) (D_supp hgs i).mul_left)
    (cs_int (hφ.continuous.mul hg.continuous) hgs.mul_left)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => sm_diff hg x)
  have e : D i (fun x => v x * ew W x) = fun x => (D i v x - D i W x * v x) * ew W x := by
    rw [D_mul (sm_diff hv.1) (sm_diff (ew_smooth hW)), D_ew hW]; ext x; ring
  have e' : ∀ x, fderiv ℝ (fun x => v x * ew W x) x (ee i) = (D i v x - D i W x * v x) * ew W x :=
    fun x => congrFun e x
  simp only [e'] at key
  exact key

/-- integration by parts for the generator -/
private theorem ibpL {W φ u : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) (hφ : ContDiff ℝ 1 φ) (hu : TF u) :
    ∫ x, φ x * (LW W u x * ew W x) = -∑ i, ∫ x, D i φ x * (D i u x * ew W x) := by
  have h : ∀ i, ∫ x, φ x * ((D i (D i u) x - D i W x * D i u x) * ew W x) =
      -∫ x, D i φ x * (D i u x * ew W x) := fun i => ibp1 hW hφ (hu.D i) i
  rw [← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun i _ => h i, ← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [LW, Finset.sum_mul, Finset.mul_sum]
  · intro i _
    have h2 := (hu.D i).D i
    refine cs_int (hφ.continuous.mul (((h2.1.continuous).sub ((D_smooth hW i).continuous.mul
      (hu.D i).1.continuous)).mul (ew_smooth hW).continuous)) ?_
    exact ((h2.2.sub (hu.D i).2.mul_left).mul_right).mul_left

/-- Bochner's formula -/
private theorem bochner {W u : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) (hu : TF u) :
    ∫ x, LW W u x ^ 2 * ew W x = (∑ j, ∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x) +
      ∫ x, (∑ j, ∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
  have hL := LW_smooth hW hu.1
  have h1 := ibpL hW (hL.of_le (by simp)) hu
  have hDL : ∀ j, D j (LW W u) = fun x => LW W (D j u) x - ∑ i, D j (D i W) x * D i u x := by
    intro j
    have d1 : ∀ i, Differentiable ℝ (D i (D i u)) := fun i => sm_diff ((hu.D i).D i).1
    have d2 : ∀ i, Differentiable ℝ (D i W) := fun i => sm_diff (D_smooth hW i)
    have d3 : ∀ i, Differentiable ℝ (D i u) := fun i => sm_diff (hu.D i).1
    ext x
    refine (congrFun (D_sum Finset.univ (u := fun i x => D i (D i u) x - D i W x * D i u x)
      (fun i => (d1 i).sub ((d2 i).mul (d3 i))) j) x).trans ?_
    simp only [LW]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 := congrFun (D_sub (d1 i) ((d2 i).mul (d3 i)) j) x
    have a2 := congrFun (D_mul (d2 i) (d3 i) j) x
    have a3 : D j (D i (D i u)) = D i (D i (D j u)) := by
      rw [D_comm (hu.D i).1 j i, D_comm hu.1 j i]
    have a4 : D j (D i u) = D i (D j u) := D_comm hu.1 j i
    refine a1.trans ?_
    have a2' : D j (D i W * D i u) x = _ := a2
    rw [a2', a3, a4]; ring
  have hK : ∀ j, Integrable (fun x => (∑ i, D j (D i W) x * D i u x * D j u x) * ew W x) := by
    intro j
    have c1 : Continuous fun x => ∑ i, D j (D i W) x * D i u x * D j u x :=
      continuous_finsetSum _ fun i _ => ((D_smooth (D_smooth hW i) j).continuous.mul
        (hu.D i).1.continuous).mul (hu.D j).1.continuous
    have c2 : HasCompactSupport fun x => ∑ i, D j (D i W) x * D i u x * D j u x := by
      have : (fun x => ∑ i, D j (D i W) x * D i u x * D j u x) =
        fun x => (∑ i, D j (D i W) x * D i u x) * D j u x := by ext x; rw [Finset.sum_mul]
      rw [this]; exact (hu.D j).2.mul_left
    exact cs_int (c1.mul (ew_smooth hW).continuous) c2.mul_right
  have h2 : ∀ j, ∫ x, D j (LW W u) x * (D j u x * ew W x) =
      -(∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x) -
        ∫ x, (∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
    intro j
    have h3 := ibpL hW ((hu.D j).1.of_le (by simp)) (hu.D j)
    have e1 : ∀ x, D j (LW W u) x * (D j u x * ew W x) = D j u x * (LW W (D j u) x * ew W x) -
        (∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
      intro x; rw [hDL j, ← Finset.sum_mul]; ring
    simp only [e1]
    rw [integral_sub, h3]
    · congr 2
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
    · exact cs_int ((hu.D j).1.continuous.mul ((LW_smooth hW (hu.D j).1).continuous.mul
        (ew_smooth hW).continuous)) (hu.D j).2.mul_right
    · exact hK j
  have e0 : ∫ x, LW W u x ^ 2 * ew W x = ∫ x, LW W u x * (LW W u x * ew W x) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  have e5 : ∫ x, (∑ j, ∑ i, D j (D i W) x * D i u x * D j u x) * ew W x =
      ∑ j, ∫ x, (∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
    rw [← integral_finsetSum _ fun j _ => hK j]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [Finset.sum_mul])
  rw [e0, h1, e5]
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end

/-! ### Mollified solutions of the weak equation -/

section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

variable {n : ℕ}

private theorem iadd {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x => f x + g x) ν := hf.add hg

private theorem isub {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x => f x - g x) ν := hf.sub hg

/-- convolution -/
private noncomputable def cn (h ρ : (𝔼 n) → ℝ) (x : 𝔼 n) : ℝ := ∫ z, h z * ρ (x - z)

private theorem cn_eq (h ρ : (𝔼 n) → ℝ) : cn h ρ = h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := rfl

private theorem cn_smooth {h ρ : (𝔼 n) → ℝ} (hh : LocallyIntegrable h) (hρ : TF ρ) :
    ContDiff ℝ ∞ (cn h ρ) := by
  rw [cn_eq]; exact hρ.2.contDiff_convolution_right _ hh hρ.1

private theorem cn_D {h ρ : (𝔼 n) → ℝ} (hh : LocallyIntegrable h) (hρ : TF ρ) (i : Fin n) :
    D i (cn h ρ) = cn h (D i ρ) := by
  ext x
  have h1 := hρ.2.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hh
    (hρ.1.of_le (by simp)) x
  unfold D
  rw [cn_eq, h1.fderiv, convolution_precompR_apply _ hh (hρ.2.fderiv (𝕜 := ℝ))
    (hρ.1.continuous_fderiv (by simp))]
  rfl

private theorem TF.refl {ρ : (𝔼 n) → ℝ} (hρ : TF ρ) (x : 𝔼 n) : TF (fun z => ρ (x - z)) :=
  ⟨hρ.1.comp (contDiff_const.sub contDiff_id), hρ.2.comp_homeomorph (Homeomorph.subLeft x)⟩

private theorem D_refl {ρ : (𝔼 n) → ℝ} (hρ : Differentiable ℝ ρ) (x : 𝔼 n) (i : Fin n) :
    D i (fun z => ρ (x - z)) = fun z => -(D i ρ (x - z)) := by
  ext z
  have h1 : HasFDerivAt (fun z : 𝔼 n => x - z) (-(ContinuousLinearMap.id ℝ (𝔼 n))) z :=
    (hasFDerivAt_id z).const_sub x
  have h2 := (hρ (x - z)).hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun z => ρ (x - z))
    ((fderiv ℝ ρ (x - z)).comp (-(ContinuousLinearMap.id ℝ (𝔼 n)))) z := h2
  unfold D
  rw [h3.fderiv]; simp

private theorem li_mul {h c : (𝔼 n) → ℝ} (hh : LocallyIntegrable h) (hc : Continuous c) :
    LocallyIntegrable (fun x => h x * c x) := by
  rw [locallyIntegrable_iff] at hh ⊢
  exact fun K hK => (hh K hK).mul_continuousOn hc.continuousOn hK

private theorem li_int {h q : (𝔼 n) → ℝ} (hh : LocallyIntegrable h) (hc : Continuous q)
    (hs : HasCompactSupport q) : Integrable (fun x => h x * q x) := by
  have := hh.integrable_smul_left_of_hasCompactSupport hc hs
  exact this.congr (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)

/-- mollified weak equation -/
private theorem weak_eq {W g ρ : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hh : LocallyIntegrable (fun x => g x * ew W x))
    (horth : ∀ u, TF u → ∫ x, g x * (LW W u x * ew W x) = 0) (hρ : TF ρ) (x : 𝔼 n) :
    ∑ i, (D i (D i (cn (fun x => g x * ew W x) ρ)) x +
      D i (cn (fun x => g x * ew W x * D i W x) ρ) x) = 0 := by
  have hWc := fun i => (D_smooth hW i).continuous
  have h1 := horth _ (hρ.refl x)
  have hd1 : ∀ i, D i (fun z => ρ (x - z)) = fun z => (-1) * D i ρ (x - z) := fun i => by
    rw [D_refl (sm_diff hρ.1) x i]; ext z; ring
  have hd2 : ∀ i, D i (D i fun z => ρ (x - z)) = fun z => D i (D i ρ) (x - z) := fun i => by
    have hdd : Differentiable ℝ fun z => D i ρ (x - z) := sm_diff ((hρ.D i).refl x).1
    rw [hd1, D_const_mul hdd, D_refl (sm_diff (hρ.D i).1) x i]; ext z; ring
  have i1 : ∀ i, Integrable fun z => g z * ew W z * D i (D i ρ) (x - z) := fun i =>
    li_int hh (((hρ.D i).D i).refl x).1.continuous (((hρ.D i).D i).refl x).2
  have i2 : ∀ i, Integrable fun z => g z * ew W z * D i W z * D i ρ (x - z) := fun i =>
    li_int (li_mul hh (hWc i)) ((hρ.D i).refl x).1.continuous ((hρ.D i).refl x).2
  have e : ∀ z, g z * (LW W (fun z => ρ (x - z)) z * ew W z) =
      ∑ i, (g z * ew W z * D i (D i ρ) (x - z) + g z * ew W z * D i W z * D i ρ (x - z)) := by
    intro z
    simp only [LW, hd2]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd1 i]; ring
  simp only [e] at h1
  rw [integral_finsetSum _ fun i _ => iadd (i1 i) (i2 i)] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (i1 i) (i2 i), cn_D hh hρ, cn_D hh (hρ.D i), cn_D (li_mul hh (hWc i)) hρ]
  rfl

/-- a mollifier of radius `ε` -/
private structure Moll (ε : ℝ) (ρ : (𝔼 n) → ℝ) : Prop where
  tf : TF ρ
  nn : ∀ x, 0 ≤ ρ x
  one : ∫ x, ρ x = 1
  sup : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ ε

private theorem moll_one {ε : ℝ} {ρ : (𝔼 n) → ℝ} (h : Moll ε ρ) (x : 𝔼 n) : ∫ z, ρ (x - z) = 1 := by
  rw [integral_sub_left_eq_self ρ volume x]; exact h.one

/-- energy estimate for the mollified solution -/
private theorem energy {W g ρ ζ : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) {ε M c : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ i, ∀ x y, |D i W x - D i W y| ≤ M * ‖x - y‖)
    (hh : LocallyIntegrable (fun x => g x * ew W x))
    (hk : Integrable (fun x => g x ^ 2 * ew W x))
    (horth : ∀ u, TF u → ∫ x, g x * (LW W u x * ew W x) = 0) (hρ : Moll ε ρ) (hζ : TF ζ)
    (hζ1 : ∀ x, |ζ x| ≤ 1) (hζ2 : ∀ i x, |D i ζ x| ≤ c)
    (hosc : ∀ x ∈ tsupport ζ, ∀ z, ‖x - z‖ ≤ ε → W x - W z ≤ Real.log 2) :
    ∑ i, ∫ x, ew W x * (ζ x * D i (fun y => cn (fun x => g x * ew W x) ρ y * Real.exp (W y)) x) ^ 2
      ≤ n * (4 * (5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2) * ∫ x, g x ^ 2 * ew W x) := by
  set h : (𝔼 n) → ℝ := fun x => g x * ew W x with hdef
  set k : (𝔼 n) → ℝ := fun x => g x ^ 2 * ew W x with kdef
  have hWc := fun i => (D_smooth hW i).continuous
  set H := cn h ρ with Hdef
  let K : Fin n → (𝔼 n) → ℝ := fun i => cn (fun x => h x * D i W x) ρ
  have sH : ContDiff ℝ ∞ H := cn_smooth hh hρ.tf
  have sK : ∀ i, ContDiff ℝ ∞ (K i) := fun i => cn_smooth (li_mul hh (hWc i)) hρ.tf
  have sW : ContDiff ℝ ∞ (fun y => Real.exp (W y)) := hW.exp
  set G : (𝔼 n) → ℝ := fun y => H y * Real.exp (W y) with Gdef
  have sG : ContDiff ℝ ∞ G := sH.mul sW
  have eP : ∀ x, ew W x * Real.exp (W x) = 1 := fun x => by rw [← Real.exp_add]; simp
  let r : Fin n → (𝔼 n) → ℝ := fun i x => K i x - D i W x * H x
  have sr : ∀ i, Continuous (r i) := fun i => (sK i).continuous.sub ((hWc i).mul sH.continuous)
  -- flux identity
  have hDG : ∀ i x, D i G x = Real.exp (W x) * (D i H x + D i W x * H x) := by
    intro i x
    have h1 := congrFun (D_mul (sm_diff sH) (sm_diff sW) i) x
    have h2 : D i (fun y => Real.exp (W y)) x = Real.exp (W x) * D i W x := by
      simp only [D]
      rw [(((sm_diff hW x).hasFDerivAt).exp).fderiv]; simp
    refine h1.trans ?_
    rw [h2]; ring
  have hflux : ∀ i x, D i H x + K i x = ew W x * D i G x + r i x := by
    intro i x
    rw [hDG, ← mul_assoc, eP]; simp only [r]; ring
  -- tested equation
  let ψ : (𝔼 n) → ℝ := fun x => ζ x * ζ x * G x
  have sψ : TF ψ := ⟨(hζ.1.mul hζ.1).mul sG, (hζ.2.mul_right).mul_right⟩
  have htest : ∑ i, ∫ x, (D i H x + K i x) * D i ψ x = 0 := by
    have e1 : ∀ i, ∫ x, (D i H x + K i x) * D i ψ x =
        -∫ x, (D i (D i H) x + D i (K i) x) * ψ x := by
      intro i
      have sF : ContDiff ℝ ∞ (fun x => D i H x + K i x) := (D_smooth sH i).add (sK i)
      have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure (𝔼 n))) (f := fun x => D i H x + K i x) (g := ψ) (v := ee i)
        (cs_int ((D_smooth sF i).continuous.mul sψ.1.continuous) sψ.2.mul_left)
        (cs_int (sF.continuous.mul (sψ.D i).1.continuous) (sψ.D i).2.mul_left)
        (cs_int (sF.continuous.mul sψ.1.continuous) sψ.2.mul_left)
        (fun x _ => sm_diff sF x) (fun x _ => sm_diff sψ.1 x)
      have e : D i (fun x => D i H x + K i x) = fun x => D i (D i H) x + D i (K i) x :=
        D_add (sm_diff (D_smooth sH i)) (sm_diff (sK i)) i
      have e' : ∀ x, fderiv ℝ (fun x => D i H x + K i x) x (ee i) =
        D i (D i H) x + D i (K i) x := fun x => congrFun e x
      simp only [e'] at key
      exact key
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib, ← integral_finsetSum]
    · have : ∀ x, ∑ i, (D i (D i H) x + D i (K i) x) * ψ x = 0 := fun x => by
        rw [← Finset.sum_mul, weak_eq hW hh horth hρ.tf x, zero_mul]
      simp [this]
    · intro i _
      exact cs_int (((D_smooth (D_smooth sH i) i).continuous.add
        (D_smooth (sK i) i).continuous).mul sψ.1.continuous) sψ.2.mul_left
  have hDψ : ∀ i x, D i ψ x = ζ x * (ζ x * D i G x + 2 * (D i ζ x * G x)) := by
    intro i x
    have h1 := congrFun (D_mul (sm_diff (hζ.1.mul hζ.1)) (sm_diff sG) i) x
    have h2 := congrFun (D_mul (sm_diff hζ.1) (sm_diff hζ.1) i) x
    refine h1.trans ?_
    rw [h2]; ring
  -- mollification bounds
  have hρi : ∀ x, Integrable fun z => ρ (x - z) := fun x =>
    cs_int (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2
  have hki : ∀ x, Integrable fun z => k z * ρ (x - z) := fun x =>
    li_int hk.locallyIntegrable (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2
  have hh2 : ∀ x, Integrable fun z => h z ^ 2 * ρ (x - z) := fun x => by
    have := li_int (li_mul hk.locallyIntegrable (ew_smooth hW).continuous)
      (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [hdef, kdef]; ring
  have hhi : ∀ x, Integrable fun z => |h z| * ρ (x - z) := fun x => by
    have := (li_int hh (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2).abs
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [abs_mul, abs_of_nonneg (hρ.nn _)]
  let J : (𝔼 n) → ℝ := fun x => ∫ z, |h z| * ρ (x - z)
  have hJ0 : ∀ x, 0 ≤ J x := fun x => integral_nonneg fun z => mul_nonneg (abs_nonneg _) (hρ.nn _)
  have hJ2 : ∀ x, J x ^ 2 ≤ ∫ z, h z ^ 2 * ρ (x - z) := by
    intro x
    have h1 : 0 ≤ ∫ z, (|h z| - J x) ^ 2 * ρ (x - z) :=
      integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hρ.nn _)
    have e : ∀ z, (|h z| - J x) ^ 2 * ρ (x - z) = h z ^ 2 * ρ (x - z) -
        2 * J x * (|h z| * ρ (x - z)) + J x ^ 2 * ρ (x - z) := fun z => by
      rw [sub_sq, sq_abs]; ring
    simp only [e] at h1
    rw [integral_add (isub (hh2 x) ((hhi x).const_mul _)) ((hρi x).const_mul _),
      integral_sub (hh2 x) ((hhi x).const_mul _), integral_const_mul, integral_const_mul,
      moll_one hρ x] at h1
    change 0 ≤ _ - 2 * J x * J x + _ at h1
    linarith
  have hHJ : ∀ x, |H x| ≤ J x := fun x => by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [abs_mul, abs_of_nonneg (hρ.nn _)]
  have hrJ : ∀ i x, |r i x| ≤ M * ε * J x := by
    intro i x
    have e : r i x = ∫ z, h z * (D i W z - D i W x) * ρ (x - z) := by
      have i1 := li_int (li_mul hh (hWc i)) (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2
      have i2 := li_int hh (hρ.tf.refl x).1.continuous (hρ.tf.refl x).2
      simp only [r, K, Hdef, cn]
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hhi x).const_mul _)
      (ae_of_all _ fun z => ?_)
    simp only [abs_mul, abs_of_nonneg (hρ.nn _)]
    by_cases hz : ρ (x - z) = 0
    · simp [hz]
    · have h1 := hρ.sup _ hz
      have h2 := hlip i z x
      rw [norm_sub_rev] at h2
      have h3 : |D i W z - D i W x| ≤ M * ε := h2.trans (mul_le_mul_of_nonneg_left h1 hM)
      calc |h z| * |D i W z - D i W x| * ρ (x - z) ≤ |h z| * (M * ε) * ρ (x - z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (hρ.nn _)
        _ = _ := by ring
  have hJk : ∀ x ∈ tsupport ζ, Real.exp (W x) * J x ^ 2 ≤ 2 * cn k ρ x := by
    intro x hx
    refine (mul_le_mul_of_nonneg_left (hJ2 x) (Real.exp_pos _).le).trans ?_
    unfold cn
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((hh2 x).const_mul _) ((hki x).const_mul _) fun z => ?_
    simp only
    by_cases hz : ρ (x - z) = 0
    · simp [hz]
    · have h1 := hosc x hx z (hρ.sup _ hz)
      have h2 : Real.exp (W x) * ew W z ≤ 2 := by
        rw [← Real.exp_add]
        calc Real.exp (W x + -W z) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
          _ = 2 := Real.exp_log two_pos
      have h3 : 0 ≤ k z * ρ (x - z) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hρ.nn _)
      calc Real.exp (W x) * (h z ^ 2 * ρ (x - z)) = (Real.exp (W x) * ew W z) * (k z *
          ρ (x - z)) := by
            simp only [hdef, kdef]; ring
        _ ≤ 2 * (k z * ρ (x - z)) := mul_le_mul_of_nonneg_right h2 h3
  have hkc : Integrable (cn k ρ) := by
    rw [cn_eq]; exact hk.integrable_convolution _ (cs_int hρ.tf.1.continuous hρ.tf.2)
  have hkc1 : ∫ x, cn k ρ x = ∫ x, k x := by
    rw [cn_eq, integral_convolution _ hk (cs_int hρ.tf.1.continuous hρ.tf.2), hρ.one]; simp
  have hkn : ∀ x, 0 ≤ cn k ρ x := fun x => integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hρ.nn _)
  -- pointwise inequality
  have hpt : ∀ i x, 1 / 2 * (ew W x * (ζ x * D i G x) ^ 2) - (D i H x + K i x) * D i ψ x ≤
      2 * (5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2) * cn k ρ x := by
    intro i x
    by_cases hx : x ∈ tsupport ζ
    · rw [hflux, hDψ]
      set a := ζ x * D i G x
      set b := D i ζ x * G x
      set P := ew W x with Pdef
      set Q := Real.exp (W x) with Qdef
      have hP : 0 < P := Real.exp_pos _
      have hQ : 0 < Q := Real.exp_pos _
      have hPQ : P * Q = 1 := eP x
      have e1 : (P * D i G x + r i x) * (ζ x * (a + 2 * b)) = P * a ^ 2 + 2 * P * a * b +
          r i x * ζ x * a + 2 * (r i x * ζ x) * b := by simp only [a]; ring
      rw [e1]
      set q := r i x * ζ x
      have s1 : 0 ≤ P * (a / 2 + 2 * b) ^ 2 := by positivity
      have s2 : 0 ≤ P * (a / 2 + Q * q) ^ 2 := by positivity
      have s3 : 0 ≤ P * (b + Q * q) ^ 2 := by positivity
      have t2 : P * (a / 2 + Q * q) ^ 2 = P * a ^ 2 / 4 + q * a + Q * q ^ 2 := by
        have : P * (a / 2 + Q * q) ^ 2 = P * a ^ 2 / 4 + (P * Q) * (q * a) + (P * Q) * Q * q ^ 2 :=
            by
          ring
        rw [this, hPQ]; ring
      have t3 : P * (b + Q * q) ^ 2 = P * b ^ 2 + 2 * (q * b) + Q * q ^ 2 := by
        have : P * (b + Q * q) ^ 2 = P * b ^ 2 + 2 * (P * Q) * (q * b) + (P * Q) * Q * q ^ 2 := by
          ring
        rw [this, hPQ]; ring
      rw [t2] at s2; rw [t3] at s3
      have b1 : P * b ^ 2 ≤ c ^ 2 * (Q * J x ^ 2) := by
        have g1 : P * G x ^ 2 = Q * H x ^ 2 := by
          have : P * G x ^ 2 = (P * Q) * (Q * H x ^ 2) := by simp only [Gdef]; ring
          rw [this, hPQ, one_mul]
        have g2 : H x ^ 2 ≤ J x ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHJ x) 2
        have g3 : D i ζ x ^ 2 ≤ c ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ2 i x) 2
        calc P * b ^ 2 = D i ζ x ^ 2 * (P * G x ^ 2) := by simp only [b]; ring
          _ = D i ζ x ^ 2 * (Q * H x ^ 2) := by rw [g1]
          _ ≤ c ^ 2 * (Q * J x ^ 2) := mul_le_mul g3 (mul_le_mul_of_nonneg_left g2 hQ.le)
              (by positivity) (by positivity)
      have b2 : Q * q ^ 2 ≤ M ^ 2 * ε ^ 2 * (Q * J x ^ 2) := by
        have g2 : r i x ^ 2 ≤ (M * ε * J x) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrJ i x) 2
        have g3 : ζ x ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hζ1 x)
        calc Q * q ^ 2 = Q * (r i x ^ 2 * ζ x ^ 2) := by simp only [q]; ring
          _ ≤ Q * ((M * ε * J x) ^ 2 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul g2 g3 (sq_nonneg _) (sq_nonneg _)) hQ.le
          _ = _ := by ring
      have b3 := hJk x hx
      have b4 : 0 ≤ 5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2 := by positivity
      have b5 := mul_le_mul_of_nonneg_left b3 b4
      have t1 : P * (a / 2 + 2 * b) ^ 2 = P * a ^ 2 / 4 + 2 * P * a * b + 4 * (P * b ^ 2) := by ring
      rw [t1] at s1
      have t4 : (5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2) * (Q * J x ^ 2) =
        5 * (c ^ 2 * (Q * J x ^ 2)) + 2 * (M ^ 2 * ε ^ 2 * (Q * J x ^ 2)) := by ring
      rw [t4] at b5
      linarith
    · have h1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hDψ, h1]
      have := hkn x
      have : 0 ≤ 2 * (5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2) * cn k ρ x := by positivity
      simpa using this
  -- integrate
  have hiA : ∀ i, Integrable fun x => ew W x * (ζ x * D i G x) ^ 2 := fun i => by
    have : (fun x => ew W x * (ζ x * D i G x) ^ 2) =
      fun x => ζ x * (ζ x * D i G x ^ 2 * ew W x) := by ext x; ring
    rw [this]
    exact cs_int (hζ.1.continuous.mul ((hζ.1.continuous.mul
      ((D_smooth sG i).continuous.pow 2)).mul (ew_smooth hW).continuous)) hζ.2.mul_right
  have hiB : ∀ i, Integrable fun x => (D i H x + K i x) * D i ψ x := fun i =>
    cs_int (((D_smooth sH i).continuous.add (sK i).continuous).mul (sψ.D i).1.continuous)
      (sψ.D i).2.mul_left
  have hfin : ∀ i, 1 / 2 * ∫ x, ew W x * (ζ x * D i G x) ^ 2 ≤
      (∫ x, (D i H x + K i x) * D i ψ x) +
        2 * (5 * c ^ 2 + 2 * M ^ 2 * ε ^ 2) * ∫ x, k x := by
    intro i
    have := integral_mono (isub ((hiA i).const_mul (1 / 2)) (hiB i)) (hkc.const_mul _) (hpt i)
    rw [integral_sub ((hiA i).const_mul _) (hiB i), integral_const_mul, integral_const_mul,
      hkc1] at this
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hfin i
  rw [Finset.sum_add_distrib, htest, zero_add, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith

end

/-! ### Density of the range of the generator -/

section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

variable {n : ℕ}

private theorem exists_cutoff : ∃ χ : (𝔼 n) → ℝ, TF χ ∧ (∀ x, |χ x| ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → χ x =
    1) := by
  let φ : ContDiffBump (0 : 𝔼 n) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport⟩, fun x => ?_, fun x hx => ?_⟩
  · rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
  · exact φ.one_of_mem_closedBall (by simpa using hx)

private theorem bdd_of_cs {f : (𝔼 n) → ℝ} (h : Continuous f) (hs : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := h.bounded_above_of_compact_support hs
  exact ⟨|C|, abs_nonneg _, fun x => (hC x).trans (le_abs_self _)⟩

/-- dilated cutoffs -/
private theorem exists_cutoffs : ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ N : ℝ, 0 < N → ∃ ζ : (𝔼 n) → ℝ, TF ζ ∧
    (∀ x, |ζ x| ≤ 1) ∧ (∀ x, ‖x‖ ≤ N → ζ x = 1) ∧ ∀ i x, |D i ζ x| ≤ c0 / N := by
  obtain ⟨χ, hχ, h1, h2⟩ := exists_cutoff (n := n)
  have h3 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x, |D i χ x| ≤ C := fun i =>
    bdd_of_cs (hχ.D i).1.continuous (hχ.D i).2
  choose C hC0 hC using h3
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun N hN => ?_⟩
  have hN' : N⁻¹ ≠ 0 := inv_ne_zero hN.ne'
  refine ⟨fun x => χ (N⁻¹ • x), ⟨hχ.1.comp (contDiff_const_smul _), ?_⟩, fun x => h1 _,
    fun x hx => h2 _ ?_, fun i x => ?_⟩
  · exact hχ.2.comp_homeomorph (Homeomorph.smulOfNeZero N⁻¹ hN')
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_le_iff₀ hN]; linarith
  · have h4 : HasFDerivAt (fun x : 𝔼 n => N⁻¹ • x) (N⁻¹ • ContinuousLinearMap.id ℝ (𝔼 n)) x :=
      (hasFDerivAt_id x).fun_const_smul _
    have h5 : HasFDerivAt (fun x => χ (N⁻¹ • x))
      ((fderiv ℝ χ (N⁻¹ • x)).comp (N⁻¹ • ContinuousLinearMap.id ℝ (𝔼 n))) x :=
      ((sm_diff hχ.1) _).hasFDerivAt.comp x h4
    have h6 : D i (fun x => χ (N⁻¹ • x)) x = N⁻¹ * D i χ (N⁻¹ • x) := by
      unfold D; rw [h5.fderiv]; simp
    rw [h6, abs_mul, abs_of_pos (inv_pos.2 hN), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((hC i _).trans ?_) (inv_pos.2 hN).le
    exact Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)

/-- a bump function used as mollifier -/
private noncomputable def bump (n : ℕ) (ε : ℝ) (h : 0 < ε) : ContDiffBump (0 : 𝔼 n) := ⟨ε / 2, ε,
    by linarith, by linarith⟩

private theorem bump_moll {ε : ℝ} (h : 0 < ε) : Moll ε ((bump n ε h).normed volume) where
  tf := ⟨(bump n ε h).contDiff_normed, (bump n ε h).hasCompactSupport_normed⟩
  nn := (bump n ε h).nonneg_normed
  one := (bump n ε h).integral_normed
  sup := fun x hx => by
    have h1 : x ∈ Function.support ((bump n ε h).normed volume) := hx
    rw [(bump n ε h).support_normed_eq] at h1
    have : ‖x‖ < ε := by simpa [bump] using h1
    exact this.le

private theorem osc_small {W : (𝔼 n) →
    ℝ} (hW : Continuous W) {K : Set (𝔼 n)} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ∀ x ∈ K, ∀ z, ‖x - z‖ ≤ ε → W x - W z ≤ δ := by
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  have hu := hK'.uniformContinuousOn_of_continuous hW.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨ε, hε, h⟩ := hu δ hδ
  refine ⟨min (ε / 2) 1, by positivity, fun x hx z hz => ?_⟩
  have h1 : dist x z ≤ min (ε / 2) 1 := by rwa [dist_eq_norm]
  have h2 : z ∈ Metric.cthickening 1 K :=
    Metric.mem_cthickening_of_dist_le z x 1 K hx (by
        rw [dist_comm]; exact h1.trans (min_le_right _ _))
  have h3 := h x (Metric.self_subset_cthickening K hx) z h2
    (lt_of_le_of_lt (h1.trans (min_le_left _ _)) (by linarith))
  rw [Real.dist_eq] at h3
  exact (le_abs_self _).trans h3.le

private theorem fderiv_enorm_le {G : (𝔼 n) → ℝ} (x : 𝔼 n) :
    ‖fderiv ℝ G x‖ ≤ ∑ i, |D i G x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v =>
      ?_
  have e : v = ∑ i, v i • (ee i : 𝔼 n) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (abs_nonneg _)

/-- translation estimate in `L¹` -/
private theorem transl {G : (𝔼 n) → ℝ} (hG : ContDiff ℝ ∞ G) (w : 𝔼 n) (r : ℝ) :
    ∫⁻ x in Metric.closedBall 0 r, ‖G (x + w) - G x‖ₑ ≤
      ‖w‖ₑ * ∫⁻ x in Metric.closedBall 0 (r + ‖w‖), ‖fderiv ℝ G x‖ₑ := by
  have hc : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  let F : (𝔼 n) → ℝ≥0∞ := (Metric.closedBall 0 (r + ‖w‖)).indicator fun x => ‖fderiv ℝ G x‖ₑ
  have hF : Measurable F := hc.measurable.eNorm.indicator Metric.isClosed_closedBall.measurableSet
  have h1 : ∀ x ∈ Metric.closedBall (0 : 𝔼 n) r, ‖G (x + w) - G x‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖w‖ₑ * F (x + t • w) := by
    intro x hx
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (x + t • w))
        (fderiv ℝ G (x + t • w) w) t := fun t _ => by
      have h2 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add x
      exact ((sm_diff hG) _).hasFDerivAt.comp_hasDerivAt t h2
    have hcc : Continuous fun t : ℝ => fderiv ℝ G (x + t • w) w :=
      (hc.comp (by fun_prop)).clm_apply continuous_const
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcc.intervalIntegrable _ _)
    simp only [one_smul, zero_smul, add_zero] at h3
    rw [← h3, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have h4 : x + t • w ∈ Metric.closedBall (0 : 𝔼 n) (r + ‖w‖) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      refine (norm_add_le _ _).trans (add_le_add hx ?_)
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    simp only [F, indicator_of_mem h4]
    rw [mul_comm]
    exact ContinuousLinearMap.le_opENorm _ _
  have hm : Measurable fun p : (𝔼 n) × ℝ => ‖w‖ₑ * F (p.1 + p.2 • w) :=
    (hF.comp (by fun_prop)).const_mul _
  calc ∫⁻ x in Metric.closedBall 0 r, ‖G (x + w) - G x‖ₑ
      ≤ ∫⁻ x in Metric.closedBall 0 r, ∫⁻ t in Ioc (0 : ℝ) 1, ‖w‖ₑ * F (x + t • w) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet h1
    _ ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖w‖ₑ * F (x + t • w) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖w‖ₑ * F (x + t • w) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖w‖ₑ * ∫⁻ x, F x := by
        refine lintegral_congr fun t => ?_
        have hFt : Measurable fun x : 𝔼 n => F (x + t • w) := hF.comp (by fun_prop)
        rw [lintegral_const_mul _ hFt, lintegral_add_right_eq_self F]
    _ = ‖w‖ₑ * ∫⁻ x, F x := by simp
    _ = _ := by rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]

private theorem const_of_transl {g : (𝔼 n) → ℝ} (hg : Measurable g)
    (h : ∀ w, ∀ᵐ x, g (x + w) = g x) : ∃ c, ∀ᵐ x, g x = c := by
  have hm : MeasurableSet {p : (𝔼 n) × (𝔼 n) | g (p.2 + p.1) = g p.2} :=
    measurableSet_eq_fun (hg.comp (by fun_prop)) (hg.comp (by fun_prop))
  have h1 := (Measure.ae_ae_comm (μ := (volume : Measure (𝔼 n))) (ν := (volume : Measure (𝔼 n)))
    (p := fun w x => g (x + w) = g x) hm).1 (ae_of_all _ h)
  obtain ⟨x0, hx0⟩ := h1.exists
  refine ⟨g x0, ?_⟩
  have h2 := (measurePreserving_add_left (volume : Measure (𝔼 n)) (-x0)).quasiMeasurePreserving.ae
      hx0
  filter_upwards [h2] with y hy
  simpa using hy

/-- from weighted energy to local `L¹` bounds of the gradient -/
private theorem grad_L1 {W G ζ : (𝔼 n) →
    ℝ} (hW : ContDiff ℝ ∞ W) (sG : ContDiff ℝ ∞ G) (hζ : TF ζ) {r m t A : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hmle : ∀ x ∈ Metric.closedBall (0 : 𝔼 n) r, m ≤ ew W x)
    (hz : ∀ x ∈ Metric.closedBall (0 : 𝔼 n) r, ζ x = 1)
    (hen : ∑ i, ∫ x, ew W x * (ζ x * D i G x) ^ 2 ≤ A * t ^ 2) :
    ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ G x‖ₑ ≤
      ENNReal.ofReal ((n * volume.real (Metric.closedBall (0 : 𝔼 n) r) + A / m) / 2 * t) := by
  have hBc : IsCompact (Metric.closedBall (0 : 𝔼 n) r) := isCompact_closedBall _ _
  have hcf : Continuous (fderiv ℝ G) := sG.continuous_fderiv (by simp)
  have hi1 : IntegrableOn (fun x => ‖fderiv ℝ G x‖) (Metric.closedBall 0 r) :=
    hcf.norm.continuousOn.integrableOn_compact hBc
  have e1 : ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ G x‖ₑ =
      ENNReal.ofReal (∫ x in Metric.closedBall 0 r, ‖fderiv ℝ G x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ fun _ => norm_nonneg _)]
    exact lintegral_congr fun x => (ofReal_norm _).symm
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  have iE : ∀ i, Integrable fun x => ew W x * (ζ x * D i G x) ^ 2 := fun i => by
    have : (fun x => ew W x * (ζ x * D i G x) ^ 2) =
      fun x => ζ x * (ζ x * D i G x ^ 2 * ew W x) := by ext x; ring
    rw [this]
    exact cs_int (hζ.1.continuous.mul ((hζ.1.continuous.mul
      ((D_smooth sG i).continuous.pow 2)).mul (ew_smooth hW).continuous)) hζ.2.mul_right
  have hpt : ∀ x ∈ Metric.closedBall (0 : 𝔼 n) r, ‖fderiv ℝ G x‖ ≤
      n * t / 2 + 1 / (2 * m * t) * ∑ i, ew W x * (ζ x * D i G x) ^ 2 := by
    intro x hx
    refine (fderiv_enorm_le x).trans ?_
    have hmx := hmle x hx
    have h3 : ∀ i, |D i G x| ≤ t / 2 + 1 / (2 * m * t) * (ew W x * (ζ x * D i G x) ^ 2) := by
      intro i
      rw [hz x hx, one_mul]
      set a := D i G x
      have h4 : |a| ≤ t / 2 + a ^ 2 / (2 * t) := by
        have h5 : 0 ≤ (|a| - t) ^ 2 / (2 * t) := by positivity
        have h6 : (|a| - t) ^ 2 / (2 * t) = a ^ 2 / (2 * t) - |a| + t / 2 := by
          rw [sub_sq, sq_abs]; field_simp
        linarith
      have h7 : a ^ 2 / (2 * t) ≤ 1 / (2 * m * t) * (ew W x * a ^ 2) := by
        have h8 : a ^ 2 / (2 * t) = 1 / (2 * m * t) * (m * a ^ 2) := by field_simp
        rw [h8]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmx (sq_nonneg _))
          (by positivity)
      linarith
    refine (Finset.sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp; ring
  have iS : Integrable fun x => ∑ i, ew W x * (ζ x * D i G x) ^ 2 :=
    integrable_finsetSum _ fun i _ => iE i
  have hv : volume (Metric.closedBall (0 : 𝔼 n) r) ≠ ⊤ := hBc.measure_lt_top.ne
  set V : ℝ := volume.real (Metric.closedBall (0 : 𝔼 n) r) with hV
  calc ∫ x in Metric.closedBall 0 r, ‖fderiv ℝ G x‖
      ≤ ∫ x in Metric.closedBall 0 r, (n * t / 2 + 1 / (2 * m * t) *
          ∑ i, ew W x * (ζ x * D i G x) ^ 2) := by
        refine setIntegral_mono_on hi1 ?_ Metric.isClosed_closedBall.measurableSet hpt
        exact (integrableOn_const hv).add (iS.const_mul _).integrableOn
    _ = V * (n * t / 2) + 1 / (2 * m * t) *
          ∫ x in Metric.closedBall 0 r, ∑ i, ew W x * (ζ x * D i G x) ^ 2 := by
        rw [integral_add (integrableOn_const hv) (iS.const_mul _).integrableOn,
          integral_const_mul]
        simp [hV]
    _ ≤ V * (n * t / 2) + 1 / (2 * m * t) * (A * t ^ 2) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (setIntegral_le_integral iS (ae_of_all _ fun x => Finset.sum_nonneg fun i _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans ?_
        rw [integral_finsetSum _ fun i _ => iE i]
        exact hen
    _ = (n * V + A / m) / 2 * t := by field_simp

private theorem ae_shift {p : (𝔼 n) → Prop} (h : ∀ᵐ x, p x) (w : 𝔼 n) : ∀ᵐ x : 𝔼 n, p (x + w) :=
  (measurePreserving_add_right (volume : Measure (𝔼 n)) w).quasiMeasurePreserving.ae h

private theorem fatou0 {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {f : ℕ → α → ℝ≥0∞}
    {g : α → ℝ≥0∞} {b : ℕ → ℝ≥0∞} (hf : ∀ j, Measurable (f j))
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hb : ∀ j, ∫⁻ x, f j x ∂ν ≤ b j) (hb0 : Tendsto b atTop (𝓝 0)) : ∫⁻ x, g x ∂ν = 0 := by
  have h1 : ∫⁻ x, g x ∂ν = ∫⁻ x, liminf (fun j => f j x) atTop ∂ν :=
    lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
  have h2 : ∫⁻ x, g x ∂ν ≤ liminf (fun j => ∫⁻ x, f j x ∂ν) atTop := by
    rw [h1]; exact lintegral_liminf_le hf
  have h3 : Tendsto (fun j => ∫⁻ x, f j x ∂ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb0 (fun _ => bot_le) hb
  rw [h3.liminf_eq] at h2
  exact le_antisymm h2 bot_le

/-- a function approximated by smooth functions with vanishing gradients is constant -/
private theorem const_of_approx {g : (𝔼 n) → ℝ} (hg : Measurable g) {G : ℕ → (𝔼 n) → ℝ}
    (sG : ∀ j, ContDiff ℝ ∞ (G j))
    (hconv : ∀ᵐ x, Tendsto (fun j => G j x) atTop (𝓝 (g x)))
    (hgrad : ∀ r : ℝ, Tendsto (fun j => ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ (G j) x‖ₑ)
      atTop (𝓝 0)) : ∃ c, ∀ᵐ x, g x = c := by
  refine const_of_transl hg fun w => ?_
  have hconvw : ∀ᵐ x, Tendsto (fun j => G j (x + w)) atTop (𝓝 (g (x + w))) :=
    ae_shift (p := fun x => Tendsto (fun j => G j x) atTop (𝓝 (g x))) hconv w
  have hmw : Measurable fun x : 𝔼 n => g (x + w) := hg.comp (measurable_id.add_const w)
  have hmd : Measurable fun x : 𝔼 n => ‖g (x + w) - g x‖ₑ := (hmw.sub hg).eNorm
  have hmG : ∀ j, Measurable fun x : 𝔼 n => ‖G j (x + w) - G j x‖ₑ := fun j => by
    have h1 : Measurable fun x : 𝔼 n => G j (x + w) :=
      (sG j).continuous.measurable.comp (measurable_id.add_const w)
    exact (h1.sub (sG j).continuous.measurable).eNorm
  have hball : ∀ r : ℝ, ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : 𝔼 n) r)),
      g (x + w) = g x := by
    intro r
    have h0 : ∫⁻ x in Metric.closedBall 0 r, ‖g (x + w) - g x‖ₑ = 0 := by
      have h2 : Tendsto (fun j => ‖w‖ₑ * ∫⁻ x in Metric.closedBall 0 (r + ‖w‖),
          ‖fderiv ℝ (G j) x‖ₑ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (hgrad (r + ‖w‖)) (a := ‖w‖ₑ) (Or.inr eNorm_ne_top)
        rwa [mul_zero] at this
      refine fatou0 hmG (ae_restrict_of_ae ?_) (fun j => transl (sG j) w r) h2
      filter_upwards [hconv, hconvw] with x h1 h2
      exact (h2.sub h1).eNorm
    rw [lintegral_eq_zero_iff hmd] at h0
    filter_upwards [h0] with x hx
    have : g (x + w) - g x = 0 := eNorm_eq_zero.1 hx
    linarith
  have hun : ∀ᵐ x, ∀ N : ℕ, x ∈ Metric.closedBall (0 : 𝔼 n) N → g (x + w) = g x := by
    rw [ae_all_iff]
    exact fun N => (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 (hball N)
  filter_upwards [hun] with x hx
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  exact hx N (by simpa using hN)

/-- the range of the generator on test functions is dense in the mean-zero functions -/
private theorem dens {W g : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ i, ∀ x y, |D i W x - D i W y| ≤ M * ‖x - y‖) (hg : Measurable g)
    (hh : LocallyIntegrable (fun x => g x * ew W x))
    (hk : Integrable (fun x => g x ^ 2 * ew W x))
    (horth : ∀ u, TF u → ∫ x, g x * (LW W u x * ew W x) = 0) : ∃ c, ∀ᵐ x, g x = c := by
  obtain ⟨c0, hc0, hcut⟩ := exists_cutoffs (n := n)
  have hNpos : ∀ j : ℕ, (0 : ℝ) < j + 1 := fun j => by positivity
  choose ζ hζ hζ1 hζ2 hζ3 using fun j : ℕ => hcut (j + 1) (hNpos j)
  choose ε0 hε0 hosc using fun j : ℕ =>
    osc_small hW.continuous (hζ j).2 (Real.log_pos one_lt_two)
  let ε : ℕ → ℝ := fun j => min (ε0 j) (1 / (j + 1))
  have hε : ∀ j, 0 < ε j := fun j => lt_min (hε0 j) (by positivity)
  have hε1 : ∀ j, ε j ≤ 1 / (j + 1) := fun j => min_le_right _ _
  let ρ : ℕ → (𝔼 n) → ℝ := fun j => (bump n (ε j) (hε j)).normed volume
  have hρ : ∀ j, Moll (ε j) (ρ j) := fun j => bump_moll (hε j)
  let h : (𝔼 n) → ℝ := fun x => g x * ew W x
  let G : ℕ → (𝔼 n) → ℝ := fun j y => cn h (ρ j) y * Real.exp (W y)
  have sG : ∀ j, ContDiff ℝ ∞ (G j) := fun j => (cn_smooth hh (hρ j).tf).mul hW.exp
  set Q := ∫ x, g x ^ 2 * ew W x with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  -- energy decay
  let A : ℝ := n * (4 * (5 * c0 ^ 2 + 2 * M ^ 2) * Q)
  have hA0 : 0 ≤ A := by positivity
  have hen : ∀ j : ℕ, ∑ i, ∫ x, ew W x * (ζ j x * D i (G j) x) ^ 2 ≤ A * (1 / (j + 1)) ^ 2 := by
    intro j
    refine (energy hW hM hlip hh hk horth (hρ j) (hζ j) (hζ1 j) (hζ3 j)
      (fun x hx z hz => hosc j x hx z (hz.trans (min_le_left _ _)))).trans ?_
    have h1 : ε j ^ 2 ≤ (1 / ((j : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (hε j).le (hε1 j) 2
    have h2 : (c0 / ((j : ℝ) + 1)) ^ 2 = c0 ^ 2 * (1 / ((j : ℝ) + 1)) ^ 2 := by ring
    rw [h2]
    have h3 : 4 * (5 * (c0 ^ 2 * (1 / ((j : ℝ) + 1)) ^ 2) + 2 * M ^ 2 * ε j ^ 2) * Q ≤
        4 * (5 * c0 ^ 2 + 2 * M ^ 2) * Q * (1 / ((j : ℝ) + 1)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * M ^ 2 * Q)
      nlinarith
    calc (n : ℝ) * _ ≤ n * (4 * (5 * c0 ^ 2 + 2 * M ^ 2) * Q * (1 / ((j : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      _ = _ := by simp only [A]; ring
  -- gradients tend to zero in local `L¹`
  have hgrad : ∀ r : ℝ, Tendsto (fun j => ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ (G j) x‖ₑ)
      atTop (𝓝 0) := by
    intro r
    have hBc : IsCompact (Metric.closedBall (0 : 𝔼 n) r) := isCompact_closedBall _ _
    obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ x ∈ Metric.closedBall (0 : 𝔼 n) r, m ≤ ew W x := by
      rcases (Metric.closedBall (0 : 𝔼 n) r).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨x0, -, hx0⟩ := hBc.exists_isMinOn hne (ew_smooth hW).continuous.continuousOn
        exact ⟨ew W x0, Real.exp_pos _, fun x hx => hx0 hx⟩
    let B : ℝ := (n * volume.real (Metric.closedBall (0 : 𝔼 n) r) + A / m) / 2
    have hbound : ∀ᶠ j : ℕ in atTop, ∫⁻ x in Metric.closedBall 0 r, ‖fderiv ℝ (G j) x‖ₑ ≤
        ENNReal.ofReal (B * (1 / (j + 1))) := by
      obtain ⟨N, hN⟩ := exists_nat_ge r
      filter_upwards [eventually_ge_atTop N] with j hj
      have hjr : r ≤ j + 1 := by
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        linarith
      exact grad_L1 hW (sG j) (hζ j) hm (by positivity) hmle
        (fun x hx => hζ2 j x ((mem_closedBall_zero_iff.1 hx).trans hjr)) (hen j)
    have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (B * (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      rw [mul_zero] at h1
      simpa using ENNReal.tendsto_ofReal h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) hbound
  -- pointwise convergence
  have hconv : ∀ᵐ x, Tendsto (fun j => G j x) atTop (𝓝 (g x)) := by
    have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure (𝔼 n))) (φ := fun j => bump n (ε j) (hε j)) (l := atTop) (K := 2)
      (by
        refine squeeze_zero (fun j => (hε j).le) hε1 tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun j => le_of_eq (by simp only [bump]; ring)) hh
    filter_upwards [h1] with x hx
    have h2 : ∀ j, ((bump n (ε j) (hε j)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        h) x = cn h (ρ j) x := by
      intro j
      rw [convolution_lsmul_swap]
      exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)
    have h3 := (hx.congr h2).mul_const (Real.exp (W x))
    have h4 : h x * Real.exp (W x) = g x := by
      simp only [h, ew, mul_assoc, ← Real.exp_add]; simp
    change Tendsto _ atTop (𝓝 (h x * Real.exp (W x))) at h3
    rwa [h4] at h3
  exact const_of_approx hg sG hconv hgrad

end

/-! ### The improved Lichnerowicz inequality -/

section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- the probability measure with density `exp (-W)` -/
private noncomputable def nuW (W : (𝔼 n) → ℝ) : Measure (𝔼 n) :=
  volume.withDensity fun x => ENNReal.ofReal (ew W x)

private theorem nint {W : (𝔼 n) → ℝ} (hW : Continuous W) (f : (𝔼 n) → ℝ) :
    ∫ x, f x ∂(nuW W) = ∫ x, f x * ew W x := by
  rw [nuW, integral_withDensity_eq_integral_toReal_smul₀]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring
  · exact (hW.neg.rexp).measurable.ennreal_ofReal.aemeasurable
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem nintble {W : (𝔼 n) → ℝ} (hW : Continuous W) (f : (𝔼 n) → ℝ) :
    Integrable f (nuW W) ↔ Integrable fun x => f x * ew W x := by
  rw [nuW, integrable_withDensity_iff_integrable_smul']
  · refine integrable_congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring
  · exact (hW.neg.rexp).measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem nuW_prob {W : (𝔼 n) → ℝ} (hi : Integrable (ew W)) (h1 : ∫ x, ew W x = 1) :
    IsProbabilityMeasure (nuW W) := by
  refine ⟨?_⟩
  rw [nuW, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le), h1]
  simp

/-- Cauchy–Schwarz for square-integrable real functions -/
private theorem cs_ineq {α : Type*} {m : MeasurableSpace α} {ν : Measure α} {a b : α → ℝ}
    (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ x, a x * b x ∂ν) ^ 2 ≤ (∫ x, a x ^ 2 ∂ν) * ∫ x, b x ^ 2 ∂ν := by
  have h1 := ha.integrable_sq
  have h2 := hb.integrable_sq
  have h3 : Integrable (fun x => a x * b x) ν := ha.integrable_mul hb
  have h4 : ∀ t : ℝ, 0 ≤ (∫ x, b x ^ 2 ∂ν) * (t * t) + (2 * ∫ x, a x * b x ∂ν) * t +
      ∫ x, a x ^ 2 ∂ν := by
    intro t
    have h5 : 0 ≤ ∫ x, (a x + t * b x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (a x + t * b x) ^ 2 = a x ^ 2 + 2 * t * (a x * b x) + t ^ 2 * b x ^ 2 :=
      fun x => by ring
    simp only [e] at h5
    rw [integral_add (iadd h1 (h3.const_mul _)) (h2.const_mul _),
      integral_add h1 (h3.const_mul _), integral_const_mul, integral_const_mul] at h5
    linarith
  have h6 := discrim_le_zero h4
  unfold discrim at h6
  linarith

private theorem LW_add {W u v : (𝔼 n) → ℝ} (hu : TF u) (hv : TF v) :
    LW W (fun x => u x + v x) = fun x => LW W u x + LW W v x := by
  ext x
  simp only [LW, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_add (sm_diff hu.1) (sm_diff hv.1), D_add (sm_diff (hu.D i).1) (sm_diff (hv.D i).1)]
  ring

private theorem LW_zero (W : (𝔼 n) → ℝ) (x : 𝔼 n) : LW W (fun _ => 0) x = 0 := by
  have h : ∀ i : Fin n, D i (fun _ : 𝔼 n => (0 : ℝ)) = fun _ => 0 := fun i => by ext x; simp [D]
  simp only [LW, h]; simp

private theorem LW_smul {W u : (𝔼 n) → ℝ} (hu : TF u) (c : ℝ) :
    LW W (fun x => c * u x) = fun x => c * LW W u x := by
  ext x
  simp only [LW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_const_mul (sm_diff hu.1), D_const_mul (sm_diff (hu.D i).1)]
  ring

private theorem TF.memLp {u : (𝔼 n) → ℝ} (hu : Continuous u) (hs : HasCompactSupport u)
    {ν : Measure (𝔼 n)} [IsFiniteMeasure ν] : MemLp u 2 ν := by
  obtain ⟨C, -, hC⟩ := bdd_of_cs hu hs
  exact MemLp.of_bound hu.aestronglyMeasurable C (ae_of_all _ hC)

/-- the Poincaré inequality follows from its dual form on test functions -/
private theorem poinc {W : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ i, ∀ x y, |D i W x - D i W y| ≤ M * ‖x - y‖) (hi : Integrable (ew W))
    (h1 : ∫ x, ew W x = 1) {k : ℝ} (hk : 0 ≤ k)
    (hS : ∀ u, TF u → ∑ i, ∫ x, D i u x ^ 2 * ew W x ≤ k * ∫ x, LW W u x ^ 2 * ew W x)
    {φ : (𝔼 n) → ℝ} (hφ : ContDiff ℝ 1 φ) (h2 : Integrable fun x => φ x ^ 2 * ew W x)
    (hD : ∀ i, Integrable fun x => D i φ x ^ 2 * ew W x) :
    (∫ x, φ x ^ 2 * ew W x) - (∫ x, φ x * ew W x) ^ 2 ≤ k * ∑ i, ∫ x, D i φ x ^ 2 * ew W x := by
  have : IsProbabilityMeasure (nuW W) := nuW_prob hi h1
  set ν := nuW W with hν
  have hWc := hW.continuous
  have mφ : MemLp φ 2 ν := (memLp_two_iff_integrable_sq hφ.continuous.aestronglyMeasurable).2
    ((nintble hWc _).2 h2)
  set a := ∫ x, φ x ∂ν with ha
  have mf : MemLp (fun x => φ x - a) 2 ν := mφ.sub (memLp_const a)
  have mL : ∀ u, TF u → MemLp (LW W u) 2 ν := fun u hu =>
    TF.memLp (LW_smooth hW hu.1).continuous (LW_supp hu.2)
  let V : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {v | ∃ u, TF u ∧ v =ᵐ[ν] LW W u}
      add_mem' := by
        rintro v w ⟨u, hu, h⟩ ⟨u', hu', h'⟩
        refine ⟨fun x => u x + u' x, ⟨hu.1.add hu'.1, hu.2.add hu'.2⟩, ?_⟩
        filter_upwards [Lp.coeFn_add v w, h, h'] with x a1 a2 a3
        rw [a1, LW_add hu hu', Pi.add_apply, a2, a3]
      zero_mem' := by
        refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x a1
        rw [a1, LW_zero]; rfl
      smul_mem' := by
        rintro c v ⟨u, hu, h⟩
        refine ⟨fun x => c * u x, ⟨contDiff_const.mul hu.1, hu.2.mul_left⟩, ?_⟩
        filter_upwards [Lp.coeFn_smul c v, h] with x a1 a2
        rw [a1, LW_smul hu, Pi.smul_apply, a2, smul_eq_mul] }
  let K := V.topologicalClosure
  have hKc : IsClosed (K : Set (Lp ℝ 2 ν)) := V.isClosed_topologicalClosure
  have : CompleteSpace K := hKc.completeSpace_coe
  let f : Lp ℝ 2 ν := mf.toLp
  let o : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp
  have hof : ⇑f =ᵐ[ν] fun x => φ x - a := mf.coeFn_toLp
  have hoo : ⇑o =ᵐ[ν] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have inn : ∀ v w : Lp ℝ 2 ν, inner ℝ v w = ∫ x, v x * w x ∂ν := fun v w => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  have hLm : ∀ u, TF u → ∫ x, LW W u x ∂ν = 0 := fun u hu => by
    have h := ibpL hW (contDiff_const (c := (1 : ℝ))) hu
    rw [nint hWc]
    simp only [one_mul] at h
    rw [h]
    have : ∀ i x, D i (fun _ : 𝔼 n => (1 : ℝ)) x = 0 := fun i x => by simp [D]
    simp [this]
  have hoV : ∀ v ∈ K, inner ℝ o v = 0 := by
    have hcl : IsClosed {v : Lp ℝ 2 ν | inner ℝ o v = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine fun v hv => (closure_minimal (s := (V : Set (Lp ℝ 2 ν))) ?_ hcl) hv
    rintro v ⟨u, hu, h⟩
    change inner ℝ o v = 0
    rw [inn, ← hLm u hu]
    refine integral_congr_ae ?_
    filter_upwards [hoo, h] with x a1 a2
    rw [a1, a2, one_mul]
  have hof0 : inner ℝ o f = 0 := by
    rw [inn]
    have : ∫ x, o x * f x ∂ν = ∫ x, (φ x - a) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hoo, hof] with x a1 a2
      rw [a1, a2, one_mul]
    rw [this, integral_sub (mφ.integrable one_le_two) (integrable_const a)]
    simp [ha]
  -- `f` lies in the closure
  have hfK : f ∈ K := by
    set z := f - K.starProjection f with hz
    have hzo : ∀ v ∈ K, inner ℝ v z = 0 := fun v hv =>
      (K.sub_starProjection_mem_orthogonal f) v hv
    have hzm := Lp.memLp z
    have hzV : ∀ u, TF u → ∫ x, z x * (LW W u x * ew W x) = 0 := by
      intro u hu
      have hv : (mL u hu).toLp ∈ K := V.le_topologicalClosure ⟨u, hu, (mL u hu).coeFn_toLp⟩
      have h3 := hzo _ hv
      rw [inn] at h3
      have h4 : ∫ x, ((mL u hu).toLp) x * z x ∂ν = ∫ x, z x * LW W u x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [(mL u hu).coeFn_toLp] with x a1
        rw [a1]; ring
      rw [h4, nint hWc] at h3
      rw [← h3]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    obtain ⟨c, hc⟩ := dens hW hM hlip (Lp.stronglyMeasurable z).measurable
      ((nintble hWc _).1 (hzm.integrable one_le_two)).locallyIntegrable
      ((nintble hWc _).1 hzm.integrable_sq) hzV
    have hcν : ∀ᵐ x ∂ν, z x = c := (withDensity_absolutelyContinuous _ _).ae_le hc
    have h5 : inner ℝ o z = c := by
      rw [inn]
      have : ∫ x, o x * z x ∂ν = ∫ _, c ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hoo, hcν] with x a1 a2
        rw [a1, a2, one_mul]
      rw [this]; simp
    have h6 : inner ℝ o z = 0 := by
      rw [hz, inner_sub_right, hof0, hoV _ (K.starProjection_apply_mem f), sub_zero]
    have h7 : z = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hcν] with x hx
      rw [hx, ← h5, h6]; rfl
    have h8 : f = K.starProjection f := sub_eq_zero.1 h7
    rw [h8]; exact K.starProjection_apply_mem f
  -- duality bound
  set Eφ := ∑ i, ∫ x, D i φ x ^ 2 * ew W x with hE
  have hE0 : 0 ≤ Eφ := Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hbV : ∀ v ∈ K, inner ℝ f v ≤ √(k * Eφ) * ‖v‖ := by
    have hcl : IsClosed {v : Lp ℝ 2 ν | inner ℝ f v ≤ √(k * Eφ) * ‖v‖} :=
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    refine fun v hv => (closure_minimal (s := (V : Set (Lp ℝ 2 ν))) ?_ hcl) hv
    rintro v ⟨u, hu, h⟩
    change inner ℝ f v ≤ √(k * Eφ) * ‖v‖
    have e1 : inner ℝ f v = -∑ i, ∫ x, D i φ x * D i u x ∂ν := by
      rw [inn]
      have e2 : ∫ x, f x * v x ∂ν = ∫ x, (φ x * LW W u x - a * LW W u x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hof, h] with x a1 a2
        rw [a1, a2]; ring
      have i5 : Integrable (fun x => φ x * LW W u x) ν := mφ.integrable_mul (mL u hu)
      rw [e2, integral_sub i5
        (((mL u hu).integrable one_le_two).const_mul _), integral_const_mul, hLm u hu, mul_zero,
        sub_zero, nint hWc]
      have h3 := ibpL hW hφ hu
      have e3 : ∫ x, φ x * LW W u x * ew W x = ∫ x, φ x * (LW W u x * ew W x) :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [e3, h3]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [nint hWc]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hv2 : ‖v‖ ^ 2 = ∫ x, LW W u x ^ 2 * ew W x := by
      rw [← real_inner_self_eq_norm_sq, inn, ← nint hWc]
      refine integral_congr_ae ?_
      filter_upwards [h] with x a2
      rw [a2]; ring
    have mD : ∀ i, MemLp (D i φ) 2 ν := fun i =>
      (memLp_two_iff_integrable_sq ((hφ.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).2 ((nintble hWc _).2 (hD i))
    have mU : ∀ i, MemLp (D i u) 2 ν := fun i => TF.memLp (hu.D i).1.continuous (hu.D i).2
    have h4 : (∑ i, ∫ x, D i φ x * D i u x ∂ν) ^ 2 ≤ Eφ * (k * ‖v‖ ^ 2) := by
      have h5 : ∀ i, |∫ x, D i φ x * D i u x ∂ν| ≤
          √(∫ x, D i φ x ^ 2 * ew W x) * √(∫ x, D i u x ^ 2 * ew W x) := fun i => by
        rw [← Real.sqrt_mul (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        rw [← nint hWc, ← nint hWc]; exact cs_ineq (mD i) (mU i)
      have h6 : |∑ i, ∫ x, D i φ x * D i u x ∂ν| ≤
          ∑ i, √(∫ x, D i φ x ^ 2 * ew W x) * √(∫ x, D i u x ^ 2 * ew W x) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h5 i)
      have h7 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => √(∫ x, D i φ x ^ 2 * ew W x)) (fun i => √(∫ x, D i u x ^ 2 * ew W x))
      have p1 : ∀ (g : (𝔼 n) → ℝ), 0 ≤ ∫ x, g x ^ 2 * ew W x := fun g =>
        integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      simp only [Real.sq_sqrt (p1 _)] at h7
      have h8 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs] at h8
      refine (h8.trans h7).trans (mul_le_mul_of_nonneg_left ?_ hE0)
      rw [hv2]; exact hS u hu
    have h9 : |∑ i, ∫ x, D i φ x * D i u x ∂ν| ≤ √(k * Eφ) * ‖v‖ := by
      have : √(k * Eφ) * ‖v‖ = √(Eφ * (k * ‖v‖ ^ 2)) := by
        rw [show Eφ * (k * ‖v‖ ^ 2) = (k * Eφ) * ‖v‖ ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg hk hE0) (‖v‖ ^ 2), Real.sqrt_sq (norm_nonneg _)]
      rw [this, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h4
    rw [e1]; exact (neg_le_abs _).trans h9
  have hff := hbV f hfK
  rw [real_inner_self_eq_norm_sq] at hff
  have hf2 : ‖f‖ ^ 2 ≤ k * Eφ := by
    have hs : √(k * Eφ) ^ 2 = k * Eφ := Real.sq_sqrt (by positivity)
    have h0 := Real.sqrt_nonneg (k * Eφ)
    nlinarith [sq_nonneg (‖f‖ - √(k * Eφ))]
  have hf3 : ‖f‖ ^ 2 = (∫ x, φ x ^ 2 * ew W x) - (∫ x, φ x * ew W x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inn, ← nint hWc, ← nint hWc]
    have e2 : ∫ x, f x * f x ∂ν = ∫ x, (φ x ^ 2 - 2 * a * φ x + a ^ 2) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hof] with x a1
      rw [a1]; ring
    have i1 := mφ.integrable_sq
    have i2 := (mφ.integrable one_le_two).const_mul (2 * a)
    rw [e2, integral_add (isub i1 i2) (integrable_const _), integral_sub i1 i2, integral_const_mul,
      ← ha]
    simp; ring
  rw [← hf3]; exact hf2

/-- **improved Lichnerowicz inequality** -/
private theorem lich {W : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) {M s α : ℝ} (hM : 0 ≤ M) (hs : 0 < s)
    (hα : 0 ≤ α) (hlip : ∀ i, ∀ x y, |D i W x - D i W y| ≤ M * ‖x - y‖) (hi : Integrable (ew W))
    (h1 : ∫ x, ew W x = 1)
    (hconv : ∀ x : 𝔼 n, ∀ v : Fin n → ℝ, s * ∑ i, v i ^ 2 ≤
      ∑ j, ∑ i, D j (D i W) x * v i * v j)
    (hl2 : ∀ θ : 𝔼 n, Integrable fun x => inner ℝ θ x ^ 2 * ew W x)
    (hvar : ∀ θ : 𝔼 n, (∫ x, inner ℝ θ x ^ 2 * ew W x) - (∫ x, inner ℝ θ x * ew W x) ^ 2 ≤
      α * ‖θ‖ ^ 2) :
    ∃ k, 0 ≤ k ∧ s * k ^ 2 ≤ α ∧ ∀ φ : (𝔼 n) → ℝ, ContDiff ℝ 1 φ →
      Integrable (fun x => φ x ^ 2 * ew W x) → (∀ i, Integrable fun x => D i φ x ^ 2 * ew W x) →
      (∫ x, φ x ^ 2 * ew W x) - (∫ x, φ x * ew W x) ^ 2 ≤
        k * ∑ i, ∫ x, D i φ x ^ 2 * ew W x := by
  have : IsProbabilityMeasure (nuW W) := nuW_prob hi h1
  have hWc := hW.continuous
  let X : ((𝔼 n) → ℝ) → ℝ := fun u => ∫ x, LW W u x ^ 2 * ew W x
  let Y : ((𝔼 n) → ℝ) → ℝ := fun u => ∑ i, ∫ x, D i u x ^ 2 * ew W x
  have hX0 : ∀ u, 0 ≤ X u := fun u =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hY0 : ∀ u, 0 ≤ Y u := fun u => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  let S : Set ℝ := {k | 0 ≤ k ∧ ∀ u, TF u → Y u ≤ k * X u}
  -- convexity term in Bochner's formula
  have hB : ∀ u, TF u → (∑ j, ∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x) + s * Y u ≤ X u := by
    intro u hu
    have hb := bochner hW hu
    have iD : ∀ i, Integrable fun x => D i u x ^ 2 * ew W x := fun i => by
      have : (fun x => D i u x ^ 2 * ew W x) = fun x => D i u x * (D i u x * ew W x) := by
        ext x; ring
      rw [this]
      exact cs_int ((hu.D i).1.continuous.mul ((hu.D i).1.continuous.mul
        (ew_smooth hW).continuous)) (hu.D i).2.mul_right
    have iW : Integrable fun x => (∑ j, ∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
      simp only [Finset.sum_mul]
      refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => ?_
      have : (fun x => D j (D i W) x * D i u x * D j u x * ew W x) =
        fun x => D j u x * (D j (D i W) x * D i u x * ew W x) := by ext x; ring
      rw [this]
      exact cs_int ((hu.D j).1.continuous.mul (((D_smooth (D_smooth hW i) j).continuous.mul
        (hu.D i).1.continuous).mul (ew_smooth hW).continuous)) (hu.D j).2.mul_right
    have h2 : s * Y u ≤ ∫ x, (∑ j, ∑ i, D j (D i W) x * D i u x * D j u x) * ew W x := by
      simp only [Y]
      rw [← integral_finsetSum _ fun i _ => iD i, ← integral_const_mul]
      refine integral_mono ((integrable_finsetSum _ fun i _ => iD i).const_mul _) iW fun x => ?_
      simp only
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hconv x fun i => D i u x) (Real.exp_pos _).le
    simp only [X]; rw [hb]; linarith
  have hne : S.Nonempty := by
    refine ⟨1 / s, by positivity, fun u hu => ?_⟩
    have h2 := hB u hu
    have h3 : 0 ≤ ∑ j, ∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x := Finset.sum_nonneg fun j _ => hY0 _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs]; linarith
  have hbd : BddBelow S := ⟨0, fun k hk => hk.1⟩
  set k0 := sInf S with hk0
  have hk00 : 0 ≤ k0 := le_csInf hne fun k hk => hk.1
  have hk0S : k0 ∈ S := by
    refine ⟨hk00, fun u hu => ?_⟩
    rcases (hX0 u).eq_or_lt with h | h
    · obtain ⟨k, hk⟩ := hne
      have := hk.2 u hu
      rw [← h] at this ⊢; simpa using this
    · rw [← div_le_iff₀ h]
      exact le_csInf hne fun k hk => (div_le_iff₀ h).2 (hk.2 u hu)
  refine ⟨k0, hk00, ?_, fun φ hφ h2 hD => poinc hW hM hlip hi h1 hk00 hk0S.2 hφ h2 hD⟩
  rcases hk00.eq_or_lt with h | hpos
  · rw [← h]; simpa using hα
  -- self-improvement
  have hstep : (k0 + α) / (1 + s * k0) ∈ S := by
    refine ⟨by positivity, fun u hu => ?_⟩
    let v : 𝔼 n := WithLp.toLp 2 fun i => ∫ x, D i u x * ew W x
    have hv : ∀ i, v i = ∫ x, D i u x * ew W x := fun i => rfl
    have hsq : ∀ (g : (𝔼 n) → ℝ), TF g → Integrable fun x => g x ^ 2 * ew W x := fun g hg =>
      (nintble hWc _).1 (TF.memLp hg.1.continuous hg.2 (ν := nuW W)).integrable_sq
    have p1 : ∀ j, (∫ x, D j u x ^ 2 * ew W x) - v j ^ 2 ≤
        k0 * ∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x := fun j =>
      poinc hW hM hlip hi h1 hk00 hk0S.2 ((hu.D j).1.of_le (by simp)) (hsq _ (hu.D j))
        fun i => hsq _ ((hu.D j).D i)
    have p2 : Y u - ‖v‖ ^ 2 ≤ k0 * ∑ j, ∑ i, ∫ x, D i (D j u) x ^ 2 * ew W x := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => p1 j
    -- the mean gradient
    have p3 : ‖v‖ ^ 2 ≤ α * X u := by
      set m := ∫ x, inner ℝ v x * ew W x with hm
      have cl : ContDiff ℝ 1 fun x : 𝔼 n => inner ℝ v x - m :=
        ((innerSL ℝ v).contDiff).sub contDiff_const
      have hDl : ∀ i x, D i (fun x : 𝔼 n => inner ℝ v x - m) x = v i := fun i x => by
        have h3 : HasFDerivAt (fun x : 𝔼 n => inner ℝ v x - m) (innerSL ℝ v) x :=
          (innerSL ℝ v).hasFDerivAt.sub_const m
        unfold D; rw [h3.fderiv]
        change inner ℝ v (ee i) = v i
        simp [EuclideanSpace.inner_single_right]
      have h4 := ibpL hW cl hu
      have h5 : ∑ i, ∫ x, D i (fun x : 𝔼 n => inner ℝ v x - m) x * (D i u x * ew W x) =
          ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hDl, integral_const_mul]; rw [← hv]; ring
      rw [h5] at h4
      have ml : MemLp (fun x : 𝔼 n => inner ℝ v x) 2 (nuW W) :=
        (memLp_two_iff_integrable_sq (by fun_prop)).2 ((nintble hWc _).2 (hl2 v))
      have ml' : MemLp (fun x : 𝔼 n => inner ℝ v x - m) 2 (nuW W) := ml.sub (memLp_const m)
      have mL : MemLp (LW W u) 2 (nuW W) :=
        TF.memLp (LW_smooth hW hu.1).continuous (LW_supp hu.2)
      have h6 := cs_ineq ml' mL
      have h7 : ∫ x, (inner ℝ v x - m) * LW W u x ∂(nuW W) = -‖v‖ ^ 2 := by
        rw [nint hWc, ← h4]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      have h8 : ∫ x, (inner ℝ v x - m) ^ 2 ∂(nuW W) =
          (∫ x, inner ℝ v x ^ 2 * ew W x) - (∫ x, inner ℝ v x * ew W x) ^ 2 := by
        have e : ∀ x : 𝔼 n, (inner ℝ v x - m) ^ 2 = inner ℝ v x ^ 2 - 2 * m * inner ℝ v x + m ^ 2 :=
          fun x => by ring
        have i1 := ml.integrable_sq
        have i2 := (ml.integrable one_le_two).const_mul (2 * m)
        simp only [e]
        rw [integral_add (isub i1 i2) (integrable_const _), integral_sub i1 i2,
          integral_const_mul, nint hWc, nint hWc, ← hm]
        simp; ring
      rw [h7, h8, nint hWc] at h6
      have h9 := h6.trans (mul_le_mul_of_nonneg_right (hvar v) (hX0 u))
      rcases (sq_nonneg ‖v‖).eq_or_lt with h | h
      · rw [← h]; exact mul_nonneg hα (hX0 u)
      · refine le_of_mul_le_mul_right ?_ h
        calc ‖v‖ ^ 2 * ‖v‖ ^ 2 = (-‖v‖ ^ 2) ^ 2 := by ring
          _ ≤ α * ‖v‖ ^ 2 * X u := h9
          _ = _ := by ring
    have p4 := hB u hu
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have p5 := mul_le_mul_of_nonneg_left p4 hk00
    nlinarith
  have h3 := csInf_le hbd hstep
  rw [← hk0, le_div_iff₀ (by positivity)] at h3
  nlinarith

end

/-! ### Gaussian smoothing of tilts -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- Gaussian kernel of variance `1 / r` -/
private noncomputable def kap (r : ℝ) (u : 𝔼 n) : ℝ := √r ^ n * ρg (√r • u)

/-- Gaussian smoothing of variance `1 / r` -/
private noncomputable def Gr (r : ℝ) (P : (𝔼 n) → ℝ) (x : 𝔼 n) : ℝ := ∫ g, P (x +
    (√r)⁻¹ • g) ∂(gs n)

private theorem kap_nonneg {r : ℝ} (u : 𝔼 n) : 0 ≤ kap r u :=
  mul_nonneg (by positivity) (MetaMathlibExt.stdGaussianPDFReal_nonneg _)

private theorem kap_smul {r : ℝ} (hr : 0 < r) (g : 𝔼 n) : kap r ((√r)⁻¹ • g) = √r ^ n * ρg g := by
  have : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [kap, smul_smul, mul_inv_cancel₀ this, one_smul]

private theorem kap_int {r : ℝ} (hr : 0 < r) (P : (𝔼 n) → ℝ) (x : 𝔼 n) :
    ∫ z, P z * kap r (z - x) = Gr r P x := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have h1 : ∫ z, P z * kap r (z - x) = ∫ w, P (x + w) * kap r w := by
    rw [← integral_add_left_eq_self (fun z => P z * kap r (z - x)) x]
    simp
  have h2 := Measure.integral_comp_smul (volume : Measure (𝔼 n)) (fun w => P (x + w) * kap r w)
    (√r)⁻¹
  simp only [kap_smul hr] at h2
  have h3 : |((√r)⁻¹ ^ Module.finrank ℝ (𝔼 n))⁻¹| = √r ^ n := by
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [h3, smul_eq_mul] at h2
  rw [h1, Gr, gint]
  have h4 : ∫ g, P (x + (√r)⁻¹ • g) * (√r ^ n * ρg g) =
      √r ^ n * ∫ g, ρg g * P (x + (√r)⁻¹ • g) := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun g => by ring)
  rw [h4] at h2
  exact (mul_left_cancel₀ (by positivity) h2).symm

private theorem kap_intble {r : ℝ} (hr : 0 < r) {P : (𝔼 n) → ℝ} {x : 𝔼 n}
    (h : Integrable (fun g => P (x + (√r)⁻¹ • g)) (gs n)) :
    Integrable fun z => P z * kap r (z - x) := by
  have hs : (√r)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hr).ne'
  rw [gintble] at h
  have h1 : Integrable fun g => (fun w => P (x + w) * kap r w) ((√r)⁻¹ • g) := by
    simp only [kap_smul hr]
    refine (h.const_mul (√r ^ n)).congr (ae_of_all _ fun g => by ring)
  have h2 := (integrable_comp_smul_iff (volume : Measure (𝔼 n)) (fun w => P (x + w) * kap r w)
    hs).1 h1
  refine (h2.comp_sub_right x).congr (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel]

private theorem Gr_bd {P : (𝔼 n) → ℝ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ y, |P y| ≤ C * (1 + ‖y‖) ^ k) {r : ℝ} (hr : 1 ≤ r) (x : 𝔼 n) (g : 𝔼 n) :
    |P (x + (√r)⁻¹ • g)| ≤ C * (1 + ‖x‖) ^ k * (1 + ‖g‖) ^ k := by
  refine (hb _).trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hC
  have h1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr)
  have h2 : ‖x + (√r)⁻¹ • g‖ ≤ ‖x‖ + ‖g‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  nlinarith [norm_nonneg x, norm_nonneg g, mul_nonneg (norm_nonneg x) (norm_nonneg g)]

/-- potential of the smoothed tilt -/
private noncomputable def WW (μ : Measure (𝔼 n)) (s : ℝ) (y : 𝔼 n) (r : ℝ) (z : 𝔼 n) : ℝ :=
  r * ‖z‖ ^ 2 / 2 - Real.log (Zt μ (fun _ => 1) (s + r) (y + r • z)) +
    (Real.log (Zt μ (fun _ => 1) s y) - Real.log (√r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹))

private theorem ew_WW (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) {r : ℝ} (hr : 0 < r)
    (z : 𝔼 n) : ew (WW μ s y r) z =
      (∫ x, wt s y x * kap r (z - x) ∂μ) / Zt μ (fun _ => 1) s y := by
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hZ := Z1_pos (μ := μ) hR0 hR s y
  have hZ' := Z1_pos (μ := μ) hR0 hR (s + r) (y + r • z)
  have hc : 0 < √r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹ := by positivity
  have e1 : ew (WW μ s y r) z = Real.exp (-(r * ‖z‖ ^ 2 / 2)) *
      Zt μ (fun _ => 1) (s + r) (y + r • z) * (√r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹) /
        Zt μ (fun _ => 1) s y := by
    simp only [ew, WW]
    have : -(r * ‖z‖ ^ 2 / 2 - Real.log (Zt μ (fun _ => 1) (s + r) (y + r • z)) +
        (Real.log (Zt μ (fun _ => 1) s y) - Real.log (√r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹))) =
        -(r * ‖z‖ ^ 2 / 2) + Real.log (Zt μ (fun _ => 1) (s + r) (y + r • z)) +
        Real.log (√r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹) - Real.log (Zt μ (fun _ => 1) s y) := by ring
    rw [this, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hZ, Real.exp_log hZ',
      Real.exp_log hc]
  rw [e1]
  congr 1
  unfold Zt
  rw [mul_assoc, mul_comm (∫ x, _ ∂μ), ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [one_mul, kap, ρg, MetaMathlibExt.stdGaussianPDFReal, wt, Fintype.card_fin]
  have e2 : Real.exp (-(r * ‖z‖ ^ 2 / 2)) * Real.exp (inner ℝ (y + r • z) x - (s + r) *
      ‖x‖ ^ 2 / 2) =
      Real.exp (inner ℝ y x - s * ‖x‖ ^ 2 / 2) * Real.exp (-‖√r • (z - x)‖ ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hs.le, Real.sq_sqrt hr.le, norm_sub_sq_real,
      inner_add_left, inner_smul_left]
    simp; ring
  calc _ = (Real.exp (-(r * ‖z‖ ^ 2 / 2)) *
        Real.exp (inner ℝ (y + r • z) x - (s + r) * ‖x‖ ^ 2 / 2)) *
        (√r ^ n * ((√(2 * Real.pi)) ^ n)⁻¹) := by ring
    _ = _ := by rw [e2]; ring

private theorem kap_cont (r : ℝ) : Continuous (kap r : (𝔼 n) → ℝ) := by
  unfold kap ρg MetaMathlibExt.stdGaussianPDFReal; fun_prop

/-- moments of the smoothed tilt -/
private theorem mom (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) {r : ℝ} (hr : 1 ≤ r)
    {P : (𝔼 n) → ℝ} (hP : Continuous P) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ y, |P y| ≤ C * (1 + ‖y‖) ^ k) :
    Integrable (fun z => P z * ew (WW μ s y r) z) ∧
      ∫ z, P z * ew (WW μ s y r) z = mt μ (Gr r P) s y := by
  have hr0 : 0 < r := by linarith
  have hw := wt_bd (μ := μ) hR0 hR s y
  have hPg : ∀ x, Integrable (fun g => P (x + (√r)⁻¹ • g)) (gs n) := fun x =>
    gint_of_bd (by fun_prop) (fun g => Gr_bd hC hb hr x g)
  let F : (𝔼 n) × (𝔼 n) → ℝ := fun p => wt s y p.1 * (P p.2 * kap r (p.2 - p.1))
  have hFc : Continuous F := by
    have h1 := kap_cont (n := n) r
    have h2 : Continuous (wt s y) := by unfold wt; fun_prop
    exact (h2.comp continuous_fst).mul ((hP.comp continuous_snd).mul (h1.comp (by fun_prop)))
  have hFi : Integrable F (μ.prod volume) := by
    rw [integrable_prod_iff hFc.aestronglyMeasurable]
    have hsl : ∀ x, Integrable fun z => F (x, z) := fun x => by
      have h1 : Integrable fun z => P z * kap r (z - x) := kap_intble hr0 (hPg x)
      have h2 : (fun z => F (x, z)) = fun z => wt s y x * (P z * kap r (z - x)) := rfl
      rw [h2]; exact h1.const_mul (wt s y x)
    refine ⟨ae_of_all _ hsl, ?_⟩
    obtain ⟨m, Cw, hCw⟩ := hw
    have hm : AEStronglyMeasurable (fun x => ∫ z, ‖F (x, z)‖) μ :=
      hFc.norm.aestronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hm (Cw * (C * (1 + R) ^ k * ∫ g : 𝔼 n, (1 + ‖g‖) ^ k ∂(gs n))) ?_
    filter_upwards [hR, hCw] with x hx hwx
    have e : ∀ z, ‖F (x, z)‖ = wt s y x * (|P z| * kap r (z - x)) := fun z => by
      simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (wt_pos _ _ _),
        abs_of_nonneg (kap_nonneg _)]
    simp only [e]
    rw [integral_const_mul, kap_int hr0 (fun z => |P z|) x]
    have h0 : 0 ≤ Gr r (fun z => |P z|) x := integral_nonneg fun g => abs_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _ _).le h0)]
    have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans hwx
    refine mul_le_mul ((le_abs_self _).trans hwx) ?_ h0 hCw0
    unfold Gr
    rw [← integral_const_mul]
    refine integral_mono (hPg x).abs ((gpow k).const_mul _) fun g => ?_
    refine (Gr_bd hC hb hr x g).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) k) hC) (by positivity)
  have hZ := Z1_pos (μ := μ) hR0 hR s y
  have e1 : ∀ z, P z * ew (WW μ s y r) z = (∫ x, F (x, z) ∂μ) * (Zt μ (fun _ => 1) s y)⁻¹ := by
    intro z
    rw [ew_WW hR0 hR s y hr0, div_eq_mul_inv, ← mul_assoc]
    congr 1
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [F]; ring)
  simp only [e1]
  refine ⟨hFi.integral_prod_right.mul_const _, ?_⟩
  rw [integral_mul_const, ← integral_prod_symm _ hFi, integral_prod _ hFi, mt, div_eq_mul_inv]
  congr 1
  unfold Zt
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F]
  rw [integral_const_mul, kap_int hr0, mul_comm]

/-- moments converge as the smoothing disappears -/
private theorem mom_lim (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n)
    {P : (𝔼 n) → ℝ} (hP : Continuous P) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ y, |P y| ≤ C * (1 + ‖y‖) ^ k) :
    Tendsto (fun r => mt μ (Gr r P) s y) atTop (𝓝 (mt μ P s y)) := by
  obtain ⟨m, Cw, hCw⟩ := wt_bd (μ := μ) hR0 hR s y
  have hwc : Continuous (wt s y) := by unfold wt; fun_prop
  let F : ℝ → (𝔼 n) × (𝔼 n) → ℝ := fun r p => P (p.1 + (√r)⁻¹ • p.2) * wt s y p.1
  have hbd : ∀ r, 1 ≤ r → ∀ᵐ p ∂(μ.prod (gs n)), ‖F r p‖ ≤
      C * (1 + R) ^ k * |Cw| * (1 + ‖p.2‖) ^ k := by
    intro r hr
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := gs n)).ae hCw
    filter_upwards [ae_fst hR, h2] with p hp hw
    simp only [F, norm_mul, Real.norm_eq_abs]
    have h3 := (Gr_bd hC hb hr p.1 p.2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + ‖p.1‖ ≤ 1 + R) k) hC) (by positivity))
    calc |P (p.1 + (√r)⁻¹ • p.2)| * |wt s y p.1| ≤ (C * (1 + R) ^ k * (1 + ‖p.2‖) ^ k) * |Cw| :=
          mul_le_mul h3 (hw.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hFc : ∀ r, Continuous (F r) := fun r =>
    (hP.comp (by fun_prop)).mul (hwc.comp continuous_fst)
  have hbi : Integrable (fun p : (𝔼 n) × (𝔼 n) => C * (1 + R) ^ k * |Cw| * (1 + ‖p.2‖) ^ k)
      (μ.prod (gs n)) := ((gpow k).comp_snd μ).const_mul _
  have h0 : Tendsto (fun r : ℝ => (√r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hlim : Tendsto (fun r => ∫ p, F r p ∂(μ.prod (gs n))) atTop
      (𝓝 (∫ p : (𝔼 n) × (𝔼 n), P p.1 * wt s y p.1 ∂(μ.prod (gs n)))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun r => (hFc r).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop 1] with r hr using hbd r hr) hbi
      (ae_of_all _ fun p => ?_)
    have h1 : Tendsto (fun r : ℝ => p.1 + (√r)⁻¹ • p.2) atTop (𝓝 (p.1 + (0 : ℝ) • p.2)) :=
      tendsto_const_nhds.add (h0.smul_const _)
    rw [zero_smul, add_zero] at h1
    exact ((hP.tendsto _).comp h1).mul_const _
  have e2 : ∫ p : (𝔼 n) × (𝔼 n), P p.1 * wt s y p.1 ∂(μ.prod (gs n)) = Zt μ P s y := by
    rw [integral_fun_fst (fun x => P x * wt s y x)]; simp [Zt]
  rw [e2] at hlim
  refine (hlim.div_const (Zt μ (fun _ => 1) s y)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hFi : Integrable (F r) (μ.prod (gs n)) := hbi.mono' (hFc r).aestronglyMeasurable (hbd r hr)
  rw [mt]
  congr 1
  rw [integral_prod _ hFi]
  unfold Zt
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [F, integral_mul_const, Gr]

end

/-! ### A Poincaré inequality for tilts -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

private theorem lin_ee (i : Fin n) : (lin (ee i) : (𝔼 n) → ℝ) = fun x => x i := by
  ext x; simp [lin, EuclideanSpace.inner_single_left]

private theorem lin_cont (θ : 𝔼 n) : Continuous (lin θ) := by unfold lin; fun_prop

private theorem lin_growth (θ y : 𝔼 n) : |lin θ y| ≤ ‖θ‖ * (1 + ‖y‖) ^ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [pow_one]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

private theorem gl1 (θ : 𝔼 n) : ∫ g, lin θ g ∂(gs n) = 0 := by
  have h : ∀ i, ∫ g : 𝔼 n, g i ∂(gs n) = 0 := fun i => by
    have := stein (n := n) (u := fun _ => 1) (u' := fun _ => 0) i continuous_const continuous_const
      (C := 1) (k := 0) (by simp) (by simp) (fun g => hasDerivAt_const _ _)
    simpa using this
  have hi : ∀ i, Integrable (fun g : 𝔼 n => θ i * g i) (gs n) := fun i =>
    (gint_of_bd (C := 1) (k := 1) (by fun_prop) fun g => by
      have := PiLp.norm_apply_le g i
      rw [Real.norm_eq_abs] at this; simpa using by linarith).const_mul _
  simp only [lin_eq]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, h, mul_zero, Finset.sum_const_zero]

private theorem gl2 (θ : 𝔼 n) : ∫ g, lin θ g ^ 2 ∂(gs n) = ‖θ‖ ^ 2 := by
  have h : ∀ i, ∫ g : 𝔼 n, g i * lin θ g ∂(gs n) = θ i := fun i => by
    have := stein (n := n) (u := lin θ) (u' := fun _ => θ i) i (lin_cont θ) continuous_const
      (C := ‖θ‖) (k := 1) (lin_growth θ) (fun g => by
        have := PiLp.norm_apply_le θ i
        rw [Real.norm_eq_abs] at this
        rw [pow_one]; nlinarith [norm_nonneg g, norm_nonneg θ,
            mul_nonneg (norm_nonneg θ) (norm_nonneg g)])
      (fun g => by
        have e : (fun t : ℝ => lin θ (g + t • ee i)) = fun t => lin θ g + t * θ i := by
          ext t; simp [lin, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
        rw [e]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (θ i)).const_add (lin θ g))
    simpa using this
  have hi : ∀ i, Integrable (fun g : 𝔼 n => θ i * (g i * lin θ g)) (gs n) := fun i =>
    (gint_of_bd (C := ‖θ‖) (k := 2) (by have := lin_cont θ; fun_prop) fun g => by
      have h1 := PiLp.norm_apply_le g i
      rw [Real.norm_eq_abs] at h1
      have h2 := lin_growth θ g
      rw [abs_mul, pow_two]
      calc |g i| * |lin θ g| ≤ (1 + ‖g‖) * (‖θ‖ * (1 + ‖g‖) ^ 1) :=
            mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring).const_mul _
  have e : ∀ g : 𝔼 n, lin θ g ^ 2 = ∑ i, θ i * (g i * lin θ g) := fun g => by
    rw [pow_two]
    nth_rewrite 1 [lin_eq]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => hi i, EuclideanSpace.real_norm_sq_eq]
  simp only [integral_const_mul, h, pow_two]

private theorem Gr_lin (r : ℝ) (θ x : 𝔼 n) : Gr r (lin θ) x = lin θ x := by
  have i1 : Integrable (fun g : 𝔼 n => lin θ g) (gs n) :=
    gint_of_bd (lin_cont θ) (lin_growth θ)
  have e : ∀ g, lin θ (x + (√r)⁻¹ • g) = lin θ x + (√r)⁻¹ * lin θ g := fun g => by
    simp only [lin, inner_add_right, inner_smul_right]
  unfold Gr
  simp only [e]
  rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, gl1]; simp

private theorem lin_sq_growth (θ y : 𝔼 n) : |lin θ y ^ 2| ≤ ‖θ‖ ^ 2 * (1 + ‖y‖) ^ 2 := by
  rw [abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using lin_growth θ y) 2

private theorem Gr_lin_sq {r : ℝ} (hr : 0 < r) (θ x : 𝔼 n) :
    Gr r (fun x => lin θ x ^ 2) x = lin θ x ^ 2 + ‖θ‖ ^ 2 / r := by
  have i1 : Integrable (fun g : 𝔼 n => lin θ g) (gs n) :=
    gint_of_bd (lin_cont θ) (lin_growth θ)
  have i2 : Integrable (fun g : 𝔼 n => lin θ g ^ 2) (gs n) :=
    gint_of_bd ((lin_cont θ).pow 2) (lin_sq_growth θ)
  have e : ∀ g, lin θ (x + (√r)⁻¹ • g) ^ 2 =
      lin θ x ^ 2 + 2 * lin θ x * (√r)⁻¹ * lin θ g + r⁻¹ * lin θ g ^ 2 := fun g => by
    have h1 : lin θ (x + (√r)⁻¹ • g) = lin θ x + (√r)⁻¹ * lin θ g := by
      simp only [lin, inner_add_right, inner_smul_right]
    have h2 : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt hr.le]
    rw [h1, ← h2]; ring
  unfold Gr
  simp only [e]
  rw [integral_add (iadd (integrable_const _) (i1.const_mul _)) (i2.const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    gl1, gl2]
  simp; ring

private theorem D_of_line {u : (𝔼 n) →
    ℝ} {i : Fin n} {x : 𝔼 n} {c : ℝ} (hu : DifferentiableAt ℝ u x)
    (h : HasDerivAt (fun t : ℝ => u (x + t • ee i)) c 0) : D i u x = c := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • ee i) (ee i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ee i)).const_add x
  have h2 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • ee i) := by simpa using hu.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

private theorem WW_smooth (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (r : ℝ) :
    ContDiff ℝ ∞ (WW μ s y r) := by
  have h1 : ContDiff ℝ ∞ (Zt μ (fun _ => 1) (s + r)) :=
    contDiff_infty.2 fun k => Zt_smooth hR0 hR (s + r) k _ (Bd.const 1)
  have h2 : ContDiff ℝ ∞ fun z : 𝔼 n => y + r • z := by fun_prop
  have h3 : ContDiff ℝ ∞ fun z : 𝔼 n => r * ‖z‖ ^ 2 / 2 :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2
  exact (h3.sub ((h1.comp h2).log fun z => (Z1_pos hR0 hR _ _).ne')).add contDiff_const

private theorem shift_line (y z : 𝔼 n) (r t : ℝ) (i : Fin n) :
    y + r • (z + t • ee i) = (y + r • z) + t • (r • ee i) := by
  rw [smul_add, smul_smul, smul_smul, mul_comm r t, add_assoc]

private theorem lin_smul_ee (r : ℝ) (i : Fin n) : (lin (r • ee i) : (𝔼 n) → ℝ) = fun x => r *
    x i := by
  ext x; simp [lin, inner_smul_left, EuclideanSpace.inner_single_left]

private theorem WW_D (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (r : ℝ) (i : Fin n) :
    D i (WW μ s y r) = fun z => r * z i - r * bt μ i (s + r) (y + r • z) := by
  ext z
  refine D_of_line (sm_diff (WW_smooth hR0 hR s y r) z) ?_
  have h1 : HasDerivAt (fun t : ℝ => ‖z + t • ee i‖ ^ 2) (2 * z i) 0 := by
    have e : ∀ t : ℝ, ‖z + t • ee i‖ ^ 2 = ‖z‖ ^ 2 + 2 * (t * z i) + t ^ 2 := fun t => by
      rw [norm_add_sq_real, inner_smul_right, norm_smul]
      simp [EuclideanSpace.inner_single_right]
    simp only [e]
    refine (((((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_mul 2).const_add (‖z‖ ^ 2)).add
      ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)).congr_deriv ?_
    simp
  have h2 := logZ_line (μ := μ) hR0 hR (r • ee i) (s + r) (y + r • z) 0
  simp only [← shift_line, zero_smul, add_zero] at h2
  have h3 : mt μ (lin (r • ee i)) (s + r) (y + r • z) = r * bt μ i (s + r) (y + r • z) := by
    rw [lin_smul_ee, mt_smul]
  rw [h3] at h2
  refine ((((h1.const_mul r).div_const 2).sub h2).add_const
    (Real.log (Zt μ (fun _ => 1) s y) - Real.log (√r ^ n * ((√(2 *
        Real.pi)) ^ n)⁻¹))).congr_deriv ?_
  ring

omit [IsProbabilityMeasure μ] in
private theorem cv_smul_right {φ ψ : (𝔼 n) → ℝ} (c s : ℝ) (y : 𝔼 n) :
    cv μ φ (fun x => c * ψ x) s y = c * cv μ φ ψ s y := by
  unfold cv
  have e : (fun x => φ x * (c * ψ x)) = fun x => c * (φ x * ψ x) := by ext x; ring
  rw [e, mt_smul, mt_smul]; ring

private theorem WW_DD (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤
    R) (s : ℝ) (y : 𝔼 n) (r : ℝ) (i j : Fin n) (z : 𝔼 n) :
    D j (D i (WW μ s y r)) z = r * (if i = j then 1 else 0) -
      r ^ 2 * cv μ (fun x => x i) (fun x => x j) (s + r) (y + r • z) := by
  refine D_of_line (sm_diff (D_smooth (WW_smooth hR0 hR s y r) i) z) ?_
  rw [WW_D hR0 hR]
  have h2 := mt_line (μ := μ) hR0 hR (Bd.coord hR i) (r • ee j) (s + r) (y + r • z) 0
  simp only [← shift_line, zero_smul, add_zero] at h2
  rw [lin_smul_ee, cv_smul_right] at h2
  have h1 : HasDerivAt (fun t : ℝ => (z + t • ee j : 𝔼 n) i) (if i = j then 1 else 0) 0 := by
    have e : (fun t : ℝ => (z + t • ee j : 𝔼 n) i) = fun t => z i + t * (if i = j then 1 else 0) :=
        by
      ext t; simp
    rw [e]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i =
        j then (1 : ℝ) else 0)).const_add (z i)
  refine ((h1.const_mul r).sub (h2.const_mul r)).congr_deriv ?_
  ring

private theorem cv_abs_le (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ ψ : (𝔼 n) → ℝ} {A B : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ᵐ x ∂μ, |φ x| ≤ A) (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (s : ℝ) (y : 𝔼 n) :
    |cv μ φ ψ s y| ≤ 2 * (A * B) := by
  have h1 : |mt μ (fun x => φ x * ψ x) s y| ≤ A * B := by
    refine mt_abs_le hR0 hR ?_ s y
    filter_upwards [hA, hB] with x a b
    rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) hA0
  have h2 : |mt μ φ s y * mt μ ψ s y| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (mt_abs_le hR0 hR hA s y) (mt_abs_le hR0 hR hB s y) (abs_nonneg _) hA0
  unfold cv
  refine (abs_sub _ _).trans ?_
  linarith

private theorem bt_lip (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (i : Fin n) (y y' : 𝔼 n) :
    |bt μ i s y - bt μ i s y'| ≤ 2 * (R * R) * ‖y - y'‖ := by
  have hxi : ∀ᵐ x ∂μ, |x i| ≤ R := by
    filter_upwards [hR] with x hx
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this; linarith
  have hd := fun t => mt_line (μ := μ) hR0 hR (Bd.coord hR i) (y - y') s y' t
  have hl : ∀ᵐ x ∂μ, |lin (y - y') x| ≤ ‖y - y'‖ * R := by
    filter_upwards [hR] with x hx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => mt μ (fun x => x i) s (y' + t • (y - y')))
    (f' := fun t => cv μ (fun x => x i) (lin (y - y')) s (y' + t • (y - y')))
    (C := 2 * (R * (‖y - y'‖ * R))) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => cv_abs_le hR0 hR hR0 hxi hl _ _)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, Real.norm_eq_abs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Poincaré inequality for tilts** with the improved constant -/
private theorem PQ (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) (y : 𝔼 n)
    {α : ℝ} (hα : 0 ≤ α) (hcov : ∀ θ : 𝔼 n, cv μ (lin θ) (lin θ) s y ≤ α * ‖θ‖ ^ 2)
    {φ : (𝔼 n) → ℝ} (hφ : ContDiff ℝ 1 φ) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ x, |φ x| ≤ C * (1 + ‖x‖) ^ k) (hb' : ∀ i x, |D i φ x| ≤ C * (1 + ‖x‖) ^ k) :
    mt μ (fun x => φ x ^ 2) s y - mt μ φ s y ^ 2 ≤
      √(α / s) * ∑ i, mt μ (fun x => D i φ x ^ 2) s y := by
  have sqb : ∀ {ψ : (𝔼 n) → ℝ}, (∀ x, |ψ x| ≤ C * (1 + ‖x‖) ^ k) →
      ∀ x, |ψ x ^ 2| ≤ C ^ 2 * (1 + ‖x‖) ^ (k * 2) := fun h x => by
    rw [abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  have hDc : ∀ i, Continuous (D i φ) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hC2 : 0 ≤ C ^ 2 := by positivity
  have key : ∀ r : ℝ, 1 ≤ r → mt μ (Gr r fun x => φ x ^ 2) s y - mt μ (Gr r φ) s y ^ 2 ≤
      √((α + 1 / r) / (r * s / (s + r))) * ∑ i, mt μ (Gr r fun x => D i φ x ^ 2) s y := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hsr : 0 < r * s / (s + r) := by positivity
    have hWs := WW_smooth (μ := μ) hR0 hR s y r
    obtain ⟨i1, e1⟩ := mom (μ := μ) hR0 hR s y hr (P := fun _ => 1) continuous_const (C := 1)
      (k := 0) zero_le_one (by simp)
    have hint : Integrable (ew (WW μ s y r)) := by simpa using i1
    have hone : ∫ z, ew (WW μ s y r) z = 1 := by
      simp only [one_mul] at e1
      rw [e1]
      have : Gr r (fun _ : 𝔼 n => (1 : ℝ)) = fun _ => 1 := by ext x; simp [Gr]
      rw [this, mt_one hR0 hR]
    have hlb : ∀ θ : 𝔼 n, Bd μ (lin θ) := fun θ => Bd.linB hR θ
    have hm2 := fun θ : 𝔼 n => mom (μ := μ) hR0 hR s y hr (P := fun x =>
        lin θ x ^ 2) ((lin_cont θ).pow 2) (by positivity)
      (lin_sq_growth θ)
    have hm1 := fun θ : 𝔼 n => mom (μ := μ) hR0 hR s y hr (lin_cont θ) (norm_nonneg θ)
      (lin_growth θ)
    have hα' : 0 ≤ α + 1 / r := by positivity
    obtain ⟨κ, hκ0, hκ, hP⟩ := lich hWs (M := r + r * (2 * (R * R) * r)) (s := r * s / (s + r))
      (α := α + 1 / r) (by positivity) hsr hα'
      (fun i x x' => by
        rw [WW_D hR0 hR]
        have h1 : |x i - x' i| ≤ ‖x - x'‖ := by
          have := PiLp.norm_apply_le (x - x') i
          rwa [Real.norm_eq_abs] at this
        have h2 := bt_lip (μ := μ) hR0 hR (s + r) i (y + r • x) (y + r • x')
        have h3 : ‖y + r • x - (y + r • x')‖ = r * ‖x - x'‖ := by
          rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le]
        rw [h3] at h2
        have e : r * x i - r * bt μ i (s + r) (y + r • x) -
            (r * x' i - r * bt μ i (s + r) (y + r • x')) = r * (x i - x' i) -
            r * (bt μ i (s + r) (y + r • x) - bt μ i (s + r) (y + r • x')) := by ring
        simp only
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hr0]
        have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
        have h5 := mul_le_mul_of_nonneg_left h2 hr0.le
        linarith)
      hint hone
      (fun x v => by
        let θ : 𝔼 n := WithLp.toLp 2 v
        have hθ : ∀ i, θ i = v i := fun i => rfl
        have hc := cov_le hμ hR0 hR (by linarith : 0 < s + r) (y + r • x) θ
        have e2 : cv μ (lin θ) (lin θ) (s + r) (y + r • x) =
            ∑ j, ∑ i, cv μ (fun x => x i) (fun x => x j) (s + r) (y + r • x) * v i * v j := by
          rw [cv_lin hR0 hR (hlb θ)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cv_comm, cv_lin hR0 hR (Bd.coord hR j), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cv_comm, hθ, hθ]; ring
        have e3 : ‖θ‖ ^ 2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq θ
        have e4 : ∑ j, ∑ i, D j (D i (WW μ s y r)) x * v i * v j =
            r * ∑ i, v i ^ 2 - r ^ 2 * cv μ (lin θ) (lin θ) (s + r) (y + r • x) := by
          rw [e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          simp only [WW_DD hR0 hR, sub_mul, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_eq_single j]
            · simp; ring
            · intro i _ hij; simp [hij]
            · simp
          · exact Finset.sum_congr rfl fun i _ => by ring
        rw [e4]
        rw [e3] at hc
        have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg r)
        have e5 : r * s / (s + r) * ∑ i, v i ^ 2 =
            r * ∑ i, v i ^ 2 - r ^ 2 * ((∑ i, v i ^ 2) / (s + r)) := by
          field_simp; ring
        rw [e5]; linarith)
      (fun θ => (hm2 θ).1)
      (fun θ => by
        have h1 := (hm2 θ).2
        have h2 := (hm1 θ).2
        have e2 : Gr r (lin θ) = lin θ := funext fun x => Gr_lin r θ x
        have e3 : Gr r (fun x => lin θ x ^ 2) = fun x => lin θ x ^ 2 + ‖θ‖ ^ 2 / r :=
          funext fun x => Gr_lin_sq hr0 θ x
        have e4 : (fun x : 𝔼 n => lin θ x ^ 2) = fun x => lin θ x * lin θ x := by ext x; ring
        have b1 : Bd μ (fun x => lin θ x ^ 2) := by rw [e4]; exact (hlb θ).mul (hlb θ)
        rw [e2] at h2
        rw [e3, mt_add hR0 hR b1 (Bd.const _), mt_const hR0 hR] at h1
        change (∫ x, lin θ x ^ 2 * ew (WW μ s y r) x) - (∫ x, lin θ x * ew (WW μ s y r) x) ^ 2 ≤ _
        rw [h1, h2]
        have h3 := hcov θ
        unfold cv at h3
        rw [← e4] at h3
        have e5 : (α + 1 / r) * ‖θ‖ ^ 2 = α * ‖θ‖ ^ 2 + ‖θ‖ ^ 2 / r := by ring
        rw [e5]; linarith)
    have m1 := mom (μ := μ) hR0 hR s y hr (P := fun x => φ x ^ 2) (hφ.continuous.pow 2) hC2 (sqb hb)
    have m2 := mom (μ := μ) hR0 hR s y hr hφ.continuous hC hb
    have m3 := fun i => mom (μ := μ) hR0 hR s y hr (P := fun x =>
        D i φ x ^ 2) ((hDc i).pow 2) hC2 (sqb (hb' i))
    have h1 := hP φ hφ m1.1 fun i => (m3 i).1
    rw [m1.2, m2.2, Finset.sum_congr rfl fun i _ => (m3 i).2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ =>
      mt_nonneg hR0 hR (fun x => integral_nonneg fun g => sq_nonneg _) s y))
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hsr]; linarith
  -- pass to the limit
  have l1 := mom_lim (μ := μ) hR0 hR s y (P := fun x => φ x ^ 2) (hφ.continuous.pow 2) hC2 (sqb hb)
  have l2 := mom_lim (μ := μ) hR0 hR s y hφ.continuous hC hb
  have l3 := fun i => mom_lim (μ := μ) hR0 hR s y (P := fun x =>
      D i φ x ^ 2) ((hDc i).pow 2) hC2 (sqb (hb' i))
  have l4 : Tendsto (fun r : ℝ => √((α + 1 / r) / (r * s / (s + r)))) atTop (𝓝 (√(α / s))) := by
    have a1 : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have a2 : Tendsto (fun r : ℝ => (α + 1 / r) * ((s * (1 / r) + 1) / s)) atTop
        (𝓝 ((α + 0) * ((s * 0 + 1) / s))) :=
      (tendsto_const_nhds.add a1).mul (((tendsto_const_nhds.mul a1).add
          tendsto_const_nhds).div_const s)
    have a3 : (α + 0) * ((s * 0 + 1) / s) = α / s := by ring
    rw [a3] at a2
    refine (Real.continuous_sqrt.tendsto _).comp (a2.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    field_simp
  refine le_of_tendsto_of_tendsto (l1.sub (l2.pow 2))
    (l4.mul (tendsto_finsetSum _ fun i _ => l3 i)) ?_
  filter_upwards [eventually_ge_atTop 1] with r hr using key r hr

end

/-! ### Traces of powers of positive semidefinite matrices -/

section

open Set Matrix

variable {n : ℕ}

/-- real spectral decomposition of a positive semidefinite matrix -/
private theorem spec {A : Mt n} (hA : A.PosSemidef) : ∃ (U : Mt n) (l : Fin n → ℝ), U * Uᵀ = 1 ∧
    Uᵀ * U = 1 ∧
    (∀ i, 0 ≤ l i) ∧ A = U * diagonal l * Uᵀ := by
  have hH := hA.isHermitian
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, hA.eigenvalues_nonneg, ?_⟩
  · have := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := hH.spectral_theorem
    conv_lhs => rw [this]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]

private theorem spec_pow {U A : Mt n} {l : Fin n → ℝ} (h2 : Uᵀ * U = 1) (h1 : U * Uᵀ = 1)
    (hA : A = U * diagonal l * Uᵀ) (m : ℕ) : A ^ m = U * diagonal (fun i => l i ^ m) * Uᵀ := by
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    rw [pow_succ, ih]
    nth_rewrite 1 [hA]
    calc U * diagonal (fun i => l i ^ m) * Uᵀ * (U * diagonal l * Uᵀ)
        = U * diagonal (fun i => l i ^ m) * (Uᵀ * U) * diagonal l * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h2, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
          simp only [pow_succ]

private theorem tr_pow_mul {U A : Mt n} {l : Fin n → ℝ} (h2 : Uᵀ * U = 1) (h1 : U * Uᵀ = 1)
    (hA : A = U * diagonal l * Uᵀ) (m : ℕ) (T : Mt n) :
    (A ^ m * T).trace = ∑ c, l c ^ m * (Uᵀ * T * U) c c := by
  rw [spec_pow h2 h1 hA, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, diagonal_mul, Matrix.mul_assoc]

private theorem tr_pow {U A : Mt n} {l : Fin n → ℝ} (h2 : Uᵀ * U = 1) (h1 : U * Uᵀ = 1)
    (hA : A = U * diagonal l * Uᵀ) (m : ℕ) : (A ^ m).trace = ∑ c, l c ^ m := by
  have := tr_pow_mul h2 h1 hA m 1
  simpa [h2] using this

private theorem quad_col {U A : Mt n} {l : Fin n → ℝ} (h2 : Uᵀ * U = 1)
    (hA : A = U * diagonal l * Uᵀ) (c : Fin n) :
    (fun i => U i c) ⬝ᵥ (A *ᵥ fun i => U i c) = l c := by
  have h : (Uᵀ * A * U) c c = l c := by
    rw [hA]
    have : Uᵀ * (U * diagonal l * Uᵀ) * U = (Uᵀ * U) * diagonal l * (Uᵀ * U) := by
      simp only [Matrix.mul_assoc]
    rw [this, h2]; simp
  rw [← h, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, transpose_apply, mulVec, Matrix.mul_apply]

private theorem tr_pow_nonneg {A : Mt n} (hA : A.PosSemidef) (m : ℕ) : 0 ≤ (A ^ m).trace := by
  obtain ⟨U, l, h1, h2, hl, hU⟩ := spec hA
  rw [tr_pow h2 h1 hU]; exact Finset.sum_nonneg fun c _ => pow_nonneg (hl c) m

end

/-! ### Third central moments of tilts -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- centred coordinates -/
private noncomputable abbrev xc (μ : Measure (𝔼 n)) (s : ℝ) (y : 𝔼 n) (i : Fin n) : (𝔼 n) → ℝ :=
  fun x => x i - bt μ i s y

omit [IsProbabilityMeasure μ] in
private theorem clin_ee (s : ℝ) (y : 𝔼 n) (i : Fin n) : clin μ s y (ee i) = xc μ s y i := by
  ext x
  have h := congrFun (lin_ee i) x
  simp only [clin, xc, lin_ee]
  rw [h]

private theorem clin_eq (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y θ x : 𝔼 n) :
    clin μ s y θ x = ∑ i, θ i * xc μ s y i x := by
  have h : mt μ (lin θ) s y = ∑ i, θ i * bt μ i s y := by
    simp only [← mt_smul]
    rw [← mt_sum _ hR0 hR fun i => (Bd.const (θ i)).mul (Bd.coord hR i)]
    congr 1; ext x; rw [lin_eq]
  simp only [clin, xc]
  rw [h, lin_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- third central moments -/
private noncomputable def c3 (μ : Measure (𝔼 n)) (s : ℝ) (y θ : 𝔼 n) (i j : Fin n) : ℝ :=
  mt μ (fun x => clin μ s y θ x * xc μ s y i x * xc μ s y j x) s y

omit [IsProbabilityMeasure μ] in
private theorem Bd.xc (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (i : Fin n) : Bd μ (xc μ s y i) :=
  (Bd.coord hR i).sub (Bd.const _)

omit [IsProbabilityMeasure μ] in
private theorem Bd.sq {φ : (𝔼 n) → ℝ} (h : Bd μ φ) : Bd μ (fun x => φ x ^ 2) := by
  have := h.mul h
  simpa only [pow_two] using this

private theorem mt_cs (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ ψ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) (hψ : Bd μ ψ)
    (s : ℝ) (y : 𝔼 n) : mt μ (fun x => φ x * ψ x) s y ^ 2 ≤
      mt μ (fun x => φ x ^ 2) s y * mt μ (fun x => ψ x ^ 2) s y := by
  have h4 : ∀ t : ℝ, 0 ≤ mt μ (fun x => ψ x ^ 2) s y * (t * t) +
      (2 * mt μ (fun x => φ x * ψ x) s y) * t + mt μ (fun x => φ x ^ 2) s y := by
    intro t
    have h5 := mt_nonneg (μ := μ) (φ := fun x => (φ x + t * ψ x) ^ 2) hR0 hR
      (fun x => sq_nonneg _) s y
    have e : (fun x => (φ x + t * ψ x) ^ 2) =
        fun x => φ x ^ 2 + ((2 * t) * (φ x * ψ x) + t ^ 2 * ψ x ^ 2) := by ext x; ring
    rw [e, mt_add hR0 hR hφ.sq (((Bd.const _).mul (hφ.mul hψ)).add ((Bd.const _).mul hψ.sq)),
      mt_add hR0 hR ((Bd.const _).mul (hφ.mul hψ)) ((Bd.const _).mul hψ.sq), mt_smul, mt_smul] at h5
    linarith
  have h6 := discrim_le_zero h4
  unfold discrim at h6
  linarith

/-- quadratic forms in centred coordinates -/
private noncomputable def qf (μ : Measure (𝔼 n)) (s : ℝ) (y : 𝔼 n) (m : Fin n → Fin n →
    ℝ) : (𝔼 n) → ℝ :=
  fun x => ∑ i, ∑ j, m i j * (xc μ s y i x * xc μ s y j x)

omit [IsProbabilityMeasure μ] in
private theorem xc_growth (s : ℝ) (y : 𝔼 n) (i : Fin n) (x : 𝔼 n) :
    |xc μ s y i x| ≤ (1 + |bt μ i s y|) * (1 + ‖x‖) := by
  have h1 := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h1
  refine (abs_sub _ _).trans ?_
  nlinarith [abs_nonneg (bt μ i s y), norm_nonneg x,
    mul_nonneg (abs_nonneg (bt μ i s y)) (norm_nonneg x)]

private theorem T3 (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) (y : 𝔼 n)
    {α : ℝ} (hα : 0 ≤ α) (hcov : ∀ θ : 𝔼 n, cv μ (lin θ) (lin θ) s y ≤ α * ‖θ‖ ^ 2) (θ : 𝔼 n) :
    ∑ i, ∑ j, c3 μ s y θ i j ^ 2 ≤ 4 * √(α / s) * α * cv μ (lin θ) (lin θ) s y := by
  set m : Fin n → Fin n → ℝ := fun i j => c3 μ s y θ i j with hm
  have hsym : ∀ i j, m i j = m j i := fun i j => by
    simp only [hm, c3]; congr 1; ext x; ring
  set N := ∑ i, ∑ j, m i j ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hx := fun i => Bd.xc (μ := μ) hR s y i
  have hθ : Bd μ (clin μ s y θ) := Bd.clin hR s y θ
  set q := qf μ s y m with hq
  have hij : ∀ i j, Bd μ (fun x => m i j * (xc μ s y i x * xc μ s y j x)) := fun i j =>
    (Bd.const _).mul ((hx i).mul (hx j))
  have hqB : Bd μ q := Bd.sum _ fun i => Bd.sum _ fun j => hij i j
  -- the pairing equals `N`
  have h1 : mt μ (fun x => q x * clin μ s y θ x) s y = N := by
    have e : (fun x => q x * clin μ s y θ x) = fun x => ∑ i, ∑ j,
        m i j * (clin μ s y θ x * xc μ s y i x * xc μ s y j x) := by
      ext x
      simp only [hq, qf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have b : ∀ i j, Bd μ fun x => m i j * (clin μ s y θ x * xc μ s y i x * xc μ s y j x) :=
      fun i j => (Bd.const _).mul ((hθ.mul (hx i)).mul (hx j))
    rw [e, mt_sum _ hR0 hR fun i => Bd.sum _ fun j => b i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mt_sum _ hR0 hR (b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mt_smul]; change m i j * m i j = _; ring
  -- subtracting the mean of `q`
  set a := mt μ q s y with ha
  have h2 : mt μ (fun x => (q x - a) * clin μ s y θ x) s y = N := by
    have e : (fun x => (q x - a) * clin μ s y θ x) =
        fun x => q x * clin μ s y θ x - a * (1 * clin μ s y θ x) := by ext x; ring
    rw [e, mt_sub hR0 hR (hqB.mul hθ) ((Bd.const _).mul ((Bd.const _).mul hθ)), h1, mt_smul,
      mt_mul_clin hR0 hR (Bd.const 1)]
    have : cv μ (fun _ => 1) (lin θ) s y = 0 := by
      unfold cv; rw [mt_one hR0 hR]; simp
    rw [this]; ring
  have h3 := mt_cs hR0 hR (hqB.sub (Bd.const a)) hθ s y
  rw [h2] at h3
  have h4 : mt μ (fun x => (q x - a) ^ 2) s y = mt μ (fun x => q x ^ 2) s y - a ^ 2 := by
    have e : (fun x => (q x - a) ^ 2) = fun x => q x ^ 2 + ((-2 * a) * q x + a ^ 2) := by
      ext x; ring
    rw [e, mt_add hR0 hR hqB.sq (((Bd.const _).mul hqB).add (Bd.const _)),
      mt_add hR0 hR ((Bd.const _).mul hqB) (Bd.const _), mt_smul, mt_const hR0 hR, ← ha]
    ring
  have h5 : mt μ (fun x => clin μ s y θ x ^ 2) s y = cv μ (lin θ) (lin θ) s y := by
    rw [← mt_clin_mul hR0 hR]; congr 1; ext x; ring
  rw [h4, h5] at h3
  -- derivatives of `q`
  have qs : ContDiff ℝ 1 q := by
    simp only [hq]; unfold qf xc
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    fun_prop
  have hDq : ∀ k x, D k q x = 2 * ∑ i, m i k * xc μ s y i x := by
    intro k x
    refine D_of_line (qs.differentiable (by simp) x) ?_
    have hc : ∀ i, HasDerivAt (fun t : ℝ => xc μ s y i (x + t • ee k)) (if i =
        k then 1 else 0) 0 := by
      intro i
      have e : (fun t : ℝ => xc μ s y i (x + t • ee k)) =
          fun t => xc μ s y i x + t * (if i = k then 1 else 0) := by
        ext t; simp [xc]; ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = k then (1 : ℝ) else 0)).const_add
        (xc μ s y i x)
    have h6 : HasDerivAt (fun t : ℝ => q (x + t • ee k)) (∑ i, ∑ j, m i j *
        ((if i = k then 1 else 0) * xc μ s y j (x + (0 : ℝ) • ee k) +
          xc μ s y i (x + (0 : ℝ) • ee k) * (if j = k then 1 else 0))) 0 := by
      simp only [hq, qf]
      exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((hc i).mul (hc j)).const_mul (m i j)
    refine h6.congr_deriv ?_
    simp only [zero_smul, add_zero, mul_add, Finset.sum_add_distrib]
    have s1 : ∑ i, ∑ j, m i j * ((if i = k then 1 else 0) * xc μ s y j x) =
        ∑ i, m i k * xc μ s y i x := by
      rw [Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun j _ => by rw [hsym k j]; simp
      · intro i _ hik; simp [hik]
      · simp
    have s2 : ∑ i, ∑ j, m i j * (xc μ s y i x * (if j = k then 1 else 0)) =
        ∑ i, m i k * xc μ s y i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · simp
    rw [s1, s2]; ring
  -- growth
  set B : ℝ := 1 + ∑ i, |bt μ i s y| with hB
  have hB1 : ∀ i, 1 + |bt μ i s y| ≤ B := fun i => by
    have := Finset.single_le_sum (f := fun i => |bt μ i s y|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    simp only [hB]; linarith
  have hB0 : 0 ≤ B := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (bt μ i s y)
    simp only [hB]; linarith
  have hxg : ∀ i x, |xc μ s y i x| ≤ B * (1 + ‖x‖) := fun i x =>
    (xc_growth s y i x).trans (mul_le_mul_of_nonneg_right (hB1 i) (by positivity))
  set S := ∑ i, ∑ j, |m i j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  let C : ℝ := S * B ^ 2 + 2 * S * B
  have hC : 0 ≤ C := by positivity
  have hle1 : ∀ x : 𝔼 n, (1 : ℝ) ≤ 1 + ‖x‖ := fun x => by linarith [norm_nonneg x]
  have hqg : ∀ x, |q x| ≤ C * (1 + ‖x‖) ^ 2 := by
    intro x
    have h7 : |q x| ≤ S * (B ^ 2 * (1 + ‖x‖) ^ 2) := by
      simp only [hq, qf]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ (B * (1 + ‖x‖)) * (B * (1 + ‖x‖)) :=
            mul_le_mul (hxg i x) (hxg j x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine h7.trans ?_
    have : 0 ≤ 2 * S * B * (1 + ‖x‖) ^ 2 := by positivity
    simp only [C]; nlinarith
  have hDg : ∀ k x, |D k q x| ≤ C * (1 + ‖x‖) ^ 2 := by
    intro k x
    rw [hDq, abs_mul, abs_two]
    have h7 : |∑ i, m i k * xc μ s y i x| ≤ S * (B * (1 + ‖x‖)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (Finset.single_le_sum (f := fun j => |m i j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ k)) (hxg i x) (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have h8 : (1 + ‖x‖) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [hle1 x]
    have h9 : 0 ≤ S * B ^ 2 * (1 + ‖x‖) ^ 2 := by positivity
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * S * B)
    simp only [C]; nlinarith
  have h7 := PQ hμ hR0 hR hs y hα hcov qs hC hqg hDg
  -- energy of `q`
  have h8 : ∑ k, mt μ (fun x => D k q x ^ 2) s y ≤ 4 * α * N := by
    have h9 : ∀ k, mt μ (fun x => D k q x ^ 2) s y ≤ 4 * (α * ∑ i, m i k ^ 2) := by
      intro k
      let w : 𝔼 n := WithLp.toLp 2 fun i => m i k
      have e : (fun x => D k q x ^ 2) = fun x => 4 * (clin μ s y w x * clin μ s y w x) := by
        ext x
        rw [hDq, clin_eq hR0 hR]
        change _ = 4 * ((∑ i, m i k * xc μ s y i x) * (∑ i, m i k * xc μ s y i x)); ring
      rw [e, mt_smul, mt_clin_mul hR0 hR]
      have h10 := hcov w
      rw [EuclideanSpace.real_norm_sq_eq] at h10
      exact mul_le_mul_of_nonneg_left h10 (by norm_num)
    refine (Finset.sum_le_sum fun k _ => h9 k).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]; ring
  have hv0 : 0 ≤ cv μ (lin θ) (lin θ) s y := by
    rw [← h5]; exact mt_nonneg hR0 hR (fun x => sq_nonneg _) s y
  have h9 : N ^ 2 ≤ (√(α / s) * (4 * α * N)) * cv μ (lin θ) (lin θ) s y :=
    h3.trans (mul_le_mul_of_nonneg_right (h7.trans (mul_le_mul_of_nonneg_left h8
      (Real.sqrt_nonneg _))) hv0)
  rcases hN0.eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc N * N = N ^ 2 := by ring
      _ ≤ _ := h9
      _ = _ := by ring

end

/-! ### Traces of matrices of second-order data -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- finite sums of jets -/
private def Jet.sum {ι : Type*} (S : Finset ι) (a : ι → Jet n) : Jet n :=
  ⟨fun s y => ∑ i ∈ S, (a i).F s y, fun s y => ∑ i ∈ S, (a i).Ft s y,
    fun k s y => ∑ i ∈ S, (a i).F1 k s y, fun k s y => ∑ i ∈ S, (a i).F2 k s y⟩

private theorem Jet.Good.sum {ι : Type*} (S : Finset ι) {I : Set ℝ} {a : ι → Jet n}
    (h : ∀ i, (a i).Good I) : (Jet.sum S a).Good I where
  d := fun σ c σ' c' τ hI h1 h2 => by
    refine (HasDerivAt.fun_sum fun i _ => (h i).d σ c σ' c' τ hI h1 h2).congr_deriv ?_
    simp only [Jet.sum, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
  dd := fun k s hs y => HasDerivAt.fun_sum fun i _ => (h i).dd k s hs y
  pF := PG.sum _ fun i => (h i).pF
  pt := PG.sum _ fun i => (h i).pt
  p1 := fun k => PG.sum _ fun i => (h i).p1 k
  p2 := fun k => PG.sum _ fun i => (h i).p2 k

private theorem Jet.L_sum {ι : Type*} (S : Finset ι) (b : Fin n → ℝ → (𝔼 n) → ℝ) (a : ι →
    Jet n) (s y) :
    (Jet.sum S a).L b s y = ∑ i ∈ S, (a i).L b s y := by
  simp only [Jet.L, Jet.sum, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private abbrev MJ (n : ℕ) := Fin n → Fin n → Jet n

/-- product of matrices of jets -/
private def mmul (M N : MJ n) : MJ n := fun i j => Jet.sum Finset.univ fun k => (M i k).mul (N k j)

/-- identity matrix of jets -/
private def mone : MJ n := fun i j => Jet.const (if i = j then 1 else 0)

private def mpow (M : MJ n) : ℕ → MJ n
  | 0 => mone
  | q + 1 => mmul (mpow M q) M

/-- matrix of values, of first derivatives and of generators -/
private def mF (M : MJ n) (s : ℝ) (y : 𝔼 n) : Mt n := fun i j => (M i j).F s y

private def mD (M : MJ n) (k : Fin n) (s : ℝ) (y : 𝔼 n) : Mt n := fun i j => (M i j).F1 k s y

private noncomputable def mL (b : Fin n → ℝ → (𝔼 n) → ℝ) (M : MJ n) (s : ℝ) (y : 𝔼 n) : Mt n :=
  fun i j => (M i j).L b s y

private theorem mpow_good {I : Set ℝ} {M : MJ n} (h : ∀ i j, (M i j).Good I) (q : ℕ) :
    ∀ i j, (mpow M q i j).Good I := by
  induction q with
  | zero => exact fun i j => Jet.Good.const _
  | succ q ih => exact fun i j => Jet.Good.sum _ fun k => (ih i k).mul (h k j)

private theorem mF_mul (M N : MJ n) (s y) : mF (mmul M N) s y = mF M s y * mF N s y := by
  ext i j; simp [mF, mmul, Jet.sum, Jet.mul, Matrix.mul_apply]

private theorem mD_mul (M N : MJ n) (k : Fin n) (s y) :
    mD (mmul M N) k s y = mD M k s y * mF N s y + mF M s y * mD N k s y := by
  ext i j
  simp [mF, mD, mmul, Jet.sum, Jet.mul, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

private theorem mL_mul (b : Fin n → ℝ → (𝔼 n) → ℝ) (M N : MJ n) (s y) :
    mL b (mmul M N) s y = mL b M s y * mF N s y + mF M s y * mL b N s y +
      ∑ k, mD M k s y * mD N k s y := by
  ext i j
  simp only [mL, mmul, Jet.L_sum, Jet.L_mul, Matrix.add_apply, Matrix.mul_apply, mF,
    Matrix.sum_apply, mD, Jet.Γ, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x k => (M i x).F1 k s y * (N x j).F1 k s y)]
  have : ∑ x, (N x j).F s y * (M i x).L b s y = ∑ x, (M i x).L b s y * (N x j).F s y :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [this]; ring

private theorem mF_one (s : ℝ) (y : 𝔼 n) : mF (mone : MJ n) s y = 1 := by
  ext i j; simp [mF, mone, Jet.const, Matrix.one_apply]

private theorem mF_pow (M : MJ n) (q : ℕ) (s y) : mF (mpow M q) s y = mF M s y ^ q := by
  induction q with
  | zero => simp [mpow, mF_one]
  | succ q ih => rw [mpow, mF_mul, ih, pow_succ]

private theorem mD_pow (M : MJ n) (k : Fin n) (q : ℕ) (s y) : mD (mpow M q) k s y =
    ∑ j ∈ Finset.range q, mF M s y ^ j * mD M k s y * mF M s y ^ (q - 1 - j) := by
  induction q with
  | zero => ext i j; simp [mpow, mD, mone, Jet.const]
  | succ q ih =>
    rw [mpow, mD_mul, ih, mF_pow, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [Matrix.mul_assoc, ← pow_succ]
      congr 2; omega
    · simp

/-- trace of a matrix of jets -/
private def mtr (M : MJ n) : Jet n := Jet.sum Finset.univ fun i => M i i

private theorem mtr_F (M : MJ n) (s y) : (mtr M).F s y = (mF M s y).trace := rfl

private theorem mtr_F1 (M : MJ n) (k : Fin n) (s y) : (mtr M).F1 k s y = (mD M k s y).trace := rfl

private theorem mtr_L (b : Fin n → ℝ → (𝔼 n) → ℝ) (M : MJ n) (s y) :
    (mtr M).L b s y = (mL b M s y).trace := by
  rw [mtr, Jet.L_sum]; rfl

variable {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- jet of a conditional covariance -/
private noncomputable def cJ (μ : Measure (𝔼 n)) (φ ψ : (𝔼 n) → ℝ) : Jet n :=
  (mJ μ fun x => φ x * ψ x).add ((Jet.const (-1)).mul ((mJ μ φ).mul (mJ μ ψ)))

private theorem cJ_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ ψ : (𝔼 n) → ℝ} (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (I : Set ℝ) : (cJ μ φ ψ).Good I :=
  (mJ_good hR0 hR (hφ.mul hψ) I).add ((Jet.Good.const _).mul
    ((mJ_good hR0 hR hφ I).mul (mJ_good hR0 hR hψ I)))

omit [IsProbabilityMeasure μ] in
private theorem cJ_F (φ ψ : (𝔼 n) → ℝ) (s y) : (cJ μ φ ψ).F s y = cv μ φ ψ s y := by
  simp only [cJ, Jet.add, Jet.mul, Jet.const, mJ, cv]; ring

private theorem cJ_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ ψ : (𝔼 n) → ℝ} (hφ : Bd μ φ)
    (hψ : Bd μ ψ) (s y) : (cJ μ φ ψ).L (bt μ) s y =
      -∑ k, cv μ φ (fun x => x k) s y * cv μ ψ (fun x => x k) s y := by
  rw [cJ, Jet.L_add, mJ_L hR0 hR (hφ.mul hψ), Jet.L_mul, Jet.L_mul, mJ_L hR0 hR hφ,
    mJ_L hR0 hR hψ, Jet.L_const]
  have : Jet.Γ (Jet.const (-1)) ((mJ μ φ).mul (mJ μ ψ)) s y = 0 := by simp [Jet.Γ, Jet.const]
  rw [this]
  simp only [Jet.const, Jet.Γ, mJ]; ring

private theorem cJ_F1 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (i j k : Fin n) (s y) :
    (cJ μ (fun x => x i) (fun x => x j)).F1 k s y = c3 μ s y (ee k) i j := by
  have hx := fun i => Bd.coord (μ := μ) hR i
  rw [c3, clin_ee]
  have e : (fun x => xc μ s y k x * xc μ s y i x * xc μ s y j x) = fun x =>
      x i * x j * x k + ((-bt μ k s y) * (x i * x j) + ((-bt μ j s y) * (x i * x k) +
        ((-bt μ i s y) * (x j * x k) + ((bt μ i s y * bt μ j s y) * x k +
        ((bt μ i s y * bt μ k s y) * x j + ((bt μ j s y * bt μ k s y) * x i +
          (-(bt μ i s y * bt μ j s y * bt μ k s y)))))))) := by
    ext x; simp only [xc]; ring
  have b1 := (Bd.const (μ := μ) (-(bt μ i s y * bt μ j s y * bt μ k s y)))
  have b2 := ((Bd.const (μ := μ) (bt μ j s y * bt μ k s y)).mul (hx i)).add b1
  have b3 := ((Bd.const (μ := μ) (bt μ i s y * bt μ k s y)).mul (hx j)).add b2
  have b4 := ((Bd.const (μ := μ) (bt μ i s y * bt μ j s y)).mul (hx k)).add b3
  have b5 := ((Bd.const (μ := μ) (-bt μ i s y)).mul ((hx j).mul (hx k))).add b4
  have b6 := ((Bd.const (μ := μ) (-bt μ j s y)).mul ((hx i).mul (hx k))).add b5
  have b7 := ((Bd.const (μ := μ) (-bt μ k s y)).mul ((hx i).mul (hx j))).add b6
  rw [e, mt_add hR0 hR (((hx i).mul (hx j)).mul (hx k)) b7,
    mt_add hR0 hR ((Bd.const _).mul ((hx i).mul (hx j))) b6,
    mt_add hR0 hR ((Bd.const _).mul ((hx i).mul (hx k))) b5,
    mt_add hR0 hR ((Bd.const _).mul ((hx j).mul (hx k))) b4,
    mt_add hR0 hR ((Bd.const _).mul (hx k)) b3, mt_add hR0 hR ((Bd.const _).mul (hx j)) b2,
    mt_add hR0 hR ((Bd.const _).mul (hx i)) b1, mt_const hR0 hR]
  simp only [mt_smul, cJ, Jet.add, Jet.mul, Jet.const, mJ, cv]
  ring

/-- the covariance matrix of the tilts, as jets -/
private noncomputable def Sg (μ : Measure (𝔼 n)) : MJ n := fun i j => cJ μ (fun x => x i) (fun x =>
    x j)

private theorem Sg_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤
    R) (I : Set ℝ) (i j) : (Sg μ i j).Good I :=
  cJ_good hR0 hR (Bd.coord hR i) (Bd.coord hR j) I

private theorem Sg_quad (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s y) (v : Fin n → ℝ) :
    v ⬝ᵥ (mF (Sg μ) s y *ᵥ v) = cv μ (lin (WithLp.toLp 2 v)) (lin (WithLp.toLp 2 v)) s y := by
  rw [cv_lin hR0 hR (Bd.linB hR _)]
  simp only [dotProduct, mulVec, mF, Sg, cJ_F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cv_comm, cv_lin hR0 hR (Bd.coord hR i)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [IsProbabilityMeasure μ] in
private theorem Sg_symm (s y) : (mF (Sg μ) s y)ᵀ = mF (Sg μ) s y := by
  ext i j; simp only [transpose_apply, mF, Sg, cJ_F]; exact cv_comm _ _ _ _

private theorem cv_lin_nonneg (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (θ : 𝔼 n) (s y) :
    0 ≤ cv μ (lin θ) (lin θ) s y := by
  rw [← mt_clin_mul hR0 hR]; exact mt_nonneg hR0 hR (fun x => mul_self_nonneg _) s y

private theorem Sg_psd (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s y) : (mF (Sg μ) s y).PosSemidef :=
    by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact Sg_symm s y
  · rw [star_trivial, Sg_quad hR0 hR]; exact cv_lin_nonneg hR0 hR _ s y

private theorem Sg_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s y) :
    mL (bt μ) (Sg μ) s y = -(mF (Sg μ) s y ^ 2) := by
  ext i j
  rw [pow_two, Matrix.neg_apply, Matrix.mul_apply]
  simp only [mL, Sg, mF, cJ_F]
  rw [cJ_L hR0 hR (Bd.coord hR i) (Bd.coord hR j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [cv_comm (fun x => x j)]

private theorem Sg_D_symm (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (k s y) :
    (mD (Sg μ) k s y)ᵀ = mD (Sg μ) k s y := by
  ext i j; simp only [transpose_apply, mD, Sg, cJ_F1 hR0 hR, c3]
  congr 1; ext x; ring

private theorem Sg_D_apply (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (k i j s y) : mD (Sg μ) k s y i j =
    mt μ (fun x => xc μ s y k x * xc μ s y i x * xc μ s y j x) s y := by
  have h := cJ_F1 (μ := μ) hR0 hR i j k s y
  rw [c3, clin_ee] at h
  exact h

end

/-! ### Conditioning on a set -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

variable {n : ℕ}

variable {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

section cond

variable {A : Set (𝔼 n)}

private theorem cond_prob (ha : 0 < μ.real A) : IsProbabilityMeasure (cond μ A) := by
  refine cond_isProbabilityMeasure fun h => ?_
  rw [measureReal_def, h] at ha; simp at ha

end cond

end

/-! ### Averages along the process and their limit at time zero -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ} {A : Set (𝔼 n)}

/-- joint continuity -/
private def JC (f : ℝ → (𝔼 n) → ℝ) : Prop := Continuous fun q : ℝ × (𝔼 n) => f q.1 q.2

private theorem Ev_tend0 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {f : ℝ → (𝔼 n) → ℝ} (hc : JC f)
    (hp : PG univ f) : Tendsto (Ev μ f) (𝓝[>] 0) (𝓝 (f 0 0)) := by
  obtain ⟨C, k, hC, hb⟩ := hp.2 0 1 (subset_univ _)
  have hlim : Tendsto (Ev μ f) (𝓝[>] 0)
      (𝓝 (∫ _ : (𝔼 n) × (𝔼 n), f 0 0 ∂(μ.prod (gs n)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => C * (1 + 1 * R + 1) ^ k * (1 + ‖p.2‖) ^ k)
      (Eventually.of_forall fun s => ?_) ?_ (((gpow k).comp_snd μ).const_mul _)
      (ae_of_all _ fun p => ?_)
    · have : Continuous (f s) := hp.1 s (mem_univ _)
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
      filter_upwards [h1] with s hs
      filter_upwards [ae_fst hR] with p hpR
      rw [Real.norm_eq_abs]
      refine (hb s ⟨hs.1.le, hs.2⟩ _).trans ((growth_shift hC hR0 hs.1.le hpR).trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := hs.1; positivity) ?_ k) hC) (by positivity)
      have h2 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
      have h3 := mul_le_mul_of_nonneg_right hs.2 hR0
      linarith
    · have h2 : Tendsto (fun s : ℝ => ((s, s • p.1 + √s • p.2) : ℝ × (𝔼 n))) (𝓝[>] 0)
          (𝓝 ((0 : ℝ), (0 : ℝ) • p.1 + √(0 : ℝ) • p.2)) := by
        refine Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      have h3 := (hc.tendsto _).comp h2
      simpa [Function.comp_def] using h3
  simpa using hlim

private theorem Ev_mono (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {I : Set ℝ} {f g : ℝ → (𝔼 n) → ℝ}
    (hf : PG I f) (hg : PG I g) {s : ℝ} (hs : s ∈ I) (hs0 : 0 ≤ s) (h : ∀ y, f s y ≤ g s y) :
    Ev μ f s ≤ Ev μ g s :=
  integral_mono (hf.Ev_int hR0 hR hs hs0) (hg.Ev_int hR0 hR hs hs0) fun _ => h _

private theorem Ev_p (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) {s : ℝ}
    (hs : 0 ≤ s) : Ev μ (mt μ φ) s = ∫ x, φ x ∂μ := by
  have h := tower hR0 hR hφ (H := fun _ => 1) continuous_const (C := 1) (k := 0) zero_le_one
    (by simp) hs ((mt_PG hR0 hR hφ univ).1 s (mem_univ _))
  simp only [mul_one] at h
  rw [Ev, ← h, integral_fun_fst φ]; simp

omit [IsProbabilityMeasure μ] in
private theorem mt_zero [IsProbabilityMeasure μ] (φ : (𝔼 n) → ℝ) : mt μ φ 0 0 = ∫ x, φ x ∂μ := by
  have hw : ∀ x : 𝔼 n, wt 0 0 x = 1 := fun x => by simp [wt]
  simp [mt, Zt, hw]

private theorem JC_mt (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) →
    ℝ} (hφ : Bd μ φ) : JC (mt μ φ) :=
  mt_cont hR0 hR hφ

/-- a function on `(0, ∞)` with controlled derivative and limit at `0` -/
private theorem antitone_lim {F F' : ℝ → ℝ} {c s1 : ℝ} (hd : ∀ s ∈ Ioc 0 s1, HasDerivAt F (F' s) s)
    (h0 : ∀ s ∈ Ioc 0 s1, F' s ≤ 0) (hl : Tendsto F (𝓝[>] 0) (𝓝 c)) {s : ℝ} (hs : s ∈ Ioc 0 s1) :
    F s ≤ c := by
  have hanti : AntitoneOn F (Ioc 0 s1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]; exact h0 t (interior_subset ht)
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioc_mem_nhdsGT hs.1] with r hr
  exact hanti ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2

end

/-! ### Linearity of averages along the process -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ} {A : Set (𝔼 n)}

omit [IsProbabilityMeasure μ] in
private theorem Ev_const_mul (c : ℝ) (f : ℝ → (𝔼 n) → ℝ) (s : ℝ) :
    Ev μ (fun r y => c * f r y) s = c * Ev μ f s := by
  rw [Ev, Ev, integral_const_mul]

private theorem Ev_add (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {I : Set ℝ} {f g : ℝ → (𝔼 n) → ℝ}
    (hf : PG I f) (hg : PG I g) {s : ℝ} (hs : s ∈ I) (hs0 : 0 ≤ s) :
    Ev μ (fun r y => f r y + g r y) s = Ev μ f s + Ev μ g s :=
  integral_add (hf.Ev_int hR0 hR hs hs0) (hg.Ev_int hR0 hR hs hs0)

end

/-! ### Truncation to convex sets -/

section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
open MathlibExt.Probability.ThinShell

variable {n : ℕ}

/-- conditioning on a ball keeps log-concavity -/
private theorem LCD_cond {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] (hμ : LCD μ) {B : Set (𝔼 n)}
    (hB : MeasurableSet B) (hBc : Convex ℝ B) (hpos : 0 < μ.real B) : LCD (cond μ B) := by
  obtain ⟨f, ⟨hf, hf0, hfc⟩, hμf⟩ := hμ
  set c := (μ.real B)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hpos
  let g : (𝔼 n) → ℝ := B.indicator fun x => c * f x
  have hg0 : ∀ x, 0 ≤ g x := fun x => indicator_nonneg (fun x _ => mul_nonneg hc0.le (hf0 x)) x
  refine ⟨g, ⟨(hf.const_mul c).indicator hB, hg0, fun x y t ht ht1 => ?_⟩, ?_⟩
  · have ht' : 0 < 1 - t := by linarith
    change g x ^ (1 - t) * g y ^ t ≤ _
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · have hz : (1 - t) • x + t • y ∈ B := hBc hx hy ht'.le ht.le (by ring)
        simp only [g, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
        rw [Real.mul_rpow hc0.le (hf0 x), Real.mul_rpow hc0.le (hf0 y)]
        have e : c ^ (1 - t) * c ^ t = c := by rw [← Real.rpow_add hc0]; simp
        calc c ^ (1 - t) * f x ^ (1 - t) * (c ^ t * f y ^ t)
            = (c ^ (1 - t) * c ^ t) * (f x ^ (1 - t) * f y ^ t) := by ring
          _ ≤ c * f ((1 - t) • x + t • y) := by
              rw [e]; exact mul_le_mul_of_nonneg_left (hfc x y t ht ht1) hc0.le
      · have : g y = 0 := indicator_of_notMem hy _
        rw [this, Real.zero_rpow ht.ne', mul_zero]; exact hg0 _
    · have : g x = 0 := indicator_of_notMem hx _
      rw [this, Real.zero_rpow ht'.ne', zero_mul]; exact hg0 _
  · have e1 : (fun x => ENNReal.ofReal (g x)) =
        B.indicator fun x => ENNReal.ofReal c * ENNReal.ofReal (f x) := by
      ext x
      by_cases hx : x ∈ B
      · simp only [g, indicator_of_mem hx]; exact ENNReal.ofReal_mul hc0.le
      · simp only [g, indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [e1, withDensity_indicator hB]
    have e2 : (fun x => ENNReal.ofReal c * ENNReal.ofReal (f x)) =
        ENNReal.ofReal c • fun x => ENNReal.ofReal (f x) := by ext x; simp
    rw [e2, withDensity_smul _ hf.ennreal_ofReal, ← restrict_withDensity hB, ← hμf,
      ProbabilityTheory.cond]
    congr 1
    rw [hc, ENNReal.ofReal_inv_of_pos hpos, measureReal_def, ENNReal.ofReal_toReal
      (measure_ne_top μ B)]

end

/-! ### Resolvent, potential and third-moment tensor -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

/-- matrix of time derivatives -/
private def mT {n : ℕ} (M : MJ n) (s : ℝ) (y : 𝔼 n) : Mt n := fun i j => (M i j).Ft s y

/-- matrix of second derivatives in direction `k` -/
private def mDD {n : ℕ} (M : MJ n) (k : Fin n) (s : ℝ) (y : 𝔼 n) : Mt n :=
  fun i j => (M i j).F2 k s y

/-- values of the resolvent `(1 + √s A)⁻¹` -/
private noncomputable def Rs {n : ℕ} (μ : Measure (𝔼 n)) (s : ℝ) (y : 𝔼 n) : Mt n :=
  (1 + √s • mF (Sg μ) s y)⁻¹

/-- jets of the resolvent `(1 + √s A)⁻¹` -/
private noncomputable def BJ {n : ℕ} (μ : Measure (𝔼 n)) : MJ n := fun i j =>
  ⟨fun s y => Rs μ s y i j,
   fun s y => (-(Rs μ s y * ((1 / (2 * √s)) • mF (Sg μ) s y + √s • mT (Sg μ) s y) * Rs μ s y)) i j,
   fun k s y => (-(√s • (Rs μ s y * mD (Sg μ) k s y * Rs μ s y))) i j,
   fun k s y => ((2 * √s ^ 2) • (Rs μ s y * mD (Sg μ) k s y * Rs μ s y * mD (Sg μ) k s y *
     Rs μ s y) -
     √s • (Rs μ s y * mDD (Sg μ) k s y * Rs μ s y)) i j⟩

/-- the potential `Tr A² (A (1 + √s A)⁻¹) ^ q` -/
private noncomputable def PJ {n : ℕ} (μ : Measure (𝔼 n)) (q : ℕ) : Jet n :=
  mtr (mmul (mpow (Sg μ) 2) (mpow (mmul (Sg μ) (BJ μ)) q))

/-- third moment tensor in the basis of the columns of `U` -/
private noncomputable def Tt {n : ℕ} (μ : Measure (𝔼 n)) (s : ℝ) (y : 𝔼 n) (U : Mt n)
    (c a b : Fin n) : ℝ :=
  ∑ k, U k c * (Uᵀ * mD (Sg μ) k s y * U) a b

/-- scalar `λ / (1 + k λ)` -/
private noncomputable def dS (k l : ℝ) : ℝ := l / (1 + k * l)

/-- scalar `1 / (1 + k λ)` -/
private noncomputable def uS (k l : ℝ) : ℝ := 1 / (1 + k * l)

/-- second derivative of `λ² (λ / (1 + k λ)) ^ q` -/
private noncomputable def gS (q : ℕ) (k l : ℝ) : ℝ :=
  dS k l ^ q * (2 + 2 * q * uS k l + q * (q + 1) * uS k l ^ 2)

/-- divided difference of the first derivative of `λ² (λ / (1 + k λ)) ^ q` -/
private noncomputable def pS (q : ℕ) (k a b : ℝ) : ℝ :=
  2 * dS k b ^ q + 2 * a * (∑ j ∈ Finset.range q, dS k a ^ j * (uS k a * uS k b) *
    dS k b ^ (q - 1 - j)) +
    q * ∑ j ∈ Finset.range (q + 1), dS k a ^ j * (uS k a * uS k b) * dS k b ^ (q - j)

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

end

/-! ### Affine images of log-concave laws -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell
open scoped ENNReal

variable {n : ℕ} {μ : Measure (𝔼 n)}

private theorem LCD_map (hμ : LCD μ) (S : (𝔼 n) ≃L[ℝ] (𝔼 n)) (b : 𝔼 n) :
    LCD (μ.map fun x => S x + b) := by
  obtain ⟨f, ⟨hf, hf0, hfc⟩, hμf⟩ := hμ
  have hdet : LinearMap.det ((S : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero
  set c : ℝ := |(LinearMap.det ((S : (𝔼 n) →L[ℝ] (𝔼 n)) : (𝔼 n) →ₗ[ℝ] (𝔼 n)))⁻¹| with hc
  have hc0 : 0 < c := abs_pos.2 (inv_ne_zero hdet)
  have hTm : Measurable fun x : 𝔼 n => S x + b := by fun_prop
  have hinv : ∀ x, S.symm (S x + b - b) = x := fun x => by simp
  have hgm : Measurable fun z : 𝔼 n => f (S.symm (z - b)) :=
    hf.comp (S.symm.continuous.measurable.comp (measurable_id.sub_const b))
  have hvol : (volume : Measure (𝔼 n)).map (fun x => S x + b) = ENNReal.ofReal c • volume := by
    have e1 : (fun x : 𝔼 n => S x + b) = (fun z => z + b) ∘ S := rfl
    rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have e2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (𝔼 n)) hdet
    change Measure.map (fun z => z + b) (Measure.map (⇑((S : (𝔼 n) →L[ℝ] (𝔼 n)) :
      (𝔼 n) →ₗ[ℝ] (𝔼 n))) volume) = _
    rw [e2, Measure.map_smul, map_add_right_eq_self]
    exact (measurable_add_const b).aemeasurable
  refine ⟨fun z => c * f (S.symm (z - b)), ⟨hgm.const_mul c, fun z => mul_nonneg hc0.le (hf0 _),
    fun x y t ht ht1 => ?_⟩, ?_⟩
  · change (c * f _) ^ (1 - t) * (c * f _) ^ t ≤ _
    rw [Real.mul_rpow hc0.le (hf0 _), Real.mul_rpow hc0.le (hf0 _)]
    have e : c ^ (1 - t) * c ^ t = c := by rw [← Real.rpow_add hc0]; simp
    have e3 : S.symm ((1 - t) • x + t • y - b) =
        (1 - t) • S.symm (x - b) + t • S.symm (y - b) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      module
    calc c ^ (1 - t) * f (S.symm (x - b)) ^ (1 - t) * (c ^ t * f (S.symm (y - b)) ^ t)
        = (c ^ (1 - t) * c ^ t) * (f (S.symm (x - b)) ^ (1 - t) * f (S.symm (y - b)) ^ t) := by ring
      _ ≤ c * f (S.symm ((1 - t) • x + t • y - b)) := by
          rw [e, e3]
          exact mul_le_mul_of_nonneg_left (hfc _ _ t ht ht1) hc0.le
  · have hg' : Measurable fun z : 𝔼 n => ENNReal.ofReal (f (S.symm (z - b))) := hgm.ennreal_ofReal
    have e4 : (fun z : 𝔼 n => ENNReal.ofReal (c * f (S.symm (z - b)))) =
        ENNReal.ofReal c • fun z => ENNReal.ofReal (f (S.symm (z - b))) := by
      ext z
      simp [ENNReal.ofReal_mul hc0.le]
    ext A hA
    rw [Measure.map_apply hTm hA, hμf, withDensity_apply _ (hTm hA), e4,
      withDensity_smul _ hg', smul_apply, withDensity_apply _ hA,
      ← lintegral_smul_measure, ← Measure.restrict_smul, ← hvol, setLIntegral_map hA hg' hTm]
    simp only [hinv]

end

/-! ### Third moments in the eigenbasis of the covariance -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- the columns of a matrix as vectors -/
private noncomputable def A_col (U : Mt n) (c : Fin n) : 𝔼 n := WithLp.toLp 2 fun k => U k c

/-- the tensor `Tt` as a moment of centred linear functionals -/
private theorem A_Tt_eq (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (U : Mt n)
    (c a b : Fin n) : Tt μ s y U c a b =
      mt μ (fun x => clin μ s y (A_col U c) x * clin μ s y (A_col U a) x *
        clin μ s y (A_col U b) x) s y := by
  have hx := fun i => Bd.xc (μ := μ) hR s y i
  have e : (fun x => clin μ s y (A_col U c) x * clin μ s y (A_col U a) x *
        clin μ s y (A_col U b) x) = fun x => ∑ k, ∑ i, ∑ j, (U k c * (U i a * U j b)) *
          (xc μ s y k x * xc μ s y i x * xc μ s y j x) := by
    ext x
    rw [clin_eq hR0 hR, clin_eq hR0 hR, clin_eq hR0 hR]
    simp only [A_col]
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB := fun k i j => (Bd.const (μ := μ) (U k c * (U i a * U j b))).mul
    (((hx k).mul (hx i)).mul (hx j))
  rw [e, mt_sum _ hR0 hR fun k => Bd.sum _ fun i => Bd.sum _ fun j => hB k i j, Tt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mt_sum _ hR0 hR fun i => Bd.sum _ fun j => hB k i j]
  simp only [Matrix.mul_apply, transpose_apply, Sg_D_apply hR0 hR, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mt_sum _ hR0 hR fun j => hB k i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mt_smul]
  ring

private theorem Tt_swap (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (U : Mt n)
    (c a b : Fin n) : Tt μ s y U c a b = Tt μ s y U a c b := by
  rw [A_Tt_eq hR0 hR, A_Tt_eq hR0 hR]
  congr 1
  ext x
  ring

private theorem Tt_swap' (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (U : Mt n)
    (c a b : Fin n) : Tt μ s y U c a b = Tt μ s y U c b a := by
  rw [A_Tt_eq hR0 hR, A_Tt_eq hR0 hR]
  congr 1
  ext x
  ring

omit [IsProbabilityMeasure μ] in
private theorem Tt_sum (s : ℝ) (y : 𝔼 n) {U : Mt n} (h1 : U * Uᵀ = 1) (a b : Fin n) :
    ∑ k, (Uᵀ * mD (Sg μ) k s y * U) a b ^ 2 = ∑ c, Tt μ s y U c a b ^ 2 := by
  let v : Fin n → ℝ := fun k => (Uᵀ * mD (Sg μ) k s y * U) a b
  have e1 : ∀ c, Tt μ s y U c a b = (v ᵥ* U) c := fun c => by
    simp only [Tt, vecMul, dotProduct, v]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e2 : (v ᵥ* U) ⬝ᵥ (v ᵥ* U) = v ⬝ᵥ v := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec]
  simp only [e1]
  simp only [dotProduct, ← pow_two] at e2
  exact e2.symm

omit [IsProbabilityMeasure μ] in
/-- multiplying a log-concave law by a log-concave weight -/
private theorem A_LCD_weight (hμ : LCD μ) {w : (𝔼 n) → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hwc : ∀ x y : 𝔼 n, ∀ t : ℝ, 0 < t → t < 1 →
      w x ^ (1 - t) * w y ^ t ≤ w ((1 - t) • x + t • y)) :
    LCD (μ.withDensity fun x => ENNReal.ofReal (w x)) := by
  obtain ⟨f, ⟨hf, hf0, hfc⟩, hμf⟩ := hμ
  refine ⟨fun x => f x * w x, ⟨hf.mul hw, fun x => mul_nonneg (hf0 x) (hw0 x),
    fun x y t ht ht1 => ?_⟩, ?_⟩
  · change (f x * w x) ^ (1 - t) * (f y * w y) ^ t ≤ _
    have h := hfc x y t ht ht1
    change f x ^ (1 - t) * f y ^ t ≤ _ at h
    rw [Real.mul_rpow (hf0 x) (hw0 x), Real.mul_rpow (hf0 y) (hw0 y)]
    calc f x ^ (1 - t) * w x ^ (1 - t) * (f y ^ t * w y ^ t)
        = (f x ^ (1 - t) * f y ^ t) * (w x ^ (1 - t) * w y ^ t) := by ring
      _ ≤ _ := mul_le_mul h (hwc x y t ht ht1)
          (mul_nonneg (Real.rpow_nonneg (hw0 x) _) (Real.rpow_nonneg (hw0 y) _)) (hf0 _)
  · conv_lhs => rw [hμf]
    rw [← withDensity_mul _ hf.ennreal_ofReal hw.ennreal_ofReal]
    congr 1
    ext x
    exact (ENNReal.ofReal_mul (hf0 x)).symm

/-- coordinates in the basis of the columns of `U` -/
private noncomputable def A_p (U : Mt n) (i : Fin n) (x : 𝔼 n) : ℝ := ∑ k, U k i * x k

private theorem A_p_lin (U : Mt n) (i : Fin n) (x : 𝔼 n) : A_p U i x = lin (A_col U i) x := by
  rw [lin_eq]; rfl

private theorem A_p_cont (U : Mt n) (i : Fin n) : Continuous (A_p U i) := by
  unfold A_p; fun_prop

private theorem A_p_inner {U : Mt n} (h1 : U * Uᵀ = 1) (x y : 𝔼 n) :
    ∑ i, A_p U i x * A_p U i y = inner ℝ x y := by
  have e : (x.ofLp ᵥ* U) ⬝ᵥ (y.ofLp ᵥ* U) = x.ofLp ⬝ᵥ y.ofLp := by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec]
  have e' := lin_eq x y
  simp only [lin] at e'
  rw [e']
  simp only [dotProduct, vecMul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [A_p, mul_comm (U _ i)]

/-- scaled coordinates in the basis of the columns of `U` -/
private noncomputable def A_T (U : Mt n) (τ : Fin n → ℝ) (x : 𝔼 n) : 𝔼 n :=
  WithLp.toLp 2 fun i => τ i * A_p U i x

private theorem A_T_equiv {U : Mt n} (h1 : U * Uᵀ = 1) {τ : Fin n → ℝ}
    (h0 : ∀ i, 0 < τ i) : ∃ S : (𝔼 n) ≃L[ℝ] (𝔼 n), ∀ x, S x = A_T U τ x := by
  let f : (𝔼 n) →ₗ[ℝ] (𝔼 n) :=
    { toFun := A_T U τ
      map_add' := fun x y => by
        ext i
        simp only [A_T, A_p, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp only [A_T, A_p, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h3 : ∀ i, A_p U i x = 0 := fun i => by
      have h4 : τ i * A_p U i x = 0 := congrArg (fun z : 𝔼 n => z i) hx
      exact (mul_eq_zero.1 h4).resolve_left (h0 i).ne'
    have h5 := A_p_inner h1 x x
    simp only [h3, mul_zero, Finset.sum_const_zero] at h5
    exact inner_self_eq_zero.1 h5.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo f hinj).toContinuousLinearEquiv, fun x => rfl⟩

private theorem A_exp_weight {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (U : Mt n) (x y : 𝔼 n) {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    Real.exp (-∑ i, c i * A_p U i x ^ 2) ^ (1 - t) * Real.exp (-∑ i, c i * A_p U i y ^ 2) ^ t ≤
      Real.exp (-∑ i, c i * A_p U i ((1 - t) • x + t • y) ^ 2) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have e : ∀ i, A_p U i ((1 - t) • x + t • y) = (1 - t) * A_p U i x + t * A_p U i y := fun i => by
    simp only [A_p_lin, lin, inner_add_right, real_inner_smul_right]
  have h : ∑ i, c i * A_p U i ((1 - t) • x + t • y) ^ 2 ≤
      ∑ i, (c i * A_p U i x ^ 2 * (1 - t) + c i * A_p U i y ^ 2 * t) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e i]
    have h3 : 0 ≤ c i * (t * (1 - t) * (A_p U i x - A_p U i y) ^ 2) :=
      mul_nonneg (hc i) (mul_nonneg (mul_nonneg ht.le (by linarith)) (sq_nonneg _))
    linarith [h3]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h
  linarith

/-- a tilt in scaled coordinates is again a tilt of a log-concave law -/
private theorem A_transf (hμ : LCD μ) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n) {U : Mt n} (h1 : U * Uᵀ = 1) {τ : Fin n → ℝ}
    (h0 : ∀ i, 0 < τ i) (hτ : ∀ i, τ i ≤ 1) :
    ∃ (ν : Measure (𝔼 n)) (y' : 𝔼 n), IsProbabilityMeasure ν ∧ LCD ν ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ R) ∧
      ∀ φ : (𝔼 n) → ℝ, mt ν φ s y' = mt μ (fun x => φ (A_T U τ x)) s y := by
  obtain ⟨S, hS⟩ := A_T_equiv h1 h0
  have hc : ∀ i, 0 ≤ s / 2 * (1 - τ i ^ 2) := fun i =>
    mul_nonneg (by positivity) (by nlinarith [h0 i, hτ i])
  let w : (𝔼 n) → ℝ := fun x => Real.exp (-∑ i, (s / 2 * (1 - τ i ^ 2)) * A_p U i x ^ 2)
  have hwc : Continuous w := by
    have := fun i => A_p_cont U i
    fun_prop
  have hw0 : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hw1 : ∀ x, w x ≤ 1 := fun x => Real.exp_le_one_iff.2 (neg_nonpos.2
    (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)))
  have hwi : Integrable w μ := Integrable.of_bound hwc.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x).le]; exact hw1 x)
  have hZ : 0 < ∫ x, w x ∂μ := integral_exp_pos hwi
  set Z := ∫ x, w x ∂μ with hZd
  let w' : (𝔼 n) → ℝ := fun x => Z⁻¹ * w x
  have hw'c : Continuous w' := continuous_const.mul hwc
  have hw'0 : ∀ x, 0 ≤ w' x := fun x => mul_nonneg (inv_pos.2 hZ).le (hw0 x).le
  let ρ : Measure (𝔼 n) := μ.withDensity fun x => ENNReal.ofReal (w' x)
  have hρp : IsProbabilityMeasure ρ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwi.const_mul _) (Eventually.of_forall hw'0),
      integral_const_mul, ← hZd, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  have hρL : LCD ρ := by
    refine A_LCD_weight hμ hw'c.measurable hw'0 fun a b t ht ht1 => ?_
    have hi := (inv_pos.2 hZ).le
    have e : Z⁻¹ ^ (1 - t) * Z⁻¹ ^ t = Z⁻¹ := by rw [← Real.rpow_add (inv_pos.2 hZ)]; simp
    rw [Real.mul_rpow hi (hw0 a).le, Real.mul_rpow hi (hw0 b).le]
    calc Z⁻¹ ^ (1 - t) * w a ^ (1 - t) * (Z⁻¹ ^ t * w b ^ t)
        = (Z⁻¹ ^ (1 - t) * Z⁻¹ ^ t) * (w a ^ (1 - t) * w b ^ t) := by ring
      _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left (A_exp_weight hc U a b ht ht1) hi
  have hm : (ρ.map fun x => S x + 0) = ρ.map S := by simp only [add_zero]
  have hSm : Measurable S := S.continuous.measurable
  have hSe : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  have hνp : IsProbabilityMeasure (ρ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 hρp
  let y' : 𝔼 n := WithLp.toLp 2 fun i => (τ i)⁻¹ * A_p U i y
  have hn : ∀ x, ‖A_T U τ x‖ ^ 2 = ∑ i, τ i ^ 2 * A_p U i x ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by simp only [A_T]; ring
  have hn' : ∀ x : 𝔼 n, ‖x‖ ^ 2 = ∑ i, A_p U i x ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← A_p_inner h1]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  have hle : ∀ x, ‖A_T U τ x‖ ≤ ‖x‖ := fun x => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn, hn']
    refine Finset.sum_le_sum fun i _ => ?_
    have : τ i ^ 2 ≤ 1 := by nlinarith [h0 i, hτ i]
    exact mul_le_of_le_one_left (sq_nonneg _) this
  refine ⟨ρ.map S, y', hνp, hm ▸ LCD_map hρL S 0, ?_, fun φ => ?_⟩
  · rw [hSe.ae_map_iff]
    have h3 : ∀ᵐ x ∂ρ, ‖x‖ ≤ R := (withDensity_absolutelyContinuous _ _).ae_le hR
    filter_upwards [h3] with x hx
    rw [hS]
    exact (hle x).trans hx
  · have key : ∀ ψ : (𝔼 n) → ℝ, Zt (ρ.map S) ψ s y' =
        Z⁻¹ * Zt μ (fun x => ψ (A_T U τ x)) s y := fun ψ => by
      simp only [Zt]
      rw [hSe.integral_map, integral_withDensity_eq_integral_toReal_smul
        hw'c.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      congr 1
      ext x
      have hyx : inner ℝ y' (A_T U τ x) = inner ℝ y x := by
        rw [← A_p_inner h1 y x]
        have := lin_eq y' (A_T U τ x)
        simp only [lin] at this
        rw [this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y', A_T]
        field_simp [(h0 i).ne']
      have he : wt s y' (A_T U τ x) * w x = wt s y x := by
        simp only [wt, w]
        rw [← Real.exp_add, hyx, hn, hn']
        congr 1
        have : ∑ i, s / 2 * (1 - τ i ^ 2) * A_p U i x ^ 2 =
            s / 2 * (∑ i, A_p U i x ^ 2 - ∑ i, τ i ^ 2 * A_p U i x ^ 2) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]
        ring
      rw [ENNReal.toReal_ofReal (hw'0 x), hS, smul_eq_mul, ← he]
      simp only [w']
      ring
    simp only [mt]
    rw [key, key, mul_div_mul_left _ _ (inv_pos.2 hZ).ne']

/-- the covariance form in the eigenbasis -/
private theorem A_quad (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} {y : 𝔼 n}
    {U : Mt n} {l : Fin n → ℝ} (h2 : Uᵀ * U = 1)
    (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) (v : Fin n → ℝ) :
    cv μ (lin (WithLp.toLp 2 (U *ᵥ v))) (lin (WithLp.toLp 2 (U *ᵥ v))) s y =
      ∑ i, l i * v i ^ 2 := by
  rw [← Sg_quad hR0 hR, hA, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, one_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem T3_spec (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n)
    {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) {α : ℝ} (hα : 0 < α) (c : Fin n) (hc : l c ≤ α) :
    ∑ a with l a ≤ α, ∑ b with l b ≤ α, Tt μ s y U c a b ^ 2 ≤ 4 * √(α / s) * α * l c := by
  let τ : Fin n → ℝ := fun i => if l i ≤ α then 1 else √(α / l i)
  have hτ1 : ∀ i, l i ≤ α → τ i = 1 := fun i hi => ite_eq_left hi
  have hτ2 : ∀ i, ¬l i ≤ α → 0 < τ i ∧ τ i ≤ 1 ∧ l i * τ i ^ 2 = α := fun i hi => by
    have h3 : 0 < l i := hα.trans (not_le.1 hi)
    have e : τ i = √(α / l i) := ite_eq_right hi
    rw [e]
    refine ⟨Real.sqrt_pos.2 (div_pos hα h3), Real.sqrt_le_one.2 ((div_le_one h3).2
      (not_le.1 hi).le), ?_⟩
    rw [Real.sq_sqrt (div_pos hα h3).le]
    field_simp
  have h0 : ∀ i, 0 < τ i := fun i => by
    by_cases hi : l i ≤ α
    · rw [hτ1 i hi]; exact one_pos
    · exact (hτ2 i hi).1
  have hτ : ∀ i, τ i ≤ 1 := fun i => by
    by_cases hi : l i ≤ α
    · exact (hτ1 i hi).le
    · exact (hτ2 i hi).2.1
  have hτl : ∀ i, l i * τ i ^ 2 ≤ α := fun i => by
    by_cases hi : l i ≤ α
    · rw [hτ1 i hi, one_pow, mul_one]; exact hi
    · exact (hτ2 i hi).2.2.le
  obtain ⟨ν, y', hνp, hν, hνR, hmt⟩ := A_transf hμ hR hs y h1 h0 hτ
  have hcv : ∀ v : 𝔼 n, cv ν (lin v) (lin v) s y' = ∑ i, l i * (τ i * v i) ^ 2 := fun v => by
    rw [← A_quad hR0 hR h2 hA fun i => τ i * v i]
    have e : ∀ x, lin v (A_T U τ x) = lin (WithLp.toLp 2 (U *ᵥ fun i => τ i * v i)) x := fun x => by
      rw [lin_eq, lin_eq]
      simp only [A_T, A_p, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [cv, hmt, e]
  have hxc : ∀ i x, xc ν s y' i (A_T U τ x) = τ i * clin μ s y (A_col U i) x := fun i x => by
    have e : ∀ x, (A_T U τ x) i = τ i * lin (A_col U i) x := fun x => by
      rw [← A_p_lin]; rfl
    simp only [xc, clin, hmt, e, mt_smul]
    ring
  have hc3 : ∀ i j, c3 ν s y' (ee c) i j = τ c * τ i * τ j * Tt μ s y U c i j := fun i j => by
    rw [c3, hmt, A_Tt_eq hR0 hR, ← mt_smul]
    congr 1
    ext x
    rw [clin_ee, hxc, hxc, hxc]
    ring
  have hT := T3 hν hR0 hνR hs y' hα.le (fun v => ?_) (ee c)
  · have e : cv ν (lin (ee c)) (lin (ee c)) s y' = l c := by
      rw [hcv, Finset.sum_eq_single c]
      · simp [hτ1 c hc]
      · intro b _ hb
        simp [hb]
      · exact fun h => absurd (Finset.mem_univ c) h
    rw [e] at hT
    refine le_trans ?_ hT
    calc ∑ a with l a ≤ α, ∑ b with l b ≤ α, Tt μ s y U c a b ^ 2
        = ∑ a with l a ≤ α, ∑ b with l b ≤ α, c3 ν s y' (ee c) a b ^ 2 := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
          rw [hc3, hτ1 c hc, hτ1 a (Finset.mem_filter.1 ha).2, hτ1 b (Finset.mem_filter.1 hb).2,
            one_mul, one_mul, one_mul]
      _ ≤ ∑ a with l a ≤ α, ∑ b, c3 ν s y' (ee c) a b ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [hcv, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc l i * (τ i * v i) ^ 2 = l i * τ i ^ 2 * v i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hτl i) (sq_nonneg _)

/-- the part of the third moments where the first index has the largest eigenvalue -/
private theorem A_top (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n)
    {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (h0 : ∀ i, 0 ≤ l i)
    (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) (c : Fin n) :
    ∑ a, ∑ b, (if l a ≤ l c ∧ l b ≤ l c then Tt μ s y U c a b ^ 2 else 0) ≤
      4 * √(l c / s) * l c ^ 2 := by
  have e : ∀ α, ∑ a, ∑ b, (if l a ≤ α ∧ l b ≤ α then Tt μ s y U c a b ^ 2 else 0) =
      ∑ a with l a ≤ α, ∑ b with l b ≤ α, Tt μ s y U c a b ^ 2 := fun α => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : l a ≤ α
    · simp only [ha, true_and, ite_true, Finset.sum_filter]
    · simp only [ha, false_and, ite_false, Finset.sum_const_zero]
  rcases (h0 c).eq_or_lt with hc | hc
  · have h3 := T3_spec hμ hR0 hR hs y h1 h2 hA one_pos c (hc ▸ zero_le_one)
    rw [← hc, mul_zero, ← e] at h3
    rw [← hc]
    simp only [zero_div, Real.sqrt_zero, mul_zero, zero_mul]
    refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) h3
    split_ifs with h4 h5 h5
    · exact le_rfl
    · exact absurd ⟨h4.1.trans zero_le_one, h4.2.trans zero_le_one⟩ h5
    · exact sq_nonneg _
    · exact le_rfl
  · rw [e]
    refine (T3_spec hμ hR0 hR hs y h1 h2 hA hc c le_rfl).trans (le_of_eq ?_)
    ring

private theorem T3_total (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n)
    {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (h0 : ∀ i, 0 ≤ l i)
    (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hgm : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b) :
    ∑ k, ∑ a, ∑ b, g (max (l a) (l b)) * (Uᵀ * mD (Sg μ) k s y * U) a b ^ 2 ≤
      ∑ c, 12 * √(l c / s) * l c ^ 2 * g (l c) := by
  let T := Tt μ s y U
  let P : Fin n → Fin n → Fin n → ℝ := fun c a b =>
    g (l c) * (if l a ≤ l c ∧ l b ≤ l c then T c a b ^ 2 else 0)
  have hP0 : ∀ c a b, 0 ≤ P c a b := fun c a b => mul_nonneg (hg0 _ (h0 c)) (by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl)
  have hPt : ∀ c a b, l a ≤ l c → l b ≤ l c → P c a b = g (l c) * T c a b ^ 2 := by
    intro c a b h h'
    simp only [P, h, h', and_self, ite_true]
  have hs1 : ∀ c a b, T c a b = T a c b := fun c a b => Tt_swap hR0 hR s y U c a b
  have hs2 : ∀ c a b, T c a b = T b a c := fun c a b => by
    rw [hs1, show T a c b = T a b c from Tt_swap' hR0 hR s y U a c b, hs1]
  have e1 : ∑ k, ∑ a, ∑ b, g (max (l a) (l b)) * (Uᵀ * mD (Sg μ) k s y * U) a b ^ 2 =
      ∑ c, ∑ a, ∑ b, g (max (l a) (l b)) * T c a b ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Tt_sum s y h1]
  have hpt : ∀ c a b, g (max (l a) (l b)) * T c a b ^ 2 ≤ P c a b + (P a c b + P b a c) := by
    intro c a b
    have hsq := sq_nonneg (T c a b)
    have hm0 : 0 ≤ max (l a) (l b) := (h0 a).trans (le_max_left _ _)
    by_cases h3 : l a ≤ l c ∧ l b ≤ l c
    · have h4 := mul_le_mul_of_nonneg_right (hgm _ _ hm0 (max_le h3.1 h3.2)) hsq
      rw [← hPt c a b h3.1 h3.2] at h4
      linarith [hP0 a c b, hP0 b a c]
    · by_cases h5 : l b ≤ l a
      · have h6 : l c ≤ l a := by
          by_contra h
          exact h3 ⟨(not_le.1 h).le, h5.trans (not_le.1 h).le⟩
        have h7 := hPt a c b h6 h5
        rw [← hs1] at h7
        rw [max_eq_left h5, ← h7]
        linarith [hP0 c a b, hP0 b a c]
      · have h5' := (not_le.1 h5).le
        have h6 : l c ≤ l b := by
          by_contra h
          exact h3 ⟨h5'.trans (not_le.1 h).le, (not_le.1 h).le⟩
        have h7 := hPt b a c h5' h6
        rw [← hs2] at h7
        rw [max_eq_right h5', ← h7]
        linarith [hP0 c a b, hP0 a c b]
  have hS : ∑ c, ∑ a, ∑ b, P c a b ≤ ∑ c, 4 * √(l c / s) * l c ^ 2 * g (l c) := by
    refine Finset.sum_le_sum fun c _ => ?_
    simp only [P, ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (A_top hμ hR0 hR hs y h1 h2 h0 hA c) (hg0 _ (h0 c))
  have c1 : ∑ c, ∑ a, ∑ b, P a c b = ∑ c, ∑ a, ∑ b, P c a b := Finset.sum_comm
  have c2 : ∑ c, ∑ a, ∑ b, P b a c = ∑ c, ∑ a, ∑ b, P c a b := by
    calc ∑ c, ∑ a, ∑ b, P b a c = ∑ c, ∑ b, ∑ a, P b a c :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ a, P b a c := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [e1]
  calc ∑ c, ∑ a, ∑ b, g (max (l a) (l b)) * T c a b ^ 2
      ≤ ∑ c, ∑ a, ∑ b, (P c a b + (P a c b + P b a c)) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          hpt c a b
    _ = 3 * ∑ c, ∑ a, ∑ b, P c a b := by
        simp only [Finset.sum_add_distrib]
        rw [c1, c2]
        ring
    _ ≤ 3 * ∑ c, 4 * √(l c / s) * l c ^ 2 * g (l c) := by linarith
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring

end

/-! ### Second-order data of the resolvent and of the potential -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-! ### Spectral form of the resolvent -/

private theorem B1_diag_mul {U : Mt n} (h2 : Uᵀ * U = 1) (a b : Fin n → ℝ) :
    (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal (fun i => a i * b i) * Uᵀ := by
  calc (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ)
      = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

private theorem B1_shift {A U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1)
    (hA : A = U * diagonal l * Uᵀ) (k : ℝ) :
    1 + k • A = U * diagonal (fun i => 1 + k * l i) * Uᵀ := by
  have e : diagonal (fun i => 1 + k * l i) = (1 : Mt n) + k • diagonal l := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul, hA]

omit [IsProbabilityMeasure μ] in
private theorem B1_res {s : ℝ} {y : 𝔼 n} {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1)
    (h2 : Uᵀ * U = 1)
    (h0 : ∀ i, 0 ≤ l i) (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) :
    (1 + √s • mF (Sg μ) s y) * (U * diagonal (fun i => uS √s (l i)) * Uᵀ) = 1 := by
  have e : (fun i => (1 + √s * l i) * uS √s (l i)) = fun _ => 1 := by
    ext i
    have h3 : 0 < 1 + √s * l i := by have := mul_nonneg (Real.sqrt_nonneg s) (h0 i); linarith
    rw [uS, mul_one_div_cancel h3.ne']
  rw [B1_shift h1 hA, B1_diag_mul h2, e, diagonal_one, Matrix.mul_one, h1]

omit [IsProbabilityMeasure μ] in
private theorem Rs_spec {s : ℝ} {y : 𝔼 n} {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1)
    (h2 : Uᵀ * U = 1)
    (h0 : ∀ i, 0 ≤ l i) (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) :
    Rs μ s y = U * diagonal (fun i => uS √s (l i)) * Uᵀ :=
  Matrix.inv_eq_right_inv (B1_res h1 h2 h0 hA)

private theorem Rs_mul (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    Rs μ s y * (1 + √s • mF (Sg μ) s y) = 1 ∧ (1 + √s • mF (Sg μ) s y) * Rs μ s y = 1 := by
  obtain ⟨U, l, h1, h2, h0, hA⟩ := spec (Sg_psd hR0 hR s y)
  have h : (1 + √s • mF (Sg μ) s y) * Rs μ s y = 1 := by
    rw [Rs_spec h1 h2 h0 hA]; exact B1_res h1 h2 h0 hA
  exact ⟨mul_eq_one_comm.1 h, h⟩

private theorem Rs_abs (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (i j) :
    |Rs μ s y i j| ≤ 1 := by
  obtain ⟨U, l, h1, h2, h0, hA⟩ := spec (Sg_psd hR0 hR s y)
  have hrow : ∀ i, ∑ c, U i c ^ 2 = 1 := fun i => by
    have h6 : (U * Uᵀ) i i = 1 := by rw [h1]; simp
    rw [Matrix.mul_apply] at h6
    rw [← h6]; exact Finset.sum_congr rfl fun j _ => by rw [transpose_apply]; ring
  have hu : ∀ c, 0 ≤ uS √s (l c) ∧ uS √s (l c) ≤ 1 := fun c => by
    have h3 := mul_nonneg (Real.sqrt_nonneg s) (h0 c)
    exact ⟨by unfold uS; positivity, by unfold uS; rw [div_le_one (by linarith)]; linarith⟩
  have e : Rs μ s y i j = ∑ c, U i c * uS √s (l c) * U j c := by
    rw [Rs_spec h1 h2 h0 hA, Matrix.mul_apply]
    simp [Matrix.mul_diagonal]
  rw [e]
  calc |∑ c, U i c * uS √s (l c) * U j c| ≤ ∑ c, |U i c * uS √s (l c) * U j c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, (U i c ^ 2 + U j c ^ 2) / 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h4 : |U i c * uS √s (l c) * U j c| = uS √s (l c) * (|U i c| * |U j c|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hu c).1]; ring
        have h5 : |U i c| * |U j c| ≤ (U i c ^ 2 + U j c ^ 2) / 2 := by
          nlinarith [sq_nonneg (|U i c| - |U j c|), sq_abs (U i c), sq_abs (U j c)]
        rw [h4]
        exact (mul_le_of_le_one_left (by positivity) (hu c).2).trans h5
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hrow, hrow]; norm_num

/-! ### Joint continuity -/

private theorem B1_contA (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    Continuous fun q : ℝ × (𝔼 n) => mF (Sg μ) q.1 q.2 := by
  have hx := fun i => Bd.coord (μ := μ) hR i
  refine continuous_matrix fun i j => ?_
  have h2 : (fun q : ℝ × (𝔼 n) => mF (Sg μ) q.1 q.2 i j) = fun q =>
      mt μ (fun x : 𝔼 n => x i * x j) q.1 q.2 -
        mt μ (fun x : 𝔼 n => x i) q.1 q.2 * mt μ (fun x : 𝔼 n => x j) q.1 q.2 := by
    ext q; simp only [mF, Sg, cJ_F, cv]
  rw [h2]
  exact (JC_mt hR0 hR ((hx i).mul (hx j))).sub ((JC_mt hR0 hR (hx i)).mul (JC_mt hR0 hR (hx j)))

private theorem B1_contR (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    Continuous fun q : ℝ × (𝔼 n) => Rs μ q.1 q.2 := by
  have h1 : Continuous fun q : ℝ × (𝔼 n) => 1 + √q.1 • mF (Sg μ) q.1 q.2 :=
    continuous_const.add ((Real.continuous_sqrt.comp continuous_fst).smul (B1_contA hR0 hR))
  have hd : ∀ q : ℝ × (𝔼 n), (1 + √q.1 • mF (Sg μ) q.1 q.2).det ≠ 0 := fun q h => by
    have h3 := congrArg det (Rs_mul (μ := μ) hR0 hR q.1 q.2).2
    rw [det_mul, h, zero_mul, det_one] at h3
    exact zero_ne_one h3
  have h2 : (fun q : ℝ × (𝔼 n) => Rs μ q.1 q.2) = fun q =>
      (1 + √q.1 • mF (Sg μ) q.1 q.2).det⁻¹ • (1 + √q.1 • mF (Sg μ) q.1 q.2).adjugate := by
    ext1 q
    rw [Rs, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h2]
  exact (h1.matrix_det.inv₀ hd).smul h1.matrix_adjugate

private theorem Rs_JC (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (i j) : JC fun s y => Rs μ s y i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (B1_contR hR0 hR))

/-! ### Curves of matrices -/

private theorem B1_mul_curve {M N : ℝ → Mt n} {M' N' : Mt n} {τ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) τ)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) τ) (i j) :
    HasDerivAt (fun t => (M t * N t) i j) ((M' * N τ + M τ * N') i j) τ := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul (hN k j)

private theorem B1_inv_curve {M N : ℝ → Mt n} {M' : Mt n} {τ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) τ)
    (hN : ∀ i j, ContinuousAt (fun t => N t i j) τ) (h : ∀ t, N t * M t = 1)
    (h' : ∀ t, M t * N t = 1) (i j) :
    HasDerivAt (fun t => N t i j) ((-(N τ * M' * N τ)) i j) τ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t, slope (fun t => N t i j) τ t =
      -∑ q, (∑ p, N t i p * slope (fun t => M t p q) τ t) * N τ q j := fun t => by
    have h3 : N t - N τ = -(N t * (M t - M τ) * N τ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h, Matrix.one_mul, Matrix.mul_assoc, h', Matrix.mul_one]
      abel
    have h4 := congrFun (congrFun h3 i) j
    rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at h4
    rw [slope_def_field, h4, neg_div, Finset.sum_div]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun q _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [slope_def_field, Matrix.sub_apply]; ring
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  refine Tendsto.congr (fun t => (e t).symm) (Tendsto.neg (tendsto_finsetSum _ fun q _ =>
    (tendsto_finsetSum _ fun p _ => ?_).mul_const _))
  exact ((hN i p).tendsto.mono_left nhdsWithin_le_nhds).mul
    (hasDerivAt_iff_tendsto_slope.1 (hM p q))

/-! ### Growth of matrix-valued functions -/

/-- polynomial growth of all entries -/
private def B1_MG (I : Set ℝ) (F : ℝ → (𝔼 n) → Mt n) : Prop := ∀ i j, PG I fun s y => F s y i j

private theorem B1_MG.mul {I : Set ℝ} {F G : ℝ → (𝔼 n) → Mt n} (hF : B1_MG I F) (hG : B1_MG I G) :
    B1_MG I fun s y => F s y * G s y := fun i j => by
  simp only [Matrix.mul_apply]
  exact PG.sum _ fun k => (hF i k).mul (hG k j)

private theorem B1_MG.add {I : Set ℝ} {F G : ℝ → (𝔼 n) → Mt n} (hF : B1_MG I F) (hG : B1_MG I G) :
    B1_MG I fun s y => F s y + G s y := fun i j => (hF i j).add (hG i j)

private theorem B1_MG.smul {I : Set ℝ} {F : ℝ → (𝔼 n) → Mt n} (hF : B1_MG I F) {k : ℝ → ℝ}
    (hk : PG I fun s (_ : 𝔼 n) => k s) : B1_MG I fun s y => k s • F s y :=
  fun i j => hk.mul (hF i j)

private theorem B1_MG.neg {I : Set ℝ} {F : ℝ → (𝔼 n) → Mt n} (hF : B1_MG I F) :
    B1_MG I fun s y => -F s y := fun i j =>
  ((hF i j).const_mul (-1)).congr fun s _ y => by simp

private theorem B1_MG.sub {I : Set ℝ} {F G : ℝ → (𝔼 n) → Mt n} (hF : B1_MG I F) (hG : B1_MG I G) :
    B1_MG I fun s y => F s y - G s y := fun i j =>
  ((hF.add hG.neg) i j).congr fun s _ y => by simp [sub_eq_add_neg]

private theorem B1_PG_sqrt (I : Set ℝ) : PG I fun s (_ : 𝔼 n) => √s :=
  ⟨fun _ _ => continuous_const, fun _ b _ => ⟨√b, 0, Real.sqrt_nonneg _, fun s hs y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), pow_zero, mul_one]
    exact Real.sqrt_le_sqrt hs.2⟩⟩

private theorem B1_PG_inv : PG (Ioi 0) fun s (_ : 𝔼 n) => 1 / (2 * √s) := by
  refine ⟨fun _ _ => continuous_const, fun a b hab =>
    ⟨1 / (2 * √a), 0, by positivity, fun s hs y => ?_⟩⟩
  have ha : 0 < a := hab ⟨le_rfl, hs.1.trans hs.2⟩
  have h1 := Real.sqrt_pos.2 ha
  rw [abs_of_nonneg (by positivity), pow_zero, mul_one]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.sqrt_le_sqrt hs.1])

private theorem B1_Rs_MG (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (I : Set ℝ) :
    B1_MG I (fun s y => Rs μ s y) := by
  intro i j
  have h1 : Continuous fun q : ℝ × (𝔼 n) => Rs μ q.1 q.2 i j := Rs_JC hR0 hR i j
  have h2 : ∀ s : ℝ, Continuous fun y : 𝔼 n => Rs μ s y i j := fun s => by
    have h3 := h1.comp (Continuous.prodMk_right (Y := 𝔼 n) s)
    simpa only [Function.comp_def] using h3
  exact PG.of_bdd (fun s _ => h2 s) 1 fun s _ y => Rs_abs hR0 hR s y i j

/-! ### The jets of the resolvent -/

private theorem B1_line {f : 𝔼 n} (y : 𝔼 n) : y + (0 : ℝ) • f = y := by simp

private theorem B1_curve (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {σ : ℝ → ℝ} {c : ℝ → 𝔼 n} {σ' : ℝ}
    {c' : 𝔼 n} {τ : ℝ} (hI : 0 < σ τ) (h1 : HasDerivAt σ σ' τ) (h2 : HasDerivAt c c' τ) (i j) :
    HasDerivAt (fun t => Rs μ (σ t) (c t) i j)
      ((-(Rs μ (σ τ) (c τ) * (σ' • ((1 / (2 * √(σ τ))) • mF (Sg μ) (σ τ) (c τ) +
        √(σ τ) • mT (Sg μ) (σ τ) (c τ)) + ∑ k, c' k • (√(σ τ) • mD (Sg μ) k (σ τ) (c τ))) *
        Rs μ (σ τ) (c τ))) i j) τ := by
  refine B1_inv_curve (M := fun t => 1 + √(σ t) • mF (Sg μ) (σ t) (c t))
    (N := fun t => Rs μ (σ t) (c t)) (fun p q => ?_) (fun p q => ?_)
    (fun t => (Rs_mul hR0 hR _ _).1) (fun t => (Rs_mul hR0 hR _ _).2) i j
  · have hs := h1.sqrt hI.ne'
    have hA := (Sg_good (μ := μ) hR0 hR univ p q).d σ c σ' c' τ (mem_univ _) h1 h2
    refine ((hs.mul hA).const_add ((1 : Mt n) p q)).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mF, mT, mD,
      mul_add, Finset.mul_sum]
    have e : ∀ k, √(σ τ) * (c' k * (Sg μ p q).F1 k (σ τ) (c τ)) =
      c' k * (√(σ τ) * (Sg μ p q).F1 k (σ τ) (c τ)) := fun k => by ring
    simp only [e]; ring
  · exact ContinuousAt.comp (f := fun t => (σ t, c t)) (Rs_JC hR0 hR p q).continuousAt
      (h1.continuousAt.prodMk h2.continuousAt)

private theorem B1_dline (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s) (y : 𝔼 n)
    (k : Fin n)
    (i j) : HasDerivAt (fun t : ℝ => Rs μ s (y + t • ee k) i j)
      ((-(√s • (Rs μ s y * mD (Sg μ) k s y * Rs μ s y))) i j) 0 := by
  have h2 : HasDerivAt (fun t : ℝ => y + t • ee k) (ee k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ee k)).const_add y
  have h := B1_curve (μ := μ) hR0 hR (σ := fun _ => s) (σ' := 0) (τ := 0) hs
    (hasDerivAt_const _ _) h2 i j
  refine h.congr_deriv ?_
  have e : ∑ m, (ee k : 𝔼 n) m • (√s • mD (Sg μ) m s y) = √s • mD (Sg μ) k s y := by
    rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
    simp
  rw [B1_line, e, zero_smul, zero_add, Matrix.mul_smul, Matrix.smul_mul]

private theorem BJ_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (i j) : (BJ μ i j).Good (Ioi 0) := by
  have gB : B1_MG (Ioi 0) (Rs μ) := B1_Rs_MG hR0 hR _
  have gA : B1_MG (Ioi 0) (mF (Sg μ)) := fun p q => (Sg_good hR0 hR _ p q).pF
  have gT : B1_MG (Ioi 0) (mT (Sg μ)) := fun p q => (Sg_good hR0 hR _ p q).pt
  have gD : ∀ k, B1_MG (Ioi 0) (mD (Sg μ) k) := fun k p q => (Sg_good hR0 hR _ p q).p1 k
  have gE : ∀ k, B1_MG (Ioi 0) (mDD (Sg μ) k) := fun k p q => (Sg_good hR0 hR _ p q).p2 k
  have gq := B1_PG_sqrt (n := n) (Ioi 0)
  have gq2 : PG (Ioi 0) fun s (_ : 𝔼 n) => 2 * √s ^ 2 :=
    ((gq.mul gq).const_mul 2).congr fun s _ y => by ring
  refine ⟨fun σ c σ' c' τ hI h1 h2 => ?_, fun k s hs y => ?_, gB i j, ?_, fun k => ?_, fun k => ?_⟩
  · refine (B1_curve hR0 hR hI h1 h2 i j).congr_deriv ?_
    have e : ∀ P : Mt n, ∀ Q : Fin n → Mt n, ∀ B : Mt n,
        -(B * (σ' • P + ∑ k, c' k • Q k) * B) =
          σ' • (-(B * P * B)) + ∑ k, c' k • (-(B * Q k * B)) := fun P Q B => by
      simp only [Matrix.mul_add, Matrix.add_mul, neg_add, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_neg, Finset.sum_neg_distrib]
    rw [e]
    simp only [BJ, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · have hB := B1_dline (μ := μ) hR0 hR hs y k
    have hT : ∀ p q, HasDerivAt (fun t : ℝ => mD (Sg μ) k s (y + t • ee k) p q)
        (mDD (Sg μ) k s y p q) 0 := fun p q => (Sg_good hR0 hR univ p q).dd k s (mem_univ _) y
    have h3 := B1_mul_curve (fun p q => B1_mul_curve hB hT p q) hB i j
    have e : ∀ (r : ℝ) (B T S : Mt n),
        -(r • ((-(r • (B * T * B)) * T + B * S) * B + B * T * -(r • (B * T * B)))) =
          (2 * r ^ 2) • (B * T * B * T * B) - r • (B * S * B) := fun r B T S => by
      simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
      module
    refine ((h3.const_mul √s).neg).congr_deriv ?_
    rw [B1_line]
    exact congrFun (congrFun (e √s (Rs μ s y) (mD (Sg μ) k s y) (mDD (Sg μ) k s y)) i) j
  · exact ((gB.mul ((gA.smul B1_PG_inv).add (gT.smul gq))).mul gB).neg i j
  · exact (((gB.mul (gD k)).mul gB).smul gq).neg i j
  · exact ((((((gB.mul (gD k)).mul gB).mul (gD k)).mul gB).smul gq2).sub
      (((gB.mul (gE k)).mul gB).smul gq)) i j

private theorem B1_mmul_good {I : Set ℝ} {M N : MJ n} (hM : ∀ i j, (M i j).Good I)
    (hN : ∀ i j, (N i j).Good I) (i j) : (mmul M N i j).Good I :=
  Jet.Good.sum _ fun k => (hM i k).mul (hN k j)

private theorem PJ_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) : (PJ μ q).Good (Ioi 0) :=
  Jet.Good.sum _ fun i => B1_mmul_good (mpow_good (Sg_good hR0 hR _) 2)
    (mpow_good (B1_mmul_good (Sg_good hR0 hR _) (BJ_good hR0 hR)) q) i i

/-! ### Values of the potential -/

omit [IsProbabilityMeasure μ] in
private theorem B1_PJ_eq (q : ℕ) (s : ℝ) (y : 𝔼 n) :
    (PJ μ q).F s y = (mF (Sg μ) s y ^ 2 * (mF (Sg μ) s y * Rs μ s y) ^ q).trace := by
  have e : mF (BJ μ) s y = Rs μ s y := rfl
  rw [PJ, mtr_F, mF_mul, mF_pow, mF_pow, mF_mul, e]

omit [IsProbabilityMeasure μ] in
private theorem PJ_F (_hR0 : 0 ≤ R) (_hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) {s : ℝ} {y : 𝔼 n} {U : Mt n}
    {l : Fin n → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (h0 : ∀ i, 0 ≤ l i) (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) :
    (PJ μ q).F s y = ∑ c, l c ^ 2 * dS √s (l c) ^ q := by
  have hD : mF (Sg μ) s y * Rs μ s y = U * diagonal (fun i => l i * uS √s (l i)) * Uᵀ := by
    rw [Rs_spec h1 h2 h0 hA, hA, B1_diag_mul h2]
  rw [B1_PJ_eq, tr_pow_mul h2 h1 hA, spec_pow h2 h1 hD]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : Uᵀ * (U * diagonal (fun i => (l i * uS √s (l i)) ^ q) * Uᵀ) * U =
      (Uᵀ * U) * diagonal (fun i => (l i * uS √s (l i)) ^ q) * (Uᵀ * U) := by
    simp only [Matrix.mul_assoc]
  rw [e, h2, Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq, dS, uS, mul_one_div]

/-- the limit at time zero, for an isotropic law -/
private theorem PJ_tend0 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) (hiso : mF (Sg μ) 0 0 = 1) :
    Tendsto (Ev μ (PJ μ q).F) (𝓝[>] 0) (𝓝 n) := by
  have hJ : JC (PJ μ q).F := by
    unfold JC
    simp only [B1_PJ_eq]
    exact (((B1_contA hR0 hR).pow 2).mul
      (((B1_contA hR0 hR).mul (B1_contR hR0 hR)).pow q)).matrix_trace
  have gA : B1_MG univ (mF (Sg μ)) := fun p q => (Sg_good hR0 hR _ p q).pF
  have gone : B1_MG (n := n) univ fun _ _ => 1 := fun p q => PG.const _
  have gpow : ∀ {F : ℝ → (𝔼 n) → Mt n}, B1_MG univ F → ∀ m : ℕ, B1_MG univ fun s y => F s y ^ m :=
    fun {F} hF m => by
      induction m with
      | zero => simpa using gone
      | succ m ih => simp only [pow_succ]; exact ih.mul hF
  have hP : PG univ (PJ μ q).F := by
    have h := (gpow gA 2).mul (gpow (gA.mul (B1_Rs_MG hR0 hR univ)) q)
    refine (PG.sum Finset.univ fun i => h i i).congr fun s _ y => ?_
    rw [B1_PJ_eq]; rfl
  have h := Ev_tend0 hR0 hR hJ hP
  have e : (PJ μ q).F 0 0 = n := by
    have hr : Rs μ 0 0 = 1 := by simp [Rs]
    rw [B1_PJ_eq, hiso, hr]; simp
  rwa [e] at h

end

/-! ### Scalar inequalities for the potential -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

private theorem B3_den {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) : 0 < 1 + k * l := by positivity

private theorem B3_dS_nonneg {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) : 0 ≤ dS k l :=
  div_nonneg hl (B3_den hk hl).le

private theorem B3_uS_nonneg {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) : 0 ≤ uS k l :=
  div_nonneg zero_le_one (B3_den hk hl).le

private theorem B3_dS_deriv {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    HasDerivAt (dS k) (uS k l ^ 2) l := by
  have h := (B3_den hk hl).ne'
  have h1 : HasDerivAt (fun x : ℝ => 1 + k * x) k l := by
    simpa using ((hasDerivAt_id l).const_mul k).const_add 1
  refine ((hasDerivAt_id l).div h1 h).congr_deriv ?_
  simp only [uS, id]
  field_simp
  ring

private theorem B3_uS_deriv {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    HasDerivAt (uS k) (-(k * uS k l ^ 2)) l := by
  have h := (B3_den hk hl).ne'
  have h1 : HasDerivAt (fun x : ℝ => 1 + k * x) k l := by
    simpa using ((hasDerivAt_id l).const_mul k).const_add 1
  refine ((hasDerivAt_const l (1 : ℝ)).div h1 h).congr_deriv ?_
  simp only [uS]
  field_simp
  ring

private theorem B3_dS_eq (k l : ℝ) : dS k l = l * uS k l := by simp only [dS, uS]; ring

private theorem B3_uS_eq {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) : k * dS k l = 1 - uS k l := by
  have h := (B3_den hk hl).ne'
  simp only [dS, uS]
  field_simp
  ring

private theorem gS_mono (q : ℕ) {k : ℝ} (hk : 0 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    gS q k a ≤ gS q k b := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (gS q k)
      (dS k x ^ (q - 1) * uS k x ^ 4 * (q ^ 2 * (q + 1) + 2 * q * (q + 1))) x := by
    intro x hx
    have hD := (B3_dS_deriv hk hx).pow q
    have hu := B3_uS_deriv hk hx
    have hu2 := hu.pow 2
    have h := hD.mul (((hu.const_mul (2 * (q : ℝ))).const_add 2).add
      (hu2.const_mul ((q : ℝ) * (q + 1))))
    refine (h.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_deriv ?_
    · simp [gS]
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have e := B3_uS_eq hk hx
        simp only [Nat.add_sub_cancel, pow_succ (dS k x) m, Pi.pow_apply, Pi.add_apply]
        generalize dS k x ^ m = Q
        generalize uS k x = u at *
        generalize dS k x = d at *
        push_cast
        have e' : u = 1 - k * d := by linarith
        subst e'
        ring
  have hm : MonotoneOn (gS q k) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx0 : 0 ≤ x := interior_subset hx
    rw [(hd x hx0).deriv]
    have := B3_dS_nonneg hk hx0
    have := B3_uS_nonneg hk hx0
    positivity
  exact hm ha (ha.trans hab) hab

/-- first derivative of `λ² (λ / (1 + k λ)) ^ q` -/
private noncomputable def B3_f1 (q : ℕ) (k l : ℝ) : ℝ := 2 * l * dS k l ^ q + q * dS k l ^ (q + 1)

private theorem B3_f1_deriv {q : ℕ} (hq : 2 ≤ q) {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    HasDerivAt (B3_f1 q k) (gS q k l) l := by
  have hD := B3_dS_deriv hk hl
  have h := (((hasDerivAt_id l).const_mul 2).mul (hD.pow q)).add
    ((hD.pow (q + 1)).const_mul (q : ℝ))
  refine (h.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_deriv ?_
  · simp [B3_f1]
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have e := B3_dS_eq k l
    simp only [gS, Nat.add_sub_cancel, pow_succ (dS k l) m, Pi.pow_apply, id]
    generalize dS k l ^ m = Q
    generalize uS k l = u at *
    rw [e]
    push_cast
    ring

private theorem B3_geom (x y w : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j * w * y ^ (m - 1 - j)) * (x - y) = w * (x ^ m - y ^ m) := by
  rw [← (Commute.all x y).geom_sum₂_mul m, ← mul_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem B3_pS_mul (q : ℕ) {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pS q k a b * (a - b) = B3_f1 q k a - B3_f1 q k b := by
  have hd : dS k a - dS k b = (a - b) * (uS k a * uS k b) := by
    have h1 := (B3_den hk ha).ne'
    have h2 := (B3_den hk hb).ne'
    simp only [dS, uS]
    field_simp
    ring
  have hu1 : uS k a * uS k b ≠ 0 := by
    have h1 := B3_den hk ha
    have h2 := B3_den hk hb
    simp only [uS]
    positivity
  have g1 := B3_geom (dS k a) (dS k b) (uS k a * uS k b) q
  have g2 := B3_geom (dS k a) (dS k b) (uS k a * uS k b) (q + 1)
  simp only [Nat.add_sub_cancel] at g2
  rw [hd] at g1 g2
  have g1' : (∑ j ∈ Finset.range q, dS k a ^ j * (uS k a * uS k b) * dS k b ^ (q - 1 - j)) *
      (a - b) = dS k a ^ q - dS k b ^ q := by
    apply mul_left_cancel₀ hu1
    rw [← g1]
    ring
  have g2' : (∑ j ∈ Finset.range (q + 1), dS k a ^ j * (uS k a * uS k b) * dS k b ^ (q - j)) *
      (a - b) = dS k a ^ (q + 1) - dS k b ^ (q + 1) := by
    apply mul_left_cancel₀ hu1
    rw [← g2]
    ring
  simp only [pS, B3_f1]
  linear_combination 2 * a * g1' + q * g2'

private theorem pS_le (q : ℕ) (hq : 2 ≤ q) {k : ℝ} (hk : 0 ≤ k) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    pS q k a b ≤ gS q k (max a b) := by
  have key : ∀ x y, 0 ≤ x → x < y → (B3_f1 q k y - B3_f1 q k x) / (y - x) ≤ gS q k y := by
    intro x y hx hxy
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (B3_f1 q k) (gS q k) hxy
      (fun z hz => (B3_f1_deriv hq hk (hx.trans hz.1)).continuousAt.continuousWithinAt)
      fun z hz => B3_f1_deriv hq hk (hx.trans hz.1.le)
    rw [← he]
    exact gS_mono q hk (hx.trans hc.1.le) hc.2.le
  have hm := B3_pS_mul q hk ha hb
  rcases lt_trichotomy a b with h | h | h
  · rw [max_eq_right h.le]
    refine le_trans (le_of_eq ?_) (key a b ha h)
    rw [eq_div_iff (sub_pos.2 h).ne']
    linarith
  · subst h
    rw [max_self]
    have e := B3_dS_eq k a
    have s1 : ∑ j ∈ Finset.range q, dS k a ^ j * (uS k a * uS k a) * dS k a ^ (q - 1 - j) =
        q * (dS k a ^ (q - 1) * uS k a ^ 2) := by
      rw [Finset.sum_congr rfl (g := fun _ => dS k a ^ (q - 1) * uS k a ^ 2) fun j hj => ?_]
      · simp
      · have hj' := Finset.mem_range.1 hj
        have : dS k a ^ (q - 1) = dS k a ^ j * dS k a ^ (q - 1 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [this]
        ring
    have s2 : ∑ j ∈ Finset.range (q + 1), dS k a ^ j * (uS k a * uS k a) * dS k a ^ (q - j) =
        (q + 1) * (dS k a ^ q * uS k a ^ 2) := by
      rw [Finset.sum_congr rfl (g := fun _ => dS k a ^ q * uS k a ^ 2) fun j hj => ?_]
      · simp
      · have hj' := Finset.mem_range.1 hj
        have : dS k a ^ q = dS k a ^ j * dS k a ^ (q - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [this]
        ring
    apply le_of_eq
    rw [pS, s1, s2, gS]
    have hp : dS k a ^ q = dS k a ^ (q - 1) * (a * uS k a) := by
      rw [← e, ← pow_succ]
      congr 1
      omega
    rw [hp]
    ring
  · rw [max_eq_left h.le]
    refine le_trans (le_of_eq ?_) (key b a hb h)
    rw [eq_div_iff (sub_pos.2 h).ne']
    linarith

private theorem B3_root {s : ℝ} (hs : 0 < s) : ∃ t : ℝ, 0 < t ∧ s = t ^ 4 ∧ √s = t ^ 2 ∧
    s ^ (-(3 / 4) : ℝ) = (t ^ 3)⁻¹ ∧ s ^ (-(1 / 2) : ℝ) = (t ^ 2)⁻¹ := by
  have h0 := hs.le
  have hp : 0 < s ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
  have e4 : s = (s ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  refine ⟨s ^ (1 / 4 : ℝ), hp, e4, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_iff_mul_self_eq h0 (by positivity)]
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_neg h0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_neg h0]
    norm_num

private theorem B3_rate_core {t w u : ℝ} (ht : 0 < t) (hw : 0 ≤ w) (hwt : w * t ^ 2 ≤ 1)
    (hu0 : 0 < u) (hu : u * (1 + t ^ 2 * w ^ 2) = 1) :
    -(24 * (w ^ 2 * u) * t) + 6 * w * t * (2 + 96 * u + 2352 * u ^ 2) ≤ 14700 := by
  have hz : 0 ≤ t * w := by positivity
  have hu1 : u ≤ 1 := by nlinarith [mul_nonneg hu0.le (mul_nonneg hz hz)]
  have hzu : t * w * u ≤ 1 := by nlinarith [mul_nonneg hu0.le (sq_nonneg (t * w - 1))]
  have hzu2 : t * w * u ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hzu hu0.le]
  have h12 : 12 * (t * w) ≤ 12 + 24 * (w ^ 2 * u) * t := by
    rcases le_or_gt (t * w) 1 with h | h
    · have : 0 ≤ 24 * (w ^ 2 * u) * t := by positivity
      linarith
    · have h1 : 1 ≤ t ^ 2 * w ^ 2 := by nlinarith
      have h2 : 1 / 2 ≤ t ^ 2 * w ^ 2 * u := by
        have := mul_le_mul_of_nonneg_left h1 hu0.le
        linarith
      have h3 : t * w * (t ^ 2 * w ^ 2 * u) ≤ w ^ 2 * u * t := by
        have : 0 ≤ w ^ 2 * u * t := by positivity
        nlinarith
      nlinarith
  nlinarith

private theorem B3_sqrt_div {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) : √(l / t ^ 4) = √l / t ^ 2 := by
  rw [Real.sqrt_div hl, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private theorem B3_wt {t w : ℝ} (ht : 0 < t) (h : w ^ 2 ≤ 1 / t ^ 4) : w * t ^ 2 ≤ 1 := by
  rw [le_div_iff₀ (by positivity)] at h
  have : (w * t ^ 2) ^ 2 ≤ 1 := by nlinarith
  nlinarith

private theorem rate {s l : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hl : 0 ≤ l) (hls : l ≤ 1 / s) :
    -((48 : ℕ) / (2 * √s) * l ^ 2 * dS √s l ^ (48 + 1)) + 6 * √(l / s) * l ^ 2 * gS 48 √s l ≤
      14700 * s ^ (-(3 / 4) : ℝ) * (l ^ 2 * dS √s l ^ 48) := by
  obtain ⟨t, ht, e, e2, e3, -⟩ := B3_root hs
  rw [e2, e3]
  subst e
  have ht1 : t ≤ 1 := by
    by_contra! h
    exact absurd hs1 (not_le.2 (one_lt_pow₀ h (by norm_num)))
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ l = w ^ 2 := ⟨√l, Real.sqrt_nonneg _, (Real.sq_sqrt hl).symm⟩
  rw [B3_sqrt_div ht hl, Real.sqrt_sq hw]
  have hwt := B3_wt ht hls
  have hden := B3_den (k := t ^ 2) (by positivity) hl
  have hu0 : 0 < uS (t ^ 2) (w ^ 2) := div_pos one_pos hden
  have hu : uS (t ^ 2) (w ^ 2) * (1 + t ^ 2 * w ^ 2) = 1 := one_div_mul_cancel hden.ne'
  have core := B3_rate_core ht hw hwt hu0 hu
  have hD := B3_dS_nonneg (k := t ^ 2) (by positivity) hl
  simp only [gS, pow_succ (dS (t ^ 2) (w ^ 2)) 48]
  have hX : 0 ≤ (w ^ 2) ^ 2 * dS (t ^ 2) (w ^ 2) ^ 48 := by positivity
  have hDe := B3_dS_eq (t ^ 2) (w ^ 2)
  generalize dS (t ^ 2) (w ^ 2) ^ 48 = Q at *
  rw [hDe]
  generalize uS (t ^ 2) (w ^ 2) = u at *
  have hfin := mul_le_mul_of_nonneg_left core
    (mul_nonneg hX (inv_nonneg.2 (pow_pos ht 3).le))
  have ht0 := ht.ne'
  refine le_trans (le_of_eq ?_) (hfin.trans (le_of_eq ?_))
  · push_cast
    field_simp
    ring
  · ring

private theorem B3_rate2_core {t w D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : 0 ≤ w)
    (hwt : w * t ^ 2 ≤ 1)
    (hD : D * (1 + t ^ 2 * w ^ 2) = w ^ 2) (hD0 : 0 ≤ D) :
    w ^ 5 ≤ 1 + 2 ^ 48 * (w ^ 4 * D ^ 48) := by
  rcases le_or_gt (t * w) 1 with h | h
  · have h1 : w ^ 2 ≤ 2 * D := by
      have hz : 0 ≤ t * w := by positivity
      have h1 : t ^ 2 * w ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hD0]
    have h2 : (w ^ 2) ^ 48 ≤ (2 * D) ^ 48 := pow_le_pow_left₀ (by positivity) h1 48
    have h3 : w ^ 4 * (w ^ 2) ^ 48 ≤ w ^ 4 * (2 * D) ^ 48 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : w ^ 5 ≤ 1 + w ^ 100 := by
      rcases le_or_gt w 1 with h5 | h5
      · have := pow_le_one₀ (n := 5) hw h5
        have := pow_nonneg hw 100
        linarith
      · have := pow_le_pow_right₀ h5.le (show 5 ≤ 100 by norm_num)
        linarith
    rw [mul_pow] at h3
    nlinarith
  · have h1 : 1 ≤ 2 * D * t ^ 2 := by
      have hw2 : 0 < w ^ 2 := by
        have : w ≠ 0 := by
          rintro rfl
          norm_num at h
        positivity
      have hz : 1 ≤ t ^ 2 * w ^ 2 := by nlinarith
      have h2 : w ^ 2 ≤ 2 * D * t ^ 2 * w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hz hD0]
      nlinarith
    have h2 : 1 ≤ 2 * D := by
      have : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
      nlinarith
    have h3 : w ≤ 2 * D := by
      have : w * 1 ≤ w * (2 * D * t ^ 2) := mul_le_mul_of_nonneg_left h1 hw
      nlinarith
    have h4 : w ≤ (2 * D) ^ 48 := h3.trans (le_self_pow₀ h2 (by norm_num))
    have h5 : w ^ 4 * w ≤ w ^ 4 * (2 * D) ^ 48 := mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [mul_pow] at h5
    nlinarith

private theorem rate' : ∃ C : ℝ, 0 < C ∧ ∀ s l : ℝ, 0 < s → s ≤ 1 → 0 ≤ l → l ≤ 1 / s →
    2 * l ^ 2 + 12 * √(l / s) * l ^ 2 ≤ C * s ^ (-(1 / 2) : ℝ) * (1 + l ^ 2 * dS √s l ^ 48) := by
  refine ⟨16 * 2 ^ 48, by positivity, fun s l hs hs1 hl hls => ?_⟩
  obtain ⟨t, ht, e, e2, -, e3⟩ := B3_root hs
  rw [e2, e3]
  subst e
  have ht1 : t ≤ 1 := by
    by_contra! h
    exact absurd hs1 (not_le.2 (one_lt_pow₀ h (by norm_num)))
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ l = w ^ 2 := ⟨√l, Real.sqrt_nonneg _, (Real.sq_sqrt hl).symm⟩
  rw [B3_sqrt_div ht hl, Real.sqrt_sq hw]
  have hwt := B3_wt ht hls
  have hden := B3_den (k := t ^ 2) (by positivity) hl
  have hD : dS (t ^ 2) (w ^ 2) * (1 + t ^ 2 * w ^ 2) = w ^ 2 := div_mul_cancel₀ _ hden.ne'
  have hD0 := B3_dS_nonneg (k := t ^ 2) (by positivity) hl
  have core := B3_rate2_core ht ht1 hw hwt hD hD0
  have hX : 0 ≤ w ^ 4 * dS (t ^ 2) (w ^ 2) ^ 48 := by positivity
  have h4 : w ^ 4 ≤ 1 + w ^ 5 := by
    rcases le_or_gt w 1 with h5 | h5
    · have := pow_le_one₀ (n := 4) hw h5
      have := pow_nonneg hw 5
      linarith
    · have := pow_le_pow_right₀ h5.le (show 4 ≤ 5 by norm_num)
      linarith
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have h6 : t ^ 2 * w ^ 4 ≤ w ^ 4 := mul_le_of_le_one_left (by positivity) ht2
  have h7 : 2 * (t ^ 2 * w ^ 4) + 12 * w ^ 5 ≤
      16 * 2 ^ 48 * (1 + w ^ 4 * dS (t ^ 2) (w ^ 2) ^ 48) := by
    generalize w ^ 4 * dS (t ^ 2) (w ^ 2) ^ 48 = X at *
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (inv_nonneg.2 (pow_pos ht 2).le)
  have ht0 := ht.ne'
  refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_))
  · field_simp
  · ring

private theorem eig_le (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    {y : 𝔼 n}
    {U : Mt n} {l : Fin n → ℝ} (_h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) (c : Fin n) : l c ≤ 1 / s := by
  rw [← quad_col h2 hA c, Sg_quad hR0 hR]
  refine (cov_le hμ hR0 hR hs y _).trans (le_of_eq ?_)
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := congrFun (congrFun h2 c) c
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by simp [pow_two]

end

/-! ### The generator applied to the potential -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- the function of a matrix with eigenvector matrix `U` that has eigenvalues `x` -/
private def B2_dg (U : Mt n) (x : Fin n → ℝ) : Mt n := U * diagonal x * Uᵀ

private theorem B2_dg_mul {U : Mt n} (h2 : Uᵀ * U = 1) (x z : Fin n → ℝ) :
    B2_dg U x * B2_dg U z = B2_dg U fun i => x i * z i := by
  unfold B2_dg
  calc U * diagonal x * Uᵀ * (U * diagonal z * Uᵀ)
      = U * diagonal x * (Uᵀ * U) * diagonal z * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

private theorem B2_dg_pow {U : Mt n} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (x : Fin n → ℝ) (m : ℕ) :
    B2_dg U x ^ m = B2_dg U fun i => x i ^ m := spec_pow h2 h1 rfl m

private theorem B2_tr_one (U : Mt n) (x : Fin n → ℝ) (H : Mt n) :
    (B2_dg U x * H).trace = ∑ c, x c * (Uᵀ * H * U) c c := by
  rw [B2_dg, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [trace, diag_apply, diagonal_mul, Matrix.mul_assoc]

private theorem B2_tr_mid {U : Mt n} (h2 : Uᵀ * U = 1) (x z : Fin n → ℝ) (H : Mt n) :
    (B2_dg U x * H * B2_dg U z).trace = ∑ c, x c * z c * (Uᵀ * H * U) c c := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, B2_dg_mul h2, B2_tr_one]
  exact Finset.sum_congr rfl fun c _ => by ring

private theorem B2_tr_two (U : Mt n) (x z : Fin n → ℝ) {H : Mt n} (hH : Hᵀ = H) :
    (B2_dg U x * H * B2_dg U z * H).trace = ∑ a, ∑ b, x a * z b * (Uᵀ * H * U) a b ^ 2 := by
  have hs : ∀ a b, (Uᵀ * H * U) b a = (Uᵀ * H * U) a b := fun a b => by
    have : (Uᵀ * H * U)ᵀ = Uᵀ * H * U := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]
    rw [← this]; exact congrFun (congrFun this b) a ▸ rfl
  have e : (B2_dg U x * H * B2_dg U z * H).trace =
      ((diagonal x * (Uᵀ * H * U)) * (diagonal z * (Uᵀ * H * U))).trace := by
    unfold B2_dg
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [trace, diag_apply, Matrix.mul_apply (M := diagonal x * (Uᵀ * H * U)), diagonal_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs a b]; ring

/-- the first derivative of the potential, as a function of `A` -/
private def B2_PM (q : ℕ) (A D : Mt n) : Mt n := (2 : ℝ) • (A * D ^ q) + (q : ℝ) • D ^ (q + 1)

private theorem B2_PM_tr {U : Mt n} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (q : ℕ) (a d : Fin n → ℝ)
    (H : Mt n) : (B2_PM q (B2_dg U a) (B2_dg U d) * H).trace =
      ∑ c, (2 * (a c * d c ^ q) + q * d c ^ (q + 1)) * (Uᵀ * H * U) c c := by
  rw [B2_PM, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    B2_dg_pow h1 h2, B2_dg_pow h1 h2, B2_dg_mul h2, B2_tr_one, B2_tr_one, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- a derivation applied to the potential -/
private theorem B2_alg {U : Mt n} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (q : ℕ)
    {A B D : Mt n} {a b : Fin n → ℝ} (hA : A = B2_dg U a) (hB : B = B2_dg U b) (hD : D = A * B)
    (H : Mt n) (κ : ℝ) :
    ((∑ j ∈ Finset.range 2, A ^ j * H * A ^ (2 - 1 - j)) * D ^ q +
      A ^ 2 * ∑ j ∈ Finset.range q, D ^ j * (B * H * B - κ • D ^ 2) * D ^ (q - 1 - j)).trace =
      (B2_PM q A D * H).trace - q * κ * (A ^ 2 * D ^ (q + 1)).trace := by
  have hD' : D = B2_dg U fun i => a i * b i := by rw [hD, hA, hB, B2_dg_mul h2]
  have e1 : ((∑ j ∈ Finset.range 2, A ^ j * H * A ^ (2 - 1 - j)) * D ^ q).trace =
      ∑ c, 2 * (a c * (a c * b c) ^ q) * (Uᵀ * H * U) c c := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Matrix.add_mul, trace_add, Matrix.mul_assoc,
      Matrix.mul_assoc (A ^ 1 * H), hA, hD', B2_dg_pow h1 h2, B2_dg_pow h1 h2, B2_dg_pow h1 h2,
      B2_dg_mul h2, B2_dg_mul h2, B2_tr_mid h2, B2_tr_mid h2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp; ring
  have e2 : ∀ j ∈ Finset.range q,
      (A ^ 2 * (D ^ j * (B * H * B - κ • D ^ 2) * D ^ (q - 1 - j))).trace =
      (∑ c, (a c * b c) ^ (q + 1) * (Uᵀ * H * U) c c) - κ * (A ^ 2 * D ^ (q + 1)).trace := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e3 : A ^ 2 * (D ^ j * (B * H * B - κ • D ^ 2) * D ^ (q - 1 - j)) =
        (A ^ 2 * D ^ j * B) * H * (B * D ^ (q - 1 - j)) - κ • (A ^ 2 * D ^ (q + 1)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, ← pow_add, ← pow_add]
      congr 1
      · simp only [Matrix.mul_assoc]
      · congr 3; omega
    rw [e3, trace_sub, trace_smul, smul_eq_mul]
    congr 1
    rw [hA, hB, hD', B2_dg_pow h1 h2, B2_dg_pow h1 h2, B2_dg_pow h1 h2, B2_dg_mul h2,
      B2_dg_mul h2, B2_dg_mul h2, B2_tr_mid h2]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e4 : (a c * b c) ^ (q + 1) =
        (a c * b c) ^ j * (a c * b c) ^ (q - 1 - j) * (a c * b c) ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [e4]; ring
  rw [trace_add, e1, Finset.mul_sum, trace_sum, Finset.sum_congr rfl e2, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hA, hD', B2_PM_tr h1 h2, mul_sub, Finset.mul_sum,
    ← add_sub_assoc, ← Finset.sum_add_distrib, mul_assoc (q : ℝ) κ]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

private theorem B2_mT_mul (M N : MJ n) (s : ℝ) (y : 𝔼 n) :
    mT (mmul M N) s y = mT M s y * mF N s y + mF M s y * mT N s y := by
  ext i j
  simp [mF, mT, mmul, Jet.sum, Jet.mul, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

private theorem B2_mT_pow (M : MJ n) (q : ℕ) (s : ℝ) (y : 𝔼 n) : mT (mpow M q) s y =
    ∑ j ∈ Finset.range q, mF M s y ^ j * mT M s y * mF M s y ^ (q - 1 - j) := by
  induction q with
  | zero => ext i j; simp [mpow, mT, mone, Jet.const]
  | succ q ih =>
    rw [mpow, B2_mT_mul, ih, mF_pow, Finset.sum_range_succ, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [Matrix.mul_assoc, ← pow_succ]
      congr 2; omega
    · simp

/-- jets of `A (1 + √s A)⁻¹` -/
private noncomputable def B2_DJ (μ : Measure (𝔼 n)) : MJ n := mmul (Sg μ) (BJ μ)

omit [IsProbabilityMeasure μ] in
private theorem B2_mF_BJ (s : ℝ) (y : 𝔼 n) : mF (BJ μ) s y = Rs μ s y := rfl

omit [IsProbabilityMeasure μ] in
private theorem B2_mF_DJ (s : ℝ) (y : 𝔼 n) : mF (B2_DJ μ) s y = mF (Sg μ) s y * Rs μ s y := by
  rw [B2_DJ, mF_mul, B2_mF_BJ]

private theorem B2_res (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    Rs μ s y = 1 - √s • (mF (Sg μ) s y * Rs μ s y) := by
  have h := (Rs_mul hR0 hR s y).2
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h
  exact eq_sub_of_add_eq h

private theorem B2_resX (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) (X : Mt n) :
    Rs μ s y * X = X - √s • (mF (Sg μ) s y * (Rs μ s y * X)) := by
  conv_lhs => rw [B2_res hR0 hR s y]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]

private theorem B2_mD_DJ (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (k : Fin n) (s : ℝ) (y : 𝔼 n) :
    mD (B2_DJ μ) k s y =
      Rs μ s y * mD (Sg μ) k s y * Rs μ s y - (0 : ℝ) • mF (B2_DJ μ) s y ^ 2 := by
  have e : mD (BJ μ) k s y = -(√s • (Rs μ s y * mD (Sg μ) k s y * Rs μ s y)) := rfl
  rw [B2_DJ, mD_mul, B2_mF_BJ, e, zero_smul, sub_zero, Matrix.mul_neg, Matrix.mul_smul,
    Matrix.mul_assoc (Rs μ s y)]
  conv_rhs => rw [B2_resX hR0 hR s y (mD (Sg μ) k s y * Rs μ s y)]
  rw [sub_eq_add_neg]

private theorem B2_mT_DJ (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    mT (B2_DJ μ) s y = Rs μ s y * mT (Sg μ) s y * Rs μ s y -
      (1 / (2 * √s)) • mF (B2_DJ μ) s y ^ 2 := by
  have e : mT (BJ μ) s y = -(Rs μ s y * ((1 / (2 * √s)) • mF (Sg μ) s y + √s • mT (Sg μ) s y) *
      Rs μ s y) := rfl
  rw [B2_mF_DJ, B2_DJ, B2_mT_mul, B2_mF_BJ, e, pow_two, Matrix.mul_assoc (Rs μ s y) (mT _ _ _)]
  conv_rhs => rw [B2_resX hR0 hR s y (mT (Sg μ) s y * Rs μ s y)]
  simp only [Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul]
  abel

private theorem B2_specR (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    ∃ (U : Mt n) (a b : Fin n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      mF (Sg μ) s y = B2_dg U a ∧ Rs μ s y = B2_dg U b := by
  obtain ⟨U, l, h1, h2, h0, hU⟩ := spec (Sg_psd hR0 hR s y)
  exact ⟨U, l, _, h1, h2, hU, Rs_spec h1 h2 h0 hU⟩

private theorem B2_F1 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) (k : Fin n) (s : ℝ)
    (y : 𝔼 n) : (PJ μ q).F1 k s y =
      (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mD (Sg μ) k s y).trace := by
  obtain ⟨U, a, b, h1, h2, hA, hB⟩ := B2_specR (μ := μ) hR0 hR s y
  have h := B2_alg h1 h2 q hA hB rfl (mD (Sg μ) k s y) 0
  rw [PJ, mtr_F1, ← B2_DJ, mD_mul, mD_pow, mD_pow, mF_pow, mF_pow, B2_mD_DJ hR0 hR k s y]
  rw [← B2_mF_DJ] at h
  rw [h]; simp

private theorem B2_Ft (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) (s : ℝ)
    (y : 𝔼 n) : (PJ μ q).Ft s y =
      (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mT (Sg μ) s y).trace -
        q * (1 / (2 * √s)) * (mF (Sg μ) s y ^ 2 * mF (B2_DJ μ) s y ^ (q + 1)).trace := by
  obtain ⟨U, a, b, h1, h2, hA, hB⟩ := B2_specR (μ := μ) hR0 hR s y
  have h := B2_alg h1 h2 q hA hB rfl (mT (Sg μ) s y) (1 / (2 * √s))
  have e : (PJ μ q).Ft s y = (mT (mmul (mpow (Sg μ) 2) (mpow (B2_DJ μ) q)) s y).trace := rfl
  rw [e, B2_mT_mul, B2_mT_pow, B2_mT_pow, mF_pow, mF_pow, B2_mT_DJ hR0 hR s y]
  rw [← B2_mF_DJ] at h
  exact h

/-- the space derivative of the matrix `B2_PM` -/
private noncomputable def B2_dP (q : ℕ) (A B D H : Mt n) : Mt n :=
  (2 : ℝ) • (H * D ^ q + A * ∑ j ∈ Finset.range q, D ^ j * (B * H * B) * D ^ (q - 1 - j)) +
    (q : ℝ) • ∑ j ∈ Finset.range (q + 1), D ^ j * (B * H * B) * D ^ (q - j)

private theorem B2_line {M : MJ n} {I : Set ℝ} (hM : ∀ i j, (M i j).Good I) {s : ℝ} (hs : s ∈ I)
    (y : 𝔼 n) (k i j : Fin n) :
    HasDerivAt (fun t : ℝ => mF M s (y + t • ee k) i j) (mD M k s y i j) 0 :=
  (hM i j).d.line k hs y

private theorem B2_PM_line (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n) (k i j : Fin n) :
    HasDerivAt (fun t : ℝ => B2_PM q (mF (Sg μ) s (y + t • ee k))
      (mF (B2_DJ μ) s (y + t • ee k)) i j)
      (B2_dP q (mF (Sg μ) s y) (Rs μ s y) (mF (B2_DJ μ) s y) (mD (Sg μ) k s y) i j) 0 := by
  have gS := Sg_good (μ := μ) hR0 hR (Ioi 0)
  have gD : ∀ i j, (B2_DJ μ i j).Good (Ioi 0) := fun i j =>
    Jet.Good.sum _ fun k => (gS i k).mul (BJ_good hR0 hR k j)
  have g1 : ∀ i j, (mmul (Sg μ) (mpow (B2_DJ μ) q) i j).Good (Ioi 0) := fun i j =>
    Jet.Good.sum _ fun k => (gS i k).mul (mpow_good gD q k j)
  have d1 := B2_line g1 (mem_Ioi.2 hs) y k i j
  have d2 := B2_line (mpow_good gD (q + 1)) (mem_Ioi.2 hs) y k i j
  have d3 := (d1.const_mul (2 : ℝ)).add (d2.const_mul (q : ℝ))
  simp only [mF_mul, mF_pow, mD_mul, mD_pow, B2_mD_DJ hR0 hR k s y, zero_smul, sub_zero] at d3
  exact d3

private theorem B2_tr_line {P T : ℝ → Mt n} {P' T' : Mt n}
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (P' i j) 0)
    (hT : ∀ i j, HasDerivAt (fun t => T t i j) (T' i j) 0) :
    HasDerivAt (fun t => (P t * T t).trace) ((P' * T 0).trace + (P 0 * T').trace) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hP i j).fun_mul (hT j i)
  convert h using 1
  · simp only [trace, diag_apply, Matrix.mul_apply]
  · simp only [trace, diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private theorem B2_F2 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) (k : Fin n) {s : ℝ}
    (hs : 0 < s) (y : 𝔼 n) : (PJ μ q).F2 k s y =
      (B2_dP q (mF (Sg μ) s y) (Rs μ s y) (mF (B2_DJ μ) s y) (mD (Sg μ) k s y) *
        mD (Sg μ) k s y).trace +
      (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mDD (Sg μ) k s y).trace := by
  have d1 := (PJ_good (μ := μ) hR0 hR q).dd k s (mem_Ioi.2 hs) y
  have d2 := B2_tr_line (fun i j => B2_PM_line (μ := μ) hR0 hR q hs y k i j)
    (T' := mDD (Sg μ) k s y) (T := fun t => mD (Sg μ) k s (y + t • ee k))
    fun i j => (Sg_good (μ := μ) hR0 hR (Ioi 0) i j).dd k s (mem_Ioi.2 hs) y
  simp only [B2_F1 hR0 hR q] at d1
  have := d1.unique d2
  simpa using this

private theorem B2_dP_tr {U : Mt n} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1) (q : ℕ) {κ : ℝ}
    {l : Fin n → ℝ}
    {A B D H : Mt n} (hA : A = B2_dg U l) (hB : B = B2_dg U fun i => uS κ (l i))
    (hD : D = B2_dg U fun i => dS κ (l i)) (hH : Hᵀ = H) :
    (B2_dP q A B D H * H).trace = ∑ a, ∑ b, pS q κ (l a) (l b) * (Uᵀ * H * U) a b ^ 2 := by
  have e1 : (H * D ^ q * H).trace = ∑ a, ∑ b, dS κ (l b) ^ q * (Uᵀ * H * U) a b ^ 2 := by
    have := B2_tr_two U (fun _ => 1) (fun i => dS κ (l i) ^ q) hH
    have e : B2_dg U (fun _ => (1 : ℝ)) = 1 := by
      rw [B2_dg, diagonal_one, Matrix.mul_one, h1]
    rw [e, Matrix.one_mul] at this
    rw [hD, B2_dg_pow h1 h2, this]; simp
  have e2 : ∀ (X Y : Fin n → ℝ), (B2_dg U X * (B * H * B) * B2_dg U Y * H).trace =
      ∑ a, ∑ b, X a * (uS κ (l a) * uS κ (l b)) * Y b * (Uᵀ * H * U) a b ^ 2 := fun X Y => by
    have e : B2_dg U X * (B * H * B) * B2_dg U Y * H =
        (B2_dg U X * B) * H * (B * B2_dg U Y) * H := by simp only [Matrix.mul_assoc]
    rw [e, hB, B2_dg_mul h2, B2_dg_mul h2, B2_tr_two U _ _ hH]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e3 : (A * (∑ j ∈ Finset.range q, D ^ j * (B * H * B) * D ^ (q - 1 - j)) * H).trace =
      ∑ a, ∑ b, l a * (∑ j ∈ Finset.range q, dS κ (l a) ^ j * (uS κ (l a) * uS κ (l b)) *
        dS κ (l b) ^ (q - 1 - j)) * (Uᵀ * H * U) a b ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, trace_sum]
    have : ∀ j ∈ Finset.range q, (A * (D ^ j * (B * H * B) * D ^ (q - 1 - j)) * H).trace =
        ∑ a, ∑ b, l a * (dS κ (l a) ^ j * (uS κ (l a) * uS κ (l b)) *
          dS κ (l b) ^ (q - 1 - j)) * (Uᵀ * H * U) a b ^ 2 := fun j _ => by
      rw [hA, hD, B2_dg_pow h1 h2, B2_dg_pow h1 h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        B2_dg_mul h2, e2]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have e4 : ((∑ j ∈ Finset.range (q + 1), D ^ j * (B * H * B) * D ^ (q - j)) * H).trace =
      ∑ a, ∑ b, (∑ j ∈ Finset.range (q + 1), dS κ (l a) ^ j * (uS κ (l a) * uS κ (l b)) *
        dS κ (l b) ^ (q - j)) * (Uᵀ * H * U) a b ^ 2 := by
    rw [Finset.sum_mul, trace_sum]
    have : ∀ j ∈ Finset.range (q + 1), (D ^ j * (B * H * B) * D ^ (q - j) * H).trace =
        ∑ a, ∑ b, (dS κ (l a) ^ j * (uS κ (l a) * uS κ (l b)) *
          dS κ (l b) ^ (q - j)) * (Uᵀ * H * U) a b ^ 2 := fun j _ => by
      rw [hD, B2_dg_pow h1 h2, B2_dg_pow h1 h2, e2]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [B2_dP, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul,
    Matrix.add_mul, trace_add, e1, e3, e4, smul_eq_mul, smul_eq_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [pS]; ring

/-- the generator of the potential in matrix form -/
private theorem B2_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (q : ℕ) {s : ℝ} (hs : 0 < s)
    (y : 𝔼 n) : (PJ μ q).L (bt μ) s y =
      (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mL (bt μ) (Sg μ) s y).trace -
        q * (1 / (2 * √s)) * (mF (Sg μ) s y ^ 2 * mF (B2_DJ μ) s y ^ (q + 1)).trace +
      1 / 2 * ∑ k, (B2_dP q (mF (Sg μ) s y) (Rs μ s y) (mF (B2_DJ μ) s y) (mD (Sg μ) k s y) *
        mD (Sg μ) k s y).trace := by
  have e : mL (bt μ) (Sg μ) s y = mT (Sg μ) s y + (1 / 2 : ℝ) • ∑ k, mDD (Sg μ) k s y +
      ∑ k, bt μ k s y • mD (Sg μ) k s y := by
    ext i j
    simp only [mL, Jet.L, mT, mDD, mD, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
  rw [Jet.L, B2_Ft hR0 hR q]
  simp only [B2_F1 hR0 hR q, B2_F2 hR0 hR q _ hs, e, trace_add, Matrix.mul_smul, trace_smul,
    Matrix.mul_sum, trace_sum, smul_eq_mul, Finset.sum_add_distrib, mul_add]
  ring

private theorem PJ_L_le (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {q : ℕ} (hq : 2 ≤ q)
    {s : ℝ}
    (hs : 0 < s) (y : 𝔼 n) {U : Mt n} {l : Fin n → ℝ} (h1 : U * Uᵀ = 1) (h2 : Uᵀ * U = 1)
    (h0 : ∀ i, 0 ≤ l i) (hA : mF (Sg μ) s y = U * diagonal l * Uᵀ) :
    (PJ μ q).L (bt μ) s y ≤ ∑ c, (-(q / (2 * √s) * l c ^ 2 * dS √s (l c) ^ (q + 1)) +
      6 * √(l c / s) * l c ^ 2 * gS q √s (l c)) := by
  have hB : Rs μ s y = B2_dg U fun i => uS √s (l i) := Rs_spec h1 h2 h0 hA
  have hA' : mF (Sg μ) s y = B2_dg U l := hA
  have hD : mF (B2_DJ μ) s y = B2_dg U fun i => dS √s (l i) := by
    rw [B2_mF_DJ, hB, hA', B2_dg_mul h2]
    congr 1; ext i; rw [uS, dS, mul_one_div]
  have hk : 0 ≤ √s := Real.sqrt_nonneg s
  have hd : ∀ i, 0 ≤ dS √s (l i) := fun i =>
    div_nonneg (h0 i) (by have := mul_nonneg hk (h0 i); linarith)
  have hg0 : ∀ x, 0 ≤ x → 0 ≤ gS q √s x := fun x hx => by
    have h3 : 0 ≤ 1 + √s * x := by have := mul_nonneg hk hx; linarith
    have h4 : 0 ≤ dS √s x := div_nonneg hx h3
    have h5 : 0 ≤ uS √s x := div_nonneg zero_le_one h3
    rw [gS]; positivity
  have t1 : (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mL (bt μ) (Sg μ) s y).trace ≤ 0 := by
    have e : (B2_PM q (mF (Sg μ) s y) (mF (B2_DJ μ) s y) * mF (Sg μ) s y ^ 2).trace =
        ∑ c, (2 * (l c * dS √s (l c) ^ q) + q * dS √s (l c) ^ (q + 1)) * l c ^ 2 := by
      rw [hA', hD, B2_PM_tr h1 h2]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      have := tr_pow_mul (T := 1) h2 h1 hA 2
      have e5 : Uᵀ * B2_dg U l ^ 2 * U = diagonal fun i => l i ^ 2 := by
        rw [B2_dg_pow h1 h2, B2_dg]
        calc Uᵀ * (U * diagonal (fun i => l i ^ 2) * Uᵀ) * U
            = (Uᵀ * U) * diagonal (fun i => l i ^ 2) * (Uᵀ * U) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      rw [e5, diagonal_apply_eq]
    rw [Sg_L hR0 hR, Matrix.mul_neg, trace_neg, e, neg_nonpos]
    refine Finset.sum_nonneg fun c _ => ?_
    have := h0 c
    have := hd c
    positivity
  have t2 : (mF (Sg μ) s y ^ 2 * mF (B2_DJ μ) s y ^ (q + 1)).trace =
      ∑ c, l c ^ 2 * dS √s (l c) ^ (q + 1) := by
    have h := B2_tr_one U (fun c => l c ^ 2 * dS √s (l c) ^ (q + 1)) 1
    rw [Matrix.mul_one, Matrix.mul_one, h2] at h
    rw [hA', hD, B2_dg_pow h1 h2, B2_dg_pow h1 h2, B2_dg_mul h2, h]
    simp
  have t3 : ∑ k, (B2_dP q (mF (Sg μ) s y) (Rs μ s y) (mF (B2_DJ μ) s y) (mD (Sg μ) k s y) *
      mD (Sg μ) k s y).trace ≤ ∑ c, 12 * √(l c / s) * l c ^ 2 * gS q √s (l c) := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      (T3_total hμ hR0 hR hs y h1 h2 h0 hA hg0 fun a b ha hab => gS_mono q hk ha hab)
    rw [B2_dP_tr h1 h2 q hA' hB hD (Sg_D_symm hR0 hR k s y)]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (pS_le q hq hk (h0 a) (h0 b)) (sq_nonneg _)
  rw [B2_L hR0 hR q hs y, t2]
  have e6 : ∑ c, (-(q / (2 * √s) * l c ^ 2 * dS √s (l c) ^ (q + 1)) +
      6 * √(l c / s) * l c ^ 2 * gS q √s (l c)) =
      -(q * (1 / (2 * √s)) * ∑ c, l c ^ 2 * dS √s (l c) ^ (q + 1)) +
        1 / 2 * ∑ c, 12 * √(l c / s) * l c ^ 2 * gS q √s (l c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e6]
  linarith

end

/-! ### The potential stays bounded up to time one -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- the drift of the potential is a small multiple of the potential -/
private theorem B3_L_le (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (y : 𝔼 n) :
    (PJ μ 48).L (bt μ) s y ≤ 14700 * s ^ (-(3 / 4) : ℝ) * (PJ μ 48).F s y := by
  obtain ⟨U, l, h1, h2, h0, hA⟩ := spec (Sg_psd hR0 hR s y)
  refine (PJ_L_le hμ hR0 hR (by norm_num) hs.1 y h1 h2 h0 hA).trans ?_
  rw [PJ_F hR0 hR 48 h1 h2 h0 hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ =>
    rate hs.1 hs.2 (h0 c) (eig_le hμ hR0 hR hs.1 h1 h2 hA c)

private theorem potential (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hiso : mF (Sg μ) 0 0 = 1)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : Ev μ (PJ μ 48).F s ≤ Real.exp 58800 * n := by
  have hgood := PJ_good (μ := μ) hR0 hR 48
  have hb : ∀ i, PG univ (bt μ i) := fun i => mt_PG hR0 hR (Bd.coord hR i) _
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => Real.exp (-(58800 * s ^ (1 / 4 : ℝ))))
      (Real.exp (-(58800 * t ^ (1 / 4 : ℝ))) * -(14700 * t ^ (-(3 / 4) : ℝ))) t := by
    intro t ht
    have h1 := (((Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl ht.ne')).const_mul
      (58800 : ℝ)).fun_neg).exp
    refine h1.congr_deriv ?_
    rw [show (1 / 4 - 1 : ℝ) = -(3 / 4) by norm_num]
    ring
  have key := antitone_lim
    (F := fun s => Ev μ (PJ μ 48).F s * Real.exp (-(58800 * s ^ (1 / 4 : ℝ))))
    (F' := fun s => Ev μ ((PJ μ 48).L (bt μ)) s * Real.exp (-(58800 * s ^ (1 / 4 : ℝ))) +
      Ev μ (PJ μ 48).F s * (Real.exp (-(58800 * s ^ (1 / 4 : ℝ))) *
        -(14700 * s ^ (-(3 / 4) : ℝ)))) (s1 := 1) (c := (n : ℝ))
    (fun t ht => (Ev_deriv hR0 hR hb hgood ht.1).mul (hd t ht.1)) (fun t ht => ?_) ?_ hs
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at key
    refine key.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg n)
    have := Real.rpow_le_one hs.1.le hs.2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  · have h1 : Ev μ ((PJ μ 48).L (bt μ)) t ≤ 14700 * t ^ (-(3 / 4) : ℝ) * Ev μ (PJ μ 48).F t := by
      have h2 : 14700 * t ^ (-(3 / 4) : ℝ) * Ev μ (PJ μ 48).F t =
          Ev μ (fun r y => 14700 * t ^ (-(3 / 4) : ℝ) * (PJ μ 48).F r y) t := by
        rw [Ev, Ev, integral_const_mul]
      rw [h2]
      exact Ev_mono hR0 hR (hgood.pL _ fun i => (hb i).mono (subset_univ _))
        (hgood.pF.const_mul _) (mem_Ioi.2 ht.1) ht.1.le fun y => B3_L_le hμ hR0 hR ht y
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(58800 * t ^ (1 / 4 : ℝ)))).le
    linarith
  · have h1 : Tendsto (fun s : ℝ => Real.exp (-(58800 * s ^ (1 / 4 : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun s : ℝ => Real.exp (-(58800 * s ^ (1 / 4 : ℝ))) := by
        have := Real.continuous_rpow_const (q := (1 / 4 : ℝ)) (by norm_num)
        fun_prop
      have h2 := hc.tendsto 0
      simp only [Real.zero_rpow (show (1 / 4 : ℝ) ≠ 0 by norm_num), mul_zero, neg_zero,
        Real.exp_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    simpa using (PJ_tend0 hR0 hR 48 hiso).mul h1

end

/-! ### The dual inequality for the coordinate functions -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- the variance of a function under a tilt as a second moment -/
private theorem C_var (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Bd μ φ) (s : ℝ)
    (y : 𝔼 n) : mt μ (fun x => (φ x - mt μ φ s y) ^ 2) s y =
      mt μ (fun x => φ x ^ 2) s y - mt μ φ s y ^ 2 := by
  have e : (fun x => (φ x - mt μ φ s y) ^ 2) = fun x =>
      φ x ^ 2 + ((-2 * mt μ φ s y) * φ x + mt μ φ s y ^ 2) := by ext x; ring
  rw [e, mt_add hR0 hR hφ.sq (((Bd.const _).mul hφ).add (Bd.const _)),
    mt_add hR0 hR ((Bd.const _).mul hφ) (Bd.const _), mt_smul, mt_const hR0 hR]
  ring

/-- the shift of the mean is controlled by the variance -/
private theorem C_dv_var (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ}
    (hφ : Bd μ φ) {s : ℝ} (hs : 0 < s) (y : 𝔼 n) :
    ∑ k, cv μ φ (fun x => x k) s y ^ 2 ≤
      1 / s * (mt μ (fun x => φ x ^ 2) s y - mt μ φ s y ^ 2) := by
  rw [← dv_norm_sq, ← C_var hR0 hR hφ]
  set θ := dv μ φ s y with hθ
  set m := mt μ φ s y with hm
  have hc := Bd.clin (μ := μ) hR s y θ
  have h1 : cv μ φ (lin θ) s y = ‖θ‖ ^ 2 := by
    rw [← dv_inner hR0 hR hφ, ← hθ, real_inner_self_eq_norm_sq]
  have h2 : mt μ (fun x => (φ x - m) * clin μ s y θ x) s y = ‖θ‖ ^ 2 := by
    have e : (fun x => (φ x - m) * clin μ s y θ x) =
        fun x => φ x * clin μ s y θ x - m * clin μ s y θ x := by ext x; ring
    have h3 := mt_mul_clin (μ := μ) hR0 hR (Bd.const 1) s y θ
    have h4 : cv μ (fun _ => 1) (lin θ) s y = 0 := by
      simp only [cv, one_mul, mt_one hR0 hR]; ring
    simp only [one_mul] at h3
    rw [e, mt_sub hR0 hR (hφ.mul hc) ((Bd.const _).mul hc), mt_mul_clin hR0 hR hφ, mt_smul, h3, h4,
      h1]
    ring
  have h5 := mt_cs hR0 hR (hφ.sub (Bd.const (μ := μ) m)) hc s y
  have h6 : mt μ (fun x => clin μ s y θ x ^ 2) s y ≤ ‖θ‖ ^ 2 / s := by
    simp only [pow_two (clin μ s y θ _)]
    rw [mt_clin_mul hR0 hR]; exact cov_le hμ hR0 hR hs y θ
  have h7 := mt_nonneg (μ := μ) (φ := fun x => (φ x - m) ^ 2) hR0 hR (fun x => sq_nonneg _) s y
  rw [h2] at h5
  have h8 := h5.trans (mul_le_mul_of_nonneg_left h6 h7)
  rcases (sq_nonneg ‖θ‖).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc ‖θ‖ ^ 2 * ‖θ‖ ^ 2 = (‖θ‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := h8
      _ = _ := by ring

omit [IsProbabilityMeasure μ] in
private theorem C_bd (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ} (hφ : Continuous φ) {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hb : ∀ x, |φ x| ≤ C * (1 + ‖x‖) ^ k) : Bd μ φ := by
  refine ⟨hφ.measurable, C * (1 + R) ^ k, ?_⟩
  filter_upwards [hR] with x hx
  exact (hb x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) k) hC)

/-- squared derivatives of a conditional mean -/
private theorem C_dv_grad (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : (𝔼 n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hb : ∀ x, |φ x| ≤ C * (1 + ‖x‖) ^ k)
    (hb' : ∀ i x, |D i φ x| ≤ C * (1 + ‖x‖) ^ k) {s : ℝ} (hs : 0 < s) (y : 𝔼 n) :
    ∑ j, cv μ φ (fun x => x j) s y ^ 2 ≤
      1 / s ^ 2 * ∑ j, mt μ (fun x => D j φ x ^ 2) s y := by
  have h1 := C_dv_var hμ hR0 hR (C_bd hR hφ.continuous hC hb) hs y
  have h2 := PQ hμ hR0 hR hs y (α := 1 / s) (by positivity)
    (fun θ => (cov_le hμ hR0 hR hs y θ).trans (le_of_eq (by ring))) hφ hC hb hb'
  have h3 : √(1 / s / s) = 1 / s := by
    rw [show 1 / s / s = (1 / s) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [h3] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  ring

/-! ### The distance of the covariance from the identity -/

/-- jet of `Tr (A - 1)²` -/
private noncomputable def C_VJ (μ : Measure (𝔼 n)) : Jet n :=
  (mtr (mmul (Sg μ) (Sg μ))).add (((Jet.const (-2)).mul (mtr (Sg μ))).add (Jet.const n))

private theorem C_mul_good {I : Set ℝ} {M N : MJ n} (hM : ∀ i j, (M i j).Good I)
    (hN : ∀ i j, (N i j).Good I) (i j) : (mmul M N i j).Good I :=
  Jet.Good.sum _ fun k => (hM i k).mul (hN k j)

private theorem C_VJ_good (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (I : Set ℝ) : (C_VJ μ).Good I :=
  (Jet.Good.sum _ fun i => C_mul_good (Sg_good hR0 hR I) (Sg_good hR0 hR I) i i).add
    (((Jet.Good.const _).mul (Jet.Good.sum _ fun i => Sg_good hR0 hR I i i)).add
      (Jet.Good.const _))

omit [IsProbabilityMeasure μ] in
omit [IsProbabilityMeasure μ] in
private theorem C_VJ_F' (s : ℝ) (y : 𝔼 n) : (C_VJ μ).F s y =
    (mF (Sg μ) s y * mF (Sg μ) s y).trace - 2 * (mF (Sg μ) s y).trace + n := by
  have : (C_VJ μ).F s y = (mF (mmul (Sg μ) (Sg μ)) s y).trace +
      (-2 * (mF (Sg μ) s y).trace + n) := rfl
  rw [this, mF_mul]; ring

omit [IsProbabilityMeasure μ] in
private theorem C_VJ_F (s : ℝ) (y : 𝔼 n) : (C_VJ μ).F s y =
    ∑ i, ∑ k, (mF (Sg μ) s y i k - if i = k then 1 else 0) ^ 2 := by
  have hs : ∀ i k, mF (Sg μ) s y k i = mF (Sg μ) s y i k := fun i k =>
    congrFun (congrFun (Sg_symm (μ := μ) s y) i) k
  rw [C_VJ_F']
  simp only [trace, diag_apply, Matrix.mul_apply, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_pow, one_pow,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  simp only [hs, ← pow_two]
  simp

private theorem C_VJ_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (s : ℝ) (y : 𝔼 n) :
    (C_VJ μ).L (bt μ) s y ≤ 2 * (mF (Sg μ) s y ^ 2).trace +
      ∑ k, (mD (Sg μ) k s y * mD (Sg μ) k s y).trace := by
  have h1 := tr_pow_nonneg (Sg_psd (μ := μ) hR0 hR s y) 3
  have h2 : Jet.Γ (Jet.const (-2)) (mtr (Sg μ)) s y = 0 := by simp [Jet.Γ, Jet.const]
  have h3 : (C_VJ μ).L (bt μ) s y = -(mF (Sg μ) s y ^ 3).trace - (mF (Sg μ) s y ^ 3).trace +
      ∑ k, (mD (Sg μ) k s y * mD (Sg μ) k s y).trace + 2 * (mF (Sg μ) s y ^ 2).trace := by
    rw [C_VJ, Jet.L_add, Jet.L_add, Jet.L_mul, Jet.L_const, Jet.L_const, h2, mtr_L, mtr_L, mL_mul,
      Sg_L hR0 hR]
    simp only [Jet.const, trace_add, trace_neg, trace_sum, Matrix.neg_mul, Matrix.mul_neg,
      ← pow_succ, ← pow_succ']
    ring
  rw [h3]; linarith

private theorem C_VJ_L_le (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) {C : ℝ} (hC : ∀ s l : ℝ, 0 < s → s ≤ 1 → 0 ≤ l → l ≤ 1 / s →
      2 * l ^ 2 + 12 * √(l / s) * l ^ 2 ≤ C * s ^ (-(1 / 2) : ℝ) * (1 + l ^ 2 * dS √s l ^ 48))
    (y : 𝔼 n) :
    (C_VJ μ).L (bt μ) s y ≤ C * s ^ (-(1 / 2) : ℝ) * (n + (PJ μ 48).F s y) := by
  obtain ⟨U, l, h1, h2, h0, hA⟩ := spec (Sg_psd (μ := μ) hR0 hR s y)
  have h3 := T3_total hμ hR0 hR hs y h1 h2 h0 hA (g := fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ _ _ => le_rfl)
  have h4 : ∀ k, (mD (Sg μ) k s y * mD (Sg μ) k s y).trace =
      ∑ a, ∑ b, 1 * (Uᵀ * mD (Sg μ) k s y * U) a b ^ 2 := by
    intro k
    set T := mD (Sg μ) k s y with hT
    have hsy : ∀ a b, (Uᵀ * T * U) b a = (Uᵀ * T * U) a b := by
      intro a b
      have : (Uᵀ * T * U)ᵀ = Uᵀ * T * U := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hT, Sg_D_symm hR0 hR,
          Matrix.mul_assoc]
      exact congrFun (congrFun this a) b
    have h5 : (T * T).trace = ((Uᵀ * T * U) * (Uᵀ * T * U)).trace := by
      have : (Uᵀ * T * U) * (Uᵀ * T * U) = Uᵀ * (T * T * U) := by
        calc _ = Uᵀ * T * (U * Uᵀ) * T * U := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, trace_mul_comm Uᵀ, Matrix.mul_assoc (T * T) U, h1, Matrix.mul_one]
    rw [h5]
    simp only [trace, diag_apply, Matrix.mul_apply, one_mul, pow_two] at hsy ⊢
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsy a b]
  refine (C_VJ_L hR0 hR s y).trans ?_
  rw [Finset.sum_congr rfl fun k _ => h4 k, tr_pow h2 h1 hA, PJ_F hR0 hR 48 h1 h2 h0 hA]
  refine (add_le_add_right h3 _).trans ?_
  have h6 : (n : ℝ) = ∑ _c : Fin n, (1 : ℝ) := by simp
  rw [h6, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have h7 := hC s (l c) hs hs1 (h0 c) (eig_le hμ hR0 hR hs h1 h2 hA c)
  simpa using h7

private theorem C_Sg_zero (hx : ∀ i, ∫ x, x i ∂μ = 0)
    (hxx : ∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) : mF (Sg μ) 0 0 = 1 := by
  ext i j
  simp only [mF, Sg, cJ_F, cv, mt_zero, hx, hxx, Matrix.one_apply]
  ring

private theorem C_V (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hiso : mF (Sg μ) 0 0 = 1)
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ s l : ℝ, 0 < s → s ≤ 1 → 0 ≤ l → l ≤ 1 / s →
      2 * l ^ 2 + 12 * √(l / s) * l ^ 2 ≤ C * s ^ (-(1 / 2) : ℝ) * (1 + l ^ 2 * dS √s l ^ 48))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Ev μ (C_VJ μ).F s ≤ 2 * (C * (1 + Real.exp 58800) * n) * √s := by
  set c := C * (1 + Real.exp 58800) * n with hc
  have hb : ∀ i, PG univ (bt μ i) := fun i => mt_PG hR0 hR (Bd.coord hR i) _
  have hgood := C_VJ_good (μ := μ) hR0 hR (Ioi 0)
  have hjc : JC (C_VJ μ).F := by
    have hx := fun i => Bd.coord (μ := μ) hR i
    have h1 : ∀ i k, Continuous fun q : ℝ × (𝔼 n) => mF (Sg μ) q.1 q.2 i k := by
      intro i k
      simp only [mF, Sg, cJ_F, cv]
      exact (JC_mt hR0 hR ((hx i).mul (hx k))).sub
        ((JC_mt hR0 hR (hx i)).mul (JC_mt hR0 hR (hx k)))
    unfold JC
    simp only [C_VJ_F]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      ((h1 i k).sub continuous_const).pow 2
  have hF0 : (C_VJ μ).F 0 0 = 0 := by
    rw [C_VJ_F, hiso]
    simp [Matrix.one_apply]
  have key := antitone_lim (F := fun s => Ev μ (C_VJ μ).F s - 2 * c * √s)
    (F' := fun s => Ev μ ((C_VJ μ).L (bt μ)) s - 2 * c * (1 / (2 * √s))) (s1 := 1) (c := 0)
    (fun t ht => ?_) (fun t ht => ?_) ?_ hs
  · linarith
  · exact (Ev_deriv hR0 hR hb hgood ht.1).sub
      ((Real.hasDerivAt_sqrt ht.1.ne').const_mul (2 * c))
  · have ht0 : t ∈ Ioi (0 : ℝ) := ht.1
    have h1 : t ^ (-(1 / 2) : ℝ) = 1 / √t := by
      rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, one_div]
    have hst : 0 < √t := Real.sqrt_pos.2 ht.1
    have hP := (PJ_good (μ := μ) hR0 hR 48).pF
    have h2 : Ev μ ((C_VJ μ).L (bt μ)) t ≤ Ev μ (fun r y => C * (1 / √t) *
        ((n : ℝ) + (PJ μ 48).F r y)) t :=
      Ev_mono hR0 hR (hgood.pL _ fun i => (hb i).mono (subset_univ _))
        (((PG.const _).add hP).const_mul _) ht0 ht.1.le fun y => by
          rw [← h1]; exact C_VJ_L_le hμ hR0 hR ht.1 ht.2 hC y
    rw [Ev_const_mul, Ev_add hR0 hR (PG.const _) hP ht0 ht.1.le] at h2
    have h3 : Ev μ (fun _ _ => (n : ℝ)) t = n := by simp [Ev]
    have h4 := potential hμ hR0 hR hiso ht
    rw [h3] at h2
    have h5 : C * (1 / √t) * (n + Ev μ (PJ μ 48).F t) ≤
        C * (1 / √t) * (n + Real.exp 58800 * n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : C * (1 / √t) * (n + Real.exp 58800 * n) = 2 * c * (1 / (2 * √t)) := by
      rw [hc]; field_simp
    linarith
  · have h1 := Ev_tend0 hR0 hR hjc (C_VJ_good (μ := μ) hR0 hR univ).pF
    have h2 : Tendsto (fun s : ℝ => 2 * c * √s) (𝓝[>] 0) (𝓝 (2 * c * √0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    rw [hF0] at h1
    simpa using h1.sub h2

/-! ### The pairing -/

/-- jet of `∑ i, Cov (φ i, x i)` -/
private noncomputable def C_HJ (μ : Measure (𝔼 n)) (φ : Fin n → (𝔼 n) → ℝ) : Jet n :=
  Jet.sum Finset.univ fun i => cJ μ (φ i) fun x => x i

omit [IsProbabilityMeasure μ] in
private theorem C_HJ_F (φ : Fin n → (𝔼 n) → ℝ) (s : ℝ) (y : 𝔼 n) :
    (C_HJ μ φ).F s y = ∑ i, cv μ (φ i) (fun x => x i) s y := by
  have h : (C_HJ μ φ).F s y = ∑ i, (cJ μ (φ i) fun x => x i).F s y := rfl
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => cJ_F _ _ _ _

private theorem C_HJ_L (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : Fin n → (𝔼 n) → ℝ}
    (hφ : ∀ i, Bd μ (φ i)) (s : ℝ) (y : 𝔼 n) : (C_HJ μ φ).L (bt μ) s y =
      -∑ i, ∑ k, cv μ (φ i) (fun x => x k) s y * mF (Sg μ) s y i k := by
  rw [C_HJ, Jet.L_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cJ_L hR0 hR (hφ i) (Bd.coord hR i)]
  simp only [mF, Sg, cJ_F]

/-- expected squared derivatives of the conditional means -/
private theorem C_EJ (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {φ : Fin n → (𝔼 n) → ℝ}
    (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k) (hb' : ∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k)
    {s : ℝ} (hs : 0 < s) :
    Ev μ (fun s y => ∑ i, ∑ j, cv μ (φ i) (fun x => x j) s y ^ 2) s ≤
      1 / s ^ 2 * ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ := by
  have hB := fun i => C_bd (μ := μ) hR (hφ i).continuous hC (hb i)
  have hD : ∀ i j, Bd μ (fun x => D j (φ i) x ^ 2) := fun i j =>
    (C_bd hR (((hφ i).continuous_fderiv one_ne_zero).clm_apply continuous_const) hC (hb' i j)).sq
  have hS : ∀ i, Bd μ (fun x => ∑ j, D j (φ i) x ^ 2) := fun i => Bd.sum _ (hD i)
  have hT := Bd.sum Finset.univ hS
  have h1 : Ev μ (fun s y => ∑ i, ∑ j, cv μ (φ i) (fun x => x j) s y ^ 2) s ≤
      Ev μ (fun r y => 1 / s ^ 2 * mt μ (fun x => ∑ i, ∑ j, D j (φ i) x ^ 2) r y) s := by
    refine Ev_mono hR0 hR (I := univ) ?_ ((mt_PG hR0 hR hT _).const_mul _) (mem_univ _) hs.le ?_
    · refine PG.sum _ fun i => PG.sum _ fun j => ?_
      have := cv_PG hR0 hR (hB i) (Bd.coord hR j) univ
      simpa only [pow_two] using this.mul this
    · intro y
      rw [mt_sum _ hR0 hR hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mt_sum _ hR0 hR (hD i)]
      exact C_dv_grad hμ hR0 hR (hφ i) hC (hb i) (hb' i) hs y
  rw [Ev_const_mul, Ev_p hR0 hR hT hs.le, integral_finsetSum _ fun i _ => (hS i).integrable] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hD i j).integrable

/-- additive form of the dual inequality -/
private theorem C_core (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hx : ∀ i, ∫ x, x i ∂μ = 0)
    (hxx : ∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    {C1 : ℝ} (hC1 : 0 < C1) (hC : ∀ s l : ℝ, 0 < s → s ≤ 1 → 0 ≤ l → l ≤ 1 / s →
      2 * l ^ 2 + 12 * √(l / s) * l ^ 2 ≤ C1 * s ^ (-(1 / 2) : ℝ) * (1 + l ^ 2 * dS √s l ^ 48))
    {φ : Fin n → (𝔼 n) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {C : ℝ} {k : ℕ} (hC0 : 0 ≤ C)
    (hb : ∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k)
    (hb' : ∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k) :
    ∑ i, ∫ x, x i * φ i x ∂μ ≤ Real.exp 1 * (3 + 4 * (C1 * (1 + Real.exp 58800))) *
      (n + ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ) := by
  set G := ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ with hG
  set c := C1 * (1 + Real.exp 58800) with hc
  have hc0 : 0 ≤ c := by positivity
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun x => sq_nonneg _
  have hiso := C_Sg_zero hx hxx
  have hB := fun i => C_bd (μ := μ) hR (hφ i).continuous hC0 (hb i)
  have hX := fun i => Bd.coord (μ := μ) hR i
  have hbt : ∀ i, PG univ (bt μ i) := fun i => mt_PG hR0 hR (hX i) _
  have hgood : ∀ I, (C_HJ μ φ).Good I := fun I =>
    Jet.Good.sum _ fun i => cJ_good hR0 hR (hB i) (hX i) I
  have hJ2 : PG univ fun s y => ∑ i, ∑ j, cv μ (φ i) (fun x => x j) s y ^ 2 := by
    refine PG.sum _ fun i => PG.sum _ fun j => ?_
    have := cv_PG hR0 hR (hB i) (hX j) univ
    simpa only [pow_two] using this.mul this
  have hVg := (C_VJ_good (μ := μ) hR0 hR univ).pF
  have hEJ := fun {s : ℝ} (hs : 0 < s) => C_EJ hμ hR0 hR hφ hC0 hb hb' hs
  have hjc : JC (C_HJ μ φ).F := by
    unfold JC
    simp only [C_HJ_F, cv]
    exact continuous_finsetSum _ fun i _ => (JC_mt hR0 hR ((hB i).mul (hX i))).sub
      ((JC_mt hR0 hR (hB i)).mul (JC_mt hR0 hR (hX i)))
  have hF0 : (C_HJ μ φ).F 0 0 = ∑ i, ∫ x, x i * φ i x ∂μ := by
    rw [C_HJ_F]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cv, mt_zero, mt_zero, mt_zero, hx, mul_zero, sub_zero]
    simp only [mul_comm]
  -- the value at time one
  have hone : Ev μ (C_HJ μ φ).F 1 ≤ (n + G) / 2 := by
    have h1 : Ev μ (C_HJ μ φ).F 1 ≤ Ev μ (fun r y => (n : ℝ) / 2 +
        1 / 2 * ∑ i, ∑ j, cv μ (φ i) (fun x => x j) r y ^ 2) 1 := by
      refine Ev_mono hR0 hR (hgood univ).pF ((PG.const _).add (hJ2.const_mul _)) (mem_univ _)
        zero_le_one fun y => ?_
      have h6 : (n : ℝ) / 2 = ∑ _c : Fin n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      rw [C_HJ_F, h6, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h7 := Finset.single_le_sum (f := fun j => cv μ (φ i) (fun x => x j) 1 y ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simp only at h7
      nlinarith [sq_nonneg (cv μ (φ i) (fun x => x i) 1 y - 1)]
    rw [Ev_add hR0 hR (PG.const _) (hJ2.const_mul _) (mem_univ _) zero_le_one, Ev_const_mul] at h1
    have h3 : Ev μ (fun _ _ => (n : ℝ) / 2) 1 = n / 2 := by simp [Ev]
    have h4 := hEJ one_pos
    rw [h3] at h1
    rw [one_pow, div_one, one_mul] at h4
    linarith
  -- the pairing with the deviation of the covariance
  have hpair : ∀ t ∈ Ioc (0 : ℝ) 1, Ev μ (fun s y => ∑ i, ∑ k, cv μ (φ i) (fun x => x k) s y *
      (mF (Sg μ) s y i k - if i = k then 1 else 0)) t ≤
        t ^ (-(3 / 4) : ℝ) * (G / 2 + c * n) := by
    intro t ht
    set w := t ^ (5 / 4 : ℝ) with hw
    have hw0 : 0 < w := Real.rpow_pos_of_pos ht.1 _
    have hPA : ∀ i k, PG univ fun s y => mF (Sg μ) s y i k - if i = k then (1 : ℝ) else 0 := by
      intro i k
      exact (((Sg_good (μ := μ) hR0 hR univ i k).pF).add
        (PG.const (n := n) (-(if i = k then (1 : ℝ) else 0)))).congr fun s _ y =>
          sub_eq_add_neg _ _
    have h1 : Ev μ (fun s y => ∑ i, ∑ k, cv μ (φ i) (fun x => x k) s y *
        (mF (Sg μ) s y i k - if i = k then 1 else 0)) t ≤ Ev μ (fun r y => w / 2 *
          (∑ i, ∑ j, cv μ (φ i) (fun x => x j) r y ^ 2) + w⁻¹ / 2 * (C_VJ μ).F r y) t := by
      refine Ev_mono hR0 hR (PG.sum _ fun i => PG.sum _ fun j =>
        (cv_PG hR0 hR (hB i) (hX j) univ).mul (hPA i j)) ((hJ2.const_mul _).add
          (hVg.const_mul _)) (mem_univ _) ht.1.le fun y => ?_
      rw [C_VJ_F, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      set p := cv μ (φ i) (fun x => x j) t y
      set q := mF (Sg μ) t y i j - if i = j then 1 else 0
      have h8 : w / 2 * p ^ 2 + w⁻¹ / 2 * q ^ 2 - p * q = (w * p - q) ^ 2 * (w⁻¹ / 2) := by
        field_simp; ring
      have h9 : 0 ≤ (w * p - q) ^ 2 * (w⁻¹ / 2) := by positivity
      linarith
    rw [Ev_add hR0 hR (hJ2.const_mul _) (hVg.const_mul _) (mem_univ _) ht.1.le, Ev_const_mul,
      Ev_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hEJ ht.1) (by positivity : 0 ≤ w / 2)
    have h3 := mul_le_mul_of_nonneg_left (C_V hμ hR0 hR hiso hC1 hC ht)
      (by positivity : 0 ≤ w⁻¹ / 2)
    have e1 : w * (1 / t ^ 2) = t ^ (-(3 / 4) : ℝ) := by
      rw [hw, one_div, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.1.le, ← Real.rpow_add ht.1]
      norm_num
    have e2 : w⁻¹ * √t = t ^ (-(3 / 4) : ℝ) := by
      rw [hw, ← Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow, ← Real.rpow_add ht.1]
      norm_num
    calc _ ≤ _ := h1
      _ ≤ _ := add_le_add h2 h3
      _ = w * (1 / t ^ 2) * (G / 2) + w⁻¹ * √t * (c * n) := by ring
      _ = _ := by rw [e1, e2]; ring
  -- the differential inequality
  set b := Real.exp 1 * (G / 2 + c * n) with hbdef
  have key := antitone_lim
    (F := fun s => -(Real.exp s * Ev μ (C_HJ μ φ).F s) - 4 * b * s ^ (1 / 4 : ℝ))
    (F' := fun s => -(Real.exp s * Ev μ (C_HJ μ φ).F s +
      Real.exp s * Ev μ ((C_HJ μ φ).L (bt μ)) s) - 4 * b * (1 / 4 * s ^ (1 / 4 - 1 : ℝ)))
    (s1 := 1) (c := -∑ i, ∫ x, x i * φ i x ∂μ)
    (fun t ht => ?_) (fun t ht => ?_) ?_ (s := 1) ⟨one_pos, le_rfl⟩
  · simp only [Real.one_rpow, mul_one] at key
    have h1 := mul_le_mul_of_nonneg_left hone (Real.exp_pos 1).le
    have h2 : 4 * b = Real.exp 1 * (2 * G + 4 * (c * n)) := by rw [hbdef]; ring
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : Real.exp 1 * ((n + G) / 2) + Real.exp 1 * (2 * G + 4 * (c * n)) ≤
        Real.exp 1 * (3 + 4 * c) * (n + G) := by
      have h4 : (n + G) / 2 + (2 * G + 4 * (c * n)) ≤ (3 + 4 * c) * (n + G) := by
        nlinarith [mul_nonneg hc0 hG0]
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 1).le
      linarith
    linarith
  · exact (((Real.hasDerivAt_exp t).mul (Ev_deriv hR0 hR hbt (hgood _) ht.1)).neg).sub
      ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul (4 * b))
  · have h1 := hpair t ht
    have ePair : Ev μ (C_HJ μ φ).F t + Ev μ ((C_HJ μ φ).L (bt μ)) t =
        -Ev μ (fun s y => ∑ i, ∑ k, cv μ (φ i) (fun x => x k) s y *
          (mF (Sg μ) s y i k - if i = k then 1 else 0)) t := by
      have hpL : PG (Ioi 0) ((C_HJ μ φ).L (bt μ)) :=
        (hgood _).pL _ fun i => (hbt i).mono (subset_univ _)
      rw [← Ev_add hR0 hR (hgood (Ioi 0)).pF hpL ht.1 ht.1.le, neg_eq_neg_one_mul, ← Ev_const_mul]
      congr 1
      ext r y
      rw [C_HJ_F, C_HJ_L hR0 hR hB]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      ring
    have e3 : (1 / 4 - 1 : ℝ) = -(3 / 4) := by norm_num
    have hr0 : 0 < t ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos ht.1 _
    have h2 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.2 ht.2
    have hs0 : 0 ≤ t ^ (-(3 / 4) : ℝ) * (G / 2 + c * n) := by positivity
    have h4 := (mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le).trans
      (mul_le_mul_of_nonneg_right h2 hs0)
    rw [← mul_add, ePair, e3]
    have e4 : 4 * b * (1 / 4 * t ^ (-(3 / 4) : ℝ)) =
        Real.exp 1 * (t ^ (-(3 / 4) : ℝ) * (G / 2 + c * n)) := by rw [hbdef]; ring
    rw [e4]
    linarith
  · have h1 := Ev_tend0 hR0 hR hjc (hgood univ).pF
    rw [hF0] at h1
    have h2 : Tendsto Real.exp (𝓝[>] 0) (𝓝 (Real.exp 0)) :=
      Tendsto.mono_left (Real.continuous_exp.tendsto 0) nhdsWithin_le_nhds
    have h3 : Tendsto (fun s : ℝ => 4 * b * s ^ (1 / 4 : ℝ)) (𝓝[>] 0)
        (𝓝 (4 * b * (0 : ℝ) ^ (1 / 4 : ℝ))) :=
      ((Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul _
    have h4 := ((h2.mul h1).neg).sub h3
    rw [Real.exp_zero, one_mul, Real.zero_rpow (by norm_num), mul_zero, sub_zero] at h4
    exact h4

/-- the inequality dual to a bound of negative Sobolev norms of the coordinates -/
private theorem hminus : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (μ : Measure (𝔼 n))
    [IsProbabilityMeasure μ] (R : ℝ),
    LCD μ → 0 ≤ R → (∀ᵐ x ∂μ, ‖x‖ ≤ R) → (∀ i, ∫ x, x i ∂μ = 0) →
    (∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) →
    ∀ (φ : Fin n → (𝔼 n) → ℝ), (∀ i, ContDiff ℝ 1 (φ i)) → ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      (∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k) → (∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k) →
      (∑ i, ∫ x, x i * φ i x ∂μ) ^ 2 ≤
        K * n * ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ := by
  obtain ⟨C1, hC1, hr⟩ := rate'
  set M := Real.exp 1 * (3 + 4 * (C1 * (1 + Real.exp 58800))) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨4 * M ^ 2, by positivity, ?_⟩
  intro n μ _ R hμ hR0 hR hx hxx φ hφ C k hC hb hb'
  set G := ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ with hG
  set S := ∑ i, ∫ x, x i * φ i x ∂μ with hS
  have h1 : ∀ t : ℝ, 0 ≤ M * G * (t * t) + -S * t + M * n := by
    intro t
    have hDt : ∀ i j, D j (fun x => t * φ i x) = fun x => t * D j (φ i) x := fun i j =>
      D_const_mul ((hφ i).differentiable one_ne_zero) t j
    have h2 := C_core hμ hR0 hR hx hxx hC1 hr (φ := fun i x => t * φ i x)
      (fun i => contDiff_const.mul (hφ i)) (C := |t| * C) (k := k) (by positivity)
      (fun i x => by
        rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg t))
      (fun i j x => by
        rw [hDt, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb' i j x) (abs_nonneg t))
    have e1 : ∑ i, ∫ x, x i * (t * φ i x) ∂μ = t * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have e2 : ∑ i, ∑ j, ∫ x, D j (fun x => t * φ i x) x ^ 2 ∂μ = t ^ 2 * G := by
      simp only [hDt, hG, Finset.mul_sum, mul_pow, integral_const_mul]
    rw [e1, e2, ← hM] at h2
    linarith
  have h3 := discrim_le_zero h1
  unfold discrim at h3
  linarith

end

/-! ### Radius variance of isotropic laws with bounded support -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ContDiff
open MathlibExt.Probability.ThinShell

variable {n : ℕ} {μ : Measure (𝔼 n)} [IsProbabilityMeasure μ] {R : ℝ}

/-- duality: a bound for the pairings with the range of the generator bounds the variance -/
private theorem D_dual {W : (𝔼 n) → ℝ} (hW : ContDiff ℝ ∞ W) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ i, ∀ x y, |D i W x - D i W y| ≤ M * ‖x - y‖) (hi : Integrable (ew W))
    (h1 : ∫ x, ew W x = 1) {B : ℝ} {φ : (𝔼 n) → ℝ} (hφ : Continuous φ)
    (h2 : Integrable fun x => φ x ^ 2 * ew W x)
    (hS : ∀ u, TF u → |∫ x, φ x * (LW W u x * ew W x)| ≤ B * √(∫ x, LW W u x ^ 2 * ew W x)) :
    (∫ x, φ x ^ 2 * ew W x) - (∫ x, φ x * ew W x) ^ 2 ≤ B ^ 2 := by
  have : IsProbabilityMeasure (nuW W) := nuW_prob hi h1
  set ν := nuW W with hν
  have hWc := hW.continuous
  have mφ : MemLp φ 2 ν := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2
    ((nintble hWc _).2 h2)
  set a := ∫ x, φ x ∂ν with ha
  have mf : MemLp (fun x => φ x - a) 2 ν := mφ.sub (memLp_const a)
  have mL : ∀ u, TF u → MemLp (LW W u) 2 ν := fun u hu =>
    TF.memLp (LW_smooth hW hu.1).continuous (LW_supp hu.2)
  let V : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {v | ∃ u, TF u ∧ v =ᵐ[ν] LW W u}
      add_mem' := by
        rintro v w ⟨u, hu, h⟩ ⟨u', hu', h'⟩
        refine ⟨fun x => u x + u' x, ⟨hu.1.add hu'.1, hu.2.add hu'.2⟩, ?_⟩
        filter_upwards [Lp.coeFn_add v w, h, h'] with x a1 a2 a3
        rw [a1, LW_add hu hu', Pi.add_apply, a2, a3]
      zero_mem' := by
        refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x a1
        rw [a1, LW_zero]; rfl
      smul_mem' := by
        rintro c v ⟨u, hu, h⟩
        refine ⟨fun x => c * u x, ⟨contDiff_const.mul hu.1, hu.2.mul_left⟩, ?_⟩
        filter_upwards [Lp.coeFn_smul c v, h] with x a1 a2
        rw [a1, LW_smul hu, Pi.smul_apply, a2, smul_eq_mul] }
  let K := V.topologicalClosure
  have hKc : IsClosed (K : Set (Lp ℝ 2 ν)) := V.isClosed_topologicalClosure
  have : CompleteSpace K := hKc.completeSpace_coe
  let f : Lp ℝ 2 ν := mf.toLp
  let o : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp
  have hof : ⇑f =ᵐ[ν] fun x => φ x - a := mf.coeFn_toLp
  have hoo : ⇑o =ᵐ[ν] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have inn : ∀ v w : Lp ℝ 2 ν, inner ℝ v w = ∫ x, v x * w x ∂ν := fun v w => by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  have hLm : ∀ u, TF u → ∫ x, LW W u x ∂ν = 0 := fun u hu => by
    have h := ibpL hW (contDiff_const (c := (1 : ℝ))) hu
    rw [nint hWc]
    simp only [one_mul] at h
    rw [h]
    have : ∀ i x, D i (fun _ : 𝔼 n => (1 : ℝ)) x = 0 := fun i x => by simp [D]
    simp [this]
  have hoV : ∀ v ∈ K, inner ℝ o v = 0 := by
    have hcl : IsClosed {v : Lp ℝ 2 ν | inner ℝ o v = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine fun v hv => (closure_minimal (s := (V : Set (Lp ℝ 2 ν))) ?_ hcl) hv
    rintro v ⟨u, hu, h⟩
    change inner ℝ o v = 0
    rw [inn, ← hLm u hu]
    refine integral_congr_ae ?_
    filter_upwards [hoo, h] with x a1 a2
    rw [a1, a2, one_mul]
  have hof0 : inner ℝ o f = 0 := by
    rw [inn]
    have : ∫ x, o x * f x ∂ν = ∫ x, (φ x - a) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hoo, hof] with x a1 a2
      rw [a1, a2, one_mul]
    rw [this, integral_sub (mφ.integrable one_le_two) (integrable_const a)]
    simp [ha]
  -- `f` lies in the closure
  have hfK : f ∈ K := by
    set z := f - K.starProjection f with hz
    have hzo : ∀ v ∈ K, inner ℝ v z = 0 := fun v hv =>
      (K.sub_starProjection_mem_orthogonal f) v hv
    have hzm := Lp.memLp z
    have hzV : ∀ u, TF u → ∫ x, z x * (LW W u x * ew W x) = 0 := by
      intro u hu
      have hv : (mL u hu).toLp ∈ K := V.le_topologicalClosure ⟨u, hu, (mL u hu).coeFn_toLp⟩
      have h3 := hzo _ hv
      rw [inn] at h3
      have h4 : ∫ x, ((mL u hu).toLp) x * z x ∂ν = ∫ x, z x * LW W u x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [(mL u hu).coeFn_toLp] with x a1
        rw [a1]; ring
      rw [h4, nint hWc] at h3
      rw [← h3]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    obtain ⟨c, hc⟩ := dens hW hM hlip (Lp.stronglyMeasurable z).measurable
      ((nintble hWc _).1 (hzm.integrable one_le_two)).locallyIntegrable
      ((nintble hWc _).1 hzm.integrable_sq) hzV
    have hcν : ∀ᵐ x ∂ν, z x = c := (withDensity_absolutelyContinuous _ _).ae_le hc
    have h5 : inner ℝ o z = c := by
      rw [inn]
      have : ∫ x, o x * z x ∂ν = ∫ _, c ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hoo, hcν] with x a1 a2
        rw [a1, a2, one_mul]
      rw [this]; simp
    have h6 : inner ℝ o z = 0 := by
      rw [hz, inner_sub_right, hof0, hoV _ (K.starProjection_apply_mem f), sub_zero]
    have h7 : z = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hcν] with x hx
      rw [hx, ← h5, h6]; rfl
    have h8 : f = K.starProjection f := sub_eq_zero.1 h7
    rw [h8]; exact K.starProjection_apply_mem f
  have hbV : ∀ v ∈ K, inner ℝ f v ≤ B * ‖v‖ := by
    have hcl : IsClosed {v : Lp ℝ 2 ν | inner ℝ f v ≤ B * ‖v‖} :=
      isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
    refine fun v hv => (closure_minimal (s := (V : Set (Lp ℝ 2 ν))) ?_ hcl) hv
    rintro v ⟨u, hu, h⟩
    change inner ℝ f v ≤ B * ‖v‖
    have e1 : inner ℝ f v = ∫ x, φ x * (LW W u x * ew W x) := by
      rw [inn]
      have e2 : ∫ x, f x * v x ∂ν = ∫ x, (φ x * LW W u x - a * LW W u x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hof, h] with x a1 a2
        rw [a1, a2]; ring
      have i5 : Integrable (fun x => φ x * LW W u x) ν := mφ.integrable_mul (mL u hu)
      rw [e2, integral_sub i5
        (((mL u hu).integrable one_le_two).const_mul _), integral_const_mul, hLm u hu, mul_zero,
        sub_zero, nint hWc]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hv2 : ‖v‖ ^ 2 = ∫ x, LW W u x ^ 2 * ew W x := by
      rw [← real_inner_self_eq_norm_sq, inn, ← nint hWc]
      refine integral_congr_ae ?_
      filter_upwards [h] with x a2
      rw [a2]; ring
    have h3 := hS u hu
    rw [← hv2, Real.sqrt_sq (norm_nonneg _), ← e1] at h3
    exact (le_abs_self _).trans h3
  have hff := hbV f hfK
  rw [real_inner_self_eq_norm_sq] at hff
  have hf2 : ‖f‖ ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg (‖f‖ - B)]
  have hf3 : ‖f‖ ^ 2 = (∫ x, φ x ^ 2 * ew W x) - (∫ x, φ x * ew W x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inn, ← nint hWc, ← nint hWc]
    have e2 : ∫ x, f x * f x ∂ν = ∫ x, (φ x ^ 2 - 2 * a * φ x + a ^ 2) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hof] with x a1
      rw [a1]; ring
    have i1 := mφ.integrable_sq
    have i2 := (mφ.integrable one_le_two).const_mul (2 * a)
    rw [e2, integral_add (isub i1 i2) (integrable_const _), integral_sub i1 i2, integral_const_mul,
      ← ha]
    simp; ring
  rw [← hf3]; exact hf2

/-- expectation of a function of the smoothed point -/
private theorem D_mom (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {r : ℝ} (hr : 1 ≤ r) {P : (𝔼 n) → ℝ}
    (hP : Continuous P) {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hb : ∀ y, |P y| ≤ C * (1 + ‖y‖) ^ k) :
    Integrable (fun z => P z * ew (WW μ 0 0 r) z) ∧ ∫ z, P z * ew (WW μ 0 0 r) z =
      ∫ p : (𝔼 n) × (𝔼 n), P (p.1 + (√r)⁻¹ • p.2) ∂(μ.prod (gs n)) := by
  obtain ⟨h1, h2⟩ := mom (μ := μ) hR0 hR 0 0 hr hP hC hb
  refine ⟨h1, ?_⟩
  rw [h2, mt_zero, integral_prod]
  · rfl
  · have hc : Continuous fun p : (𝔼 n) × (𝔼 n) => P (p.1 + (√r)⁻¹ • p.2) := by fun_prop
    refine prod_int (C := C * (1 + R) ^ k) (k := k) hc.aestronglyMeasurable ?_
    filter_upwards [ae_fst (μ := μ) hR] with p hp
    refine (Gr_bd hC hb hr p.1 p.2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC

private theorem D_coord_le (x : 𝔼 n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- integrability of bounded continuous functions times powers of the Gaussian variable -/
private theorem D_int {f : (𝔼 n) × (𝔼 n) → ℝ} (hf : Continuous f) {C : ℝ}
    (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (h : ∀ p : (𝔼 n) × (𝔼 n), ‖p.1‖ ≤ R → |f p| ≤ C * (1 + ‖p.2‖) ^ 1) :
    Integrable f (μ.prod (gs n)) := by
  refine prod_int (C := C) (k := 1) hf.aestronglyMeasurable ?_
  filter_upwards [ae_fst (μ := μ) hR] with p hp using h p hp

private theorem D_sq_int_le {α : Type*} {m : MeasurableSpace α} {ν : Measure α}
    [IsProbabilityMeasure ν]
    {f : α → ℝ} (h : MemLp f 2 ν) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  have := cs_ineq h (memLp_const (1 : ℝ))
  simpa using this

/-- the part of the pairing that comes from the law itself -/
private theorem D_part1 (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {K : ℝ}
    (hK : ∀ (φ : Fin n → (𝔼 n) → ℝ), (∀ i, ContDiff ℝ 1 (φ i)) → ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      (∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k) → (∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k) →
      (∑ i, ∫ x, x i * φ i x ∂μ) ^ 2 ≤ K * n * ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ)
    {φ : Fin n → (𝔼 n) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ i x, |φ i x| ≤ C) (h1 : ∀ i j x, |D j (φ i) x| ≤ C) (a : ℝ) :
    (∑ i, ∫ p : (𝔼 n) × (𝔼 n), p.1 i * φ i (p.1 + a • p.2) ∂(μ.prod (gs n))) ^ 2 ≤
      K * n * ∑ i, ∑ j, ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + a • p.2) ^ 2 ∂(μ.prod (gs n)) := by
  have hφc := fun i => (hφ i).continuous
  have hDc : ∀ i j, Continuous (D j (φ i)) := fun i j =>
    ((hφ i).continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => p.1 i * φ i (p.1 + a • p.2))
      (μ.prod (gs n)) := fun i => by
    have := hφc i
    refine D_int (C := R * C) (by fun_prop) hR fun p hp => ?_
    rw [abs_mul, pow_one]
    have h2 := mul_le_mul ((D_coord_le p.1 i).trans hp) (h0 i (p.1 + a • p.2)) (abs_nonneg _) hR0
    nlinarith [norm_nonneg p.2, mul_nonneg hR0 hC]
  have i2 : ∀ i j, Integrable (fun p : (𝔼 n) × (𝔼 n) => D j (φ i) (p.1 + a • p.2) ^ 2)
      (μ.prod (gs n)) := fun i j => by
    have := hDc i j
    refine D_int (C := C ^ 2) (by fun_prop) hR fun p hp => ?_
    rw [abs_pow, pow_one]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (h1 i j (p.1 + a • p.2)) 2
    nlinarith [norm_nonneg p.2, sq_nonneg C]
  let H : (𝔼 n) → ℝ := fun g => ∑ i, ∫ x, x i * φ i (x + a • g) ∂μ
  let E : (𝔼 n) → ℝ := fun g => ∑ i, ∑ j, ∫ x, D j (φ i) (x + a • g) ^ 2 ∂μ
  have hHE : ∀ g, H g ^ 2 ≤ K * n * E g := fun g => by
    have e : ∀ i j x, D j (fun x => φ i (x + a • g)) x = D j (φ i) (x + a • g) := fun i j x => by
      simp only [D, fderiv_comp_add_right]
    have h2 := hK (fun i x => φ i (x + a • g))
      (fun i => (hφ i).comp (contDiff_id.add contDiff_const)) C 0 hC
      (fun i x => by simpa using h0 i _) (fun i j x => by simpa [e] using h1 i j _)
    simpa only [e] using h2
  have iH : Integrable H (gs n) := integrable_finsetSum _ fun i _ => (i1 i).integral_prod_right
  have iE : Integrable E (gs n) := integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (i2 i j).integral_prod_right
  have mH : MemLp H 2 (gs n) := by
    rw [memLp_two_iff_integrable_sq iH.aestronglyMeasurable]
    refine (iE.const_mul (K * n)).mono' (iH.aestronglyMeasurable.pow 2) (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hHE g
  have e1 : ∑ i, ∫ p : (𝔼 n) × (𝔼 n), p.1 i * φ i (p.1 + a • p.2) ∂(μ.prod (gs n)) =
      ∫ g, H g ∂(gs n) := by
    rw [integral_finsetSum _ fun i _ => (i1 i).integral_prod_right]
    exact Finset.sum_congr rfl fun i _ => integral_prod_symm _ (i1 i)
  have e2 : ∑ i, ∑ j, ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + a • p.2) ^ 2 ∂(μ.prod (gs n)) =
      ∫ g, E g ∂(gs n) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (i2 i j).integral_prod_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i2 i j).integral_prod_right]
    exact Finset.sum_congr rfl fun j _ => integral_prod_symm _ (i2 i j)
  rw [e1, e2, ← integral_const_mul]
  exact (D_sq_int_le mH).trans (integral_mono mH.integrable_sq (iE.const_mul _) hHE)

/-- the part of the pairing that comes from the Gaussian variable -/
private theorem D_part2 (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    {φ : Fin n → (𝔼 n) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ i x, |φ i x| ≤ C) (h1 : ∀ i j x, |D j (φ i) x| ≤ C) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    (∑ i, ∫ p : (𝔼 n) × (𝔼 n), p.2 i * φ i (p.1 + a • p.2) ∂(μ.prod (gs n))) ^ 2 ≤
      n * ∑ i, ∑ j, ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + a • p.2) ^ 2 ∂(μ.prod (gs n)) := by
  have hφc := fun i => (hφ i).continuous
  have hDc : ∀ i j, Continuous (D j (φ i)) := fun i j =>
    ((hφ i).continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : ∀ i, Integrable (fun p : (𝔼 n) × (𝔼 n) => p.2 i * φ i (p.1 + a • p.2))
      (μ.prod (gs n)) := fun i => by
    have := hφc i
    refine D_int (C := C) (by fun_prop) hR fun p hp => ?_
    rw [abs_mul, pow_one]
    have h2 := mul_le_mul (D_coord_le p.2 i) (h0 i (p.1 + a • p.2)) (abs_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg p.2]
  have m2 : ∀ i j, MemLp (fun p : (𝔼 n) × (𝔼 n) => D j (φ i) (p.1 + a • p.2)) 2
      (μ.prod (gs n)) := fun i j => by
    have := hDc i j
    have hc : Continuous fun p : (𝔼 n) × (𝔼 n) => D j (φ i) (p.1 + a • p.2) := by fun_prop
    exact MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun p => h1 i j _)
  have e1 : ∀ i, ∫ p : (𝔼 n) × (𝔼 n), p.2 i * φ i (p.1 + a • p.2) ∂(μ.prod (gs n)) =
      a * ∫ p : (𝔼 n) × (𝔼 n), D i (φ i) (p.1 + a • p.2) ∂(μ.prod (gs n)) := fun i => by
    rw [← integral_const_mul, integral_prod _ (i1 i),
      integral_prod _ (((m2 i i).integrable one_le_two).const_mul a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have c1 := hφc i
    have c2 := hDc i i
    refine stein (C := C) (k := 0) i (by fun_prop) (by fun_prop) (fun g => by simpa using h0 i _)
      (fun g => ?_) fun g => ?_
    · rw [abs_mul, abs_of_nonneg ha0, pow_zero, mul_one]
      nlinarith [h1 i i (x + a • g), abs_nonneg (D i (φ i) (x + a • g))]
    · have hd := ((hφ i).differentiable (by simp) (x + a • g)).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => x + a • (g + t • ee i)) (a • ee i) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).smul_const (ee i)).const_add g).const_smul a
        simpa using this.const_add x
      have hd' : HasFDerivAt (φ i) (fderiv ℝ (φ i) (x + a • g))
          (x + a • (g + (0 : ℝ) • ee i)) := by simpa using hd
      have h3 := hd'.comp_hasDerivAt (0 : ℝ) hl
      rw [map_smul, smul_eq_mul] at h3
      exact h3
  have hE : ∀ i, (∫ p : (𝔼 n) × (𝔼 n), D i (φ i) (p.1 + a • p.2) ∂(μ.prod (gs n))) ^ 2 ≤
      ∑ j, ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + a • p.2) ^ 2 ∂(μ.prod (gs n)) := fun i =>
    (D_sq_int_le (m2 i i)).trans (Finset.single_le_sum
      (f := fun j => ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + a • p.2) ^ 2 ∂(μ.prod (gs n)))
      (fun j _ => integral_nonneg fun p => sq_nonneg _) (Finset.mem_univ i))
  simp only [e1]
  rw [← Finset.mul_sum, mul_pow]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    fun i => ∫ p : (𝔼 n) × (𝔼 n), D i (φ i) (p.1 + a • p.2) ∂(μ.prod (gs n))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hE i)
    (Nat.cast_nonneg n))
  have h5 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  exact (mul_le_of_le_one_left (sq_nonneg _) h5).trans h4

/-- the pairing of the coordinates with a vector field, for the smoothed law -/
private theorem D_key (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {K : ℝ}
    (hK : ∀ (φ : Fin n → (𝔼 n) → ℝ), (∀ i, ContDiff ℝ 1 (φ i)) → ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      (∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k) → (∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k) →
      (∑ i, ∫ x, x i * φ i x ∂μ) ^ 2 ≤ K * n * ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ)
    {φ : Fin n → (𝔼 n) → ℝ} (hφ : ∀ i, ContDiff ℝ 1 (φ i)) {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ i x, |φ i x| ≤ C) (h1 : ∀ i j x, |D j (φ i) x| ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i, ∫ z, z i * φ i z * ew (WW μ 0 0 r) z) ^ 2 ≤
      2 * (K + 1) * n * ∑ i, ∑ j, ∫ z, D j (φ i) z ^ 2 * ew (WW μ 0 0 r) z := by
  have hφc := fun i => (hφ i).continuous
  have hDc : ∀ i j, Continuous (D j (φ i)) := fun i j =>
    ((hφ i).continuous_fderiv (by simp)).clm_apply continuous_const
  have ha0 : 0 ≤ (√r)⁻¹ := by positivity
  have ha1 : (√r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hr)
  have p1 := D_part1 hR0 hR hK hφ hC h0 h1 (√r)⁻¹
  have p2 := D_part2 hR hφ hC h0 h1 ha0 ha1
  have e1 : ∀ i j, ∫ z, D j (φ i) z ^ 2 * ew (WW μ 0 0 r) z =
      ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + (√r)⁻¹ • p.2) ^ 2 ∂(μ.prod (gs n)) := fun i j =>
    (D_mom (μ := μ) hR0 hR hr (P := fun z => D j (φ i) z ^ 2) ((hDc i j).pow 2) (C := C ^ 2)
      (k := 0) (by positivity) fun y => by
        rw [abs_pow, pow_zero, mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 i j y) 2).2
  have e2 : ∀ i, ∫ z, z i * φ i z * ew (WW μ 0 0 r) z =
      ∫ p : (𝔼 n) × (𝔼 n), p.1 i * φ i (p.1 + (√r)⁻¹ • p.2) ∂(μ.prod (gs n)) +
      (√r)⁻¹ * ∫ p : (𝔼 n) × (𝔼 n), p.2 i * φ i (p.1 + (√r)⁻¹ • p.2) ∂(μ.prod (gs n)) := by
    intro i
    have c1 := hφc i
    rw [(D_mom (μ := μ) hR0 hR hr (P := fun z => z i * φ i z) (by fun_prop) (C := C)
      (k := 1) hC fun y => ?_).2, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine D_int (C := R * C) (by fun_prop) hR fun p hp => ?_
      rw [abs_mul, pow_one]
      have h2 := mul_le_mul ((D_coord_le p.1 i).trans hp) (h0 i (p.1 + (√r)⁻¹ • p.2))
        (abs_nonneg _) hR0
      nlinarith [norm_nonneg p.2, mul_nonneg hR0 hC]
    · refine (D_int (C := C) (by fun_prop) hR fun p hp => ?_).const_mul _
      rw [abs_mul, pow_one]
      have h2 := mul_le_mul (D_coord_le p.2 i) (h0 i (p.1 + (√r)⁻¹ • p.2)) (abs_nonneg _)
        (norm_nonneg _)
      nlinarith [norm_nonneg p.2]
    · rw [abs_mul, pow_one]
      have h2 := mul_le_mul (D_coord_le y i) (h0 i y) (abs_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg y]
  simp only [e1, e2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  set E := ∑ i, ∑ j, ∫ p : (𝔼 n) × (𝔼 n), D j (φ i) (p.1 + (√r)⁻¹ • p.2) ^ 2 ∂(μ.prod (gs n))
  set A := ∑ i, ∫ p : (𝔼 n) × (𝔼 n), p.1 i * φ i (p.1 + (√r)⁻¹ • p.2) ∂(μ.prod (gs n))
  set B := ∑ i, ∫ p : (𝔼 n) × (𝔼 n), p.2 i * φ i (p.1 + (√r)⁻¹ • p.2) ∂(μ.prod (gs n))
  have h5 : ((√r)⁻¹ * B) ^ 2 ≤ n * E := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha0 ha1)).trans p2
  nlinarith [sq_nonneg (A - (√r)⁻¹ * B)]

/-- the Hessian of the potential of the smoothed law is nonnegative -/
private theorem D_hess (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {r : ℝ} (hr : 0 < r)
    (x : 𝔼 n) (v : Fin n → ℝ) : 0 ≤ ∑ j, ∑ i, D j (D i (WW μ 0 0 r)) x * v i * v j := by
  let θ : 𝔼 n := WithLp.toLp 2 v
  have hθ : ∀ i, θ i = v i := fun i => rfl
  have hc := cov_le hμ hR0 hR (by linarith : 0 < 0 + r) (0 + r • x) θ
  have hb : Bd μ (lin θ) := by
    rw [show (lin θ : (𝔼 n) → ℝ) = fun x => ∑ i, θ i * x i from funext fun x => lin_eq θ x]
    exact Bd.sum Finset.univ fun i => (Bd.const (θ i)).mul (Bd.coord hR i)
  have e2 : cv μ (lin θ) (lin θ) (0 + r) (0 + r • x) =
      ∑ j, ∑ i, cv μ (fun x => x i) (fun x => x j) (0 + r) (0 + r • x) * v i * v j := by
    rw [cv_lin hR0 hR hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cv_comm, cv_lin hR0 hR (Bd.coord hR j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cv_comm, hθ, hθ]; ring
  have e3 : ‖θ‖ ^ 2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq θ
  have e4 : ∑ j, ∑ i, D j (D i (WW μ 0 0 r)) x * v i * v j =
      r * ∑ i, v i ^ 2 - r ^ 2 * cv μ (lin θ) (lin θ) (0 + r) (0 + r • x) := by
    rw [e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    simp only [WW_DD hR0 hR, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp; ring
      · intro i _ hij; simp [hij]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [e4]
  rw [e3] at hc
  have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg r)
  have e5 : r * ∑ i, v i ^ 2 = r ^ 2 * ((∑ i, v i ^ 2) / (0 + r)) := by
    rw [zero_add]; field_simp
  rw [e5]; linarith

private theorem D_nsq (i : Fin n) (x : 𝔼 n) : D i (fun x : 𝔼 n => ‖x‖ ^ 2) x = 2 * x i := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv
  simp only [D, h]
  simp [EuclideanSpace.inner_single_right]

/-- the variance bound for the smoothed law -/
private theorem D_var (hμ : LCD μ) (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (φ : Fin n → (𝔼 n) → ℝ), (∀ i, ContDiff ℝ 1 (φ i)) → ∀ (C : ℝ) (k : ℕ), 0 ≤ C →
      (∀ i x, |φ i x| ≤ C * (1 + ‖x‖) ^ k) → (∀ i j x, |D j (φ i) x| ≤ C * (1 + ‖x‖) ^ k) →
      (∑ i, ∫ x, x i * φ i x ∂μ) ^ 2 ≤ K * n * ∑ i, ∑ j, ∫ x, D j (φ i) x ^ 2 ∂μ)
    {r : ℝ} (hr : 1 ≤ r) :
    mt μ (Gr r fun x => (‖x‖ ^ 2) ^ 2) 0 0 - mt μ (Gr r fun x => ‖x‖ ^ 2) 0 0 ^ 2 ≤
      8 * (K + 1) * n := by
  have hr0 : 0 < r := by linarith
  have hWs := WW_smooth (μ := μ) hR0 hR 0 0 r
  obtain ⟨i1, e1⟩ := mom (μ := μ) hR0 hR 0 0 hr (P := fun _ => 1) continuous_const (C := 1)
    (k := 0) zero_le_one (by simp)
  have hint : Integrable (ew (WW μ 0 0 r)) := by simpa using i1
  have hone : ∫ z, ew (WW μ 0 0 r) z = 1 := by
    simp only [one_mul] at e1
    rw [e1]
    have : Gr r (fun _ : 𝔼 n => (1 : ℝ)) = fun _ => 1 := by ext x; simp [Gr]
    rw [this, mt_one hR0 hR]
  have m1 := mom (μ := μ) hR0 hR 0 0 hr (P := fun x => (‖x‖ ^ 2) ^ 2) (by fun_prop) (C := 1)
    (k := 4) zero_le_one fun x => by
      rw [← pow_mul, abs_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4
  have m2 := mom (μ := μ) hR0 hR 0 0 hr (P := fun x => ‖x‖ ^ 2) (by fun_prop) (C := 1)
    (k := 2) zero_le_one fun x => by
      rw [abs_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hB : √(8 * (K + 1) * n) ^ 2 = 8 * (K + 1) * n := Real.sq_sqrt (by positivity)
  rw [← m1.2, ← m2.2, ← hB]
  refine D_dual hWs (M := r + r * (2 * (R * R) * r)) (by positivity)
    (fun i x x' => ?_) hint hone (φ := fun x => ‖x‖ ^ 2) (by fun_prop) m1.1
    fun u hu => ?_
  · rw [WW_D hR0 hR]
    have h1 : |x i - x' i| ≤ ‖x - x'‖ := D_coord_le (x - x') i
    have h2 := bt_lip (μ := μ) hR0 hR (0 + r) i (0 + r • x) (0 + r • x')
    have h3 : ‖0 + r • x - (0 + r • x')‖ = r * ‖x - x'‖ := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le]
    rw [h3] at h2
    have e : r * x i - r * bt μ i (0 + r) (0 + r • x) -
        (r * x' i - r * bt μ i (0 + r) (0 + r • x')) = r * (x i - x' i) -
        r * (bt μ i (0 + r) (0 + r • x) - bt μ i (0 + r) (0 + r • x')) := by ring
    simp only
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hr0]
    have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
    have h5 := mul_le_mul_of_nonneg_left h2 hr0.le
    linarith
  · have hb0 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x, |D i u x| ≤ C := fun i =>
      bdd_of_cs (hu.D i).1.continuous (hu.D i).2
    have hb1 : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ x, |D j (D i u) x| ≤ C := fun i j =>
      bdd_of_cs ((hu.D i).D j).1.continuous ((hu.D i).D j).2
    choose c0 hc0 hc0' using hb0
    choose c1 hc1 hc1' using hb1
    have hs0 : 0 ≤ ∑ i, c0 i := Finset.sum_nonneg fun i _ => hc0 i
    have hs1 : 0 ≤ ∑ i, ∑ j, c1 i j := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hc1 i j
    have key := D_key (μ := μ) hR0 hR hK (φ := fun i => D i u)
      (fun i => (hu.D i).1.of_le (by simp)) (C := ∑ i, c0 i + ∑ i, ∑ j, c1 i j) (by positivity)
      (fun i x => by
        have := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ i)
        linarith [hc0' i x])
      (fun i j x => by
        have h2 := Finset.single_le_sum (fun j _ => hc1 i j) (Finset.mem_univ j)
        have h3 := Finset.single_le_sum (f := fun i => ∑ j, c1 i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hc1 i j) (Finset.mem_univ i)
        linarith [hc1' i j x]) hr
    have hbo := bochner hWs hu
    have hpos : 0 ≤ ∫ x, (∑ j, ∑ i, D j (D i (WW μ 0 0 r)) x * D i u x * D j u x) *
        ew (WW μ 0 0 r) x := integral_nonneg fun x =>
      mul_nonneg (D_hess hμ hR0 hR hr0 x fun i => D i u x) (Real.exp_pos _).le
    have hle : ∑ i, ∑ j, ∫ z, D j (D i u) z ^ 2 * ew (WW μ 0 0 r) z ≤
        ∫ x, LW (WW μ 0 0 r) u x ^ 2 * ew (WW μ 0 0 r) x := by rw [hbo]; linarith
    have hib := ibpL hWs (φ := fun x => ‖x‖ ^ 2) (contDiff_norm_sq ℝ) hu
    have e2 : ∑ i, ∫ x, D i (fun x : 𝔼 n => ‖x‖ ^ 2) x * (D i u x * ew (WW μ 0 0 r) x) =
        2 * ∑ i, ∫ z, z i * D i u z * ew (WW μ 0 0 r) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [D_nsq]; ring)
    rw [hib, e2, abs_neg, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h6 := key.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [mul_pow]; linarith

private theorem var_bdd : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (μ : Measure (𝔼 n))
    [IsProbabilityMeasure μ] (R : ℝ),
    LCD μ → 0 ≤ R → (∀ᵐ x ∂μ, ‖x‖ ≤ R) → (∀ i, ∫ x, x i ∂μ = 0) →
    (∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) →
    ∫ x, (‖x‖ ^ 2 - n) ^ 2 ∂μ ≤ K * n := by
  obtain ⟨K, hK0, hK⟩ := hminus
  refine ⟨8 * (K + 1), by positivity, fun n μ _ R hμ hR0 hR hc hcov => ?_⟩
  have hv := fun r (hr : 1 ≤ r) => D_var hμ hR0 hR hK0.le (hK n μ R hμ hR0 hR hc hcov) hr
  have l1 := mom_lim (μ := μ) hR0 hR 0 0 (P := fun x => (‖x‖ ^ 2) ^ 2) (by fun_prop) (C := 1)
    (k := 4) zero_le_one fun x => by
      rw [← pow_mul, abs_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 4
  have l2 := mom_lim (μ := μ) hR0 hR 0 0 (P := fun x => ‖x‖ ^ 2) (by fun_prop) (C := 1)
    (k := 2) zero_le_one fun x => by
      rw [abs_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h1 := le_of_tendsto (l1.sub (l2.pow 2)) (by
    filter_upwards [eventually_ge_atTop 1] with r hr using hv r hr)
  rw [mt_zero, mt_zero] at h1
  have b1 : Bd μ (fun x => ‖x‖ ^ 2) := Bd.nsq hR
  have i1 := b1.integrable
  have i2 := (b1.mul b1).integrable
  have e1 : ∫ x, ‖x‖ ^ 2 ∂μ = n := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun i _ => by
      simpa [sq] using ((Bd.coord hR i).mul (Bd.coord hR i)).integrable]
    simp [sq, hcov]
  have e2 : ∫ x, (‖x‖ ^ 2 - n) ^ 2 ∂μ = ∫ x, (‖x‖ ^ 2) ^ 2 ∂μ - (n : ℝ) ^ 2 := by
    have e3 : ∀ x : 𝔼 n, (‖x‖ ^ 2 - n) ^ 2 = ‖x‖ ^ 2 * ‖x‖ ^ 2 - 2 * n * ‖x‖ ^ 2 + (n : ℝ) ^ 2 :=
      fun x => by ring
    simp only [e3]
    rw [integral_add (isub i2 (i1.const_mul _)) (integrable_const _), integral_sub i2
      (i1.const_mul _), integral_const_mul, e1]
    simp only [integral_const, probReal_univ, one_smul, ← sq]
    ring
  rw [e2]; rw [e1] at h1; exact h1

end

/-! ### Truncation and renormalisation -/

section

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open MathlibExt.Probability.ThinShell
open scoped ENNReal

variable {n : ℕ} {μ : Measure (𝔼 n)}

/-- the map of a matrix on Euclidean space -/
private theorem E_equiv {S T : Mt n} (h1 : S * T = 1) (h2 : T * S = 1) :
    ∃ E : (𝔼 n) ≃L[ℝ] (𝔼 n), ∀ x i, E x i = ∑ j, S i j * x j := by
  have e1 : (Matrix.toEuclideanLin S).comp (Matrix.toEuclideanLin T) = LinearMap.id := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h1]
  have e2 : (Matrix.toEuclideanLin T).comp (Matrix.toEuclideanLin S) = LinearMap.id := by
    ext x i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h2]
  refine ⟨(LinearEquiv.ofLinearMap _ _ e1 e2).toContinuousLinearEquiv, fun x i => ?_⟩
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- barycentre and covariance -/
private noncomputable def bE (μ : Measure (𝔼 n)) (i : Fin n) : ℝ := ∫ x, x i ∂μ

private noncomputable def cE (μ : Measure (𝔼 n)) : Mt n :=
  fun i j => ∫ x, x i * x j ∂μ - bE μ i * bE μ j

/-- quadratic form of the inverse covariance at the centred point -/
private noncomputable def qE (μ : Measure (𝔼 n)) (x : 𝔼 n) : ℝ :=
  (fun i => x i - bE μ i) ⬝ᵥ ((cE μ)⁻¹ *ᵥ fun i => x i - bE μ i)

private theorem E_norm {K : ℝ} (hK : ∀ (n : ℕ) (μ : Measure (𝔼 n)) [IsProbabilityMeasure μ] (R : ℝ),
    LCD μ → 0 ≤ R → (∀ᵐ x ∂μ, ‖x‖ ≤ R) → (∀ i, ∫ x, x i ∂μ = 0) →
    (∀ i j, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) →
    ∫ x, (‖x‖ ^ 2 - n) ^ 2 ∂μ ≤ K * n) [IsProbabilityMeasure μ] (hμ : LCD μ) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hM : (cE μ).PosDef) :
    ∫ x, (qE μ x - n) ^ 2 ∂μ ≤ K * n := by
  obtain ⟨U, l, h1, h2, h0, hA⟩ := spec hM.posSemidef
  have hl : ∀ i, 0 < l i := by
    intro i
    refine lt_of_le_of_ne (h0 i) fun h => ?_
    have h3 : (cE μ).det ≠ 0 := hM.det_pos.ne'
    apply h3
    rw [hA, det_mul, det_mul, det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) h.symm]
    simp
  set S : Mt n := diagonal (fun i => (√(l i))⁻¹) * Uᵀ with hS
  set T : Mt n := U * diagonal (fun i => √(l i)) with hT
  have hsq : ∀ i, √(l i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hl i)).ne'
  have hST : S * T = 1 := by
    have : S * T = diagonal (fun i => (√(l i))⁻¹) * (Uᵀ * U) * diagonal (fun i => √(l i)) := by
      simp only [hS, hT, Matrix.mul_assoc]
    rw [this, h2, Matrix.mul_one, diagonal_mul_diagonal]
    simp [hsq]
  have hTS : T * S = 1 := mul_eq_one_comm.1 hST
  have hTT : T * Tᵀ = cE μ := by
    rw [hA, hT, transpose_mul, diagonal_transpose]
    have : U * diagonal (fun i => √(l i)) * (diagonal (fun i => √(l i)) * Uᵀ) =
        U * (diagonal (fun i => √(l i)) * diagonal (fun i => √(l i))) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, diagonal_mul_diagonal]
    simp only [Real.mul_self_sqrt (h0 _)]
  have hSM : S * cE μ * Sᵀ = 1 := by
    have : S * (T * Tᵀ) * Sᵀ = (S * T) * (S * T)ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [← hTT, this, hST]; simp
  have hSS : Sᵀ * S = (cE μ)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have : Sᵀ * S * (T * Tᵀ) = Sᵀ * (S * T) * Tᵀ := by simp only [Matrix.mul_assoc]
    rw [← hTT, this, hST, Matrix.mul_one, ← transpose_mul, hTS]; simp
  obtain ⟨E, hE⟩ := E_equiv hST hTS
  set bv : 𝔼 n := WithLp.toLp 2 (bE μ) with hbv
  have hbvi : ∀ i, bv i = bE μ i := fun i => rfl
  let F : (𝔼 n) → (𝔼 n) := fun x => E x + -(E bv)
  have hF : Measurable F := by fun_prop
  have hFi : ∀ x i, F x i = ∑ j, S i j * (x j - bE μ j) := by
    intro x i
    simp only [F, PiLp.add_apply, PiLp.neg_apply, hE, hbvi, mul_sub, Finset.sum_sub_distrib]
    ring
  have hnF : ∀ x, ‖F x‖ ^ 2 = qE μ x := by
    intro x
    have e1 : (fun i => F x i) = S *ᵥ fun i => x i - bE μ i := by
      ext i; rw [hFi]; rfl
    rw [EuclideanSpace.real_norm_sq_eq, qE, ← hSS, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← e1]
    simp only [dotProduct, sq]
  have hpr : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hci : ∀ i, Integrable (fun x : 𝔼 n => x i) μ := fun i => (Bd.coord hR i).integrable
  have hcij : ∀ i j, Integrable (fun x : 𝔼 n => x i * x j) μ := fun i j =>
    ((Bd.coord hR i).mul (Bd.coord hR j)).integrable
  have hcc : ∀ i j, Integrable (fun x : 𝔼 n => (x i - bE μ i) * (x j - bE μ j)) μ := fun i j =>
    (((Bd.coord hR i).sub (Bd.const _)).mul ((Bd.coord hR j).sub (Bd.const _))).integrable
  have hcM : ∀ i j, ∫ x, (x i - bE μ i) * (x j - bE μ j) ∂μ = cE μ i j := by
    intro i j
    have e1 : (fun x : 𝔼 n => (x i - bE μ i) * (x j - bE μ j)) = fun x =>
        x i * x j - (bE μ j * x i + bE μ i * x j - bE μ i * bE μ j) := by ext x; ring
    have i1 := (hci i).const_mul (bE μ j)
    have i2 := (hci j).const_mul (bE μ i)
    rw [e1, integral_sub (hcij i j) (isub (iadd i1 i2) (integrable_const _)),
      integral_sub (iadd i1 i2) (integrable_const _), integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    change _ - (bE μ j * bE μ i + bE μ i * bE μ j - bE μ i * bE μ j) = _ - bE μ i * bE μ j
    ring
  have key := hK n (μ.map F) (‖(E : (𝔼 n) →L[ℝ] (𝔼 n))‖ * R + ‖E bv‖) (LCD_map hμ E _)
    (by positivity) ?_ ?_ ?_
  · rw [integral_map hF.aemeasurable (by fun_prop)] at key
    simpa only [hnF] using key
  · rw [ae_map_iff hF.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hR] with x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have := (E : (𝔼 n) →L[ℝ] (𝔼 n)).le_opNorm x
    have h5 := mul_le_mul_of_nonneg_left hx (norm_nonneg (E : (𝔼 n) →L[ℝ] (𝔼 n)))
    have h6 : ‖E x‖ ≤ ‖(E : (𝔼 n) →L[ℝ] (𝔼 n))‖ * ‖x‖ := this
    linarith
  · intro i
    rw [integral_map hF.aemeasurable (by fun_prop)]
    simp only [hFi]
    rw [integral_finsetSum _ fun j _ => (isub (hci j) (integrable_const _)).const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub (hci j) (integrable_const _)]
    simp [bE]
  · intro i j
    rw [integral_map hF.aemeasurable (by fun_prop)]
    simp only [hFi, Finset.sum_mul_sum]
    have e1 : (S * cE μ * Sᵀ) i j = if i = j then 1 else 0 := by rw [hSM, Matrix.one_apply]
    have e2 : ∀ k m, (fun x : 𝔼 n => S i k * (x k - bE μ k) * (S j m * (x m - bE μ m))) =
        fun x => S i k * S j m * ((x k - bE μ k) * (x m - bE μ m)) := fun k m => by ext x; ring
    have e3 : ∀ k m, Integrable
        (fun x : 𝔼 n => S i k * (x k - bE μ k) * (S j m * (x m - bE μ m))) μ := fun k m => by
      rw [e2]; exact (hcc k m).const_mul _
    rw [← e1, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ => e3 k m]
    simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun m _ => e3 k m]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [e2, integral_const_mul, hcM]
    ring

/-- averages over balls -/
private theorem E_ball [IsProbabilityMeasure μ] {f : (𝔼 n) → ℝ} (hf : Integrable f μ) :
    Tendsto (fun m : ℕ => ∫ x, f x ∂(cond μ (Metric.closedBall 0 (m : ℝ)))) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  have hB : ∀ m : ℕ, MeasurableSet (Metric.closedBall (0 : 𝔼 n) (m : ℝ)) := fun m =>
    Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone fun m : ℕ => Metric.closedBall (0 : 𝔼 n) (m : ℝ) := fun a b h =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have hU : ⋃ m : ℕ, Metric.closedBall (0 : 𝔼 n) (m : ℝ) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact ⟨m, by simpa using hm⟩
  have h1 := tendsto_setIntegral_of_monotone (μ := μ) hB hmono (f := f) hf.integrableOn
  have h2 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU, setIntegral_univ] at h1
  rw [hU, measure_univ] at h2
  have h3 : Tendsto (fun m : ℕ => μ.real (Metric.closedBall (0 : 𝔼 n) (m : ℝ))) atTop (𝓝 1) := by
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h2
  have h4 := (h3.inv₀ one_ne_zero).mul h1
  simp only [inv_one, one_mul] at h4
  refine h4.congr fun m => ?_
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

private theorem target : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
        normalizedRadiusVariance μ ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK0, hK⟩ := var_bdd
  refine ⟨K, hK0, fun n hn μ h => ?_⟩
  have hprob : IsProbabilityMeasure μ := h.1
  have hLCD : LCD μ := h.2.1
  set B : ℕ → Set (𝔼 n) := fun m => Metric.closedBall 0 (m : ℝ) with hBd
  set ν : ℕ → Measure (𝔼 n) := fun m => cond μ (B m) with hν
  have hB : ∀ m, MeasurableSet (B m) := fun m => Metric.isClosed_closedBall.measurableSet
  have hb : ∀ i, Tendsto (fun m => bE (ν m) i) atTop (𝓝 0) := fun i => by
    have := E_ball (h.2.2.1 i).1
    rwa [(h.2.2.1 i).2] at this
  have hc : Tendsto (fun m => cE (ν m)) atTop (𝓝 (1 : Mt n)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h1 := (E_ball (h.2.2.2 i j).1).sub ((hb i).mul (hb j))
    rw [(h.2.2.2 i j).2, mul_zero, sub_zero] at h1
    exact h1
  have hdet : Tendsto (fun m => (cE (ν m)).det) atTop (𝓝 1) := by
    have h1 : Continuous fun M : Mt n => M.det := by fun_prop
    have h2 := (h1.tendsto 1).comp hc
    rwa [det_one] at h2
  have hinv : Tendsto (fun m => (cE (ν m))⁻¹) atTop (𝓝 (1 : Mt n)) := by
    have h1 : Continuous fun M : Mt n => M.adjugate := by fun_prop
    have h2 := (hdet.inv₀ one_ne_zero).smul ((h1.tendsto 1).comp hc)
    simp only [Matrix.adjugate_one, inv_one, one_smul] at h2
    refine h2.congr fun m => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have hq : ∀ x, Tendsto (fun m => qE (ν m) x) atTop (𝓝 (‖x‖ ^ 2)) := by
    intro x
    have h1 : ∀ i, Tendsto (fun m => x i - bE (ν m) i) atTop (𝓝 (x i)) := fun i => by
      simpa using tendsto_const_nhds.sub (hb i)
    have h2 : Tendsto (fun m => qE (ν m) x) atTop
        (𝓝 (∑ i, x i * ∑ j, (1 : Mt n) i j * x j)) := by
      refine tendsto_finsetSum _ fun i _ => (h1 i).mul (tendsto_finsetSum _ fun j _ => ?_)
      exact ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv i)) j).mul (h1 j)
    convert h2 using 2
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply, sq]
  have hmass : ∀ᶠ m in atTop, 0 < μ.real (B m) := by
    have h1 := E_ball (μ := μ) (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm
    refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
    have h2 : μ (B m) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0.symm
    rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h2] at hm
    simp at hm
  have hmain : ∀ᶠ m in atTop, ∫⁻ x, (B m).indicator
      (fun x => ENNReal.ofReal ((qE (ν m) x - n) ^ 2)) x ∂μ ≤ ENNReal.ofReal (K * n) := by
    filter_upwards [hmass, hdet.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm hd
    have hp : IsProbabilityMeasure (ν m) := cond_prob hm
    have hR : ∀ᵐ x ∂(ν m), ‖x‖ ≤ (m : ℝ) := by
      filter_upwards [ae_cond_mem (hB m)] with x hx
      simpa [hBd] using hx
    have hPD : (cE (ν m)).PosDef := by
      have h1 : cE (ν m) = mF (Sg (ν m)) 0 0 := by
        ext i j
        rw [show mF (Sg (ν m)) 0 0 i j = _ from cJ_F _ _ _ _, cv, mt_zero, mt_zero, mt_zero]
        rfl
      have h2 : (cE (ν m)).PosSemidef := h1 ▸ Sg_psd m.cast_nonneg hR 0 0
      exact h2.posDef_iff_det_ne_zero.2 hd.ne'
    have h1 := E_norm hK (LCD_cond hLCD (hB m) (convex_closedBall _ _) hm) m.cast_nonneg hR hPD
    have hqm : Measurable fun x => (qE (ν m) x - n) ^ 2 := by
      unfold qE dotProduct mulVec dotProduct
      fun_prop
    have hBdq : Bd (ν m) fun x => (qE (ν m) x - n) ^ 2 := by
      have h1 : ∀ i, Bd (ν m) fun x => x i - bE (ν m) i := fun i =>
        (Bd.coord hR i).sub (Bd.const _)
      have h2 : Bd (ν m) (qE (ν m)) := by
        unfold qE dotProduct mulVec dotProduct
        exact Bd.sum _ fun i => (h1 i).mul (Bd.sum _ fun j => (Bd.const _).mul (h1 j))
      have h3 := h2.sub (Bd.const (n : ℝ))
      simp only [sq]
      exact h3.mul h3
    have h2 : ∫⁻ x, ENNReal.ofReal ((qE (ν m) x - n) ^ 2) ∂(ν m) ≤ ENNReal.ofReal (K * n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hBdq.integrable
        (ae_of_all _ fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    rw [lintegral_indicator (hB m)]
    refine le_trans ?_ h2
    change _ ≤ ∫⁻ x, ENNReal.ofReal ((qE (ν m) x - n) ^ 2) ∂((μ (B m))⁻¹ • μ.restrict (B m))
    rw [lintegral_smul_measure]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 prob_le_one)
  have hlim : ∀ x, liminf (fun m => (B m).indicator
      (fun x => ENNReal.ofReal ((qE (ν m) x - n) ^ 2)) x) atTop =
        ENNReal.ofReal ((‖x‖ ^ 2 - n) ^ 2) := by
    intro x
    refine Tendsto.liminf_eq ?_
    have h1 := ENNReal.tendsto_ofReal (((hq x).sub_const (n : ℝ)).pow 2)
    refine h1.congr' ?_
    obtain ⟨m0, hm0⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop m0] with m hm
    have : x ∈ B m := by
      have h3 : (m0 : ℝ) ≤ m := by exact_mod_cast hm
      simpa [hBd] using hm0.trans h3
    rw [indicator_of_mem this]
  have hfin : ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2 - n) ^ 2) ∂μ ≤ ENNReal.ofReal (K * n) := by
    simp only [← hlim]
    refine (lintegral_liminf_le fun m => ?_).trans ?_
    · refine Measurable.indicator ?_ (hB m)
      unfold qE dotProduct mulVec dotProduct
      fun_prop
    · exact liminf_le_of_frequently_le' hmain.frequently
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold normalizedRadiusVariance
  refine ENNReal.div_le_of_le_mul (hfin.trans ?_)
  rw [ENNReal.ofReal_mul hK0.le, ENNReal.ofReal_natCast]

end

/-- **Klartag–Lehec thin-shell variance bound.** There is a real $C > 0$ such that for every
natural number $n \ge 1$ and every isotropic log-concave measure $\mu$ on $\mathbb{R}^n$, the
normalized radius variance $\frac{1}{n} \int (|x|^2 - n)^2 \, d\mu(x)$ is at most $C$.

Source: arXiv:2507.15495v1, Theorem 1.1. The constant is not optimized or made explicit. -/
public theorem klartagLehec2025_variance_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
        normalizedRadiusVariance μ ≤ ENNReal.ofReal C :=
  target

end MathlibExt.Probability.ThinShell
