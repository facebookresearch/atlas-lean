/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bourgain spaces

This module constructs, for $d \in \mathbb{N}$, real exponents $s, b$ and continuous dispersion
relations $h$ on the duals $\mathbb{R}^d$ and $\mathbb{Z}^d$, the Bourgain spaces $X^{s,b}$ of the
Euclidean space $\mathbb{R}^d$ and of the torus $(\mathbb{R}/\mathbb{Z})^d$, together with their
restrictions to intervals of time, as closed subspaces of $L^2$ and their quotients.

The definitions keep the full names of the wanted statement they provide.
-/

namespace MathlibExt.Analysis.BourgainSpaceWanted

open MeasureTheory
open scoped FourierTransform

@[expose] public noncomputable section

-- The Euclidean space ℝ^d of spatial variables.
@[nolint docBlame]
abbrev Spatial (d : ℕ) := EuclideanSpace ℝ (Fin d)

-- Schwartz functions of time and space, the core of the Euclidean and periodized models.
@[nolint docBlame]
abbrev Core (d : ℕ) := SchwartzMap (Spatial (d + 1)) ℂ

-- The point of ℝ^(d+1) with time coordinate `t` followed by the coordinates of `x`.
@[nolint docBlame]
def spacetimePoint (d : ℕ) (t : ℝ) (x : Spatial d) : Spatial (d + 1) :=
  WithLp.toLp 2 (Fin.cons t (fun i => x i))

-- A Schwartz function read as a function of time and Euclidean space.
@[nolint docBlame]
def euclideanCore (d : ℕ) (u : Core d) (t : ℝ) (x : Spatial d) : ℂ :=
  u (spacetimePoint d t x)

-- The spatial periodization of a Schwartz function, as a function of time and the torus.
@[nolint docBlame]
def torusCore (d : ℕ) (u : Core d) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' n : Fin d → ℤ, u (spacetimePoint d t
    (WithLp.toLp 2 (fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).val + (n i : ℝ))))

-- The space-time Fourier transform of a core function, read on frequencies `(τ, ξ)`.
@[nolint docBlame]
def euclideanFourier (d : ℕ) (u : Core d) (z : ℝ × Spatial d) : ℂ :=
  (𝓕 u) (spacetimePoint d z.1 z.2)

-- The time Fourier transform of the torus Fourier coefficients of the periodization.
@[nolint docBlame]
def torusFourier (d : ℕ) (u : Core d) (z : ℝ × (Fin d → ℤ)) : ℂ :=
  𝓕 (fun t : ℝ => UnitAddTorus.mFourierCoeff (torusCore d u t) z.2) z.1

-- The Japanese bracket `⟨r⟩ = sqrt(1 + r²)`.
@[nolint docBlame]
def bracket (r : ℝ) : ℝ := Real.sqrt (1 + r ^ 2)

-- A Fourier transform weighted by `⟨radius ξ⟩^s ⟨τ - h ξ⟩^b`.
@[nolint docBlame]
def weightedFourier {Ξ : Type} (s b : ℝ) (h radius : Ξ → ℝ)
    (F : ℝ × Ξ → ℂ) (z : ℝ × Ξ) : ℂ :=
  ((bracket (radius z.2)) ^ s * (bracket (z.1 - h z.2)) ^ b : ℝ) • F z

-- A global closed subspace of `L²` and, for each set of times, a closed subspace of it.
@[nolint docBlame]
structure BourgainModel (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) where
  globalSpace : ClosedSubmodule ℂ (Lp ℂ 2 ((volume : Measure ℝ).prod ν))
  vanishing : Set ℝ → ClosedSubmodule ℂ globalSpace

attribute [nolint docBlame] BourgainModel.globalSpace BourgainModel.vanishing

-- The conditions of the specification on a model, for given weights, transforms and cores.
@[nolint docBlame]
def IsBourgainModel {Ξ M S : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (s b : ℝ) (h radius : Ξ → ℝ) (F : S → ℝ × Ξ → ℂ)
    (eval : S → ℝ → M → ℂ) (X : BourgainModel Ξ ν) : Prop :=
  X.globalSpace = (Submodule.span ℂ
    {v : Lp ℂ 2 ((volume : Measure ℝ).prod ν) | ∃ u : S,
      ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
        v = hu.toLp (weightedFourier s b h radius (F u))}).closure ∧
  CompleteSpace X.globalSpace ∧
  (∀ (u : S) (hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν))
      (v : X.globalSpace),
    (v : Lp ℂ 2 ((volume : Measure ℝ).prod ν)) = hu.toLp (weightedFourier s b h radius (F u)) →
    ‖v‖ = Real.sqrt (∫ z : ℝ × Ξ,
      (bracket (radius z.2)) ^ (2 * s) *
        (bracket (z.1 - h z.2)) ^ (2 * b) * ‖F u z‖ ^ 2 ∂(volume : Measure ℝ).prod ν)) ∧
  ∀ I : Set ℝ, I.Nonempty → Set.OrdConnected I → (IsOpen I ∨ IsClosed I) →
    X.vanishing I = (Submodule.span ℂ
      {v : X.globalSpace | ∃ u : S,
        ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
          (v : Lp ℂ 2 ((volume : Measure ℝ).prod ν)) =
            hu.toLp (weightedFourier s b h radius (F u)) ∧
          ∀ t ∈ I, ∀ x : M, eval u t x = 0}).closure ∧
    ∀ q : X.globalSpace ⧸ (X.vanishing I).toSubmodule,
      ‖q‖ = sInf {r : ℝ | ∃ v : X.globalSpace,
        (Submodule.Quotient.mk v : X.globalSpace ⧸ (X.vanishing I).toSubmodule) = q ∧
        r = ‖v‖}

end

noncomputable section Construction

-- The squared norm of a weighted value.
private theorem norm_weightedFourier_sq {Ξ : Type} (s b : ℝ) (h radius : Ξ → ℝ) (G : ℝ × Ξ → ℂ)
    (z : ℝ × Ξ) :
    ‖weightedFourier s b h radius G z‖ ^ 2 =
      (bracket (radius z.2)) ^ (2 * s) * (bracket (z.1 - h z.2)) ^ (2 * b) * ‖G z‖ ^ 2 := by
  have h1 : 0 < bracket (radius z.2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < bracket (z.1 - h z.2) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 ≤ (bracket (radius z.2)) ^ s * (bracket (z.1 - h z.2)) ^ b := by positivity
  rw [weightedFourier, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_pow, mul_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le]
  push_cast
  ring_nf

-- The norm of the class of a weighted image in `L²`.
private theorem norm_toLp_weightedFourier {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (s b : ℝ)
    (h radius : Ξ → ℝ) (G : ℝ × Ξ → ℂ)
    (hG : MemLp (weightedFourier s b h radius G) 2 ((volume : Measure ℝ).prod ν)) :
    ‖hG.toLp (weightedFourier s b h radius G)‖ = Real.sqrt (∫ z : ℝ × Ξ,
      (bracket (radius z.2)) ^ (2 * s) *
        (bracket (z.1 - h z.2)) ^ (2 * b) * ‖G z‖ ^ 2 ∂(volume : Measure ℝ).prod ν) := by
  rw [Lp.norm_toLp, hG.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_weightedFourier_sq]
  rw [Real.sqrt_eq_rpow, one_div]

-- The quotient norm as an infimum over the fibre.
private theorem norm_quotient_eq_sInf {E : Type} [SeminormedAddCommGroup E] [Module ℂ E]
    (T : Submodule ℂ E) (q : E ⧸ T) :
    ‖q‖ = sInf {r : ℝ | ∃ v : E, (Submodule.Quotient.mk v : E ⧸ T) = q ∧ r = ‖v‖} := by
  rw [show ‖q‖ = Metric.infDist 0 {m : E | (Submodule.Quotient.mk m : E ⧸ T) = q} from rfl,
    Metric.infDist_eq_iInf]
  have : {r : ℝ | ∃ v : E, (Submodule.Quotient.mk v : E ⧸ T) = q ∧ r = ‖v‖} =
      (fun v : E => ‖v‖) '' {m : E | (Submodule.Quotient.mk m : E ⧸ T) = q} := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  rw [this, sInf_image']
  simp [dist_zero_left]

variable {Ξ M S : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) (s b : ℝ) (h radius : Ξ → ℝ)
  (F : S → ℝ × Ξ → ℂ) (eval : S → ℝ → M → ℂ)

-- The closed span of the weighted images of the core functions.
private def globalSpaceOf : ClosedSubmodule ℂ (Lp ℂ 2 ((volume : Measure ℝ).prod ν)) :=
  (Submodule.span ℂ
    {v : Lp ℂ 2 ((volume : Measure ℝ).prod ν) | ∃ u : S,
      ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
        v = hu.toLp (weightedFourier s b h radius (F u))}).closure

-- The model: the closed span of the weighted images, and for each set of times the closed span
-- of the images of the core functions that vanish at those times.
private def model : BourgainModel Ξ ν where
  globalSpace := globalSpaceOf ν s b h radius F
  vanishing I := (Submodule.span ℂ
      {v : globalSpaceOf ν s b h radius F | ∃ u : S,
        ∃ hu : MemLp (weightedFourier s b h radius (F u)) 2 ((volume : Measure ℝ).prod ν),
          (v : Lp ℂ 2 ((volume : Measure ℝ).prod ν)) =
            hu.toLp (weightedFourier s b h radius (F u)) ∧
          ∀ t ∈ I, ∀ x : M, eval u t x = 0}).closure

private theorem isBourgainModel_model :
    IsBourgainModel ν s b h radius F eval (model ν s b h radius F eval) := by
  refine ⟨rfl, inferInstance, fun u hu v hv => ?_, fun I _ _ _ => ⟨rfl, fun q => ?_⟩⟩
  · rw [show ‖v‖ = ‖(v : Lp ℂ 2 ((volume : Measure ℝ).prod ν))‖ from rfl, hv,
      norm_toLp_weightedFourier]
  · exact norm_quotient_eq_sInf _ q

end Construction

public noncomputable section

/-- **Bourgain Fourier restriction norm space `X^{s,b}`.** For real `s,b` and continuous
real dispersions on the duals of `ℝ^d` and `(ℝ/ℤ)^d`, respectively, the two components
are the Hilbert completions of the finite-norm Schwartz cores with
`‖u‖² = ∫_ℝ ∫_{M̂} ⟨ξ⟩^{2s} ⟨τ-h(ξ)⟩^{2b} |ũ(τ,ξ)|² dξ dτ`,
where `⟨r⟩ = sqrt(1+r²)` and
`ũ(τ,ξ) = ∫_ℝ ∫_M u(t,x) exp(-2πi(tτ+x·ξ)) dx dt`.
The Euclidean dual has Lebesgue measure, and the integer dual has counting measure.
The torus core consists of spatial periodizations of Euclidean Schwartz functions;
its transform uses the normalized unit-torus Fourier coefficients and the time Fourier
transform. Each completion is realized as the closed span of its weighted Fourier image
in `L²`, with the inherited Hilbert norm. The closed span uses only core functions whose weighted
Fourier transforms belong to `L²`.

For every nonempty open or closed interval `I`, including a closed singleton, restriction
means the completed quotient by the closed span of core functions vanishing on `I`.
Thus `X^{s,b}(I) = X^{s,b}/N_I`, and its norm is
`‖q‖ = inf {‖v‖ : v ∈ X^{s,b}, v + N_I = q}` over all global extensions.
This completion-of-core-restrictions convention specifies restriction without assigning
pointwise values to arbitrary completed elements.

Source: J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets
and applications to nonlinear evolution equations, Part I: Schrödinger equations* (1993),
[DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).

Source: T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis* (2006), §2.6 (global
weighted norms, in the author's Fourier convention),
[DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106). -/
def bourgainSpace (d : ℕ) (s b : ℝ)
    (hE : Spatial d → ℝ) (_hE : Continuous hE)
    (hT : (Fin d → ℤ) → ℝ) (_hT : Continuous hT) :
    {X : BourgainModel (Spatial d) volume //
      IsBourgainModel volume s b hE (fun ξ => ‖ξ‖)
        (euclideanFourier d) (euclideanCore d) X} ×
    {X : BourgainModel (Fin d → ℤ) Measure.count //
      IsBourgainModel Measure.count s b hT
        (fun ξ => ‖(WithLp.toLp 2 (fun i => (ξ i : ℝ)) : Spatial d)‖)
        (torusFourier d) (torusCore d) X} :=
  (⟨model volume s b hE (fun ξ => ‖ξ‖) (euclideanFourier d) (euclideanCore d),
      isBourgainModel_model _ _ _ _ _ _ _⟩,
    ⟨model Measure.count s b hT
        (fun ξ => ‖(WithLp.toLp 2 (fun i => (ξ i : ℝ)) : Spatial d)‖) (torusFourier d)
        (torusCore d),
      isBourgainModel_model _ _ _ _ _ _ _⟩)

end

end MathlibExt.Analysis.BourgainSpaceWanted
