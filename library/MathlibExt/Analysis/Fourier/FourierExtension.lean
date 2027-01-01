/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The Fourier extension operator of a compact smooth hypersurface

For a measure `σ` on `ℝ^d`, the Fourier extension of a function `g : ℝ^d → ℂ` is the function on
`ℝ^d` whose value at `x` is the integral of `g(ξ) e^{2πi⟪x, ξ⟫}` against `σ`, read as `0` when the
integrand is not integrable; for a `σ`-integrable `g` it is the inverse Fourier transform of the
complex measure `g σ` (`MathlibExt.Analysis.Fourier.fourierExtensionOfMeasure`). For the
finite smooth surface measure `σ` of a compact smooth hypersurface `S = Set.range ι` of `ℝ^d`
(`d ≥ 2`), it is the Fourier extension operator of `S` on `σ`-integrable functions
(`fourierExtension`). That operator is the adjoint of the operator that restricts the Fourier
transform of a function on `ℝ^d` to `S`, so bounds for it from `L^q(σ)` to `L^p(ℝ^d)` are the dual
form of Fourier restriction estimates.

## Main definitions

* `MathlibExt.Analysis.Fourier.fourierExtensionOfMeasure`: the Fourier extension of a function
  against any measure on `ℝ^d`.
* `fourierExtension`: the Fourier extension operator of a compact smooth hypersurface, given by
  the general one, with its specification.
* `MathlibExt.Analysis.Fourier.IsTransversalHypersurfaceFamily`: `ν`-transversality of `d`
  compact smooth hypersurface patches with unit normal fields.
* `MathlibExt.Analysis.Fourier.multilinearExtensionGeometricMean`: the geometric-mean quantity
  used in the `d`-linear restriction estimate, built from the `d` Fourier extensions.

## Implementation notes

* `MathlibExt.Analysis.Fourier.fourierExtensionOfMeasure_apply` gives the defining formula, and
  `MathlibExt.Analysis.Fourier.fourierExtensionOfMeasure_eq_fourierIntegral` identifies the
  general definition with Mathlib's `VectorFourier.fourierIntegral` for the character
  `Real.fourierChar` and the bilinear form `-innerₗ`, the convention of the inverse Fourier
  transform `𝓕⁻`.

## References

* [T. Tao, *Some recent progress on the Restriction conjecture* (§3, p. 4, the formula after
  (5))][tao2003restriction], where the operator is written `(F dσ)∨` for a smooth `F` on a
  compact subset with nonempty interior of the sphere, the paraboloid or the cone, with its
  canonical measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff Manifold

namespace MathlibExt.Analysis.Fourier

/-- **Fourier extension of a function against a measure.** Let $d$ be a natural number, let
$\sigma$ be a measure on the Euclidean space $\mathbb R^d$, and let $g$ be a function from
$\mathbb R^d$ to the complex numbers. The Fourier extension of $g$ against $\sigma$ is the
function $E_\sigma g$ on $\mathbb R^d$ given by
$E_\sigma g(x) = \int g(\xi)\, e^{2\pi i \langle x, \xi \rangle}\, d\sigma(\xi)$ for every
$x \in \mathbb R^d$, where $\langle x, \xi \rangle$ is the Euclidean inner product. The integral
is read as $0$ when its integrand is not integrable with respect to $\sigma$. When $g$ is
integrable with respect to $\sigma$, $E_\sigma g$ is the inverse Fourier transform of the complex
measure $g\,\sigma$.

Source: [T. Tao, *Some recent progress on the Restriction conjecture* (§3, p. 4, the formula
after (5))][tao2003restriction], where it is written $(F\,d\sigma)^\vee$ for a smooth function $F$
on a compact subset with nonempty interior of the sphere, the paraboloid or the cone, with its
canonical measure; here the measure and the function are arbitrary. -/
noncomputable def fourierExtensionOfMeasure {d : ℕ} (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ, g ξ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) ∂σ

-- The defining formula of the Fourier extension against a measure.
theorem fourierExtensionOfMeasure_apply {d : ℕ} (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExtensionOfMeasure σ g x =
      ∫ ξ, g ξ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) ∂σ :=
  rfl

-- The Fourier extension against a measure is Mathlib's vector Fourier integral with the character
-- `t ↦ e^{2πit}` and the bilinear form `-⟪·, ·⟫`, the convention of the inverse transform `𝓕⁻`.
theorem fourierExtensionOfMeasure_eq_fourierIntegral {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierExtensionOfMeasure σ g x =
      VectorFourier.fourierIntegral Real.fourierChar σ
        (-innerₗ (EuclideanSpace ℝ (Fin d))) g x := by
  simp only [fourierExtensionOfMeasure, VectorFourier.fourierIntegral, LinearMap.neg_apply,
    neg_neg, innerₗ_apply_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [real_inner_comm x ξ, mul_comm]

end MathlibExt.Analysis.Fourier

namespace MathlibExt.Analysis.FourierExtensionWanted

/-- **Fourier extension operator for a compact smooth hypersurface.** Let `d ≥ 2`,
let `ι : M → ℝ^d` be a smooth embedding of a `(d - 1)`-dimensional manifold `M` into
Euclidean space `ℝ^d`, with compact image `S = Set.range ι`. For the finite smooth
surface measure `σ = β dH^{d-1}|_S`,
construct the operator `E_S` with the pointwise defining formula
`E_S g(x) = ∫ g(ξ) exp(2π i ⟪x, ξ⟫) dσ(ξ)` for every `σ`-integrable `g`.
This is also called the adjoint Fourier restriction operator.

The smooth embedding has a `(d - 1)`-dimensional model with corners, allowing
boundary. The density is nonnegative on `S`, smooth and compactly supported
in its manifold coordinates. Inputs are integrable ambient representatives
of functions on `S`; the defining integral is independent of the choice of
`σ`-almost-everywhere representative. Hausdorff measure uses Mathlib's
normalization, whose fixed factor can be absorbed into the density.

Sources: E. M. Stein, *Harmonic Analysis* (1993), Ch. IX, §2, pp. 386–390,
https://doi.org/10.1515/9781400883929. -/
public noncomputable def fourierExtension {d : ℕ} (_hd : 2 ≤ d)
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1))) H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (ι : M → EuclideanSpace ℝ (Fin d))
    (_hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ι)
    (_hS : IsCompact (Set.range ι))
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (_hβ_nonneg : ∀ ξ ∈ Set.range ι, 0 ≤ β ξ)
    (_hβ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (β ∘ ι))
    (_hβ_support : HasCompactSupport (β ∘ ι))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (_hσ : σ = ((Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict
      (Set.range ι)).withDensity (fun ξ ↦ ENNReal.ofReal (β ξ))) :
    { E : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ } →
        EuclideanSpace ℝ (Fin d) → ℂ //
      ∀ (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ })
        (x : EuclideanSpace ℝ (Fin d)),
        E g x = ∫ ξ, g.1 ξ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) ∂σ } :=
  ⟨fun g => MathlibExt.Analysis.Fourier.fourierExtensionOfMeasure σ g.1,
    fun _ _ => by
      -- The statement keeps these instance binders, though the formula itself needs neither.
      have _ : IsManifold I ∞ M := inferInstance
      have _ : IsFiniteMeasure σ := inferInstance
      rfl⟩

end MathlibExt.Analysis.FourierExtensionWanted

namespace MathlibExt.Analysis.Fourier

/-- **Transversal hypersurface patches.** Let `d ≥ 2` and `ν > 0`. For `j = 1, …, d` let
`ιⱼ : Mⱼ → ℝ^d` be a smooth embedding of a `(d - 1)`-dimensional manifold with compact image, the
patch `Sⱼ = Set.range ιⱼ`, and let `nⱼ` be a smooth unit normal vector field on `Sⱼ`: at each point
it has norm one and is orthogonal to the image of the tangent space under the derivative of `ιⱼ`.
The family `(S₁, …, S_d)` is `ν`-transversal if for every choice of points
`ξⱼ ∈ Sⱼ`, the determinant of the matrix whose columns are `n₁(ξ₁), …, n_d(ξ_d)` has absolute
value at least `ν`.

The normal fields are ambient functions, of which only the values on the patches matter. The
surface measures that equip the patches play no part in this condition; they enter the
geometric mean of the `d` Fourier extensions, `multilinearExtensionGeometricMean`.

Source: J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya
conjectures*, Acta Math. 196 (2006), 261–302, §1,
https://doi.org/10.1007/s11511-006-0006-4. -/
def IsTransversalHypersurfaceFamily {d : ℕ} (_hd : 2 ≤ d) (ν : ℝ) (_hν : 0 < ν)
    {H : Fin d → Type*} [∀ j, TopologicalSpace (H j)]
    (I : ∀ j, ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1))) (H j))
    {M : Fin d → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace (H j) (M j)]
    [∀ j, IsManifold (I j) ∞ (M j)]
    (ι : ∀ j, M j → EuclideanSpace ℝ (Fin d))
    (_hι : ∀ j, Manifold.IsSmoothEmbedding (I j) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (ι j))
    (_hS : ∀ j, IsCompact (Set.range (ι j)))
    (n : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_hn_unit : ∀ j (x : M j), ‖n j (ι j x)‖ = 1)
    (_hn_normal : ∀ j (x : M j) (v : TangentSpace (I j) x),
      inner ℝ (n j (ι j x)) (mfderiv (I j) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (ι j) x v) = 0)
    (_hn_smooth : ∀ j, ContMDiff (I j) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (n j ∘ ι j)) : Prop :=
  ∀ ξ : ∀ j, M j, ν ≤ |(Matrix.of fun i k => n k (ι k (ξ k)) i).det|

/-- **The geometric mean of `d` Fourier extensions.** Let `d ≥ 2`. For `j = 1, …, d` let
`Sⱼ = Set.range ιⱼ` be a compact smooth hypersurface patch of `ℝ^d` with finite smooth surface
measure `σⱼ = βⱼ dH^{d-1}|_{Sⱼ}`, and let `gⱼ ∈ L²(Sⱼ, σⱼ)`. The geometric-mean quantity used in
the `d`-linear restriction estimate sends `(g₁, …, g_d)` to the function on `ℝ^d` whose value at
`x` is `∏ⱼ |E_{Sⱼ} gⱼ(x)|^{1/d}`, where `E_{Sⱼ}` is the Fourier extension operator of `Sⱼ`
(`MathlibExt.Analysis.FourierExtensionWanted.fourierExtension`), applied to `gⱼ`, which is
`σⱼ`-integrable since `σⱼ` is finite. The quantity is not linear in each input.

Source: J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya
conjectures*, Acta Math. 196 (2006), 261–302, §1,
https://doi.org/10.1007/s11511-006-0006-4. -/
noncomputable def multilinearExtensionGeometricMean {d : ℕ} (hd : 2 ≤ d)
    {H : Fin d → Type*} [∀ j, TopologicalSpace (H j)]
    (I : ∀ j, ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1))) (H j))
    {M : Fin d → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace (H j) (M j)]
    [∀ j, IsManifold (I j) ∞ (M j)]
    (ι : ∀ j, M j → EuclideanSpace ℝ (Fin d))
    (hι : ∀ j, Manifold.IsSmoothEmbedding (I j) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (ι j))
    (hS : ∀ j, IsCompact (Set.range (ι j)))
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hβ_nonneg : ∀ j, ∀ ξ ∈ Set.range (ι j), 0 ≤ β j ξ)
    (hβ_smooth : ∀ j, ContMDiff (I j) 𝓘(ℝ, ℝ) ∞ (β j ∘ ι j))
    (hβ_support : ∀ j, HasCompactSupport (β j ∘ ι j))
    (σ : Fin d → Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsFiniteMeasure (σ j)]
    (hσ : ∀ j, σ j = ((Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict
      (Set.range (ι j))).withDensity (fun ξ ↦ ENNReal.ofReal (β j ξ)))
    (g : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) (hg : ∀ j, MemLp (g j) 2 (σ j))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j, ‖(MathlibExt.Analysis.FourierExtensionWanted.fourierExtension hd (I j) (ι j) (hι j)
      (hS j) (β j) (hβ_nonneg j) (hβ_smooth j) (hβ_support j) (σ j) (hσ j)).1
      ⟨g j, (hg j).integrable one_le_two⟩ x‖ ^ ((1 : ℝ) / d)

end MathlibExt.Analysis.Fourier
