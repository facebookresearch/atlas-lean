/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Collision probabilities of p-stable locality-sensitive hashing

A seed is a projection vector `a` and a shift `b`, uniform on `[0, w)` for a width `w > 0`,
and the hash of `v` is `⌊(⟪a, v⟫ + b) / w⌋`. The target statement gives the collision
probability for fixed projections, its integral form when the projected difference is a
scaled copy of a fixed law, and the closed forms for a standard Gaussian projection
(`p = 2`, Euclidean distance) and for i.i.d. standard Cauchy coordinates (`p = 1`, `ℓ₁`
distance), together with the positivity, strict monotonicity and locality sensitivity of
both families.

## References

* Mayur Datar, Nicole Immorlica, Piotr Indyk and Vahab S. Mirrokni,
  *Locality-Sensitive Hashing Scheme Based on p-Stable Distributions*, Proceedings of the
  20th Annual Symposium on Computational Geometry (SoCG 2004), §§3.1, 3.2 and 4.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal ProbabilityTheory

/-- The law of the shift of a p-stable hash of width `w`: Lebesgue measure on `ℝ`
conditioned on `[0, w)`, the uniform law on `[0, w)` when `w > 0`. -/
noncomputable def pStableShiftLaw (w : ℝ) : Measure ℝ :=
  volume[|Set.Ico 0 w]

/-- The p-stable hash of width `w` on a real inner product space: the seed `(a, b)` sends
`v` to `⌊(⟪a, v⟫ + b) / w⌋`. -/
noncomputable def pStableHash {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ) (s : E × ℝ) (v : E) : ℤ :=
  ⌊(⟪s.1, v⟫ + s.2) / w⌋

/-- The p-stable hash of width `w` on `ℝ^d` with the coordinate dot product: the seed
`(a, b)` sends `v` to `⌊(∑ i, a i * v i + b) / w⌋`. -/
noncomputable def pStableCoordHash {d : ℕ} (w : ℝ) (s : (Fin d → ℝ) × ℝ) (v : Fin d → ℝ) :
    ℤ :=
  ⌊(∑ i, s.1 i * v i + s.2) / w⌋

/-- The collision probability of the Gaussian (`p = 2`) hash of width `w` at distance `c`:
`∫₀ʷ (2 / c) φ(t / c) (1 - t / w) dt`, with `φ` the standard normal density. -/
noncomputable def gaussianCollisionProb (w c : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..w, 2 / c * gaussianPDFReal 0 1 (t / c) * (1 - t / w)

/-- The collision probability of the Cauchy (`p = 1`) hash of width `w` at distance `c`:
`(2 / π) arctan (w / c) - (c / (π w)) log (1 + w² / c²)`. -/
noncomputable def cauchyCollisionProb (w c : ℝ) : ℝ :=
  2 / π * arctan (w / c) - c / (π * w) * log (1 + w ^ 2 / c ^ 2)

/-- **Collision probabilities of p-stable locality-sensitive hashing.** Let `w > 0`, let the
shift `b` be uniform on `[0, w)` (`pStableShiftLaw w`), independent of the projection
vector `a`, and let `pStableHash w (a, b) v = ⌊(⟪a, v⟫ + b) / w⌋` on a real inner product
space `E`.

1. For fixed reals `x, y`, `⌊(x + b) / w⌋ = ⌊(y + b) / w⌋` with probability
   `max 0 (1 - |x - y| / w)`.
2. For any probability law `ν` of `a` on `E`, any points `u, v` and any `c ≥ 0` such that
   `⟪a, u - v⟫` has the law of `c * Z` with `Z` of probability law `μ` on `ℝ`, the
   collision probability of `u` and `v` is `∫ max 0 (1 - c |z| / w) dμ(z)`.
3. (`p = 2`.) If `E` is finite-dimensional and `a` has the standard Gaussian law
   `stdGaussian E`, then for `u ≠ v` with `c = ‖u - v‖` the collision probability is
   `gaussianCollisionProb w c`, the integral `∫₀ʷ (2 / c) φ(t / c) (1 - t / w) dt`, and this
   equals `P(|Z| ≤ w / c) - 2c / (√(2π) w) * (1 - exp (-w² / (2c²)))` for `Z` standard
   normal.
4. (`p = 1`.) On `ℝ^d`, with coordinates of `a` i.i.d. standard Cauchy
   (`cauchyMeasure 0 1`) and the coordinate dot product, `∑ i, a i * (u i - v i)` is Cauchy
   with location `0` and scale `c = ∑ i, |u i - v i|`, and for `u ≠ v` the collision
   probability is `cauchyCollisionProb w c`, that is
   `(2 / π) arctan (w / c) - (c / (π w)) log (1 + w² / c²)`.
5. Both `c ↦ gaussianCollisionProb w c` and `c ↦ cauchyCollisionProb w c` are strictly
   positive and strictly decreasing on `c > 0`. Hence, for `0 < d₁ < d₂`, the Gaussian
   family satisfies the conditions of locality sensitivity for `‖u - v‖` with bounds
   `gaussianCollisionProb w d₁` and `gaussianCollisionProb w d₂`, and the Cauchy family
   for `∑ i, |u i - v i|` with bounds `cauchyCollisionProb w d₁` and
   `cauchyCollisionProb w d₂`: every collision event is measurable, pairs at distance at
   most `d₁` collide with probability at least the first bound, and pairs at distance at
   least `d₂` with probability at most the second. These are the clauses of
   `IsLocalitySensitive` other than `d₁ < d₂`, written out because that definition asks
   for a finite type of hash values and these hashes take values in `ℤ`.

Probabilities are real numbers, read with `ENNReal.toReal`.

Source: Datar, Immorlica, Indyk and Mirrokni (SoCG 2004): §3.1 for the 1-stability of the
Cauchy law and the 2-stability of the Gaussian law; §3.2 for the hash family, with the
shift uniform on `[0, r]`, and the integral form of the collision probability with `f_p`
the density of the absolute value of a p-stable variable; §4.1 for the two closed forms.
The source asserts without proof that the collision probability decreases monotonically
in `c` and that the family is then sensitive with `p₁ = p(1)`, `p₂ = p(c)`. The source
does not prove the fixed-projection formula (item 1), the strict positivity, or the
strictness of the decrease. -/
public theorem_wanted pStableHash_collision_probability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {w : ℝ} (hw : 0 < w) :
    (∀ x y : ℝ,
      (pStableShiftLaw w {b | ⌊(x + b) / w⌋ = ⌊(y + b) / w⌋}).toReal =
        max 0 (1 - |x - y| / w)) ∧
    (∀ (ν : Measure E) [IsProbabilityMeasure ν] (μ : Measure ℝ) [IsProbabilityMeasure μ]
        (c : ℝ) (u v : E), 0 ≤ c →
      ν.map (fun a => ⟪a, u - v⟫) = μ.map (fun z => c * z) →
      ((ν.prod (pStableShiftLaw w)) {s | pStableHash w s u = pStableHash w s v}).toReal =
        ∫ z, max 0 (1 - c * |z| / w) ∂μ) ∧
    (∀ [FiniteDimensional ℝ E] (u v : E), u ≠ v →
      (((stdGaussian E).prod (pStableShiftLaw w))
          {s | pStableHash w s u = pStableHash w s v}).toReal =
        gaussianCollisionProb w ‖u - v‖ ∧
      gaussianCollisionProb w ‖u - v‖ =
        (gaussianReal 0 1 {z | |z| ≤ w / ‖u - v‖}).toReal -
          2 * ‖u - v‖ / (√(2 * π) * w) * (1 - exp (-w ^ 2 / (2 * ‖u - v‖ ^ 2)))) ∧
    (∀ (d : ℕ) (u v : Fin d → ℝ),
      (Measure.pi fun _ : Fin d => cauchyMeasure 0 1).map
          (fun a => ∑ i, a i * (u i - v i)) =
        cauchyMeasure 0 (∑ i, ‖u i - v i‖₊) ∧
      (u ≠ v →
        (((Measure.pi fun _ : Fin d => cauchyMeasure 0 1).prod (pStableShiftLaw w))
            {s | pStableCoordHash w s u = pStableCoordHash w s v}).toReal =
          cauchyCollisionProb w (∑ i, |u i - v i|))) ∧
    (∀ c > 0, 0 < gaussianCollisionProb w c) ∧
    StrictAntiOn (gaussianCollisionProb w) (Set.Ioi 0) ∧
    (∀ c > 0, 0 < cauchyCollisionProb w c) ∧
    StrictAntiOn (cauchyCollisionProb w) (Set.Ioi 0) ∧
    (∀ [FiniteDimensional ℝ E] (d₁ d₂ : ℝ), 0 < d₁ → d₁ < d₂ → ∀ u v : E,
      let s := {σ : E × ℝ | pStableHash w σ u = pStableHash w σ v}
      MeasurableSet s ∧
        (‖u - v‖ ≤ d₁ →
          gaussianCollisionProb w d₁ ≤ (((stdGaussian E).prod (pStableShiftLaw w)) s).toReal) ∧
        (d₂ ≤ ‖u - v‖ →
          (((stdGaussian E).prod (pStableShiftLaw w)) s).toReal ≤ gaussianCollisionProb w d₂)) ∧
    (∀ (d : ℕ) (d₁ d₂ : ℝ), 0 < d₁ → d₁ < d₂ → ∀ u v : Fin d → ℝ,
      let s := {σ : (Fin d → ℝ) × ℝ | pStableCoordHash w σ u = pStableCoordHash w σ v}
      MeasurableSet s ∧
        (∑ i, |u i - v i| ≤ d₁ →
          cauchyCollisionProb w d₁ ≤
            (((Measure.pi fun _ : Fin d => cauchyMeasure 0 1).prod (pStableShiftLaw w)) s).toReal) ∧
        (d₂ ≤ ∑ i, |u i - v i| →
          (((Measure.pi fun _ : Fin d => cauchyMeasure 0 1).prod (pStableShiftLaw w)) s).toReal ≤
            cauchyCollisionProb w d₂))

end Cslib.Algorithms.Lean.LocalitySensitiveHashing
