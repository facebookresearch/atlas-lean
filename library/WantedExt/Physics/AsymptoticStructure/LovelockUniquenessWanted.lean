/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # Lovelock's uniqueness theorem for the Einstein tensor

Metrics are given in coordinates on open subsets of `ℝ⁴`. A second-order jet of a metric at a
point is the triple `(g_cd, ∂_e g_cd, ∂_e ∂_f g_cd)` of arrays of real numbers.
-/

open Set Matrix MetaMathlibExt
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

@[expose] public section

/-- The space of second-order metric jets in dimension four: triples
`(g_cd, ∂_e g_cd, ∂_e ∂_f g_cd)`, indexed as `j.1 c d`, `j.2.1 e c d`, `j.2.2 e f c d`. -/
abbrev asMetricJetSpace : Type :=
  (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- The second-order jet of a metric `g` at `x`: `(g_cd(x), ∂_e g_cd(x), ∂_e ∂_f g_cd(x))`. -/
noncomputable def asMetricJet (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    asMetricJetSpace :=
  (fun c d => g x c d,
    fun e c d => fderiv ℝ (fun y => g y c d) x (Pi.single e 1),
    fun e f c d =>
      fderiv ℝ (fun z => fderiv ℝ (fun y => g y c d) z (Pi.single f 1)) x (Pi.single e 1))

/-- The pullback of a metric under a coordinate change `φ`: `(φ^* g)(x) = Jᵀ g(φ(x)) J` with
`J = MetaMathlibExt.jacobianMatrix φ x`, the matrix `J_ij = ∂_j φ_i(x)`. -/
noncomputable def asPullbackMetric (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (φ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (jacobianMatrix φ x)ᵀ * g (φ x) * jacobianMatrix φ x

/-- The contravariant Einstein tensor `G^{ab} = g^{ac} g^{bd} (R_cd - (1/2) R g_cd)` of a
metric in coordinates. -/
noncomputable def asCoordEinsteinUp (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (g x)⁻¹ * (Matrix.of (asCoordRicci g x) - (asCoordScalar g x / 2) • g x) * (g x)⁻¹

/-- The divergence `∇_a A^{ab} = ∂_a A^{ab} + Γ^a_{ac} A^{cb} + Γ^b_{ac} A^{ac}` of a
contravariant two-tensor field `A` in the metric `g`. -/
noncomputable def asCoordDivUp (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (b : Fin 4) : ℝ :=
  ∑ a, fderiv ℝ (fun y => A y a b) x (Pi.single a 1) +
    ∑ a, ∑ c, (coordChristoffel g x a a c * A x c b + coordChristoffel g x b a c * A x a c)

/-- A smooth pseudo-Riemannian metric of signature `s` in coordinates on `V`, for `s i = ±1`:
components `C^∞` on `V` and, at every point `x` of `V`, `Pᵀ g(x) P = diag(s)` for some invertible
`P`; so `g(x)` is symmetric and nondegenerate. -/
def asIsCoordMetricOn (s : Fin 4 → ℝ) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (V : Set (Fin 4 → ℝ)) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) V) ∧
    ∀ x ∈ V, ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧ Pᵀ * g x * P = diagonal s

end

/-- **Lovelock's theorem (dimension four).** Fix a signature `s`, a vector of signs
`s i = ±1`. Let `𝒜` be a tensor concomitant of order two: a
smooth function of the second-order jet `(g_cd, ∂_e g_cd, ∂_e ∂_f g_cd)` (smooth where
`det g ≠ 0`), the same in all charts, so that `A^{ab}[g](x) = 𝒜(jet of g at x)` transforms as a
contravariant tensor: `A[φ^* g](y) = J⁻¹ A[g](φ y) J⁻ᵀ` for every coordinate change `φ` with
Jacobian `J`. Suppose that for every smooth pseudo-Riemannian metric `g` of signature `s` on every
open `V ⊆ ℝ⁴`, `A^{ab}[g]` is symmetric and divergence-free, `∇_a A^{ab}[g] = 0`. Then there are
constants `α, Λ ∈ ℝ` with `A^{ab}[g] = α G^{ab} + Λ g^{ab}` for every such metric, where
`G^{ab} = R^{ab} - (1/2) R g^{ab}` is the Einstein tensor (`asCoordEinsteinUp`). The constants may
depend on `s`: `sgn(det g) g^{ab}` satisfies the hypotheses in every signature. The corollary on
Euler–Lagrange expressions of diffeomorphism-invariant Lagrangians is not encoded here.

Sources: D. Lovelock, "The Einstein tensor and its generalizations", J. Math. Phys. 12 (1971),
498–501, doi:10.1063/1.1665613; D. Lovelock, "The four-dimensionality of space and the Einstein
tensor", J. Math. Phys. 13 (1972), 874–876, doi:10.1063/1.1666069. -/
public theorem_wanted lovelock_uniqueness (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (𝒜 : asMetricJetSpace → Fin 4 → Fin 4 → ℝ)
    (hsmooth : ContDiffOn ℝ ∞ 𝒜 {j : asMetricJetSpace | (Matrix.of j.1).det ≠ 0})
    (hnatural : ∀ (V V' : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
      (φ : (Fin 4 → ℝ) → Fin 4 → ℝ), IsOpen V → IsOpen V' → asIsCoordMetricOn s g V →
      (∀ i, ContDiffOn ℝ ∞ (fun y => φ y i) V') → MapsTo φ V' V →
      (∀ y ∈ V', (jacobianMatrix φ y).det ≠ 0) →
      ∀ y ∈ V', Matrix.of (𝒜 (asMetricJet (asPullbackMetric g φ) y)) =
        (jacobianMatrix φ y)⁻¹ * Matrix.of (𝒜 (asMetricJet g (φ y))) *
          ((jacobianMatrix φ y)⁻¹)ᵀ)
    (hsymm : ∀ (V : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → asIsCoordMetricOn s g V → ∀ x ∈ V,
        (Matrix.of (𝒜 (asMetricJet g x)))ᵀ = Matrix.of (𝒜 (asMetricJet g x)))
    (hdiv : ∀ (V : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → asIsCoordMetricOn s g V → ∀ x ∈ V, ∀ b : Fin 4,
        asCoordDivUp g (fun y => Matrix.of (𝒜 (asMetricJet g y))) x b = 0) :
    ∃ α Λ : ℝ, ∀ (V : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      IsOpen V → asIsCoordMetricOn s g V → ∀ x ∈ V,
        Matrix.of (𝒜 (asMetricJet g x)) = α • asCoordEinsteinUp g x + Λ • (g x)⁻¹

end WantedExt.Physics.AsymptoticStructure
