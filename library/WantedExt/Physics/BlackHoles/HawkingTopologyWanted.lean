/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic

/-! # Hawking's black hole topology theorem and the Galloway–Schoen generalization

Part (a) is stated for a `bhStationaryBlackHole`. Part (b) is stated for an initial data set
`(W, γ, K)` with `W ⊆ ℝⁿ` open, `γ` Riemannian and `K` symmetric (the induced metric and second
fundamental form of a spacelike hypersurface), and a closed hypersurface `Σ = {ψ = 0}` with
outward normal `ν = ∇ψ/|∇ψ|`; the intrinsic geometry of `Σ` is computed through the Gauss
equation from ambient quantities.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

variable {n : ℕ}

/-- The covariant derivative `∇ₖ Kᵢⱼ = ∂ₖ Kᵢⱼ - Γˡₖᵢ Kₗⱼ - Γˡₖⱼ Kᵢₗ` of a covariant 2-tensor. -/
def bhCovDerivTwoTensor (γ K : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (k i j : Fin n) : ℝ :=
  pd k (fun y => K y i j) x -
    ∑ l, (coordChristoffel γ x l k i * K x l j + coordChristoffel γ x l k j * K x i l)

/-- The trace `tr_γ K = γⁱʲ Kᵢⱼ`. -/
def bhTraceWrt (γ K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, γ⁻¹ i j * K i j

/-- The local energy density `μ = ½ (R_γ + (tr K)² - |K|²_γ)` of an initial data set. -/
def bhIDEnergyDensity (γ K : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2) * (KaluzaKlein.scalar γ x + bhTraceWrt (γ x) (K x) ^ 2 -
    ∑ i, ∑ j, ∑ a, ∑ b, (γ x)⁻¹ i a * (γ x)⁻¹ j b * K x i j * K x a b)

/-- The momentum density `Jⱼ = γⁱᵏ ∇ₖ Kᵢⱼ - ∂ⱼ (tr K)` of an initial data set. -/
def bhIDMomentumDensity (γ K : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => ∑ i, ∑ k, (γ x)⁻¹ i k * bhCovDerivTwoTensor γ K x k i j -
    pd j (fun y => bhTraceWrt (γ y) (K y)) x

/-- The unit normal `νⁱ = γⁱʲ ∂ⱼψ / |dψ|_γ` of the level sets of `ψ`. -/
def bhUnitNormal (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (√(Matrix.toBilin' (γ x)⁻¹ (bhGrad ψ x) (bhGrad ψ x)))⁻¹ • ((γ x)⁻¹ *ᵥ bhGrad ψ x)

/-- The inverse induced metric `qⁱʲ = γⁱʲ - νⁱ νʲ` of the level sets of `ψ`. -/
def bhLevelInvMetric (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (γ x)⁻¹ - Matrix.of fun i j => bhUnitNormal γ ψ x i * bhUnitNormal γ ψ x j

/-- The second fundamental form `Aᵢⱼ = ∇ᵢ∇ⱼψ / |dψ|_γ` of the level sets of `ψ` (its restriction
to tangent vectors is `γ(∇_X ν, Y)`). -/
def bhLevelSecondFF (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => bhCoordHessian γ ψ x i j /
    √(Matrix.toBilin' (γ x)⁻¹ (bhGrad ψ x) (bhGrad ψ x))

/-- The mean curvature `H = qⁱʲ Aᵢⱼ` of the level sets of `ψ`. -/
def bhLevelMeanCurv (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, bhLevelInvMetric γ ψ x i j * bhLevelSecondFF γ ψ x i j

/-- The outward null expansion `θ⁺ = qⁱʲ (Kᵢⱼ + Aᵢⱼ)` of the level sets of `ψ`: the trace over
the surface of `χ⁺ = K + A`, the null second fundamental form along `ℓ⁺ = u + ν`. -/
def bhOutwardNullExpansion (γ K : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, bhLevelInvMetric γ ψ x i j * (K x i j + bhLevelSecondFF γ ψ x i j)

/-- The intrinsic Ricci tensor of the level sets of `ψ` from the Gauss equation,
`Ric_Σ(Y, Z) = Ric_γ(Y, Z) - γ(R(ν, Y)Z, ν) + H A(Y, Z) - A(Y, eₐ) qᵃᵇ A(e_b, Z)`, valid for
`Y`, `Z` tangent; here `γ(R(ν, Y)Z, ν) = γₘᵢ νᵐ Rⁱⱼₖₗ νᵏ Yˡ Zʲ`. -/
def bhLevelRicci (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (l j : Fin n) : ℝ :=
  let ν := bhUnitNormal γ ψ x
  let A := bhLevelSecondFF γ ψ x
  KaluzaKlein.ricci γ x l j - ∑ m, ∑ i, ∑ k, γ x m i * ν m * coordRiemann γ x i j k l * ν k +
    bhLevelMeanCurv γ ψ x * A l j - (A * bhLevelInvMetric γ ψ x * A) l j

/-- The intrinsic scalar curvature `R_Σ = qʲˡ (Ric_Σ)ⱼₗ` of the level sets of `ψ`. -/
def bhLevelScalar (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ l, ∑ j, bhLevelInvMetric γ ψ x l j * bhLevelRicci γ ψ x l j

/-- The intrinsic Laplacian on the level sets of `ψ` of a function `f`:
`Δ_Σ f = qⁱʲ ∇ᵢ∇ⱼ f - H ν(f)`. -/
def bhLevelLaplacian (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ψ f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, bhLevelInvMetric γ ψ x i j * bhCoordHessian γ f x i j -
    bhLevelMeanCurv γ ψ x * ∑ i, bhUnitNormal γ ψ x i * pd i f x

/-- `{ψ = 0} ∩ W` is a compact regular level set: it is compact, `ψ` is smooth on `W` and
`dψ ≠ 0` on it. -/
def bhIsClosedLevelSurface (W : Set (Fin n → ℝ)) (ψ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ψ W ∧ IsCompact {x ∈ W | ψ x = 0} ∧ ∀ x ∈ W, ψ x = 0 → bhGrad ψ x ≠ 0

/-- **Hawking's topology theorem (Hawking 1972) and its generalization (Galloway–Schoen 2006).**

(a) Let `B` be a stationary asymptotically flat four-dimensional black hole
(`bhStationaryBlackHole`, vanishing cosmological constant, globally hyperbolic domain of outer
communications `D`) whose Einstein tensor `G = 8π T` satisfies the dominant energy condition.
Every connected component of the horizon cross-section `∂D ∩ U ∩ {x₀ = 0}` is homeomorphic to the
2-sphere. (The closure of an arbitrary Cauchy surface of `D` need not meet the horizon in a surface,
so the cross-section is the compact one of `bhStationaryBlackHole`.)

(b) Let `(W, γ, K)` be an initial data set in dimension `n ≥ 3` satisfying the dominant energy
condition `μ ≥ |J|_γ`, and let `Σ = {ψ = 0}` be a connected compact regular hypersurface with
outward normal `ν` that is a marginally outer trapped surface, `θ⁺ = 0`, and outermost: no other
non-empty compact regular `Σ' = {ψ' = 0}` outside `Σ` and homologous to it has `θ⁺ ≤ 0`. Here the
exterior `{ψ' > 0}` lies inside the exterior `{ψ > 0}` of `Σ`, and the region `{ψ ≥ 0, ψ' ≤ 0}`
between the two surfaces is compact. Without the last condition every small sphere in the exterior,
with its normal pointing inwards, would be a competitor. Then either `Σ` is of positive Yamabe type,
or `Σ` is Ricci-flat with `χ⁺ = K + A` vanishing on `TΣ` and `μ + J(ν) = G(u, ℓ⁺) = 0` along `Σ`.
Positive Yamabe type means that `Σ` carries some metric of positive scalar curvature. For `n ≥ 4`
this is stated with a smooth Riemannian metric `h` on `W` whose restriction to `Σ` has positive
scalar curvature; every metric on `Σ` extends to such an `h`. For `n = 3`, every connected component
of `Σ` is homeomorphic to `S²` (Gauss–Bonnet).

The metric of positive scalar curvature need not be conformal to the metric that `γ` induces on `Σ`.
For the conformal class there is the following addition, for `n ≥ 4` (so `m = n - 1 ≥ 3`): either
some smooth `φ > 0` has `-(4(m-1)/(m-2)) Δ_Σ φ + R_Σ φ > 0` on `Σ` (so `φ^{4/(m-2)}` times the
induced metric has positive scalar curvature), or `Σ` is scalar-flat with `χ⁺ = 0` on `TΣ` and
`μ + J(ν) = 0` along `Σ`. Scalar-flat cannot be sharpened to Ricci-flat here: a Berger sphere `S³`
with `R_Σ = 0` and nonzero Ricci curvature occurs as such an outermost surface with `K = 0`.

Sources: S. W. Hawking, Black holes in general relativity, Comm. Math. Phys. 25 (1972),
152–166; S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, 1973,
§9.3; G. J. Galloway and R. Schoen, A generalization of Hawking's black hole topology theorem to
higher dimensions, Comm. Math. Phys. 266 (2006), 571–576. -/
public theorem_wanted hawking_black_hole_topology :
    (∀ B : bhStationaryBlackHole,
      (∀ x ∈ B.U, bhDominantEnergy (B.g x) (bhCoordEinstein B.g x)) →
      ∀ x ∈ frontier B.D ∩ B.U ∩ {x | x 0 = 0},
        Nonempty (connectedComponentIn (frontier B.D ∩ B.U ∩ {x | x 0 = 0}) x ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ (n : ℕ) (W : Set (Fin n → ℝ)) (γ K : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (ψ : (Fin n → ℝ) → ℝ), 3 ≤ n → bhIsSmoothRiemannianOn γ W →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => K x i j) W) → (∀ x ∈ W, (K x)ᵀ = K x) →
      (∀ x ∈ W, √(Matrix.toBilin' (γ x)⁻¹ (bhIDMomentumDensity γ K x)
        (bhIDMomentumDensity γ K x)) ≤ bhIDEnergyDensity γ K x) →
      bhIsClosedLevelSurface W ψ → IsConnected {x ∈ W | ψ x = 0} →
      (∀ x ∈ W, ψ x = 0 → bhOutwardNullExpansion γ K ψ x = 0) →
      (∀ ψ' : (Fin n → ℝ) → ℝ, bhIsClosedLevelSurface W ψ' →
        {x ∈ W | ψ' x = 0}.Nonempty → {x ∈ W | 0 < ψ' x} ⊆ {x ∈ W | 0 < ψ x} →
        IsCompact {x ∈ W | 0 ≤ ψ x ∧ ψ' x ≤ 0} →
        (∀ x ∈ W, ψ' x = 0 → bhOutwardNullExpansion γ K ψ' x ≤ 0) →
        {x ∈ W | ψ' x = 0} = {x ∈ W | ψ x = 0}) →
      let Sig := {x ∈ W | ψ x = 0}
      let msurf : ℝ := (n : ℝ) - 1
      let borderline : Prop :=
        (∀ x ∈ Sig, ∀ Y Z : Fin n → ℝ, ∑ i, Y i * pd i ψ x = 0 → ∑ i, Z i * pd i ψ x = 0 →
          Matrix.toBilin' (K x + bhLevelSecondFF γ ψ x) Y Z = 0) ∧
        ∀ x ∈ Sig, bhIDEnergyDensity γ K x +
          ∑ j, bhIDMomentumDensity γ K x j * bhUnitNormal γ ψ x j = 0
      (((4 ≤ n → ∃ h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, bhIsSmoothRiemannianOn h W ∧
            ∀ x ∈ Sig, 0 < bhLevelScalar h ψ x) ∧
          (n = 3 → ∀ x ∈ Sig, Nonempty (connectedComponentIn Sig x ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∨
        (∀ x ∈ Sig, ∀ Y Z : Fin n → ℝ, ∑ i, Y i * pd i ψ x = 0 → ∑ i, Z i * pd i ψ x = 0 →
          Matrix.toBilin' (Matrix.of fun l j => bhLevelRicci γ ψ x l j) Y Z = 0) ∧ borderline) ∧
      (4 ≤ n → (∃ φ : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ φ W ∧ (∀ x ∈ Sig, 0 < φ x) ∧
          ∀ x ∈ Sig, 0 < -(4 * (msurf - 1) / (msurf - 2)) * bhLevelLaplacian γ ψ φ x +
            bhLevelScalar γ ψ x * φ x) ∨
        (∀ x ∈ Sig, bhLevelScalar γ ψ x = 0) ∧ borderline)

end WantedExt.Physics.BlackHoles
