/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Geometry.Euclidean.HypersurfaceCurvature
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import WantedExt.Geometry.BoundaryDifferentialFormsWanted

@[expose] public noncomputable section

namespace WantedExt.Geometry.CRFunctionDifferentialWanted

open Set
open scoped Manifold ContDiff
open WantedExt.Geometry.BoundaryDifferentialFormsWanted (Form exteriorDerivative coordinateWedge)

-- Real coordinates of a complex vector: real parts followed by imaginary parts.
private def toRealCoords (n : ℕ) (v : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (fun i : Fin (n + n) =>
    match (finSumFinEquiv (m := n) (n := n)).symm i with
    | Sum.inl j => ((EuclideanSpace.proj j) v).re
    | Sum.inr j => ((EuclideanSpace.proj j) v).im)

-- Coordinate selector: position in `ℝ^{2n}` of `y_j` when `j ∈ S`, of `x_j` otherwise.
private def coordIndex (n : ℕ) (S : Finset (Fin n)) : Fin n → Fin (n + n) :=
  fun j => finSumFinEquiv (m := n) (n := n) (if j ∈ S then Sum.inr j else Sum.inl j)

-- Real part of the holomorphic coordinate determinant over even-cardinality subsets.
private def reCoordDet (n : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => S.card % 2 = 0),
    (-1 : ℝ) ^ (S.card / 2) * coordinateWedge (coordIndex n S) w

-- Imaginary part of the holomorphic coordinate determinant over odd-cardinality subsets.
private def imCoordDet (n : ℕ) (w : Fin n → EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => S.card % 2 = 1),
    (-1 : ℝ) ^ (S.card / 2) * coordinateWedge (coordIndex n S) w

-- Real part of `c` times the holomorphic coordinate determinant.
private def reWeightedTop (n : ℕ) (c : ℂ) (w : Fin n → EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  c.re * reCoordDet n w - c.im * imCoordDet n w

-- Imaginary part of `c` times the holomorphic coordinate determinant.
private def imWeightedTop (n : ℕ) (c : ℂ) (w : Fin n → EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  c.re * imCoordDet n w + c.im * reCoordDet n w

/-- **Differential of a smooth CR function.** Let $M \subseteq \mathbb{C}^n$ with $n \ge 1$ be a
smooth real hypersurface, of real dimension $2n-1$, and $f : M \to \mathbb{C}$ smooth and CR, so its
differential vanishes on antiholomorphic tangent vectors. At each point of $M$, the complex
differential $df$ lies in the complex span of the restrictions of $dz_1, \dots, dz_n$ to $M$. With
$dz = dz_1 \wedge \cdots \wedge dz_n$ restricted to $M$, one has $d(f\,dz) = df \wedge dz = 0$ on
$M$, stated as vanishing of real and imaginary parts.

Sources: Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §3.3, Lemma 3.3.5, pp. 119–120; tangential CR condition in §3.2, Definition 3.2.3, p. 111. -/
public theorem_wanted crFunctionDifferential
    (n m : ℕ) [NeZero n] [NeZero m]
    (M : Set (EuclideanSpace ℂ (Fin n)))
    [ChartedSpace (EuclideanHalfSpace m) {p // p ∈ M}]
    [IsManifold (𝓡∂ m) ∞ {p // p ∈ M}]
    (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hM : ∀ p ∈ M, ∃ ρ : EuclideanSpace ℂ (Fin n) → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction M ρ p)
    (hf_smooth : ∃ U : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ f U)
    (hCR : ∀ p ∈ M, ∀ ρ : EuclideanSpace ℂ (Fin n) → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction M ρ p →
      ∀ v : EuclideanSpace ℂ (Fin n),
        Complex.barDerivAlong (fun x => (ρ x : ℂ)) v p = 0 →
        Complex.barDerivAlong f v p = 0)
    (hembed : ContMDiff (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (Subtype.val : {p // p ∈ M} → EuclideanSpace ℂ (Fin n)))
    (htangent : ∀ p : {p // p ∈ M}, ∀ ρ : EuclideanSpace ℂ (Fin n) → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction M ρ ↑p →
      ∀ v : TangentSpace (𝓡∂ m) p,
        fderiv ℝ ρ ↑p (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
          Subtype.val p v) = 0) :
    (∀ p : {p // p ∈ M}, ∀ ρ : EuclideanSpace ℂ (Fin n) → ℝ,
      EuclideanGeometry.IsLocalDefiningFunction M ρ ↑p →
      ∃ c : Fin n → ℂ, ∀ v : TangentSpace (𝓡∂ m) p,
        fderiv ℝ f ↑p (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
          Subtype.val p v) =
          ∑ j : Fin n, c j * ((EuclideanSpace.proj j)
            (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) Subtype.val p v))) ∧
    ∀ αRe αIm : Form m {p // p ∈ M} n,
      (∀ p : {p // p ∈ M}, ∀ v : Fin n → TangentSpace (𝓡∂ m) p,
        αRe p v = reWeightedTop n (f ↑p)
          (fun k => toRealCoords n (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
            Subtype.val p (v k))) ∧
        αIm p v = imWeightedTop n (f ↑p)
          (fun k => toRealCoords n (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
            Subtype.val p (v k)))) →
      (exteriorDerivative αRe = 0 ∧ exteriorDerivative αIm = 0 ∧
        ∀ p : {p // p ∈ M}, ∀ w : Fin (n + 1) → TangentSpace (𝓡∂ m) p,
          let D : ℂ := Matrix.det (fun j k => Fin.cases
            (fderiv ℝ f ↑p (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
              Subtype.val p (w k)))
            (fun j' => (EuclideanSpace.proj j')
              (mfderiv (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) Subtype.val p (w k))) j);
          (exteriorDerivative αRe p) w = D.re ∧
          (exteriorDerivative αIm p) w = D.im ∧ D.re = 0 ∧ D.im = 0)

end WantedExt.Geometry.CRFunctionDifferentialWanted
