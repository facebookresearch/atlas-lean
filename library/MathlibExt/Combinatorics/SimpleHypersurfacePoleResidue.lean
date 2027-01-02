/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HolomorphicDeRham
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Residue form at a simple hypersurface pole

The Poincaré residue of `ω = (A/Q) dz_1 ∧ ⋯ ∧ dz_d` along the smooth hypersurface
`V = {Q = 0}` is the pullback of `(-1)^{k-1} (A/∂_k Q)` times the volume form with
`dz_k` deleted, whenever `∂_k Q` is nowhere zero. The wedge equation and the pullback
are stated through their values on tangent vectors.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (§C.2.1, Props. C.6 and C.8, eq. (C.2.1), pp. 505–506 of the authors' PDF)][pemantle2024acsv]
-/

set_option autoImplicit false

namespace Combinatorics.SimpleHypersurfacePoleResidue

open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.HolomorphicDeRham
open TopologicalSpace
open scoped Manifold ContDiff BigOperators

@[expose] public noncomputable section

public noncomputable def delIdx (d : ℕ) (k : Fin d) (j : Fin (d - 1)) : Fin d :=
  if (j : ℕ) < (k : ℕ) then ⟨(j : ℕ), by have h1 := j.2; have h2 := k.2; omega⟩
  else ⟨(j : ℕ) + 1, by have h1 := j.2; have h2 := k.2; omega⟩

public noncomputable def holDiff (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]
    (Q : space X → ℂ) (x : space X) : CoordinateSpace d →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, ℂ) Q x

public noncomputable def partDeriv (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]
    (Q : space X → ℂ) (k : Fin d) (x : space X) : ℂ :=
  holDiff X d Q x (EuclideanSpace.single k 1)

public noncomputable def volCoeff (d : ℕ) (v : Fin d → CoordinateSpace d) : ℂ :=
  Matrix.det (fun i j => v i j)

public noncomputable def delCoeff (d : ℕ) (k : Fin d)
    (w : Fin (d - 1) → CoordinateSpace d) : ℂ :=
  Matrix.det (fun i j => w i (delIdx d k j))

public noncomputable def wedgeExpand (d : ℕ) (f : CoordinateSpace d →L[ℂ] ℂ)
    (g : CoordinateSpace d [⋀^Fin (d - 1)]→L[ℂ] ℂ)
    (v : Fin d → CoordinateSpace d) : ℂ :=
  ∑ i : Fin d, (-1 : ℂ) ^ (i : ℕ) * f (v i) * g (fun j => v (delIdx d i j))

public noncomputable def residueCoeff (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]
    (A Q : space X → ℂ) (k : Fin d) (x : space X) : ℂ :=
  (-1 : ℂ) ^ (k : ℕ) * (A x / partDeriv X d Q k x)

end

-- Deletion in successor dimension is the usual increasing enumeration of the other indices.
private theorem delIdx_succ {n : ℕ} (k : Fin (n + 1)) (j : Fin n) :
    delIdx (n + 1) k j = k.succAbove j := rfl

-- The first row is the k-th coordinate vector, so only its k-th cofactor contributes.
private theorem volCoeff_cons_single {n : ℕ} (k : Fin (n + 1))
    (w : Fin n → CoordinateSpace (n + 1)) :
    volCoeff (n + 1) (Fin.cons (EuclideanSpace.single k 1) w) =
      (-1 : ℂ) ^ (k : ℕ) * delCoeff (n + 1) k w := by
  let v : Fin (n + 1) → CoordinateSpace (n + 1) := Fin.cons (EuclideanSpace.single k 1) w
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => v i j
  change M.det = _
  rw [Matrix.det_succ_row_zero M]
  simp [M, v, EuclideanSpace.single, PiLp.single_apply, Matrix.submatrix, delCoeff, delIdx_succ,
    mul_ite, ite_mul]
  rfl

-- On vectors in the kernel of f, only the first term of the wedge expansion survives.
private theorem wedgeExpand_cons {n : ℕ} (f : CoordinateSpace (n + 1) →L[ℂ] ℂ)
    (g : CoordinateSpace (n + 1) [⋀^Fin n]→L[ℂ] ℂ) (u : CoordinateSpace (n + 1))
    (w : Fin n → CoordinateSpace (n + 1)) (hw : ∀ i, f (w i) = 0) :
    wedgeExpand (n + 1) f g (Fin.cons u w) = f u * g w := by
  rw [wedgeExpand, Fin.sum_univ_succ]
  simp [delIdx_succ, hw]

/-- **Residue form at a simple hypersurface pole.** Let `U` be an open subset of `(ℂ*)^d`
with coordinates `z_1, …, z_d`, let `Q` and `A` be holomorphic on `U`, and suppose the partial
derivative `∂_k Q` is nowhere zero on `U`. Put `V = {Q = 0} ∩ U` and suppose the form
`ω = (A/Q) dz_1 ∧ ⋯ ∧ dz_d` has simple poles along `V`. For the Poincaré residue convention
`Res_V ω = ι^* θ` with `dQ ∧ θ = A dz_1 ∧ ⋯ ∧ dz_d`, the residue form equals the pullback to `V`
of `(-1)^{k-1} (A/∂_k Q) dz_1 ∧ ⋯ ∧ \hat{dz_k} ∧ ⋯ ∧ dz_d`, with the surviving differentials
kept in increasing order.

Here `k : Fin d` is zero-based, so the sign is `(-1)^k`; the wedge equation is stated through
its expansion on tangent vectors, and the pullback along `ι : V ↪ U` as restriction to tangent
vectors annihilated by `dQ`.

Source: R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
expanded second edition, Cambridge University Press, 2024, Appendix C, §C.2.1, Propositions C.6
and C.8, equation (C.2.1) and proof, pp. 505–506. -/
public theorem simple_hypersurface_pole_residue
    (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]
    (U : Opens (space X)) (k : Fin d)
    (z : Fin d → space X → ℂ)
    (hz : ∀ j, ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, ℂ) ∞ (z j) ↑U)
    (hdz : ∀ (x : U) (j : Fin d) (v : CoordinateSpace d),
      holDiff X d (z j) ↑x v = v j)
    (hstar : ∀ (x : U) (j : Fin d), z j ↑x ≠ 0)
    (Q A : space X → ℂ)
    (hQ : ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, ℂ) ∞ Q ↑U)
    (hA : ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, ℂ) ∞ A ↑U)
    (hQk : ∀ x : U, partDeriv X d Q k ↑x ≠ 0)
    (θ : ↥(holomorphicForms X d U (d - 1)))
    (hwedge : ∀ (x : U) (v : Fin d → CoordinateSpace d),
      wedgeExpand d (holDiff X d Q ↑x) (θ.1 x) v = A ↑x * volCoeff d v)
    : ∀ (x : U), Q ↑x = 0 →
      ∀ (w : Fin (d - 1) → CoordinateSpace d),
        (∀ i, holDiff X d Q ↑x (w i) = 0) →
        θ.1 x w = residueCoeff X d A Q k ↑x * delCoeff d k w := by
  cases d with
  | zero => exact k.elim0
  | succ n =>
    intro x _ w hw
    have h := hwedge x (Fin.cons (EuclideanSpace.single k 1) w)
    rw [wedgeExpand_cons (n := n) _ (θ.1 x) (EuclideanSpace.single k 1) w hw,
      volCoeff_cons_single (n := n) k w] at h
    change partDeriv X (n + 1) Q k x * θ.1 x w = _ at h
    unfold residueCoeff
    field_simp [hQk x]
    linear_combination h

end Combinatorics.SimpleHypersurfacePoleResidue
