/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Block
public import PhyslibExt.Mechanics.BeamStiffness

/-!
# Local elastic stiffness of a space frame member

Four blocks couple the two ends in extension, torsion and bending in two planes.

## i. Overview

A straight prismatic member has a right-handed local frame with `x` pointing from end 1
to end 2 and transverse principal axes `y` and `z`. At each end the translations are
`(u, v, w)` and the infinitesimal rotations are `(θx, θy, θz)`. The model includes only
linear elastic stiffness and sets both shear flexibility parameters to zero.

The beam coordinates use deflection and slope at each end. The slope of `v` is `θz`,
whereas that of `w` is `-θy`. Thus both rotational coordinates change sign in the second
bending plane, on the force side as well as the displacement side of the matrix.

## ii. Key results

- `LocalFrame.stiffness` combines `Mechanics.EulerBernoulli.axialStiffness` and
  `Mechanics.EulerBernoulli.beamStiffness` in twelve coordinates.
- `LocalFrame.rules` gives the four submatrices, the signs in the last block and the
  vanishing of all entries between blocks.

## iii. Table of contents

- A. Endpoint coordinates and signs
- B. Local stiffness matrix

## iv. References

Source: [Henri Gavin, *Geometric Stiffness Effects in 2D and 3D Frames* (revision of 28 April
2025, §1, pp. 2–3; Figure 3 and equations (22)–(25), pp. 9–11; §6, p. 12, with both shear
flexibilities zero)][gavin2025geometric] (not read; unverified)
-/

@[expose] public noncomputable section

namespace LocalFrame

open Matrix Mechanics.EulerBernoulli

/-! ## A. Endpoint coordinates and signs -/

/-- Endpoint coordinates grouped by extension, torsion, bending about `z` and bending about `y`. -/
abbrev Axes := (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 4)

/-- Indices of the axial translations `(u₁, u₂)`. -/
def axial (i : Fin 2) : Axes := .inl (.inl i)

/-- Indices of the twists `(θx₁, θx₂)`. -/
def twist (i : Fin 2) : Axes := .inl (.inr i)

/-- Indices of `(v₁, θz₁, v₂, θz₂)` for bending about `z`. -/
def vθz (i : Fin 4) : Axes := .inr (.inl i)

/-- Indices of `(w₁, θy₁, w₂, θy₂)` for bending about `y`. -/
def wθy (i : Fin 4) : Axes := .inr (.inr i)

/-- Block number from 0 to 3 in the order `axial`, `twist`, `vθz`, `wθy`. -/
def block : Axes → Fin 4
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 3

/-- The signs converting the `wθy` coordinates to deflections and slopes at both ends. -/
def signs : Fin 4 → ℝ := ![1, -1, 1, -1]

/-! ## B. Local stiffness matrix -/

/-- Local linear elastic stiffness of a straight prismatic member without shear flexibility.
The physical regime has length `L > 0` and positive rigidities `EA`, `GJ`, `EIy`, `EIz`.
The formula is defined for all real inputs. In right-handed axes with `x` from end 1 to end 2
and principal axes `y, z`, the diagonal blocks are `axialStiffness EA L` on `(u₁, u₂)`,
`axialStiffness GJ L` on `(θx₁, θx₂)`, `beamStiffness EIz L` on `(v₁, θz₁, v₂, θz₂)` and
`Dᵀ * beamStiffness EIy L * D` on `(w₁, θy₁, w₂, θy₂)`. Here `D = diag(1, -1, 1, -1)`
accounts for the slope `-θy` of `w`. Entries between different blocks are zero.

Source: [Henri Gavin, *Geometric Stiffness Effects in 2D and 3D Frames* (revision of 28 April
2025, §1, pp. 2–3; Figure 3 and equations (22)–(25), pp. 9–11; §6, p. 12, with both shear
flexibilities zero)][gavin2025geometric] (not read; unverified) -/
def stiffness (EA GJ EIy EIz L : ℝ) : Matrix Axes Axes ℝ :=
  let D := diagonal signs
  fromBlocks (fromBlocks (axialStiffness EA L) 0 0 (axialStiffness GJ L)) 0 0
    (fromBlocks (beamStiffness EIz L) 0 0 (Dᵀ * beamStiffness EIy L * D))

/-- For positive length and rigidities, the twelve coordinates give the axial, torsional,
`EIz` and signed `EIy` submatrices of `stiffness`. Each entry of the last block carries both
its row and column signs, and entries between different blocks vanish. Positivity specifies
the physical regime but is not needed for these identities, derived here from `Matrix.fromBlocks`,
`Matrix.diagonal_transpose`, `Matrix.mul_diagonal` and `Matrix.diagonal_mul`. -/
lemma rules (EA GJ EIy EIz L : ℝ) (_ha : 0 < EA) (_ht : 0 < GJ) (_hy : 0 < EIy)
    (_hz : 0 < EIz) (_hl : 0 < L) :
    let K := stiffness EA GJ EIy EIz L
    let D := diagonal signs
    Fintype.card Axes = 12 ∧
    K.submatrix axial axial = axialStiffness EA L ∧
    K.submatrix twist twist = axialStiffness GJ L ∧
    K.submatrix vθz vθz = beamStiffness EIz L ∧
    K.submatrix wθy wθy = Dᵀ * beamStiffness EIy L * D ∧
    (∀ i j, K (wθy i) (wθy j) = signs i * beamStiffness EIy L i j * signs j) ∧
    (∀ i j, block i ≠ block j → K i j = 0) := by
  intro K D
  refine ⟨by simp [Axes], rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i j
    change ((diagonal signs)ᵀ * beamStiffness EIy L * diagonal signs) i j = _
    rw [diagonal_transpose, mul_diagonal, diagonal_mul]
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j)) h <;> first | rfl | exact (h rfl).elim

end LocalFrame
