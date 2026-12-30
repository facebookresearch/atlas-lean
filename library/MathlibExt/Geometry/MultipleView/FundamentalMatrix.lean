/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Analysis.InnerProductSpace.Pseudoinverse

/-!
# Fundamental matrix of two projective cameras

A projective camera is a real `3 × 4` matrix of rank `3` acting on homogeneous coordinates, and its
centre spans its null space. For cameras `P` and `P'`, the epipole `e' = P' C` is the image of the
centre `C` of `P` under `P'`, and the fundamental matrix is `F = [e']ₓ P' P⁺`, where `[a]ₓ` is the
matrix of the cross product with `a` and `P⁺` is the pseudoinverse of `P`. Two image points
correspond when they are the images of one space point under the two cameras.
-/

@[expose] public section

open Matrix

namespace MultipleViewGeometry

/-- **Projective camera.** A projective camera is a real $3 \times 4$ matrix $P$ of rank $3$,
determined up to scale. Away from its centre, it maps a space point $X$, a nonzero homogeneous
vector in $\mathbb R^4$, to the image point represented by $PX$.

Conventions: the camera is the matrix itself; a nonzero multiple of `P` represents the same camera.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
def IsProjectiveCamera (P : Matrix (Fin 3) (Fin 4) ℝ) : Prop :=
  P.rank = 3

/-- **Centre of a projective camera.** The centre of a projective camera $P$ is the homogeneous
vector $C \in \mathbb R^4$ that spans the null space of $P$, so that $PC = 0$.

Conventions: `IsCameraCentre P C` says that `C` spans the kernel of `P` acting on `Fin 4 → ℝ`
(`Matrix.mulVecLin P`). The definition allows any real `3 × 4` matrix; for a projective camera that
kernel is a line.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
def IsCameraCentre (P : Matrix (Fin 3) (Fin 4) ℝ) (C : Fin 4 → ℝ) : Prop :=
  Submodule.span ℝ {C} = LinearMap.ker P.mulVecLin

/-- **Cross-product matrix.** For $a \in \mathbb R^3$, $[a]_\times$ is the skew-symmetric
$3 \times 3$ matrix with $[a]_\times b = a \times b$ for every $b \in \mathbb R^3$.

Conventions: `crossMatrix a` is the matrix of the linear map `crossProduct a` in the standard basis
(`LinearMap.toMatrix'`), so that `crossMatrix a *ᵥ b = crossProduct a b`. The definition allows
any commutative ring in place of `ℝ`.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
def crossMatrix {R : Type*} [CommRing R] (a : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  LinearMap.toMatrix' (crossProduct a)

/-- **Epipole.** Let $P$ and $P'$ be projective cameras and let $C$ be the centre of $P$. The
epipole in the second image is $e' = P'C$, the image of the first camera's centre under the
second camera.

Conventions: `epipole P' C` is `P' *ᵥ C`. The definition allows any real `3 × 4` matrix `P'` and
any vector `C`.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
def epipole (P' : Matrix (Fin 3) (Fin 4) ℝ) (C : Fin 4 → ℝ) : Fin 3 → ℝ :=
  P' *ᵥ C

/-- **Fundamental matrix of two projective cameras.** Let $P, P'$ be projective cameras with
distinct centres $C \ne C'$, and let $e' = P'C$ be the epipole in the second image. The
fundamental matrix of the ordered pair $(P, P')$ is $F = [e']_\times\, P' P^{+}$, taken up to a
nonzero scalar, where $P^{+}$ is the pseudo-inverse of $P$, so that $PP^{+} = I$.

Conventions: `C` is a chosen homogeneous vector for the centre of `P`, `crossMatrix` is
$[\cdot]_\times$ and `epipole P' C` is $e'$. $P^{+}$ is the matrix, in the standard bases, of the
pseudoinverse `LinearMap.pseudoinverse` of `P` acting from `EuclideanSpace ℝ (Fin 4)` to
`EuclideanSpace ℝ (Fin 3)` (`Matrix.toEuclideanLin`); by `LinearMap.toMatrix_pseudoinverse` this is
the Moore–Penrose inverse `Matrix.moorePenrose` of `P`. The definition allows any real `3 × 4`
matrices and any vector `C`; the page requires distinct centres because the formula gives `F = 0`
when `C` is also the centre of `P'`.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
noncomputable def fundamentalMatrix (P P' : Matrix (Fin 3) (Fin 4) ℝ) (C : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  crossMatrix (epipole P' C) * P' *
    Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin P).pseudoinverse

/-- **Corresponding image points.** Let $P$ and $P'$ be projective cameras. A pair of image points
$x \leftrightarrow x'$ corresponds if $x = PX$ and $x' = P'X$ for some space point $X$.

Conventions: image points are nonzero vectors in `Fin 3 → ℝ`, determined up to a nonzero scalar,
so `x = PX` says that `x` is a nonzero multiple of `P *ᵥ X`, and likewise for `x'`. The definition
allows any real `3 × 4` matrices `P` and `P'`.

Source: as defined on the repository page `graph/roadmap/Geometry/affine-and-projective-geometry/`
`multiple-view-geometry/fundamental-matrix.md`, which credits [R. Hartley and A. Zisserman,
*Multiple View Geometry in Computer Vision* (Section 9.2: Result 9.1, equation (9.1) and Example 9.2
(equations (9.2)–(9.4)), pp. 242–244; Result 9.3 and Definition 9.4, p. 245)][hartley2004multiple]
(not read; unverified). -/
def Corresponds (P P' : Matrix (Fin 3) (Fin 4) ℝ) (x x' : Fin 3 → ℝ) : Prop :=
  x ≠ 0 ∧ x' ≠ 0 ∧ ∃ X : Fin 4 → ℝ, (∃ c : ℝ, x = c • P *ᵥ X) ∧ ∃ c' : ℝ, x' = c' • P' *ᵥ X

end MultipleViewGeometry
