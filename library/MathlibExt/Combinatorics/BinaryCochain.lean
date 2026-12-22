/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Augmented binary cochains on finite simplicial complexes

Cochains and differentials are indexed by face cardinality, so the empty face has index
zero. Cocycles, coboundaries, reduced cohomology and the weighted support norm are indexed
by nonnegative dimension.
-/

public section

namespace MathlibExt.Combinatorics

open RationalSimplicialHomologyShared

/-- A binary cochain of degree $k-1$ is a function on the faces of cardinality $k$ with
values in the two-element field. At $k=0$ the domain consists of the empty face if present. -/
abbrev BinaryCochain (K : Finset (Finset ℕ)) (k : ℕ) := facesOfCard K k → ZMod 2

namespace BinaryCochain

variable (K : Finset (Finset ℕ))

/-- The augmented binary coboundary from degree $k-1$ to degree $k$ is the linear map
whose matrix is the transpose of the support indicator of the rational boundary matrix.
Both signs of an incidence contribute one in the two-element field.

Source: Y. Dikstein, I. Dinur, A. Lubotzky, *Low acceptance agreement tests via
bounded-degree symplectic HDXs*, FOCS (2024), arXiv:2402.01078, Section 2
(the augmented coboundary) (not read; unverified). -/
noncomputable abbrev coboundary (k : ℕ) : BinaryCochain K k →ₗ[ZMod 2] BinaryCochain K (k + 1) :=
  ((boundaryMatrix K k).transpose.map (fun a => if a = 0 then (0 : ZMod 2) else 1)).mulVecLin

/-- Binary cocycles of nonnegative degree $i$ form the kernel of the outgoing coboundary.
At the top dimension there are no faces in the target degree. -/
noncomputable abbrev cocycles (i : ℕ) : Submodule (ZMod 2) (BinaryCochain K (i + 1)) :=
  LinearMap.ker (coboundary K (i + 1))

/-- Binary coboundaries of nonnegative degree $i$ form the image of the incoming
coboundary, including the augmentation for $i=0$. -/
noncomputable abbrev coboundaries (i : ℕ) : Submodule (ZMod 2) (BinaryCochain K (i + 1)) :=
  LinearMap.range (coboundary K i)

/-- Reduced binary cohomology in degree $i$ is the quotient of cocycles by the submodule
of cocycles that are coboundaries. The preimage along the inclusion makes sense even for
a family not closed under subsets. -/
noncomputable abbrev ReducedCohomology (i : ℕ) :=
  ↥(cocycles K i) ⧸ (coboundaries K i).comap (cocycles K i).subtype

/-- The weighted norm of a binary cochain in degree $0 ≤ i ≤ d$ on a pure weighted
complex of dimension $d$ is the sum of the induced face masses on its nonzero values. -/
noncomputable abbrev weightedNorm {K : Finset (Finset ℕ)} {d i : ℕ}
    (X : PureWeightedComplex K d) (hi : i ≤ d) (f : BinaryCochain K (i + 1)) : ℝ :=
  ∑ σ with f σ ≠ 0, (X.faceLaw (Nat.succ_le_succ hi) σ).toReal

end BinaryCochain

end MathlibExt.Combinatorics
