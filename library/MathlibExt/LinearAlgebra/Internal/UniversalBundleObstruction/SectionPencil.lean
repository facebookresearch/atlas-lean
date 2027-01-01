/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.ExpandingSpaces
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.CyclicShiftMatrix
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public noncomputable section

/-!
# Matrix pencils on a space of sections
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open MvPolynomial

universe u
variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

-- Subspaces `P ⊆ D` of `V` and `b, c, d, e ∈ K` such that: `P` is expanding; `b, c, d, e` map `P`
-- into `D`; every `v ∈ D` with `b v ∈ D` lies in `P`; and if `K`-linear endomorphisms `A`, `B` of
-- `V` map `P` into `D` and satisfy `A v + b B v = (x c d + y c e) v` for all `v ∈ P`, with
-- `x, y ∈ k`, then `x = y = 0`.
structure Pencil (P D : Submodule k V) (b c d e : K) : Prop where
  stable : Expands K P
  le : P ≤ D
  mul : ∀ v ∈ P, b • v ∈ D ∧ c • v ∈ D ∧ d • v ∈ D ∧ e • v ∈ D
  ker : ∀ v ∈ D, b • v ∈ D → v ∈ P
  obstruction : ∀ A B : V →ₗ[K] V, (∀ v ∈ P, A v ∈ D ∧ B v ∈ D) → ∀ x y : k,
    (∀ v ∈ P, A v + b • B v = (x • (c*d) + y • (c*e)) • v) → x = 0 ∧ y = 0

-- Action on tuples of vectors by the rows of a scalar matrix.
def mix {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (v : Fin n → V) (i : Fin n) : V :=
  ∑ j, A i j • v j

open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

-- The pencil at `(u, z)`: with `S` the shift of parameter `u` and `D = diag(z, ζ z, …)`, it sends
-- `(x, y)` to `x + b y + (zⁿ - 1) (c S x + d D y + e S D y)`.
def pencilMap {n : ℕ} (ζ u z : k) (b c d e : K) (v : Fin n → V × V) (i : Fin n) : V :=
  let S := shift (n := n) u
  let D := twistDiag (n := n) ζ z
  let x := fun j ↦ (v j).1
  let y := fun j ↦ (v j).2
  x i + b • y i + (z ^ n - 1) • (c • mix S x i + d • mix D y i + e • mix (S * D) y i)

end MathlibExt.LinearAlgebra.SectionPencil.Internal
