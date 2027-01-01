/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MathlibExt.LinearAlgebra.GeneralPosition

/-!
# Counting boundary points in general position

A proper affine subspace cannot contain a full affine basis. Thus a hyperplane boundary costs
at most the ambient dimension when one passes from a closed half-space to its strict side.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

/-- **General-position points on a proper affine subspace.** Let a family of points in an
$n$-dimensional affine space over a division ring be in general position, meaning that any at
most $n+1$ are affinely independent. A finite selection whose points all belong to a proper
affine subspace contains at most $n$ indices. -/
public theorem card_le_of_mem_proper_affineSubspace {K V E I : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddTorsor V E] {p : I → E}
    (hgp : IsGeneralPosition K (Module.finrank K V) p) {H : AffineSubspace K E} (hH : H ≠ ⊤)
    (S : Finset I) (hS : ∀ i ∈ S, p i ∈ H) : S.card ≤ Module.finrank K V := by
  by_contra! h
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq h
  have hi := hgp T hcard.le
  have htop : affineSpan K (Set.range (T.restrict p)) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hcard)
  apply hH
  apply top_unique
  rw [← htop, affineSpan_le]
  rintro _ ⟨i, rfl⟩
  exact hS i (hTS i.property)

end MathlibExt.Combinatorics.ConvexPosition3D
