/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FunctionFieldPullback
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTopRep
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ContShortExactDiscrete
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul

/-! # The Kummer sequence of an elliptic curve as a short exact sequence of discrete modules

For a Weierstrass curve `W'` over a field `K`, a field extension `L` of `K` and a natural number
`m`, `W'.kummerShortComplex L m` is the short complex
`0 → W'[m](L) → W'(L) → W'(L) → 0` in `TopRep ℤ Gal(L/K)` formed by the inclusion of the
`m`-torsion and multiplication by `m` (`WeierstrassCurve.Affine.torsionTopRepι` and
`WeierstrassCurve.Affine.pointsTopRepZSMul`), where `W'(L)` is the group `(W'⁄L).Point` of
nonsingular points of `W'` with coordinates in `L` (the point at infinity and the nonsingular
affine points). When `W'` is elliptic, `L` is algebraically closed and integral over `K`, and
`m ≠ 0`, it satisfies `TopRep.ContShortExact`, a condition under
which the continuous cochains of a short complex over a locally compact group form a short exact
sequence. Multiplication by `m` is surjective on the points of an elliptic curve over an
algebraically closed field for every `m ≠ 0`, in every characteristic, and the stabilizers of
points are open; `TopRep.ContShortExact.of_discrete` turns these facts into the statement. For
`L = AlgebraicClosure K` the short complex is `WeierstrassCurve.kummerShortComplex`, in
`TopRep ℤ (Field.absoluteGaloisGroup K)`.
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve.Affine

variable {K : Type u} [Field K] (W' : Affine K) (L : Type u) [Field L] [Algebra K L]
  [DecidableEq L]

/-- The Kummer sequence `0 → W'[m](L) → W'(L) → W'(L) → 0` of the Weierstrass curve `W'` over `K`,
for a field extension `L` of `K` and a natural number `m`, as a short complex in
`TopRep ℤ Gal(L/K)`: its first map is the inclusion `W'.torsionTopRepι L m` of the `m`-torsion
points with coordinates in `L`, and its second map is multiplication by `m`,
`W'.pointsTopRepZSMul L m`, on the group `(W'⁄L).Point` of nonsingular points with coordinates in
`L`. -/
noncomputable def kummerShortComplex (m : ℕ) : ShortComplex (TopRep.{u} ℤ Gal(L/K)) :=
  ShortComplex.mk (W'.torsionTopRepι L m) (W'.pointsTopRepZSMul L m) (by
    ext P
    exact (Submodule.mem_torsionBy_iff _ _).1 P.2)

/-- Let `W'` be an elliptic curve over a field `K`, let `L` be an algebraically closed field that
is an integral extension of `K`, and let `m ≠ 0` be a natural number. Then the Kummer sequence
`0 → W'[m](L) → W'(L) → W'(L) → 0` of discrete objects of `TopRep ℤ Gal(L/K)`, formed by the
inclusion of the `m`-torsion points and multiplication by `m` on the points with coordinates in
`L`, satisfies `TopRep.ContShortExact`. -/
theorem kummerShortComplex_contShortExact [IsAlgClosed L] [Algebra.IsIntegral K L]
    [W'.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    TopRep.ContShortExact (W'.kummerShortComplex L m) := by
  have : DiscreteTopology (W'.kummerShortComplex L m).X₁ :=
    inferInstanceAs (DiscreteTopology (W'.torsionTopRep L m))
  have : DiscreteTopology (W'.kummerShortComplex L m).X₂ :=
    inferInstanceAs (DiscreteTopology (W'.pointsTopRep L))
  have : DiscreteTopology (W'.kummerShortComplex L m).X₃ :=
    inferInstanceAs (DiscreteTopology (W'.pointsTopRep L))
  refine TopRep.ContShortExact.of_discrete ?_ ?_ ?_ ?_
  · exact Subtype.val_injective
  · intro y hy
    exact ⟨⟨y, (Submodule.mem_torsionBy_iff _ _).2 hy⟩, rfl⟩
  · intro y
    exact Point.exists_zsmul_eq_of_isAlgClosed (W'.baseChange L) (Int.natCast_ne_zero.2 hm) y
  · exact W'.pointsTopRep_isOpen_setOf_ρ_eq L

end WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]

/-- The Kummer sequence of the Weierstrass curve `W` over `K` with coordinates in
`AlgebraicClosure K`, as a short complex in `TopRep ℤ (Field.absoluteGaloisGroup K)`: the short
complex `W.toAffine.kummerShortComplex (AlgebraicClosure K) m`, formed by the inclusion of the
`m`-torsion points and multiplication by `m`. -/
noncomputable abbrev kummerShortComplex (m : ℕ) :
    ShortComplex (TopRep.{u} ℤ (Field.absoluteGaloisGroup K)) :=
  W.toAffine.kummerShortComplex (AlgebraicClosure K) m

/-- Let `W` be an elliptic curve over a field `K` and let `m ≠ 0` be a natural number. Then the
Kummer sequence `0 → W[m] → W(AlgebraicClosure K) → W(AlgebraicClosure K) → 0` of discrete objects
of `TopRep ℤ (Field.absoluteGaloisGroup K)`, formed by the inclusion of the `m`-torsion points and
multiplication by `m` on the points with coordinates in `AlgebraicClosure K`, satisfies
`TopRep.ContShortExact`. -/
theorem kummer_contShortExact [W.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    TopRep.ContShortExact (W.kummerShortComplex m) :=
  W.toAffine.kummerShortComplex_contShortExact (AlgebraicClosure K) hm

end WeierstrassCurve
