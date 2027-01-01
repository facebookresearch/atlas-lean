/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil
public import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# The weak Mordell–Weil theorem for elliptic curves

`MathlibExt.AlgebraicGeometry.EllipticCurve.weakMordellWeil`: for an elliptic curve `W` over a
number field and an integer `n ≥ 2`, the quotient of the group of points of `W` by its subgroup of
`n`-th multiples is finite.
-/

public section

namespace MathlibExt.AlgebraicGeometry.EllipticCurve

/-- **Weak Mordell–Weil theorem for elliptic curves.** Let $K$ be a number field, let $E$ be an
elliptic curve over $K$, given by a Weierstrass equation $W$ with coefficients in $K$ and nonzero
discriminant, and let $n \ge 2$ be an integer. Write $E(K)$ for the Mordell–Weil group of $E$, the
abelian group of the points of $E$ with coordinates in $K$ together with the point at infinity
(here, the points of the projective Weierstrass model of $W$). Then the quotient of $E(K)$ by its
subgroup $nE(K) = \{nP : P \in E(K)\}$ is finite:

$$[E(K) : nE(K)] < \infty.$$

This is a corollary of `MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil`,
by which $E(K)$ is finitely generated, and `ModN.instFinite`, by which a finitely generated abelian
group has finite quotient by its subgroup of $n$-th multiples when $n \ne 0$.

Source: as stated on the repository page `graph/roadmap/NumberTheory/arithmetic-geometry/`
`birch-and-swinnerton-dyer-conjecture/mordell-weil-and-descent/weak-mordell-weil-theorem.md`,
which credits [Joseph H. Silverman, *The Arithmetic of Elliptic Curves* (Chapter VIII, Theorem
VIII.1.1, p. 208, and Chapter X, the proof of Theorem X.4.2(b), p. 333)][silverman2009arithmetic]
(not read; unverified). -/
theorem weakMordellWeil {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] {n : ℕ} (hn : 2 ≤ n) :
    Finite (WeierstrassCurve.Projective.Point W ⧸
      (nsmulAddMonoidHom n : WeierstrassCurve.Projective.Point W →+ _).range) := by
  have : NeZero n := ⟨by omega⟩
  have : Module.Finite ℤ (WeierstrassCurve.Projective.Point W) :=
    Module.Finite.iff_addGroup_fg.mpr (MordellWeilWanted.mordellWeil W)
  -- Mathlib's quotient by the `n`-th multiples is taken by the range of scalar multiplication.
  have h : (LinearMap.range (LinearMap.lsmul ℤ (WeierstrassCurve.Projective.Point W)
      (n : ℤ))).toAddSubgroup =
      (nsmulAddMonoidHom n : WeierstrassCurve.Projective.Point W →+ _).range := by
    ext x
    simp
  have hfin : Finite (ModN (WeierstrassCurve.Projective.Point W) n) := inferInstance
  rw [← h]
  exact hfin

end MathlibExt.AlgebraicGeometry.EllipticCurve
