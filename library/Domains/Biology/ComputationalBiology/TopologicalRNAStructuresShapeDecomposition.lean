/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresShapeDecomposition.Counting

/-!
# Shape decomposition of topological RNA structures

For `1 ≤ g`, `1 ≤ λ`, `1 ≤ r` and `λ ≤ r + 1`, pruning secondary intervals and contracting
parallel arcs assigns a unique shape to each RNA structure. Its fiber consists of an exterior
secondary interval and one decorated stem per arc. The equivalence preserves genus, both length
bounds, and vertex and arc counts. Specializing to perfect matchings gives the chord form.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

namespace WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt.HarerZagier

/-- **Shape decomposition of `𝐃_g`** (Li–Reidys 2016, Theorem 7 and Corollary 2, equations (7)
and (9)): for `g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`, in `ℚ⟦x, y⟧`,

  `𝐃_g = 𝐃_0 𝐒_g((x²y)^r 𝐃_0² / (1 - x²y - (x²y)^r (𝐃_0² - 1)))`

and

  `𝐃_g = (𝐀 / 𝐁) 𝐂_g((x²y)^r 𝐀 / 𝐁²)`,

where `𝐒_g` and `𝐂_g` are the generating functions of shapes and of linear chord diagrams of
genus `g` (`shapeSeries g` and `MetaMathlibExt.HarerZagier.chordSeries g`), substituted by
`PowerSeries.subst`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 7, equation (7), and Corollary 2, equation (9). -/
public theorem genFun_shape_decomposition {g lam r : ℕ} (hg : 1 ≤ g) (hlam : 1 ≤ lam)
    (hr : 1 ≤ r) (hlr : lam ≤ r + 1) :
    genFun g lam r = genFun 0 lam r * (shapeSeries g).subst (shapeArgument lam r) ∧
      genFun g lam r = (polyA r : MvPowerSeries (Fin 2) ℚ) *
        (polyB lam r : MvPowerSeries (Fin 2) ℚ)⁻¹ * (chordSeries g).subst (chordArgument lam r)
    := by
  have hshape := ShapeDecomposition.shape_identity_of_fiber_equivs hr
    (ShapeDecomposition.Fibers.shapeFiberEquiv hg hr hlr)
  have hone := ShapeDecomposition.shape_identity_of_fiber_equivs (lam := 1) (r := 1) le_rfl
    (ShapeDecomposition.Fibers.shapeFiberEquiv hg le_rfl (by decide))
  exact ⟨hshape, ShapeDecomposition.chord_of_shape hlam hr hshape hone⟩

end WantedExt.Biology.ComputationalBiology.TopologicalRNAStructuresWanted
