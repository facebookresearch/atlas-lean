/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ComplexPointsCohomologicalDimension

/-!
# Tests for the cohomological dimension of closed algebraic subsets

On a proper scheme over `ℂ` of Krull dimension at most `n`, a complex of flasque sheaves that is
exact in positive degrees has exact global sections in every degree greater than `2 * n`. Near a
closed subset of Krull dimension zero with compact set of complex points, no degree is lost.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.ComplexAnalytification MathlibExt.Topology.Sheaves

namespace MathlibExtTest.AlgebraicGeometry.ComplexPointsCohomologicalDimension

variable {Y : Scheme.{0}} {y : Y ⟶ Spec (.of ℂ)}
  (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (ComplexPoints y))) ℤ)

/-- Near a closed subset of Krull dimension zero, no degree is lost. -/
example [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y] (hI : ∀ i, (I.X i).IsFlasque)
    (hex : ∀ i, 0 < i → I.ExactAt i) (T : Closeds Y) (hT : topologicalKrullDim T = 0)
    (hc : IsCompact {p : ComplexPoints y | p.schemePoint ∈ T}) :
    ExactNear (I.d 0 1) (I.d 1 2) {p : ComplexPoints y | p.schemePoint ∈ T} :=
  exactNear_setOf_schemePoint_mem I hI hex (n := 0) T hT.le hc rfl rfl (by simp)

/-- On a proper scheme over `ℂ` of Krull dimension at most `n`, global sections are exact in every
degree greater than `2 * n`. -/
example [IsProper y] {n : ℕ} (hY : topologicalKrullDim Y ≤ n) (hI : ∀ i, (I.X i).IsFlasque)
    (hex : ∀ i, 0 < i → I.ExactAt i) {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l)
    (hj : 2 * n < j) (z : (I.X j).obj.obj (op ⊤)) (hz : (I.d j l).hom.app (op ⊤) z = 0) :
    ∃ w : (I.X i).obj.obj (op ⊤), (I.d i j).hom.app (op ⊤) w = z := by
  have huniv : {p : ComplexPoints y | p.schemePoint ∈ (⊤ : Closeds Y)} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ trivial
  have hc : IsCompact {p : ComplexPoints y | p.schemePoint ∈ (⊤ : Closeds Y)} := by
    have : Subsingleton (ComplexPoints (𝟙 (Spec (.of ℂ)))) :=
      ⟨fun p q ↦ ComplexPoints.ext <| (Category.comp_id p.hom).symm.trans <|
        p.hom_comp.trans <| q.hom_comp.symm.trans <| Category.comp_id q.hom⟩
    rw [huniv]
    exact (ComplexPoints.isProperMap_map (y' := 𝟙 _) y (Category.comp_id y)).isCompact_preimage
      isCompact_univ
  have h := exactNear_setOf_schemePoint_mem I hI hex (n := n) ⊤
    ((Homeomorph.Set.univ Y).isInducing.topologicalKrullDim_le.trans hY) hc hij hjl (by simpa)
  obtain ⟨V, hV, hKV, w, hw⟩ := liftsNear_iff.mp (exactNear_iff.mp h ⊤ (Set.subset_univ _) z hz)
  obtain rfl : V = ⊤ := top_unique fun q _ ↦
    hKV (show q.schemePoint ∈ (⊤ : Closeds Y) from trivial)
  exact ⟨w, hw.trans (ConcreteCategory.congr_hom ((I.X j).obj.map_id (op ⊤)) z)⟩

end MathlibExtTest.AlgebraicGeometry.ComplexPointsCohomologicalDimension
