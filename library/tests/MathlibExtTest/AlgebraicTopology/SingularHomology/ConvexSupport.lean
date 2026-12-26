/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ConvexSupport
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # A nonzero relative class restricted to an endpoint of its support -/

open CategoryTheory Limits Topology Set AlgebraicTopology ConvexSupport

noncomputable section

private abbrev X := TopCat.of ℝ
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev P := TopPair.ofSubset (X := X) ({0}ᶜ : Set ℝ)
private abbrev H₀ := (singularHomologyFunctor AddCommGrpCat.{0} 0).obj G
private def pos : P.snd := ⟨1, by norm_num⟩
private def negPt : P.snd := ⟨-1, by norm_num⟩
private def signedPoints := pointHomologyClass G P.snd pos - pointHomologyClass G P.snd negPt

private lemma separated : ZerothHomotopy.mk negPt ≠ ZerothHomotopy.mk pos := by
  intro he
  obtain ⟨q⟩ := (Quotient.exact he : Joined negPt pos)
  let f (t : unitInterval) : ℝ := (q t).val
  have hc : _root_.IsPreconnected (range f) :=
    isPreconnected_range (continuous_subtype_val.comp q.continuous)
  have hl : (-1 : ℝ) ∈ range f := ⟨0, congrArg Subtype.val q.source⟩
  have hr : (1 : ℝ) ∈ range f := ⟨1, congrArg Subtype.val q.target⟩
  obtain ⟨t, ht⟩ := hc.Icc_subset hl hr (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact (q t).property ht

private lemma signed_nonzero : signedPoints (1 : G) ≠ 0 := by
  classical
  let p (z : ZerothHomotopy P.snd) : G ⟶ G := if z = .mk pos then 𝟙 _ else 0
  let detect := (P.snd.singularHomology₀Iso G).hom ≫ Sigma.desc p
  have h (y : P.snd) : pointHomologyClass G P.snd y ≫ detect = p (.mk y) := by
    dsimp only [pointHomologyClass, detect]
    rw [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  have eq : signedPoints ≫ detect = 𝟙 G := by
    rw [signedPoints, Preadditive.sub_comp, h, h]
    dsimp only [p]
    rw [if_pos rfl, if_neg separated, sub_zero]
  intro hz
  have := ConcreteCategory.congr_hom eq (1 : G)
  change detect (signedPoints 1) = 1 at this
  rw [hz, map_zero] at this
  exact (by decide : (0 : G) ≠ 1) this

-- The local class at zero has boundary [+1] − [−1] in the punctured line, nonzero modulo four.
private lemma local_class : ∃ u : group (X := X) G 1 {0},
    (relativeSingularBoundary _ G 0).app P u = signedPoints 1 := by
  have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace ℝ)
  have : Subsingleton (ZerothHomotopy P.fst) := inferInstanceAs (Subsingleton (ZerothHomotopy ℝ))
  have hz : signedPoints ≫ H₀.map P.map = 0 := by
    rw [signedPoints, Preadditive.sub_comp, pointHomologyClass_naturality,
      pointHomologyClass_naturality]
    dsimp only [pointHomologyClass]
    rw [Subsingleton.elim (ZerothHomotopy.mk (P.map pos)) (.mk (P.map negPt)), sub_self]
  let a := relativeSingularHomologyKernelIsoOfContractibleAmbient _ G P 0
  let b := kernel.lift (H₀.map P.map) signedPoints hz
  refine ⟨(b ≫ a.inv) 1, ?_⟩
  have h : (b ≫ a.inv) ≫ (relativeSingularBoundary _ G 0).app P = signedPoints := by
    rw [← relativeSingularHomologyKernelIsoOfContractibleAmbient_hom_ι]
    change (b ≫ a.inv) ≫ a.hom ≫ kernel.ι (H₀.map P.map) = signedPoints
    rw [Category.assoc, a.inv_hom_id_assoc, kernel.lift_ι]
  exact ConcreteCategory.congr_hom h (1 : G)

-- The endpoint 0 is not interior to [0,1]. The actual restriction preserves a detected
-- nonzero class, and has exactly one preimage of this local value.
example : ∃ u : group (X := X) G 1 {0},
    (relativeSingularBoundary _ G 0).app P u = signedPoints 1 ∧ u ≠ 0 ∧
    ∃! c : group (X := X) G 1 (Icc 0 1),
      evaluate (X := X) G 1 (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) c = u := by
  obtain ⟨u, hu⟩ := local_class
  refine ⟨u, hu, fun h => signed_nonzero (hu.symm.trans (h ▸ map_zero _)), ?_⟩
  have hx : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have : IsIso (evaluate (X := X) G 1 hx) := isIso_model_restriction isCompact_Icc.isBounded
    ((convex_Icc _ _).starConvex hx) hx G 1
  exact (ConcreteCategory.bijective_of_isIso (evaluate (X := X) G 1 hx)).existsUnique u

-- Excision really can be needed: the chart has proper open image in the ambient line.
private def chart : X ⟶ X :=
  (TopCat.isoOfHomeo (X := X) (Y := TopCat.of (Metric.ball (0 : ℝ) 1)) Homeomorph.unitBall).hom ≫
    TopCat.subspaceIncl (X := X) (Metric.ball 0 1)

private lemma chart_open : IsOpenEmbedding chart :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp (Homeomorph.unitBall (E := ℝ)).isOpenEmbedding

private abbrev K : Set ℝ := Icc 0 1

example (i : ℕ) (a : (y : K) → group (X := X) G i {chart y.val})
    (h : ∀ y : K, ∃ U : Set X, IsOpen U ∧ chart y.val ∈ U ∧ ∃ b : group G i U,
      ∀ (z : K) (hz : chart z.val ∈ U), evaluate G i hz b = a z) :
    ∃! c : group (X := X) G i (chart '' K), ∀ y : K,
      evaluate (X := X) G i (mem_image_of_mem chart y.property) c = a y :=
  existsUnique_chart_class chart chart_open isCompact_Icc (convex_Icc _ _) G i a h
