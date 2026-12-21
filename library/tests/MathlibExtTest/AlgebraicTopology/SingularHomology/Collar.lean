/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Collar
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic

/-! # The two endpoint collars of an interval -/

open CategoryTheory Limits Set Topology AlgebraicTopology CollarHomology

noncomputable section

private abbrev X := TopCat.of unitInterval
private abbrev B : Set X := {0, 1}
private abbrev P := TopPair.ofSubset (X := X) B
private abbrev T := Ico (0 : ℝ) (1 / 2)
private def left (t : T) : unitInterval := ⟨t.val, t.property.1, by linarith [t.property.2]⟩
private instance : Finite B := ((Set.finite_singleton (1 : X)).insert 0).to_subtype

private def chart (p : B × T) : unitInterval :=
  if p.1.val = 0 then left p.2 else unitInterval.symm (left p.2)

private lemma incidence : IsOpenEmbedding chart := by
  have hl : IsOpenEmbedding left := IsOpenEmbedding.inclusion
    (show T ⊆ Icc (0 : ℝ) 1 from fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (by
      have eq : (Subtype.val : unitInterval → ℝ) ⁻¹' T = {t | t.val < 1 / 2} := by
        ext t; exact ⟨fun h => h.2, fun h => ⟨t.property.1, h⟩⟩
      rw [eq]; exact isOpen_lt continuous_subtype_val continuous_const)
  have hr : IsOpenEmbedding (fun t : T => unitInterval.symm (left t)) :=
    unitInterval.symmHomeomorph.isOpenEmbedding.comp hl
  have h (b : B) : IsOpenEmbedding (fun t : T => chart (b, t)) := by
    by_cases hb : b.val = 0
    · simpa only [chart, hb, ite_true] using hl
    · simpa only [chart, hb, ite_false] using hr
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 (fun b => (h b).continuous)) _
    (isOpenMap_prod_of_discrete_left.2 (fun b => (h b).isOpenMap))
  rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, t⟩ eq
  have eq' := congrArg Subtype.val eq
  change ((if a = 0 then left s else unitInterval.symm (left s)) : unitInterval).val =
    ((if b = 0 then left t else unitInterval.symm (left t)) : unitInterval).val at eq'
  rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals change _ = _ at ha hb; subst a; subst b
  all_goals simp [left, unitInterval.coe_symm_eq] at eq'
  all_goals first
    | exact Prod.ext rfl (Subtype.ext (by linarith))
    | exfalso; linarith [s.2.2, t.2.2]

private def collar : Collar B (1 / 2) where
  pos := by norm_num
  chart := chart
  openEmbedding := incidence
  anchor b := by
    obtain ⟨a, ha⟩ := b
    rcases ha with h | h <;> change a = _ at h <;> subst a <;>
      apply Subtype.ext <;> simp [chart, left]

private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev H := singularHomologyIntData AddCommGrpCat.{0} G
private def p : B := ⟨0, by simp [B]⟩
private def q : B := ⟨1, by simp [B]⟩
private def d := pointHomologyClass G (TopCat.of B) q - pointHomologyClass G (TopCat.of B) p
private abbrev toNat (Y : TopCat.{0}) := (singularHomologyNatToIntIso _ G 0).app Y
private def signed := d ≫ (toNat (TopCat.of B)).inv

private lemma endpoints_ne : ZerothHomotopy.mk p ≠ ZerothHomotopy.mk q := by
  intro h
  obtain ⟨f⟩ := (Quotient.exact h : Joined p q)
  have hpq : p = q := f.source.symm.trans (((isPreconnected_range f.continuous).subsingleton
    (mem_range_self 0) (mem_range_self 1)).trans f.target)
  exact zero_ne_one (congrArg (fun b : B => b.val.val) hpq : (0 : ℝ) = 1)

private lemma endpoint_detector : ∃ ε : (H.H 0).obj (TopCat.of B) ⟶ G, signed ≫ ε = 𝟙 G := by
  classical
  let leg (z : ZerothHomotopy B) : G ⟶ G := if z = .mk q then 𝟙 _ else 0
  let f := ((TopCat.of B).singularHomology₀Iso G).hom ≫ Sigma.desc leg
  have pt (b : B) : pointHomologyClass G (TopCat.of B) b ≫ f = leg (.mk b) := by
    dsimp only [pointHomologyClass, f]; rw [Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  refine ⟨(toNat (TopCat.of B)).hom ≫ f, ?_⟩
  change (d ≫ (toNat _).inv) ≫ (toNat _).hom ≫ f = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, d, Preadditive.sub_comp, pt, pt]
  have hl : leg (.mk p) = 0 := ite_eq_right endpoints_ne
  have hr : leg (.mk q) = 𝟙 G := ite_eq_left rfl
  rw [hl, hr, sub_zero]

private lemma preimage_signed : ∃ a : (H.Hₚ 1).obj P, H.boundary 1 P a = signed 1 := by
  let i : TopCat.of B ⟶ X := P.map
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 0).obj G
  have hz : d ≫ F.map i = 0 := by
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
    have : Subsingleton (ZerothHomotopy X) :=
      inferInstanceAs (Subsingleton (ZerothHomotopy unitInterval))
    rw [d, Preadditive.sub_comp, pointHomologyClass_naturality, pointHomologyClass_naturality]
    dsimp only [pointHomologyClass]
    rw [Subsingleton.elim (ZerothHomotopy.mk (i q)) (.mk (i p)), sub_self]
  have hz' : signed ≫ H.subspaceMap (1 - 1) P = 0 := by
    have h := (singularHomologyNatToIntIso _ G 0).inv.naturality i
    change F.map i ≫ (toNat _).inv = (toNat _).inv ≫ (H.H 0).map i at h
    change (d ≫ (toNat _).inv) ≫ (H.H 0).map i = 0
    rw [Category.assoc, ← h, ← Category.assoc, hz, zero_comp]
  have ex := TopPair.HomologyTheoryData.IsExact.exact_boundary_subspaceMap H 1 P
  exact (ShortComplex.ab_exact_iff _).mp ex (signed 1) (ConcreteCategory.congr_hom hz' (1 : G))

-- The boundary reads [+1] − [0]; after removing both endpoints and projecting the two
-- positive collar ends back onto them, the terminal coefficient is still 1, not −1 or 0.
example :
    let hB : IsClosed B := ((Set.finite_singleton (1 : X)).insert 0).isClosed
    let iso := comparison collar hB G 1
    let proj := (H.H 0).map (TopCat.ofHom (X := TopCat.of (B × Ioo (0 : ℝ) (1 / 2)))
      (Y := TopCat.of B) ⟨Prod.fst, continuous_fst⟩)
    ∃ (a : (H.Hₚ 1).obj P) (ε : (H.H 0).obj (TopCat.of B) ⟶ G),
      H.boundary 1 P a = signed 1 ∧
        ε (proj (H.boundary 1 (positivePair collar) (iso.hom a))) = 1 := by
  intro hB iso proj
  obtain ⟨a, ha⟩ := preimage_signed
  obtain ⟨ε, hε⟩ := endpoint_detector
  refine ⟨a, ε, ha, ?_⟩
  have h := ConcreteCategory.congr_hom (comparison_boundary collar hB G 1) a
  exact (congrArg (fun x => ε x) (h.trans ha)).trans (ConcreteCategory.congr_hom hε (1 : G))

-- The quarter point belongs to the wider collar but not the narrow one. The two class
-- comparisons nevertheless agree after the narrower positive strip is included in the wider.
example :
    let x : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let hs : 0 < (1 / 8 : ℝ) := by norm_num
    let hs' : (1 / 8 : ℝ) ≤ 1 / 2 := by norm_num
    let hB : IsClosed B := ((Set.finite_singleton (1 : X)).insert 0).isClosed
    x ∈ collar.neighborhood ∧ x ∉ (collar.trim hs hs').neighborhood ∧
      ∀ a : (H.Hₚ 1).obj P, (H.Hₚ 1).map (widen collar hs hs')
        ((comparison (collar.trim hs hs') hB G 1).hom a) = (comparison collar hB G 1).hom a := by
  intro x hs hs' hB
  refine ⟨⟨(p, ⟨1 / 4, by norm_num, by norm_num⟩), ?_⟩, ?_, fun a =>
    ConcreteCategory.congr_hom (comparison_trim collar hs hs' hB G 1) a⟩
  · apply Subtype.ext; simp [collar, chart, p, left, x]
  · rintro ⟨⟨b, t⟩, ht⟩
    rw [trim_chart] at ht
    have h := congrArg Subtype.val ht
    by_cases hb : b.val = 0 <;> simp [collar, chart, hb, left, x] at h <;> linarith [t.2.2]
