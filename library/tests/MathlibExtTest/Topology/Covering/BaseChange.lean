/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.BaseChange
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic

noncomputable section

open CategoryTheory Limits IsCoveringMap.BaseChange Set
open scoped unitInterval

namespace PullbackCoverTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev torus := TopCat.of (T × T)
private abbrev line := TopCat.of ℝ
private abbrev circle := TopCat.of T
private def negFst : torus ⟶ circle := TopCat.ofHom ⟨fun z ↦ -z.1, continuous_fst.neg⟩
private def proj : line ⟶ circle := TopCat.ofHom ⟨(↑), AddCircle.continuous_mk' 1⟩
private lemma cov : IsCoveringMap proj := AddCircle.isCoveringMap_coe 1
private abbrev o : torus := (0, 0)
private abbrev e : proj ⁻¹' {negFst o} := ⟨(0 : ℝ), by change (0 : T) = -0; simp⟩
private abbrev z := (fiberHomeomorph negFst proj o).symm e
private abbrev W := (TopCat.pullbackCone negFst proj).pt
private abbrev q := TopCat.pullbackFst negFst proj
private abbrev circleLoop : Path (0 : T) 0 :=
  (AddCircle.zsmulLoop 1 0 1).cast (by simp) (by simp)
private def horizontal : Path o o := circleLoop.prod (Path.refl 0)
private def vertical : Path o o := (Path.refl 0).prod circleLoop

-- The base map negates the first circle coordinate. Starting at the sheet 0, a positive
-- horizontal loop ends on sheet -1, not 1; a vertical loop stays on sheet 0.
private lemma horizontal_endpoint :
    (fiberHomeomorph negFst proj o ((covering negFst proj cov).monodromy (.mk horizontal) z)).val =
      (-1 : ℝ) := by
  rw [fiberHomeomorph_monodromy]
  let l : C(I, ℝ) := ⟨fun t ↦ -(t : ℝ), continuous_subtype_val.neg⟩
  change (cov.monodromy (.mk (horizontal.map negFst.hom.continuous)) _).val = _
  apply (cov.monodromy_eq_apply_one (Γ := l) ?_ (by simp [l])).trans
  · simp [l]
  · funext t
    change ((-(t : ℝ) : ℝ) : T) = -((↑((1 : ℤ) • ((t : ℝ) * 1) + 0) : T))
    simp

private lemma vertical_image : (FundamentalGroup.map negFst.hom o)
    (FundamentalGroup.fromPath (.mk vertical)) = 1 := by
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (vertical.map negFst.hom.continuous) =
    Path.Homotopic.Quotient.mk (Path.refl _)
  congr 1

example : FundamentalGroup.fromPath (.mk horizontal) ∉
    (FundamentalGroup.mapOfEq q.hom (x := z.val) (y := o) rfl).range := by
  intro h
  have hfix := ((covering negFst proj cov).mem_range_mapOfEq_iff_monodromy_eq z
    (FundamentalGroup.fromPath (.mk horizontal))).mp h
  have := congrArg (fun v : q ⁻¹' {o} ↦ (fiberHomeomorph negFst proj o v).val) hfix
  rw [horizontal_endpoint] at this
  exact (by norm_num : (-1 : ℝ) ≠ 0) this

-- The marked component has a nontrivial fundamental group: a vertical winding belongs
-- to the image, even though horizontal winding does not. This is not the universal torus cover.
example : FundamentalGroup.fromPath (.mk vertical) ∈
    (FundamentalGroup.mapOfEq (q.hom.comp (ContinuousMap.subtypeVal (pathComponent z.val)))
      (x := (⟨z.val, mem_pathComponent_self _⟩ : pathComponent z.val)) (y := o) rfl).range := by
  have h := component_range_eq_kernel negFst proj cov o e
  exact h.symm ▸ (show FundamentalGroup.fromPath (.mk vertical) ∈
    (FundamentalGroup.map negFst.hom o).ker from vertical_image)

example : FundamentalGroup.fromPath (.mk vertical) ≠ 1 := by
  intro h
  let snd : C(torus, T) := ⟨Prod.snd, continuous_snd⟩
  have hs := congrArg (fun v ↦ AddCircle.windingNumber ((FundamentalGroup.map snd o) v)) h
  change AddCircle.windingNumber (FundamentalGroup.fromPath (.mk circleLoop)) = _ at hs
  have hone : AddCircle.windingNumber (FundamentalGroup.fromPath (.mk circleLoop)) = 1 :=
    AddCircle.windingNumber_zsmulLoop 0 1
  rw [hone] at hs
  simp [AddCircle.windingNumber] at hs

-- Surjectivity is not part of Mathlib's covering predicate. The chosen pullback of an
-- empty covering is still a covering, and the identified fiber is actually empty.
example (f : torus ⟶ circle) (p : TopCat.of PEmpty.{1} ⟶ circle) :
    IsCoveringMap (pullback.fst f p) ∧ IsEmpty ((TopCat.pullbackFst f p) ⁻¹' {o}) :=
  ⟨covering_fst f p (.of_isEmpty _), Function.isEmpty fun x ↦ (fiberHomeomorph f p o x).val⟩


-- A marked section would supply a lift of the entire negative projection to the real line,
-- which the horizontal loop obstructs. Pulling back over the line itself has a diagonal section.
example : ¬ ∃ s : C(torus, W), (∀ t, q (s t) = t) ∧ s o = z.val := by
  intro hs
  have : LocallyPathConnectedSpace T :=
    (cov.isQuotientMap QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace torus := inferInstanceAs (LocallyPathConnectedSpace (T × T))
  have hr := (exists_section_iff negFst proj cov o e).mp hs
  let γ := FundamentalGroup.fromPath (.mk horizontal)
  have h := hr (show (FundamentalGroup.map negFst.hom o) γ ∈ _ from ⟨γ, rfl⟩)
  have hx := (cov.mem_range_mapOfEq_iff_monodromy_eq e ((FundamentalGroup.map negFst.hom o) γ)).mp h
  have h₀ : (fiberHomeomorph negFst proj o ((covering negFst proj cov).monodromy γ.asHom z)).val =
      (0 : ℝ) := congrArg Subtype.val
        ((fiberHomeomorph_monodromy negFst proj cov γ.asHom z).trans hx)
  exact (by norm_num : (-1 : ℝ) ≠ 0) (horizontal_endpoint.symm.trans h₀)

example : ∃ s : C(line, (TopCat.pullbackCone proj proj).pt),
    ∀ t, TopCat.pullbackFst proj proj (s t) = t :=
  ⟨⟨fun t ↦ ⟨(t, t), rfl⟩, (continuous_id.prodMk continuous_id).subtype_mk _⟩, fun _ ↦ rfl⟩

end PullbackCoverTest
