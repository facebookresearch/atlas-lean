/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.HalfSpaceBoundary
import MathlibExt.AlgebraicTopology.SingularHomology.Local
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.ZMod.Basic

/-! # Distinguishing the boundary and the interior of the entire unit interval -/

open CategoryTheory Limits Set AlgebraicTopology HalfSpaceBoundary

noncomputable section

private abbrev X := TopCat.of unitInterval
private abbrev P (t : unitInterval) := TopPair.ofSubset (X := X) ({t}ᶜ : Set X)
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev H (t : unitInterval) := (relativeSingularHomologyFunctor _ G 1).obj (P t)
private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma vanish_left (V : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero ((relativeSingularHomologyFunctor _ V n).obj (P 0)) := by
  apply isZero_local_of_face (n := 1) (x := (0 : unitInterval)) (X := X)
    (IccLeftChart 0 1) isClosed_singleton _ _ V n
  · exact (zero_lt_one : (0 : ℝ) < 1)
  · change (0 : ℝ) - 0 = 0; exact sub_self _

private lemma vanish_right (V : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero ((relativeSingularHomologyFunctor _ V n).obj (P 1)) := by
  apply isZero_local_of_face (n := 1) (x := (1 : unitInterval)) (X := X)
    (IccRightChart 0 1) isClosed_singleton _ _ V n
  · exact (zero_lt_one : (0 : ℝ) < 1)
  · change (1 : ℝ) - 1 = 0; exact sub_self _

private abbrev E := EuclideanSpace ℝ (Fin 1)
-- Use the same chart for every interior point. An open Euclidean patch computes its local
-- homology; the inclusion into the closed interval preserves that group.
private def interiorIso (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) (G : AddCommGrpCat.{0}) :
    localSingularHomology G 1 X t ≅ G := by
  let e : E ≃ₜ ℝ := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph
  let U : Set E := e ⁻¹' Ioo (0 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage e.continuous
  let v : U := ⟨e.symm t.val, by
    change 0 < e (e.symm t.val) ∧ e (e.symm t.val) < 1
    rw [e.apply_symm_apply]; exact ⟨unitInterval.pos_iff_ne_zero.mpr h₀, unitInterval.lt_one_iff_ne_one.mpr h₁⟩⟩
  let equiv : U ≃ₜ Ioo (0 : ℝ) 1 := e.subtype fun _ => Iff.rfl
  let inc := Set.inclusion (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ unitInterval)
  have hop : Topology.IsOpenEmbedding inc := Topology.IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  let f : TopCat.of U ⟶ X := TopCat.ofHom ⟨inc ∘ equiv,hop.continuous.comp equiv.continuous⟩
  have hf : Topology.IsOpenEmbedding f := hop.comp equiv.isOpenEmbedding
  have iso := isIso_localSingularHomologyMap_of_isOpenEmbedding G 1 f hf v isClosed_singleton
  have hv : f v = t := Subtype.ext (e.apply_symm_apply _)
  let m := (relativeSingularHomologyFunctor _ G 1).map (puncturedPairMap f v fun _ => hf.injective.ne)
  exact eqToIso (congrArg (localSingularHomology G 1 X) hv.symm) ≪≫ (asIso m).symm ≪≫
    openEuclideanLocalHomologyIso G 1 1 ho v ≪≫ eqToIso (ite_eq_left rfl)

private lemma interior_class (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    ∃ a : H t, a ≠ 0 := by
  let e := interiorIso t h₀ h₁ G
  refine ⟨e.inv (1 : G), fun h => ?_⟩
  have h' := congrArg e.hom h
  rw [← ConcreteCategory.comp_apply, e.inv_hom_id, map_zero] at h'
  exact (by decide : (1 : G) ≠ 0) h'

-- This tests all points, not just a positive and a negative example.
example (t : unitInterval) : IsZero (H t) ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra! hi
    obtain ⟨a, ha⟩ := interior_class t hi.1 hi.2
    exact ha ((AddCommGrpCat.subsingleton_of_isZero h).elim a 0)
  · rintro (rfl | rfl)
    · exact vanish_left G 1
    · exact vanish_right G 1

-- A disconnected half-plane patch. The inclusion is an equivalence even though the
-- punctured patch and the patch itself cannot both be contracted to a single point.
private abbrev Y := EuclideanHalfSpace 2
private abbrev tangent (z : Y) := z.val (1 : Fin 2)
private abbrev patch : Set Y := {z | tangent z ≠ 0}
private abbrev removed : Set Y := {z | z.val 0 = 0 ∧ 0 < tangent z}
private lemma tang_cont : Continuous tangent :=
  (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_subtype_val
private lemma patch_open : IsOpen patch :=
  isOpen_compl_singleton.preimage tang_cont
private def facePt (a : ℝ) : Y := ⟨EuclideanSpace.single (1 : Fin 2) a, by
  simp [EuclideanSpace.single]⟩
private lemma tang_pt (a : ℝ) : tangent (facePt a) = a := by simp [tangent, facePt]

example : ¬IsPreconnected patch ∧ facePt 1 ∈ patch ∩ removed ∧
    ∃ h : ContinuousMap.HomotopyEquiv ↥(removedᶜ ∩ patch) patch, ∀ z, (h z).val = z.val := by
  refine ⟨?_, ⟨?_, ?_⟩, complementEquiv patch_open removed (fun _ h _ => h.1),
    complementEquiv_apply patch_open removed (fun _ h _ => h.1)⟩
  · intro hp
    have hm : facePt (-1) ∈ patch := by change tangent _ ≠ 0; rw [tang_pt]; norm_num
    have hp' : facePt 1 ∈ patch := by change tangent _ ≠ 0; rw [tang_pt]; norm_num
    have hh := hp.image tangent tang_cont.continuousOn
    have hz := hh.Icc_subset (mem_image_of_mem _ hm) (mem_image_of_mem _ hp')
    obtain ⟨z, hz', he⟩ := hz (show (0 : ℝ) ∈ Icc (tangent (facePt (-1))) (tangent (facePt 1)) by
      simp [tang_pt])
    exact hz' he
  · change tangent _ ≠ 0; rw [tang_pt]; norm_num
  · change (facePt 1).val 0 = 0 ∧ 0 < tangent (facePt 1)
    rw [tang_pt]; exact ⟨by simp [facePt], zero_lt_one⟩
