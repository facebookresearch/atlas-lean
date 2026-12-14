/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ConePuncture
import Mathlib.Tactic

/-! # Recovering the base of a fan from point deletions -/

public noncomputable section

open CategoryTheory MonoidalCategory Set Function Topology TopologicalSpace

namespace ConePuncture

universe u
variable (X Y : TopCat.{u})
local notation "J" => unitInterval
local notation "pt(" a "," t ")" => TopCat.coneCylinder X (a, Homeomorph.symm TopCat.I.homeomorph t)
local notation "apex" => TopCat.conePoint X PUnit.unit
local notation "off(" p ")" => Set.compl (singleton p)

private lemma half_path : PathConnectedSpace (Iio (1 : J)) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine ⟨0,zero_lt_one,fun s hs ↦ ?_⟩
  exact ⟨⟨⟨Icc.convexComb 0 s,Icc.continuous_convexComb ..⟩,Icc.convexComb_zero ..,
    Icc.convexComb_one ..⟩,fun t ↦ (Icc.convexComb_le bot_le t).trans_lt (show s < 1 from hs)⟩

/-- **Connectivity after deletion of the cone apex.**

The cone minus its apex is connected exactly when its base is connected, and path connected
exactly when its base is path connected. Two points in the punctured cone are joined there
if and only if their base labels are joined in the base; their heights below one do not matter.

Source: Derived from the half-open cylinder description. The cone construction follows
A. Hatcher, *Algebraic Topology*, Chapter 0, p. 9. D. Bartošová and A. Kwiatkowska,
[*Lelek fan from a projective Fraïssé limit*](https://arxiv.org/pdf/1312.7514), §1.1, pp. 1–2,
describe the off-apex coordinates of the classical Cantor fan. -/
theorem apex_deletion : (IsConnected off(apex) ↔ ConnectedSpace X) ∧
    (IsPathConnected off(apex) ↔ PathConnectedSpace X) ∧
    ∀ (a b : X) (s r : Iio (1 : J)), JoinedIn off(apex) (pt(a,s.val)) (pt(b,r.val)) ↔
      Joined a b := by
  have : PathConnectedSpace (Iio (1 : J)) := half_path
  obtain ⟨e,rep⟩ := apex_chart X
  have onto : Surjective (Prod.fst : X × Iio (1 : J) → X) := fun x ↦ ⟨(x,⟨0,zero_lt_one⟩),rfl⟩
  rw [isConnected_iff_connectedSpace,isPathConnected_iff_pathConnectedSpace]
  refine ⟨⟨fun _ ↦ (onto.comp e.symm.surjective).connectedSpace
    (continuous_fst.comp e.symm.continuous),
    fun _ ↦ e.connectedSpace_iff.mp inferInstance⟩,
    ⟨fun _ ↦ (onto.comp e.symm.surjective).pathConnectedSpace
    (continuous_fst.comp e.symm.continuous),fun _ ↦ e.pathConnectedSpace⟩,?_⟩
  intro a b s r; rw [← rep a s,← rep b r,joinedIn_iff_joined (e (a,s)).prop (e (b,r)).prop]
  constructor
  · intro h; change Joined (e (a,s)) (e (b,r)) at h
    have hh := h.map e.symm.continuous; rw [e.symm_apply_apply,e.symm_apply_apply] at hh
    exact hh.map continuous_fst
  · intro h; exact (h.prod (PathConnectedSpace.joined s r)).map e.continuous

/-- **Recognition of cone tips by deletion.**

Suppose a space has at least two points and no path joins two distinct points. The base
embedded at height zero in its cone consists of exactly the points whose deletion leaves
a path-connected complement. No apex or height function is needed to recognize this subset
intrinsically. In particular this applies to nontrivial totally disconnected spaces.

Source: Intrinsic tip criterion derived here using the cone construction in A. Hatcher,
*Algebraic Topology*, Chapter 0, p. 9. D. Bartošová and A. Kwiatkowska,
[*Lelek fan from a projective Fraïssé limit*](https://arxiv.org/pdf/1312.7514), §1.1, pp. 1–2,
give the classical Cantor fan and its arms, not this general deletion criterion. -/
theorem tips [Nontrivial X] (rigid : ∀ x y : X, Joined x y → x = y) (z : TopCat.cone X) :
    IsPathConnected off(z) ↔ z ∈ range (TopCat.coneBase X) := by
  refine ⟨fun h ↦ ?_,?_⟩
  · obtain ⟨⟨a,s⟩,rfl⟩ := (TopCat.coneCylinder_isQuotientMap X).surjective z
    let t := TopCat.I.homeomorph s
    change IsPathConnected off(pt(a,t)) at h
    change pt(a,t) ∈ range (TopCat.coneBase X)
    rcases eq_or_ne t 0 with h0 | h0
    · rw [h0]; exact ⟨a,rfl⟩
    rcases eq_or_ne t 1 with h1 | h1
    · have one : pt(a,(1 : J)) = apex := TopCat.coneCylinder_eq_conePoint_of_snd_eq_one X _ rfl
      rw [h1,one] at h
      have : PathConnectedSpace X := (apex_deletion X).2.1.mp h
      obtain ⟨a,b,ne⟩ := exists_pair_ne X
      exact (ne (rigid a b (PathConnectedSpace.joined a b))).elim
    · obtain ⟨b,ne,j⟩ := (interior_paths X a t (lt_of_le_of_ne bot_le h0.symm)
        (lt_of_le_of_ne le_top h1)).1.mp h
      exact (ne (rigid a b j).symm).elim
  · rintro ⟨a,rfl⟩; exact tip_deletion X a

/-- **Unmarked homeomorphisms of fans recover the base homeomorphisms.**

For two nontrivial spaces whose paths all have equal endpoints, each homeomorphism between
their cones restricts to a unique homeomorphism between their height-zero bases. In
particular their cones are homeomorphic if and only if the original spaces are homeomorphic.
No preservation of the apex, radial coordinates, or heights is assumed of the input map.

Source: Reconstruction derived here from the deletion tests. The functorial cone construction
follows A. Hatcher, *Algebraic Topology*, Chapter 0, p. 9. -/
theorem recover_base [Nontrivial X] [Nontrivial Y] (hx : ∀ x y : X, Joined x y → x = y)
    (hy : ∀ x y : Y, Joined x y → x = y) :
    (∀ H : TopCat.cone X ≃ₜ TopCat.cone Y, ∃! e : X ≃ₜ Y,
      ∀ a, H (TopCat.coneBase X a) = TopCat.coneBase Y (e a)) ∧
      (Nonempty (TopCat.cone X ≃ₜ TopCat.cone Y) ↔ Nonempty (X ≃ₜ Y)) := by
  have gets (H : TopCat.cone X ≃ₜ TopCat.cone Y) (z : TopCat.cone X) :
      z ∈ range (TopCat.coneBase X) ↔ H z ∈ range (TopCat.coneBase Y) := by
    rw [← tips X hx,← tips Y hy,← H.isPathConnected_preimage]
    rw [show H ⁻¹' off(H z) = off(z) by ext x; exact H.injective.eq_iff.not]
  have res (H : TopCat.cone X ≃ₜ TopCat.cone Y) : ∃! e : X ≃ₜ Y,
      ∀ a, H (TopCat.coneBase X a) = TopCat.coneBase Y (e a) := by
    let A := (TopCat.coneBase_isEmbedding X).toHomeomorph
    let B := (TopCat.coneBase_isEmbedding Y).toHomeomorph
    let G := H.subtype (gets H)
    let e := A.trans (G.trans B.symm)
    have eq (a : X) : H (TopCat.coneBase X a) = TopCat.coneBase Y (e a) :=
      (congrArg Subtype.val (B.apply_symm_apply (G (A a)))).symm
    refine ⟨e,eq,fun e' hm ↦ ?_⟩; ext a; exact (TopCat.coneBase_isEmbedding Y).injective
      ((hm a).symm.trans (eq a))
  exact ⟨res,⟨fun ⟨H⟩ ↦ ⟨(res H).exists.choose⟩,fun ⟨e⟩ ↦
    ⟨TopCat.homeoOfIso (TopCat.coneFunctor.mapIso (TopCat.isoOfHomeo e))⟩⟩⟩

end ConePuncture
