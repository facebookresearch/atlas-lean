/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sheaves.ExactNearCompact

/-!
# Tests for exactness of complexes of sheaves near a compact set

Sections lift along an identity map, and two zero maps are not exact near a point where the middle
sheaf has a section with a nonzero germ. A complex of flasque sheaves that is exact in positive
degrees is exact in degree `2` near a compact interval of the real line and in degree `3` near a
compact rectangle of the plane. Exactness in one degree passes to the stalks of the direct image
along a closed map with finite fibres, and sections of an injective sheaf of modules extend from
open subsets.
-/

public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace MathlibExt.Topology.Sheaves

universe u

namespace MathlibExtTest.Topology.Sheaves.ExactNearCompact

variable {k : Type u} [Ring k] {X : TopCat.{u}} {F G H : TopCat.Sheaf (ModuleCat.{u} k) X}

/-- Every section lifts along an identity map near every set of points of its domain. -/
example {U : Opens X} (z : F.obj.obj (op U)) {K : Set X} (hK : K ⊆ U) : LiftsNear (𝟙 F) z K :=
  liftsNear_iff.mpr ⟨U, le_rfl, hK, F.obj.map (homOfLE le_rfl).op z, rfl⟩

/-- Two zero maps are not exact near a point where the middle sheaf has a nonzero germ. -/
example {U : Opens X} {x : X} (hx : x ∈ U) (z : G.obj.obj (op U))
    (hz : G.presheaf.germ U x hx z ≠ 0) : ¬ ExactNear (0 : F ⟶ G) (0 : G ⟶ H) {x} := by
  intro h
  obtain ⟨V, hV, hxV, w, hw⟩ :=
    liftsNear_iff.mp (exactNear_iff.mp h U (Set.singleton_subset_iff.mpr hx) z rfl)
  refine hz ?_
  have h₁ : G.presheaf.germ V x (hxV rfl) (G.obj.map (homOfLE hV).op z) =
      G.presheaf.germ U x hx z :=
    Presheaf.germ_res_apply G.presheaf (homOfLE hV) x (hxV rfl) z
  rw [← h₁, ← hw]
  exact map_zero _

/-- One coordinate bounds the degree near a compact interval. -/
example (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of ℝ)) ℤ)
    (hI : ∀ i, (I.X i).IsFlasque) (hex : ∀ i, 0 < i → I.ExactAt i) (a b : ℝ) :
    ExactNear (I.d 1 2) (I.d 2 3) (Set.Icc a b) :=
  exactNear_of_finite_fibres I hI hex (Finset.univ : Finset Unit) (fun _ x ↦ x) isCompact_Icc
    (fun _ _ ↦ continuousOn_id)
    (fun c ↦ (Set.finite_singleton (c ())).subset fun _ hx ↦ hx.2 () (Finset.mem_univ _))
    rfl rfl (by simp)

/-- Two coordinates bound the degree near a compact rectangle. -/
example (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of (ℝ × ℝ))) ℤ)
    (hI : ∀ i, (I.X i).IsFlasque) (hex : ∀ i, 0 < i → I.ExactAt i) (a b c d : ℝ) :
    ExactNear (I.d 2 3) (I.d 3 4) (Set.Icc a b ×ˢ Set.Icc c d) :=
  exactNear_of_finite_fibres I hI hex (Finset.univ : Finset Bool)
    (fun j x ↦ cond j x.1 x.2) (isCompact_Icc.prod isCompact_Icc)
    (fun j _ ↦ j.rec continuous_snd.continuousOn continuous_fst.continuousOn)
    (fun v ↦ (Set.finite_singleton (v true, v false)).subset fun _ hx ↦
      Prod.ext (hx.2 true (Finset.mem_univ _)) (hx.2 false (Finset.mem_univ _)))
    rfl rfl (by simp)

/-- Along a closed map with finite fibres, exactness in one degree passes to the stalks of the
direct image. -/
example [T2Space X] {Y : TopCat.{u}} {f : X ⟶ Y} (hf : IsClosedMap f) {y : Y}
    (hy : (f ⁻¹' {y}).Finite) (I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ)
    [(I.X 0).IsFlasque] (h : I.ExactAt 2) :
    (((I.sc' 1 2 3).map (Sheaf.pushforward (ModuleCat.{u} k) f)).map
      (Sheaf.forget (ModuleCat.{u} k) Y ⋙ Presheaf.stalkFunctor (ModuleCat.{u} k) y)).Exact :=
  exact_stalk_pushforward hf (I.sc' 1 2 3) y
    (exactNear_of_finite (I.d_comp_d 0 1 2) hy fun x ↦
      exactNear_singleton_of_exactAt I rfl rfl h x)

/-- Sections of an injective sheaf of modules extend from open subsets. -/
example [Injective F] {U V : Opens X} (h : V ≤ U) (s : F.obj.obj (op V)) :
    ∃ t : F.obj.obj (op U), F.obj.map (homOfLE h).op t = s :=
  have := isFlasque_of_injective F
  (ModuleCat.epi_iff_surjective _).mp (Presheaf.IsFlasque.epi (F := F.obj) (homOfLE h).op) s

end MathlibExtTest.Topology.Sheaves.ExactNearCompact
