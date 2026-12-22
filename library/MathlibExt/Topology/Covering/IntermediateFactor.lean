/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Piecewise

/-!
# A continuous factor between covering spaces

For a tower `E → Y → Z` with locally connected base `Z`, if the second map and the composite
are coverings, the first map is a covering. If the deck group of the composite is transitive
on each fibre, so is the deck group of the first map. There is no assumption on the number of
sheets, or that the spaces or the fibres are nonempty or connected.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Exercise 16, p. 80, and the definition of normal covering on p. 70.
  Page numbers here are those of that edition.
-/

public section

open Set Topology Filter Function

namespace IsCoveringMap

variable {E Y Z : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : E → Y} {g : Y → Z}

private theorem locallyConnected_total [LocallyConnectedSpace Z] (hg : IsCoveringMap g) :
    LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro y U hy
  obtain ⟨φ, hφ, _⟩ := hg.isLocalHomeomorph y
  have := φ.open_target.locallyConnectedSpace
  have := φ.toHomeomorphSourceTarget.isOpenEmbedding.locallyConnectedSpace
  let a : φ.source := ⟨y, hφ⟩
  obtain ⟨s, hs, hso, has, hsc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace φ.source) a _
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hy)
  exact ⟨Subtype.val '' s, image_subset_iff.mpr hs, φ.open_source.isOpenMap_subtype_val _ hso,
    ⟨a, has, rfl⟩, hsc.image _ continuous_subtype_val.continuousOn⟩

private theorem evenlyCovered_factor {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (hf : Continuous f) (hg : IsCoveringMap g) {y : Y} {U : Set Z}
    (H : (g ∘ f) ⁻¹' U ≃ₜ U × I) (hH : ∀ a, ((H a).1 : Z) = g (f a))
    {V : Set Y} (hVo : IsOpen V) (hy : y ∈ V) (hVc : IsPreconnected V) (hVU : V ⊆ g ⁻¹' U) :
    IsEvenlyCovered f y (f ⁻¹' {y}) := by
  let a₀ : V := ⟨y, hy⟩
  let base (v : V) : U := ⟨g v, hVU v.2⟩
  have hbase : Continuous base := (hg.continuous.comp continuous_subtype_val).subtype_mk _
  -- A sheet of the composite supplies a candidate inverse over the whole neighbourhood.
  let σ (i : I) (v : V) : E := H.symm (base v, i)
  have hσ (i : I) : Continuous (σ i) := continuous_subtype_val.comp
    (H.symm.continuous.comp (hbase.prodMk continuous_const))
  have proj (i : I) (v : V) : g (f (σ i v)) = g v := by
    change g (f (H.symm (base v, i))) = _
    rw [← hH, H.apply_symm_apply]
  have := isPreconnected_iff_preconnectedSpace.mp hVc
  have agree (i : I) (a b : V) (ha : f (σ i a) = a) : f (σ i b) = b :=
    congrFun (hg.eq_of_comp_eq (hf.comp (hσ i)) continuous_subtype_val (funext (proj i)) a ha) b
  -- Agreement at one point singles out exactly the sheets that lift the inclusion of V.
  let J := {i : I // f (σ i a₀) = y}
  let coord (a : f ⁻¹' V) : (g ∘ f) ⁻¹' U := ⟨a.val, hVU a.2⟩
  let v (a : f ⁻¹' V) : V := ⟨f a.val, a.2⟩
  have cancel (a : f ⁻¹' V) : σ (H (coord a)).2 (v a) = a := by
    have eq : H (coord a) = (base (v a), (H (coord a)).2) := Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (base (v a), (H (coord a)).2) : E) = _
    rw [← eq, H.symm_apply_apply]
  let idx (a : f ⁻¹' V) : J := ⟨(H (coord a)).2,
    agree _ (v a) a₀ (congrArg f (cancel a))⟩
  have hidx (j : J) (w : V) : f (σ j w) = w := agree _ a₀ w j.2
  let T : f ⁻¹' V ≃ₜ V × J :=
    { toFun := fun a ↦ (v a, idx a)
      invFun := fun w ↦ ⟨σ w.2 w.1, show f (σ w.2 w.1) ∈ V by rw [hidx]; exact w.1.2⟩
      left_inv := fun a ↦ Subtype.ext (cancel a)
      right_inv := fun ⟨w, j⟩ ↦ by
        refine Prod.ext (Subtype.ext (hidx j w)) (Subtype.ext ?_)
        change (H ⟨(H.symm (base w, j.val)).val, _⟩).2 = j.val
        rw [Subtype.coe_eta, H.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.prodMk ((hf.comp continuous_subtype_val).subtype_mk _) ?_
        exact ((H.continuous.comp (continuous_subtype_val.subtype_mk _)).snd).subtype_mk _
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (H.symm.continuous.comp
          ((hbase.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
    ⟨inferInstance, V, hy, hVo, hVo.preimage hf, T, fun _ ↦ rfl⟩

/-- **A continuous factor of a covering through another covering.** Let $f:E\to Y$ be continuous
and $g:Y\to Z$ a covering map, where $Z$ is locally connected. If $g\circ f:E\to Z$ is also a
covering map, then $f:E\to Y$ is a covering map: every point of $Y$ has an evenly covered
neighbourhood. Empty fibres are allowed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=89),
online edition, §1.3, Exercise 16, p. 80, first assertion, stated for locally path-connected $Z$. -/
theorem of_comp_of_locallyConnectedSpace [LocallyConnectedSpace Z] (hg : IsCoveringMap g)
    (hgf : IsCoveringMap (g ∘ f)) (hf : Continuous f) : IsCoveringMap f := by
  intro y
  obtain ⟨hI, U, hgy, hU, _, H, hH⟩ := hgf (g y)
  have := locallyConnected_total hg
  obtain ⟨V, hVU, hVo, hy, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace Y) y _ ((hU.preimage hg.continuous).mem_nhds hgy)
  exact evenlyCovered_factor hf hg H hH hVo hy hVc.isPreconnected hVU

private noncomputable def patch (D : E ≃ₜ E) (A B : Set E) (z : E) : E := by
  classical
  exact if z ∈ A then D z else if z ∈ B then D.symm z else z

private lemma patch_cont (D : E ≃ₜ E) {A B : Set E} (ha : IsClopen A) (hb : IsClopen B) :
    Continuous (patch D A B) := by
  classical
  exact Continuous.piecewise (by simp [ha.frontier_eq]) D.continuous
    (Continuous.piecewise (by simp [hb.frontier_eq]) D.symm.continuous continuous_id)

private lemma patch_left (D : E ≃ₜ E) {A B : Set E} (hAB : A = B ∨ Disjoint A B)
    (ha : MapsTo D A B) (hb : MapsTo D.symm B A) :
    LeftInverse (patch D.symm B A) (patch D A B) := by
  intro z
  classical
  by_cases hz : z ∈ A
  · simp [patch, hz, ha hz]
  by_cases hz' : z ∈ B
  · have hdisj := hAB.resolve_left (fun h ↦ hz (h ▸ hz'))
    have hn : D.symm z ∉ B := (Set.disjoint_left.mp hdisj) (hb hz')
    simp [patch, hz, hz', hn, hb hz']
  · simp [patch, hz, hz']

private lemma normal_factor [LocallyConnectedSpace E] (hf : Continuous f) (hg : IsCoveringMap g)
    (hn : ∀ a b : E, (g ∘ f) a = (g ∘ f) b → ∃ d : deck (g ∘ f), d • a = b) :
    ∀ a b : E, f a = f b → ∃ d : deck f, d • a = b := by
  classical
  intro a b hab
  obtain ⟨d, hd⟩ := hn a b (congrArg g hab)
  let D : E ≃ₜ E := d.val
  change D a = b at hd
  let A := connectedComponent a
  let B := connectedComponent b
  have ha : MapsTo D A B := by
    simpa only [A, B, hd] using D.continuous.mapsTo_connectedComponent a
  have hb : MapsTo D.symm B A := by
    simpa only [A, B, D.symm_apply_eq.mpr hd.symm] using
      D.symm.continuous.mapsTo_connectedComponent b
  have hAB : A = B ∨ Disjoint A B := or_iff_not_imp_left.mpr connectedComponent_disjoint
  -- If the components differ, swap them. If they coincide, use D on that component.
  let φ : E ≃ₜ E :=
    { toFun := patch D A B
      invFun := patch D.symm B A
      left_inv := patch_left D hAB ha hb
      right_inv := patch_left D.symm (hAB.imp Eq.symm (fun h ↦ h.symm)) hb ha
      continuous_toFun := patch_cont D (isClopen_connectedComponent ..)
        (isClopen_connectedComponent ..)
      continuous_invFun := patch_cont D.symm (isClopen_connectedComponent ..)
        (isClopen_connectedComponent ..) }
  have hfD : EqOn (f ∘ D) f A := hg.eqOn_of_comp_eqOn isPreconnected_connectedComponent
    (hf.comp D.continuous).continuousOn hf.continuousOn (fun z _ ↦ deck.proj_smul d z)
    mem_connectedComponent (by simp [hd, hab])
  have hcomm : f ∘ φ = f := by
    funext z
    change f (patch D A B z) = f z
    by_cases hz : z ∈ A
    · simpa [patch, hz] using hfD hz
    by_cases hz' : z ∈ B
    · simpa [patch, hz, hz'] using (hfD (hb hz')).symm
    · simp [patch, hz, hz']
  refine ⟨⟨φ, hcomm⟩, ?_⟩
  change patch D A B a = b
  simpa [patch, A, mem_connectedComponent] using hd

/-- **Normality of a covering passes to the intermediate factor.** Let $f:E\to Y$ be continuous,
let $g:Y\to Z$ be a covering map with $Z$ locally connected, and suppose $g\circ f$ is a normal
covering: for any two points in one fibre there is a self-homeomorphism of $E$ over $Z$ sending
one to the other. Then $f$ is a covering map and is normal: given $a,b\in E$ with $f(a)=f(b)$,
there is a self-homeomorphism $d$ of $E$ satisfying $f\circ d=f$ and $d(a)=b$. No condition is
imposed on an empty fibre.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=89),
online edition, §1.3, Exercise 16, p. 80, second assertion, stated for locally path-connected $Z$.
-/
theorem normal_of_comp_of_locallyConnectedSpace [LocallyConnectedSpace Z] (hg : IsCoveringMap g)
    (hgf : IsCoveringMap (g ∘ f)) (hf : Continuous f)
    (hn : ∀ a b : E, (g ∘ f) a = (g ∘ f) b → ∃ d : deck (g ∘ f), d • a = b) :
    IsCoveringMap f ∧ ∀ a b : E, f a = f b → ∃ d : deck f, d • a = b := by
  have := locallyConnected_total hgf
  exact ⟨hg.of_comp_of_locallyConnectedSpace hgf hf, normal_factor hf hg hn⟩

end IsCoveringMap
