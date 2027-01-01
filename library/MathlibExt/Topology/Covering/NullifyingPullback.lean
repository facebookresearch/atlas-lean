/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.NullAspherical
public import MathlibExt.Topology.Covering.NumberOfSheets
import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import MathlibExt.Topology.Covering.BaseChange
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # The connected cover that kills a map

The cover is the path component of a marked point in the pullback of a contractible cover along
the map. It is a covering, and the image of its fundamental group is the kernel of the map on
fundamental groups, by `IsCoveringMap.BaseChange.component_covering` and
`IsCoveringMap.BaseChange.component_range_eq_kernel`.
-/

noncomputable section

open CategoryTheory Limits Set Topology Function

universe u

namespace NullifyingCover

variable {A E Y : TopCat.{u}} (p : E ⟶ Y) (hp : IsCoveringMap p) (f : A ⟶ Y) (a : A)
variable [ContractibleSpace E] [LocallyPathConnectedSpace A]

include hp in
private lemma sub_iff {V : TopCat.{u}} [PathConnectedSpace V] (r : V ⟶ A)
    (hr : IsCoveringMap r) (v : r ⁻¹' {a}) (e : p ⁻¹' {f a}) :
    (f.hom.comp r.hom).Nullhomotopic ↔
      (FundamentalGroup.mapOfEq r.hom v.2).range ≤ (FundamentalGroup.map f.hom a).ker := by
  obtain ⟨z, hz⟩ := v; change r z = a at hz; subst a
  have : LocallyPathConnectedSpace V := hr.locallyPathConnectedSpace
  rw [null_iff p.hom hp (f.hom.comp r.hom) z e, FundamentalGroup.mapOfEq_rfl]
  have cm (γ : FundamentalGroup V z) : FundamentalGroup.map (f.hom.comp r.hom) z γ =
      FundamentalGroup.map f.hom (r z) (FundamentalGroup.map r.hom z γ) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp (p := γ.asHom) (f := r.hom) (g := f.hom)
  constructor
  · rintro k _ ⟨γ, rfl⟩
    exact (cm γ).symm.trans (DFunLike.congr_fun k γ)
  · intro h; apply MonoidHom.ext; intro γ; exact (cm γ).trans (h ⟨γ, rfl⟩)

include hp in
/-- **The least connected covering that makes a map nullhomotopic.**
For a map of a locally path-connected space into a space with a contractible cover,
choose a source point and a lift of its image. The path component of that pair in the
pulled-back cover kills the map; it covers the component of the marked source point,
not necessarily other components. Its marked fiber is in bijection with the image of the
induced fundamental-group map. A pointed path-connected cover kills the map if and only
if it admits a unique map to this component over the base preserving the chosen lift.

Source: Derived here, using Propositions 1.32–1.33, pp. 61–62, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem least (e : p ⁻¹' {f a}) :
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.property.symm⟩
    let q := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    let u : pathComponent z := ⟨z, mem_pathComponent_self _⟩
    IsCoveringMap q ∧ (f.hom.comp q).Nullhomotopic ∧
      Nonempty ((q ⁻¹' {a}) ≃ (FundamentalGroup.map f.hom a).range) ∧
      ∀ (V : TopCat.{u}) [PathConnectedSpace V] (r : V ⟶ A), IsCoveringMap r →
        ∀ v : r ⁻¹' {a}, (f.hom.comp r.hom).Nullhomotopic ↔
          ∃! k : C(V, pathComponent z), k v = u ∧ q ∘ k = r := by
  intro z q u
  have pc : PathConnectedSpace (pathComponent z) := isPathConnected_iff_pathConnectedSpace.mp
    isPathConnected_pathComponent
  let hq := (IsCoveringMap.BaseChange.component_covering f p hp z).1
  have hk : (FundamentalGroup.mapOfEq q (x := u) (y := a) rfl).range =
      (FundamentalGroup.map f.hom a).ker :=
    IsCoveringMap.BaseChange.component_range_eq_kernel f p hp a e
  let pt : q ⁻¹' {a} := ⟨u, rfl⟩
  let g : TopCat.of (pathComponent z) ⟶ A := TopCat.ofHom q
  have nul := (sub_iff p hp f a g hq pt e).mpr hk.le
  refine ⟨hq, nul, ⟨(hq.quotientRangeEquivFiber pt).symm.trans
    ((Subgroup.quotientEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange _).toEquiv)⟩, ?_⟩
  intro V _ r hr v
  have : LocallyPathConnectedSpace V := hr.locallyPathConnectedSpace
  constructor
  · intro hn
    have hl : (FundamentalGroup.map r.hom v.val).range ≤
        (FundamentalGroup.mapOfEq q (x := u) (y := r v.val) v.2.symm).range := by
      obtain ⟨w, hw⟩ := v; change r w = a at hw; subst a
      have h := (sub_iff p hp f (r w) r hr ⟨w, rfl⟩ e).mp hn
      rwa [hk, ← FundamentalGroup.mapOfEq_rfl r.hom w]
    exact hq.existsUnique_continuousMap_lifts_of_range_le (f := r.hom) v.2.symm hl
  · rintro ⟨k, ⟨_, he⟩, _⟩
    have eq : q.comp k = r.hom := ContinuousMap.ext (congrFun he)
    have hn : (f.hom.comp (q.comp k)).Nullhomotopic := nul.comp_left k
    rwa [eq] at hn

include hp in
/-- **The image order divides the degree of every connected nullifying cover.**
When a map becomes null on a pointed path-connected cover of its locally path-connected
source and the target has a contractible cover, the order of the image on fundamental
groups divides the sheet number. Infinite cardinalities here have natural value zero.

Source: Derived here, using Proposition 1.32, p. 61, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem image_dvd (e : p ⁻¹' {f a}) {V : TopCat.{u}} [PathConnectedSpace V] (r : V ⟶ A)
    (hr : IsCoveringMap r) (v : r ⁻¹' {a}) (hn : (f.hom.comp r.hom).Nullhomotopic) :
    Nat.card (FundamentalGroup.map f.hom a).range ∣ Nat.card (r ⁻¹' {a}) := by
  have h := (sub_iff p hp f a r hr v e).mp hn
  exact (Subgroup.index_ker (FundamentalGroup.map f.hom a)) ▸
    (hr.natCard_fiber_eq_index v).symm ▸ Subgroup.index_dvd_of_le h

include hp in
/-- **A finite cover kills a map exactly when its fundamental-group image is finite.**
For a map from a path-connected, locally path-connected space into the base of a
contractible covering, some surjective path-connected covering with finite fiber over the
marked point makes the map nullhomotopic if and only if the image of the induced
fundamental-group map is finite.

Source: Derived here, using Propositions 1.32–1.33, pp. 61–62, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition, PDF
dated 26 October 2022, for the null statement posed as an exercise there in §1.B, Exercise 2, p. 96
(not read; unverified). -/
public theorem finite_iff [PathConnectedSpace A] (e : p ⁻¹' {f a}) :
    (∃ (V : TopCat.{u}) (_ : PathConnectedSpace V) (r : V ⟶ A), IsCoveringMap r ∧
      Surjective r ∧ Finite (r ⁻¹' {a}) ∧ (f.hom.comp r.hom).Nullhomotopic) ↔
      Finite (FundamentalGroup.map f.hom a).range := by
  constructor
  · rintro ⟨V, pc, r, hr, sur, fin, hn⟩
    obtain ⟨v, hv⟩ := sur a
    have : Nonempty (r ⁻¹' {a}) := ⟨⟨v, hv⟩⟩
    have pos := Nat.card_pos (α := r ⁻¹' {a})
    have d := image_dvd p hp f a e r hr ⟨v, hv⟩ hn
    exact (Nat.card_pos_iff.mp (Nat.pos_of_dvd_of_pos d pos)).2
  · intro fin
    let z : (TopCat.pullbackCone f p).pt := ⟨(a, e.val), e.2.symm⟩
    let V := TopCat.of (pathComponent z)
    let q := (TopCat.pullbackFst f p).hom.comp (ContinuousMap.subtypeVal (pathComponent z))
    obtain ⟨cov, hn, ⟨eq⟩, _⟩ := least p hp f a e
    exact ⟨V, isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent,
      TopCat.ofHom q, cov, (IsCoveringMap.BaseChange.component_covering f p hp z).2 inferInstance,
      Finite.of_equiv _ eq.symm, hn⟩

end NullifyingCover
end
