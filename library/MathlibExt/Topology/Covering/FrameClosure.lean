/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.Topology.Covering.Deck
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.Data.Finite.Perm

/-! # The regular closure of a finite covering by ordering its sheets

A frame above a point of the base is a bijective labeling of the fiber by the chosen finite
index type. Give frames the subspace topology from the base times the product of the labeled
total spaces. Over a locally path-connected base, the chosen frame component realizes
the monodromy kernel. For a path-connected original total space and a chosen slot,
this is the normal core of that slot's stabilizer. The connected and path components
of the frame agree over a locally path-connected base.
Neither a universal cover nor semilocal simple connectivity of the base is required.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for normality and deck groups.
  The construction from all sheet orderings, the degree and its marked factorization property
  are derived here; they are not statements of that proposition.
-/

noncomputable section

open Function Set Topology FundamentalGroup

namespace FrameCover

variable {E X : Type*} {p : E → X} {ι : Type*} {x : X}

/-- **The space of all labelings of covering fibers.**

A point consists of a base point and a tuple of points upstairs that lists its entire fiber
exactly once. The topology is the subspace topology from the base times the product of the
labeled total spaces. It does not identify frames differing by a permutation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. This space of simultaneous labelings is constructed here. -/
public abbrev Frames (p : E → X) (ι : Type*) :=
  {w : X × (ι → E) // ∃ a : ι ≃ p ⁻¹' {w.1}, ∀ i, (a i).val = w.2 i}

/- The common base point of the ordered sheets. -/
public abbrev proj (w : Frames p ι) := w.val.1

/- Form the marked point of the full frame cover. -/
@[expose] public def frame (a : ι ≃ p ⁻¹' {x}) : Frames p ι :=
  ⟨(x, fun i ↦ (a i).val), a, fun _ ↦ rfl⟩

private lemma slotP (w : Frames p ι) (i : ι) : p (w.val.2 i) = proj w := by
  obtain ⟨a, ha⟩ := w.property; rw [← ha i]; exact (a i).property

private def allLabels (a : ι ≃ p ⁻¹' {x}) : Equiv.Perm ι ≃ proj (p := p) (ι := ι) ⁻¹' {x} := by
  let f (g : Equiv.Perm ι) : proj (p := p) (ι := ι) ⁻¹' {x} := ⟨frame (g.trans a), rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g h eq; ext i; apply a.injective; apply Subtype.ext
    exact congrArg (fun v : proj (p := p) (ι := ι) ⁻¹' {x} ↦ v.val.val.2 i) eq
  · rintro ⟨⟨⟨y, t⟩, hf⟩, hy⟩; change y = x at hy; subst y; obtain ⟨b, hb⟩ := hf
    refine ⟨b.trans a.symm, Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun i ↦ ?_)))⟩
    change (a (a.symm (b i))).val = t i; rw [a.apply_symm_apply]; exact hb i

/-- **The full space of frames has factorially many sheets over a labeled fiber.**

If a fiber contains $n$ points and an ordering of its points has been chosen, the full frame
fiber contains $n!$ frames. This counts all orderings, not only those reachable by lifting loops
from the chosen frame.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The factorial count for the complete frame fiber is derived here. -/
public theorem frame_count [Finite ι] (a : ι ≃ p ⁻¹' {x}) :
    Nat.card (proj (p := p) (ι := ι) ⁻¹' {x}) = (Nat.card ι).factorial := by
  rw [Nat.card_congr (allLabels a).symm, Nat.card_perm]

variable [TopologicalSpace E] [TopologicalSpace X]

private lemma chart [Finite ι] (x : X) (hp : IsCoveringMap p) :
    IsEvenlyCovered (proj (p := p) (ι := ι)) x (proj (p := p) (ι := ι) ⁻¹' {x}) := by
  obtain ⟨hd, U, hx, hU, hpU, H, hH⟩ := hp x
  let F := p ⁻¹' {x}
  let J := {f : ι → F // Bijective f}
  let A := proj (p := p) (ι := ι) ⁻¹' U
  let eqv (u : U) : p ⁻¹' {u.val} ≃ F := {
    toFun e := (H ⟨e.val, by
      change p e.val ∈ U; rw [show p e.val = u.val from e.property]; exact u.property⟩).2
    invFun i := ⟨(H.symm (u, i)).val, by
      change p (H.symm (u, i)).val = u.val; rw [← hH, Homeomorph.apply_symm_apply]⟩
    left_inv e := by
      let a : p ⁻¹' U := ⟨e.val, by
        change p e.val ∈ U; rw [show p e.val = u.val from e.property]; exact u.property⟩
      have hb : (u, (H a).2) = H a := Prod.ext (Subtype.ext
        ((show p e.val = u.val from e.property).symm.trans (hH a).symm)) rfl
      exact Subtype.ext (congrArg (fun v : p ⁻¹' U ↦ v.val)
        ((congrArg H.symm hb).trans (H.symm_apply_apply a)))
    right_inv i := by
      change (H ⟨(H.symm (u, i)).val, _⟩).2 = i; rw [Subtype.coe_eta, H.apply_symm_apply] }
  let base (z : A) : U := ⟨proj z.val, z.property⟩
  let coord (z : A) (i : ι) : p ⁻¹' {(base z).val} := ⟨z.val.val.2 i, slotP z.val i⟩
  let lab (z : A) : J := ⟨eqv (base z) ∘ coord z, by
    obtain ⟨a, ha⟩ := z.val.property
    have he : coord z = a := funext fun i ↦ Subtype.ext (ha i).symm
    rw [he]; exact (a.trans (eqv (base z))).bijective⟩
  let inv (q : U × J) : A :=
    ⟨frame ((Equiv.ofBijective q.2.val q.2.property).trans (eqv q.1).symm), q.1.property⟩
  let e : A ≃ₜ U × J := {
    toFun z := (base z, lab z)
    invFun := inv
    left_inv z := by
      apply Subtype.ext; apply Subtype.ext; refine Prod.ext rfl ?_; funext i
      exact congrArg Subtype.val ((eqv (base z)).symm_apply_apply (coord z i))
    right_inv q := by
      refine Prod.ext rfl ?_; apply Subtype.ext; funext i
      exact (eqv q.1).apply_symm_apply (q.2.val i)
    continuous_toFun := by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      · apply Continuous.subtype_mk; apply continuous_pi; intro i
        let c (z : A) : p ⁻¹' U := ⟨z.val.val.2 i, by
          change p (z.val.val.2 i) ∈ U; rw [slotP z.val i]; exact z.property⟩
        have hc : Continuous c := ((continuous_apply i).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
        exact continuous_snd.comp (H.continuous.comp hc)
    continuous_invFun := by
      apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply Continuous.prodMk
      · exact continuous_subtype_val.comp continuous_fst
      · apply continuous_pi; intro i
        exact continuous_subtype_val.comp (H.symm.continuous.comp (continuous_fst.prodMk
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))) }
  have he : IsEvenlyCovered (proj (p := p) (ι := ι)) x J :=
    ⟨inferInstance, U, hx, hU, hU.preimage (continuous_fst.comp continuous_subtype_val), e,
      fun _ ↦ rfl⟩
  exact he.to_isEvenlyCovered_preimage

variable [Finite ι] (hp : IsCoveringMap p)

include hp in
/-- **The projection from finite orderings of fibers is a covering map.**

Let $p:E\to X$ be a covering and fix a finite set of labels. Sending a bijectively labeled fiber
to its base point is again a covering. Locally its discrete fiber consists of all bijections
from the label set to the original discrete fiber; it may be empty if their sizes differ.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The finite frame covering is constructed here. -/
public theorem frame_covering : IsCoveringMap (proj (p := p) (ι := ι)) := fun y ↦ chart y hp

/-- **The regular closure model is the component of one chosen frame.**

Choose an ordering of a fiber of a finite cover. Retain only the component of that ordering in
the full space of frames. Over a locally path-connected base this component is also the path
component. One must not replace it by all frames without a transitivity hypothesis for the
action on orderings.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The component model for realizing the regular closure is derived here. -/
public abbrev Closure (a : ι ≃ p ⁻¹' {x}) := ↥(connectedComponent (frame a))

/- The distinguished frame in its own component. -/
public abbrev mark (a : ι ≃ p ⁻¹' {x}) : Closure a := ⟨frame a, mem_connectedComponent⟩

/- Projection of the component to the original base. -/
public abbrev down (a : ι ≃ p ⁻¹' {x}) (u : Closure a) := proj u.val

/- Forget all slots except i. -/
public abbrev eval (a : ι ≃ p ⁻¹' {x}) (i : ι) (u : Closure a) := u.val.val.2 i

variable [LocallyPathConnectedSpace X]

include hp in
/-- **The component of a chosen finite frame covers the base component.**

Over a locally path-connected base the projection restricted to the component of a chosen frame
is an ordinary covering map, allowing empty fibers away from its base component. Over a
connected base it is surjective. No universal cover is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The frame-component covering assertion is derived here. -/
public theorem closure_covering (a : ι ≃ p ⁻¹' {x}) : IsCoveringMap (down a) := by
  let h := frame_covering (ι := ι) hp
  have := h.locallyPathConnectedSpace
  exact h.domRestrict_connectedComponent (frame a)

include hp in
/- The chosen connected component is path-connected over a locally path-connected base. -/
public theorem pathConnected (a : ι ≃ p ⁻¹' {x}) : PathConnectedSpace (Closure a) := by
  have := (frame_covering (ι := ι) hp).locallyPathConnectedSpace
  change PathConnectedSpace (connectedComponent (frame a))
  rw [← pathComponent_eq_connectedComponent]
  exact isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent

omit [Finite ι] [LocallyPathConnectedSpace X] in
private lemma ce (a : ι ≃ p ⁻¹' {x}) (i : ι) : Continuous (eval a i) :=
  (continuous_apply i).comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
omit [Finite ι] [LocallyPathConnectedSpace X] in
/- The evaluation triangle commutes on every point, not just at the chosen mark. -/
public theorem eval_over (a : ι ≃ p ⁻¹' {x}) (i : ι) (v : Closure a) : p (eval a i v) = down a v :=
  slotP v.val i
private abbrev mf (a : ι ≃ p ⁻¹' {x}) : down a ⁻¹' {x} := ⟨mark a, rfl⟩

/-- **Transport of a frame follows the original path in every labeled slot.**

Over a locally path-connected base, start at a chosen finite ordering and lift a base path in
its frame component. Reading slot $i$ of its endpoint gives the same point as lifting the path
in the original cover from the sheet that had label $i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The simultaneous endpoint formula in the frame component is derived here.
-/
public theorem transport_slot (a : ι ≃ p ⁻¹' {x}) {y : X} (r : Path.Homotopic.Quotient x y)
    (i : ι) : (hp.monodromy r (a i)).val = eval a i
      (((closure_covering hp a).monodromy r ⟨mark a, rfl⟩).val) := by
  obtain ⟨c⟩ := r
  let h := closure_covering hp a
  let v := h.liftPath c.toContinuousMap (mark a) c.source
  let l : C(unitInterval, E) := ⟨eval a i ∘ v, (ce a i).comp v.continuous⟩
  have h₀ : v 0 = mark a := h.liftPath_zero ..
  have he : p ∘ l = c := funext fun t ↦
    (eval_over a i (v t)).trans (congrFun (h.liftPath_lifts ..) t)
  exact (hp.monodromy_eq_apply_one (e := a i) (Γ := l) he (congrArg (eval a i) h₀)).trans
    (congrArg (eval a i)
      (h.monodromy_eq_apply_one (e := mf a) (Γ := v) (h.liftPath_lifts ..) h₀).symm)

private abbrev R {F : Type*} [TopologicalSpace F] {q : F → X} (h : IsCoveringMap q)
    (e : q ⁻¹' {x}) := (mapOfEq ⟨q, h.continuous⟩ e.property).range

/-- **The covering subgroup realized by a frame component is the monodromy kernel.**

For a finite labeling over a locally path-connected base, the image of the fundamental group of
the chosen frame component consists exactly of the loops acting trivially on the entire marked
fiber of the original cover. It is not merely the stabilizer of one labeled point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The realization of this kernel by the actual frame component is derived
here. -/
public theorem range_eq_kernel (a : ι ≃ p ⁻¹' {x}) :
    (mapOfEq ⟨down a, (closure_covering hp a).continuous⟩ (x := mark a) (y := x) rfl).range =
      (hp.monodromyPerm x).ker := by
  let h := closure_covering hp a
  ext γ; rw [h.mem_range_mapOfEq_iff_monodromy_eq (mf a) γ]; change _ ↔ hp.monodromyPerm x γ = 1
  constructor
  · intro eq; apply Equiv.ext; intro z; obtain ⟨i, rfl⟩ := a.surjective z; apply Subtype.ext
    exact (transport_slot hp a γ.asHom i).trans
      (congrArg (fun v : down a ⁻¹' {x} ↦ eval a i v.val) eq)
  · intro eq
    let v := h.monodromy γ.asHom (mf a)
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact v.property
    · funext i; exact (transport_slot hp a γ.asHom i).symm.trans
        (congrArg (fun g : Equiv.Perm (p ⁻¹' {x}) ↦ (g (a i)).val) eq)

omit [Finite ι] [LocallyPathConnectedSpace X] in
private lemma core_eq [PathConnectedSpace E] (e : p ⁻¹' {x}) :
    (hp.monodromyPerm x).ker = (R hp e).normalCore := by
  let := hp.fundamentalGroupMulAction x
  apply le_antisymm
  · apply Subgroup.normal_le_normalCore.mpr; intro γ h
    apply (hp.mem_range_mapOfEq_iff_monodromy_eq e γ).mpr
    exact congrArg (fun g : Equiv.Perm (p ⁻¹' {x}) ↦ g e) h
  · intro γ h; apply Equiv.ext; intro z; obtain ⟨c, hc⟩ := hp.exists_monodromy_eq e z
    let t := fromPath c
    have hf := (hp.mem_range_mapOfEq_iff_monodromy_eq e (t⁻¹ * γ * t)).mp
      (by simpa only [inv_inv] using h t⁻¹)
    change (t⁻¹ * γ * t) • e = e at hf
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hf
    change γ • z = z; have ht : t • e = z := hc; rwa [ht] at hf

/-- **The frame component realizes the normal core of a covering subgroup.**

For a covering with path-connected total space over a locally path-connected base, choose a
finite ordering of a fiber and a slot in it. The subgroup realized by the frame component is the
largest normal subgroup contained in the image subgroup at that slot. No semilocal simple
connectivity of the base is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The realization by frames and the normal-core identification are derived
here. -/
public theorem range_eq_core [PathConnectedSpace E] (a : ι ≃ p ⁻¹' {x}) (i : ι) :
    (mapOfEq ⟨down a, (closure_covering hp a).continuous⟩ (x := mark a) (y := x) rfl).range =
      (mapOfEq ⟨p, hp.continuous⟩ (a i).property).range.normalCore :=
  (range_eq_kernel hp a).trans (core_eq hp (a i))

include hp in
/-- **Evaluation of a frame component at one label covers the original space.**

For a cover over a locally path-connected base with connected total space, choose a finite frame
and a slot. Sending a frame in that component to its point in the given slot is a surjective
covering onto the original total space, commuting with projection to the base.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The concrete intermediate evaluation map is derived here. -/
public theorem evaluation_covering [PreconnectedSpace E] (a : ι ≃ p ⁻¹' {x}) (i : ι) :
    IsCoveringMap (eval a i) ∧ Surjective (eval a i) := by
  have := pathConnected hp a
  have eq : p ∘ eval a i = down a := funext (eval_over a i)
  have hc := hp.of_comp_of_locallyConnectedSpace (eq.symm ▸ closure_covering hp a) (ce a i)
  exact ⟨hc, hc.surjective⟩

include hp in
/-- **The connected frame closure is a regular covering.**

Over a connected locally path-connected base, the component of a chosen finite frame is a
quotient covering by its full deck group. The original cover need not be regular. The acting
group in this assertion is the deck group of the frame component's projection to the base.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The normality criterion is Proposition 1.39(a); its application to the
constructed frame component is derived here. -/
public theorem regular [PreconnectedSpace X] (a : ι ≃ p ⁻¹' {x}) :
    IsQuotientCoveringMap (down a) (deck (down a)) := by
  have := pathConnected hp a
  have := (closure_covering hp a).locallyPathConnectedSpace
  have hn : (R (closure_covering hp a) (mf a)).Normal :=
    (show R (closure_covering hp a) (mf a) = _ from range_eq_kernel hp a).symm ▸
      inferInstanceAs ((hp.monodromyPerm x).ker.Normal)
  exact (closure_covering hp a).isQuotientCoveringMap_deck_of_normal
    (closure_covering hp a).surjective (mf a) hn

/-- **The sheets of the regular closure are labeled by the monodromy image.**

With a chosen finite ordering over a locally path-connected base, the fiber of its frame
component over the marked base point bijects with the group of permutations induced by loops in
the original cover. Only permutations in the monodromy image occur.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The proof of Proposition 1.32, printed p. 61, labels a connected cover's
sheets by cosets via endpoints. The identification here with the original monodromy image is
derived. -/
public def labels (a : ι ≃ p ⁻¹' {x}) : down a ⁻¹' {x} ≃ (hp.monodromyPerm x).range := by
  have := pathConnected hp a
  exact (((closure_covering hp a).quotientRangeEquivFiber (mf a)).symm.trans
    (Subgroup.quotientEquivOfEq (range_eq_kernel hp a))).trans
      (QuotientGroup.quotientKerEquivRange _).toEquiv

private lemma labels_of_loop (a : ι ≃ p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    (labels hp a ((closure_covering hp a).monodromy γ.asHom (mf a))).val =
      hp.monodromyPerm x γ := by
  have := pathConnected hp a
  rw [← (closure_covering hp a).quotientRangeEquivFiber_mk (mf a) γ]
  change ((QuotientGroup.quotientKerEquivRange _) (Subgroup.quotientEquivOfEq (range_eq_kernel hp a)
    (((closure_covering hp a).quotientRangeEquivFiber (mf a)).symm
      (((closure_covering hp a).quotientRangeEquivFiber (mf a)) (QuotientGroup.mk γ))))).val = _
  rw [Equiv.symm_apply_apply]; rfl

/-- **A frame's monodromy label acts on the original sheets slot by slot.**

In the frame-component fiber over the chosen base point, the permutation labeling a frame
carries each entry of the original ordering to the entry of that frame in the same slot. The
direction is forward transport, not the inverse permutation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The normalization of these permutation labels on actual frame entries is
derived here. -/
public theorem label_slot (a : ι ≃ p ⁻¹' {x}) (w : down a ⁻¹' {x}) (i : ι) :
    (((labels hp a w).val (a i)).val) = eval a i w.val := by
  have := pathConnected hp a
  obtain ⟨c, hc⟩ := (closure_covering hp a).exists_monodromy_eq (mf a) w
  let γ := fromPath c
  rw [← hc]
  rw [show (labels hp a ((closure_covering hp a).monodromy c (mf a))).val = _ from
    labels_of_loop hp a γ]
  exact transport_slot hp a c i

/-- **The degree of the regular closure is the order of the monodromy image.**

For a finite cover over a connected locally path-connected base, the number of sheets in its
regular closure is the order of the permutation image of its monodromy. At the marked base point
the formula also holds without global connectedness of the base. The full frame cover can have
strictly greater degree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The proof of Proposition 1.32, printed p. 61, relates sheet number to
subgroup index. Its application to this realized monodromy kernel gives the degree formula here.
-/
public theorem degree (a : ι ≃ p ⁻¹' {x}) :
    Nat.card (down a ⁻¹' {x}) = Nat.card (hp.monodromyPerm x).range := Nat.card_congr (labels hp a)

private lemma lift_exists {Y B W : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace W] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {r : Y → B} {v : W → B} (hr : IsCoveringMap r) (hv : IsCoveringMap v) {z : B}
    (b : r ⁻¹' {z}) (w : v ⁻¹' {z}) (hle : R hr b ≤ R hv w) :
    ∃ f : C(Y, W), f b = w.val ∧ v ∘ f = r := by
  obtain ⟨u, rfl⟩ := b
  change (mapOfEq ⟨r, hr.continuous⟩ (x := u) rfl).range ≤ _ at hle
  rw [mapOfEq_rfl] at hle
  exact (hv.existsUnique_continuousMap_lifts_of_range_le (f := ⟨r, hr.continuous⟩) (a₀ := u)
    (e₀ := w.val) w.property hle).exists

private lemma lift_le {Y B W : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace W]
    {r : Y → B} {v : W → B} (hr : IsCoveringMap r) (hv : IsCoveringMap v) {z : B}
    (b : r ⁻¹' {z}) (w : v ⁻¹' {z}) (f : C(Y, W)) (hb : f b = w.val) (he : v ∘ f = r) :
    R hr b ≤ R hv w := by
  obtain ⟨u, rfl⟩ := b
  change (mapOfEq ⟨r, hr.continuous⟩ (x := u) rfl).range ≤ _; rw [mapOfEq_rfl]
  exact hv.range_map_le_of_lift (f := ⟨r, hr.continuous⟩) (a₀ := u) (e₀ := w.val) w.property hb he

include hp in
/-- **Every marked regular cover dominating a finite cover factors through its frame closure.**

Let the original cover have path-connected total space and locally path-connected base. Choose a
finite ordering and a slot. Given a path-connected regular covering and a specified map from it
to the original cover over the base respecting that slot’s mark, there is a unique marked factor
through the frame component. The factor is itself a surjective covering, and evaluation at the
slot recovers the specified map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. The marked lifting criterion is Proposition 1.33, printed pp. 61–62. The
regular-closure factorization with the specified evaluation triangle is derived here. -/
public theorem universal [PathConnectedSpace E] (a : ι ≃ p ⁻¹' {x}) (i : ι)
    {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] {r : Y → X}
    (hr : IsQuotientCoveringMap r (deck r)) (b : r ⁻¹' {x}) (v : C(Y, E))
    (hb : v b = (a i).val) (he : p ∘ v = r) :
    ∃! f : C(Y, Closure a), f b = mark a ∧ down a ∘ f = r ∧ eval a i ∘ f = v ∧
      IsCoveringMap f ∧ Surjective f := by
  have := hr.isCoveringMap.locallyPathConnectedSpace
  have := pathConnected hp a
  have hn : (R hr.isCoveringMap b).Normal :=
    (show (hr.isCoveringMap.monodromyPerm x).ker = R hr.isCoveringMap b from
      hr.ker_monodromyPerm b) ▸
      inferInstanceAs ((hr.isCoveringMap.monodromyPerm x).ker.Normal)
  have hl := lift_le hr.isCoveringMap hp b (a i) v hb he
  have hrange : R (closure_covering hp a) (mf a) = (R hp (a i)).normalCore := range_eq_core hp a i
  have hl' : R hr.isCoveringMap b ≤ R (closure_covering hp a) (mf a) :=
    (Subgroup.normal_le_normalCore.mpr hl).trans_eq hrange.symm
  obtain ⟨f, hf, hg⟩ := lift_exists hr.isCoveringMap (closure_covering hp a) b (mf a) hl'
  have hd : eval a i ∘ f = v := hp.eq_of_comp_eq ((ce a i).comp f.continuous) v.continuous
    (by rw [← comp_assoc, show p ∘ eval a i = down a from funext (eval_over a i), hg, he]) b
    (by change eval a i (f b) = v b; rw [hf, hb]; rfl)
  have hc := (closure_covering hp a).of_comp_of_locallyConnectedSpace
    (hg.symm ▸ hr.isCoveringMap) f.continuous
  exact ⟨f, ⟨hf, hg, hd, hc, hc.surjective⟩, fun g h ↦ DFunLike.coe_injective
    ((closure_covering hp a).eq_of_comp_eq g.continuous f.continuous (h.2.1.trans hg.symm)
      b (h.1.trans hf.symm))⟩

/-- **The evaluation from the regular closure is an isomorphism exactly at a normal subgroup.**

For a cover with path-connected total space and locally path-connected base, choose a finite
ordering and a slot. Evaluation at that slot from the frame component is a homeomorphism exactly
when the original based image subgroup is normal. The map being tested is evaluation itself, not
an unspecified comparison.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.39(a,b), printed p. 71, for the normal-cover and
deck-group background. Proposition 1.37, printed p. 67, gives the marked equal-image isomorphism
test. The evaluation criterion for this frame model is derived here. -/
public theorem eval_homeomorph_iff [PathConnectedSpace E] (a : ι ≃ p ⁻¹' {x}) (i : ι) :
    IsHomeomorph (eval a i) ↔ (mapOfEq ⟨p, hp.continuous⟩ (a i).property).range.Normal := by
  have := pathConnected hp a
  have m := (closure_covering hp a).exists_based_homeomorph_iff_range_eq hp (mf a) (a i)
  have h := range_eq_core hp a i
  constructor
  · intro hh; let H := hh.homeomorph
    have eq : R (closure_covering hp a) (mf a) = R hp (a i) := m.mp ⟨H, rfl, funext (eval_over a i)⟩
    change (R hp (a i)).Normal
    exact (show (R hp (a i)).normalCore = R hp (a i) from h.symm.trans eq) ▸
      inferInstanceAs ((R hp (a i)).normalCore.Normal)
  · intro hn
    obtain ⟨H, hb, he⟩ := m.mpr (h.trans (Subgroup.normalCore_eq_self _))
    have eq : (H : Closure a → E) = eval a i := hp.eq_of_comp_eq H.continuous (ce a i)
      (he.trans (show p ∘ eval a i = down a from funext (eval_over a i)).symm) (mark a) hb
    exact eq ▸ H.isHomeomorph

end FrameCover
