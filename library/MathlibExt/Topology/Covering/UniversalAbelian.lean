/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.UniversalCover
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.NumberOfSheets
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-! # The universal abelian covering space

Identify points of the based universal cover under the commutator subgroup of its deck group.
The resulting cover is regular and has abelian deck group. It covers every connected abelian
cover, uniquely once the target of the mark is specified. An identification of the fundamental
group with a free group on a specified basis turns the action of the free basis on the fiber into
the integer grid. This last statement is about the labeled fiber and generator transport, not a
topological realization of a graph.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Exercise 18, printed p. 80. The construction, deck-group coordinates and
  normalized generator formulas below are given here to answer the exercise.
-/

noncomputable section

open Set Function Topology FundamentalGroup MulAction

namespace AbelianCover

section Orbit

variable {U B G : Type*} [TopologicalSpace U] [TopologicalSpace B] [Group G] [MulAction G U]
  {p : U → B} (hp : IsQuotientCoveringMap p G) (K : Subgroup G) [K.Normal]

private abbrev O (K : Subgroup G) (U : Type*) [MulAction G U] := orbitRel.Quotient K U
private abbrev cls (u : U) : O K U := Quotient.mk _ u

private def shift (g : G) (v : O K U) : O K U := Quotient.map (g • ·) (by
  intro a b hab
  obtain ⟨k, hk⟩ := hab
  refine ⟨⟨g * k * g⁻¹, (inferInstance : K.Normal).conj_mem k.val k.property g⟩, ?_⟩
  change (g * k.val * g⁻¹) • (g • b) = g • a
  rw [← mul_smul, inv_mul_cancel_right, ← hk, mul_smul]; rfl) v

@[instance_reducible] private def act : MulAction (G ⧸ K) (O K U) where
  smul a := Quotient.liftOn' a (shift K) (by
    intro g h eq
    funext v
    induction v using Quotient.inductionOn with | _ u => ?_
    have hg : g⁻¹ * h ∈ K := QuotientGroup.leftRel_apply.mp eq
    have hh := (inferInstance : K.Normal).conj_mem (g⁻¹ * h) hg g
    have hm : h * g⁻¹ ∈ K := by simpa [← mul_assoc] using hh
    apply Quotient.sound; refine ⟨⟨g * h⁻¹, ?_⟩, ?_⟩
    · simpa using K.inv_mem hm
    · change (g * h⁻¹) • (h • u) = g • u; rw [← mul_smul, inv_mul_cancel_right])
  one_smul v := by
    induction v using Quotient.inductionOn with | _ u => exact congrArg (cls K) (one_smul G u)
  mul_smul a b v := by
    induction a using Quotient.inductionOn' with | _ a => ?_
    induction b using Quotient.inductionOn' with | _ b => ?_
    induction v using Quotient.inductionOn with | _ u => exact congrArg (cls K) (mul_smul a b u)

private def down : O K U → B := Quotient.lift p (by
  intro a b h
  obtain ⟨k, hk⟩ := h
  exact (congrArg p hk).symm.trans (hp.map_smul (k : G)))

private lemma orbitCover : letI := act (U := U) K; IsQuotientCoveringMap (down hp K) (G ⧸ K) := by
  let := act (U := U) K
  let := hp.toContinuousConstSMul
  let : ContinuousConstSMul K U := ⟨fun k ↦ continuous_const_smul (k : G)⟩
  have qo : IsOpenMap (cls (U := U) K) := isOpenMap_quotient_mk'_mul
  have qq : IsQuotientMap (cls (U := U) K) := isQuotientMap_quotient_mk'
  refine ⟨qq.of_comp_isQuotientMap hp.toIsQuotientMap, ⟨?_⟩, ?_, ?_⟩
  · rintro ⟨g⟩; exact qq.continuous_iff.mpr (qq.continuous.comp (continuous_const_smul g))
  · rintro ⟨a⟩ ⟨b⟩; constructor
    · intro eq; obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp eq
      exact ⟨QuotientGroup.mk g, congrArg (cls K) hg⟩
    · rintro ⟨⟨g⟩, hg⟩; exact (congrArg (down hp K) hg).symm.trans (hp.map_smul g)
  · rintro ⟨u⟩; obtain ⟨V, hV, hd⟩ := hp.disjoint u
    refine ⟨cls K '' V, qo.image_mem_nhds hV, ?_⟩
    rintro ⟨g⟩ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, b, hb, eq⟩
    obtain ⟨k, hk⟩ := Quotient.exact (show cls K b = cls K (g • a) from eq)
    have hh : (k.val * g) • a = b := (mul_smul ..).trans hk
    have hkg := hd (k.val * g) ⟨b, ⟨a, ha, hh⟩, hb⟩
    exact (QuotientGroup.eq_one_iff g).mpr ((eq_inv_of_mul_eq_one_right hkg) ▸ K.inv_mem k.property)

private lemma orbitPlain : IsCoveringMap (down hp K) := by
  let := act (U := U) K
  exact (orbitCover hp K).isCoveringMap

private lemma subgroupRange {x : B} (u : p ⁻¹' {x}) :
    let h := orbitPlain hp K
    (mapOfEq ⟨down hp K, h.continuous⟩ (x := cls K u.val) (y := x) u.property).range =
      K.op.comap (hp.fundamentalGroupToMulOpposite u) := by
  let h := orbitPlain hp K
  let a : down hp K ⁻¹' {x} := ⟨cls K u.val, u.property⟩
  let f : C(U, O K U) := ⟨cls K, isQuotientMap_quotient_mk'.continuous⟩
  ext γ
  change γ ∈ (mapOfEq ⟨_, h.continuous⟩ (x := a.val) (y := x) a.property).range ↔
    (hp.fundamentalGroupToMulOpposite u γ).unop ∈ K
  rw [h.mem_range_mapOfEq_iff_monodromy_eq a γ]
  let z := hp.isCoveringMap.monodromy γ.asHom u
  have hv : h.monodromy γ.asHom a = (⟨f z, z.property⟩ : down hp K ⁻¹' {x}) := by
    apply h.monodromy_eq_of_map_eq ((hp.isCoveringMap.liftPathQuotient γ.asHom u).map f)
    rw [← Path.Homotopic.Quotient.map_comp]
    exact hp.isCoveringMap.map_liftPathQuotient ..
  rw [hv, Subtype.ext_iff]
  let t := (hp.fundamentalGroupToMulOpposite u γ).unop
  have eq : t • u.val = z.val := hp.unop_fundamentalGroupToMulOpposite_smul
  constructor
  · intro he; obtain ⟨k, hk⟩ := Quotient.exact he
    have := hp.isCancelSMul
    have htk : t = k.val := IsCancelSMul.right_cancel _ _ u.val (eq.trans hk.symm)
    change t ∈ K; exact htk ▸ k.property
  · intro ht; exact Quotient.sound ⟨⟨t, ht⟩, eq⟩

end Orbit

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {q : E → X} {x : X}

private abbrev R (hq : IsCoveringMap q) (e : q ⁻¹' {x}) :=
  (mapOfEq ⟨q, hq.continuous⟩ e.property).range

/-- **When a covering has a transitive, abelian group of deck transformations.**

Let a surjective covering have path-connected, locally path-connected total space, and choose a
point over $x$. Its full deck group acts transitively on fibers and is abelian exactly when the
image subgroup of the chosen lift contains the commutator subgroup of $\pi_1(X,x)$. An abelian
deck group without transitivity does not suffice.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The recognition criterion
in terms of containment of the commutator is derived here. -/
public theorem abelian_iff [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hq : IsCoveringMap q) (hs : Surjective q) (e : q ⁻¹' {x}) :
    (IsQuotientCoveringMap q (deck q) ∧ IsMulCommutative (deck q)) ↔
      commutator (FundamentalGroup X x) ≤ (mapOfEq ⟨q, hq.continuous⟩ e.property).range := by
  constructor
  · rintro ⟨h, hd⟩
    have hm := Group.Abelianization.commutator_le_ker (h.fundamentalGroupToMulOpposite e)
    rwa [h.ker_fundamentalGroupToMulOpposite e, h.ker_monodromyPerm e] at hm
  · intro hh
    let := Subgroup.Normal.of_commutator_le _ hh
    let := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hh
    let h := hq.isQuotientCoveringMap_deck_of_normal hs e inferInstance
    let d := hq.quotientRangeMulEquivDeck hs e
    exact ⟨h, (d.trans (MulEquiv.inv' (deck q)).symm).isMulCommutative.mp inferInstance⟩

private abbrev uni (x : X) := UniversalCover.proj (x₀ := x)

/-- **The commutator-orbit model for the universal abelian cover.**

Take the based path-class universal-cover model of a space $X$ and identify points in the same
orbit under the commutator subgroup of its full deck group. This defines a topological quotient;
its covering interpretation applies for a path-connected, locally path-connected and semilocally
simply connected base.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.36, pp. 66–67, constructs a quotient of based path classes for a subgroup. The deck-commutator
orbit presentation is the specialization here. -/
public abbrev Space (x : X) :=
  orbitRel.Quotient (commutator (deck (UniversalCover.proj (x₀ := x)))) (UniversalCover x)

/-- **The endpoint projection for the commutator-orbit model.**

Identifying points of the universal-cover model under commutators of deck transformations does
not change their endpoint in the base. The endpoint therefore defines a map on these orbits.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.36, pp. 66–67, gives the endpoint projection on the quotient of based path classes. Here it is
represented on deck-commutator orbits. -/
public def projection (x : X) : Space x → X := Quotient.lift (uni x) (by
  intro a b h
  obtain ⟨k, hk⟩ := h
  exact (congrArg (uni x) hk).symm.trans (deck.proj_smul k.val b))

/-- **A distinguished point in the commutator-orbit model.**

For a base point $x$, take the orbit of the constant path at $x$ in the quotient of the
universal-cover model by commutators of deck transformations. This chooses the mark used for
based comparisons.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.36, pp. 66–67, uses the constant-path class to mark the subgroup cover. Here the mark is its
deck-commutator orbit. -/
public def mark (x : X) : Space x := ⟦UniversalCover.basepoint x⟧

/-- **The marked point of the commutator-orbit model lies over the base point.**

The endpoint projection sends the orbit of the based constant path back to its base point. This
normalization does not depend on any representative of that orbit.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. See the proof of
Proposition 1.36, pp. 66–67, for the endpoint projection and constant-path mark. This formula
evaluates them in the commutator-orbit model. -/
public theorem projection_mark (x : X) : projection x (mark x) = x := by rfl

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

private lemma reg (x : X) : IsQuotientCoveringMap (uni x) (deck (uni x)) :=
  UniversalCover.isCoveringMap_proj.isQuotientCoveringMap_deck_of_simplyConnectedSpace
    UniversalCover.proj_surjective

/-- **The commutator-orbit projection is a covering.**

For a path-connected, locally path-connected and semilocally simply connected space, the
quotient of its based universal cover by the derived subgroup of the deck group covers the
original space.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.36, pp. 66–67, constructs the covering for a subgroup. The residual quotient action on
deck-commutator orbits is used here. -/
public theorem covering (x : X) : IsCoveringMap (projection x) := orbitPlain (reg x) _

private abbrev e (x : X) : (projection x) ⁻¹' {x} := ⟨mark x, projection_mark x⟩
private def theta (x : X) :=
  (reg x).fundamentalGroupEquiv (⟨UniversalCover.basepoint x, rfl⟩ : (uni x) ⁻¹' {x})

/-- **The universal abelian covering subgroup is the full commutator subgroup.**

Let $X$ be path-connected, locally path-connected and semilocally simply connected. The image of
the fundamental group of the commutator-orbit cover at its distinguished point is precisely the
commutator subgroup of $\pi_1(X,x)$, as a subgroup with this fixed base point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. Proposition 1.36 and its
proof, pp. 66–67, identify the image subgroup of the based path-class construction. Here that
calculation is made for the explicit deck-commutator orbit model. -/
public theorem marked_range (x : X) :
    (mapOfEq ⟨projection x, (covering x).continuous⟩ (x := mark x) (projection_mark x)).range =
      commutator (FundamentalGroup X x) := by
  let u : uni x ⁻¹' {x} := ⟨UniversalCover.basepoint x, rfl⟩
  refine (subgroupRange (reg x) (commutator (deck (uni x))) u).trans ?_
  let t := (theta x).trans (MulEquiv.inv' (deck (uni x))).symm
  have h := map_commutator_of_surjective (f := t.toMonoidHom) t.surjective
  ext γ
  change (theta x γ).unop ∈ commutator (deck (uni x)) ↔ γ ∈ commutator (FundamentalGroup X x)
  rw [← Subgroup.inv_mem_iff]
  change t γ ∈ commutator (deck (uni x)) ↔ _
  rw [← h]; exact Subgroup.mem_map_iff_mem (f := t.toMonoidHom) t.injective

private lemma normalR (x : X) : (R (covering x) (e x)).Normal := by
  rw [show R (covering x) (e x) = _ from marked_range x]; infer_instance

private def oppDeck (x : X) :
    Group.Abelianization (FundamentalGroup X x) ≃* (deck (projection x))ᵐᵒᵖ := by
  let := normalR x
  let := (covering x).locallyPathConnectedSpace
  exact (QuotientGroup.quotientMulEquivOfEq (marked_range x).symm).trans
    ((covering x).quotientRangeMulEquivDeck (covering x).surjective (e x))

/-- **The deck group of the universal abelian cover is the abelianized fundamental group.**

For a path-connected, locally path-connected and semilocally simply connected base $X$, its
abelianized fundamental group is isomorphic to the full group of deck transformations of the
commutator cover. Commutativity allows the target to be the deck group itself rather than its
opposite.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. Proposition 1.39(b) and its
proof, p. 71, identify the deck group with the quotient by the image subgroup in the normal case.
The commutator specialization and explicit forward convention with the ordinary deck group are
given here. -/
public def deckEquiv (x : X) :
    Group.Abelianization (FundamentalGroup X x) ≃* deck (projection x) :=
  MulEquiv.unop (MulOpposite.opMulEquiv.symm.trans (oppDeck x))

/-- **An abelianized loop acts on the marked sheet by forward transport.**

In the universal abelian cover of a path-connected, locally path-connected and semilocally
simply connected space, the deck transformation labeled by a loop's abelianization takes the
distinguished point to the endpoint of the lift of that loop from the point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. Proposition 1.39(b) and its
proof, p. 71, specify a deck transformation by a lifted endpoint in the book’s loop convention.
Here the commutator-cover normalization uses forward transport and the ordinary deck group. -/
public theorem deckEquiv_smul (x : X) (γ : FundamentalGroup X x) :
    deckEquiv x (Group.Abelianization.of γ) • mark x =
      ((covering x).monodromy γ.asHom ⟨mark x, projection_mark x⟩).val := by
  let := normalR x
  let := (covering x).locallyPathConnectedSpace
  exact (covering x).quotientRangeMulEquivDeck_mk_smul (covering x).surjective (e x) γ

omit [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
private lemma factors {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    {p : Y → X} {q : F → X} [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [PathConnectedSpace F] (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) {x : X} (a : p ⁻¹' {x}) (b : q ⁻¹' {x}) (hle : R hp a ≤ R hq b) :
    ∃! f : C(Y, F), f a = b.val ∧ q ∘ f = p ∧ IsCoveringMap f ∧ Surjective f := by
  obtain ⟨z, rfl⟩ := a
  rw [show R hp (⟨z, rfl⟩ : p ⁻¹' {p z}) = (map ⟨p, hp.continuous⟩ z).range by
    exact congrArg MonoidHom.range (mapOfEq_rfl _ _)] at hle
  obtain ⟨f, ⟨hfb, hfp⟩, hu⟩ := hq.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨p, hp.continuous⟩) (a₀ := z) (e₀ := b.val) b.property hle
  have hc := hq.of_comp_of_locallyConnectedSpace (hfp.symm ▸ hp) f.continuous
  exact ⟨f, ⟨hfb, hfp, hc, hc.surjective⟩, fun v hv ↦ hu v ⟨hv.1, hv.2.1⟩⟩

/-- **The commutator-orbit covering is regular with abelian full deck group.**

Over a path-connected, locally path-connected and semilocally simply connected base, the
commutator-orbit projection is a quotient covering by its full deck group, and that group is
commutative.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The verification for the
explicit quotient model is given here. -/
public theorem abelian (x : X) : IsQuotientCoveringMap (projection x) (deck (projection x)) ∧
    IsMulCommutative (deck (projection x)) := by
  let := (covering x).locallyPathConnectedSpace
  exact (abelian_iff (covering x) (covering x).surjective (e x)).mpr (marked_range x).ge

variable {F : Type*} [TopologicalSpace F] [PathConnectedSpace F] {q : F → X}

/-- **Every connected abelian covering is covered by the universal abelian cover.**

Let $X$ be path-connected, locally path-connected and semilocally simply connected. For a
path-connected covering over $X$ that is a quotient covering by its abelian full deck group,
prescribe a lift of $x$. There is a unique based map of covers from the commutator cover taking
its mark to that lift. The factor map is itself a surjective covering.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The unique marked factor
and its covering property are made explicit here. -/
public theorem universal {x : X} (b : q ⁻¹' {x}) (h : IsQuotientCoveringMap q (deck q))
    [IsMulCommutative (deck q)] : ∃! f : C(Space x, F), f (mark x) = b.val ∧
      q ∘ f = projection x ∧ IsCoveringMap f ∧ Surjective f := by
  let := (covering x).locallyPathConnectedSpace
  let := h.isCoveringMap.locallyPathConnectedSpace
  exact factors (covering x) h.isCoveringMap (e x) b ((marked_range x).le.trans
    ((abelian_iff h.isCoveringMap h.surjective b).mp ⟨h, inferInstance⟩))

omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
private lemma incl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {p : A → X} {q : B → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x : X} (a : p ⁻¹' {x}) (b : q ⁻¹' {x})
    (f : C(A, B)) (ha : f a = b.val) (hc : q ∘ f = p) : R hp a ≤ R hq b := by
  obtain ⟨v, rfl⟩ := a
  unfold R; rw [mapOfEq_rfl]
  exact hq.range_map_le_of_lift (f := ⟨p, hp.continuous⟩) (a₀ := v) (e₀ := b.val) b.property ha hc

/-- **A based cover is the universal abelian cover exactly at the commutator subgroup.**

For a path-connected, locally path-connected and semilocally simply connected base, a marked
covering with path-connected total space is isomorphic over the base to the commutator-orbit
model, preserving marks, exactly when its image subgroup is the commutator subgroup.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. Proposition 1.37, p. 67,
states the based isomorphism criterion for equal covering subgroups. Its commutator-subgroup case
is applied to this orbit model. -/
public theorem model_iff {x : X} (hq : IsCoveringMap q) (b : q ⁻¹' {x}) :
    (∃ h : F ≃ₜ Space x, h b = mark x ∧ projection x ∘ h = q) ↔
      (mapOfEq ⟨q, hq.continuous⟩ b.property).range = commutator (FundamentalGroup X x) := by
  rw [← marked_range x]; exact hq.exists_based_homeomorph_iff_range_eq (covering x) b (e x)

/-- **An abelian covering mapping back to the commutator cover is isomorphic to it.**

Fix a path-connected, locally path-connected and semilocally simply connected base. A marked
path-connected regular cover with abelian full deck group admits a based map to the commutator
cover over the base exactly when it is based-isomorphic to that cover. In particular another
abelian cover with the marked universal property represents the same based isomorphism class.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The stronger recognition
test using just the reverse map is derived here. -/
public theorem unique_iff {x : X} (b : q ⁻¹' {x}) (hq : IsQuotientCoveringMap q (deck q))
    [IsMulCommutative (deck q)] : (∃ f : C(F, Space x), f b = mark x ∧ projection x ∘ f = q) ↔
      ∃ h : F ≃ₜ Space x, h b = mark x ∧ projection x ∘ h = q := by
  constructor
  · rintro ⟨f, hb, hf⟩; apply (model_iff hq.isCoveringMap b).mpr
    have := hq.isCoveringMap.locallyPathConnectedSpace
    exact le_antisymm
      ((incl hq.isCoveringMap (covering x) b (e x) f hb hf).trans (marked_range x).le)
      ((abelian_iff hq.isCoveringMap hq.surjective b).mp ⟨hq, inferInstance⟩)
  · rintro ⟨h, hb, hh⟩; exact ⟨⟨h, h.continuous⟩, hb, hh⟩

/-- **An unmarked map to the universal abelian cover already detects its isomorphism class.**

Suppose the base is path-connected, locally path-connected and semilocally simply connected.
If a path-connected regular cover with abelian full deck group maps to the universal abelian
cover over the identity, it is isomorphic to it over the base. The isomorphism can send any
specified point over the base point to the distinguished sheet, even if the map did not.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 18, printed p. 80, for uniqueness up to isomorphism. Recognition from a map
with no prescribed sheet is derived here. -/
public theorem unique_unmarked {x : X} (b : q ⁻¹' {x}) (hq : IsQuotientCoveringMap q (deck q))
    [IsMulCommutative (deck q)] : (∃ f : C(F, Space x), projection x ∘ f = q) ↔
      ∃ h : F ≃ₜ Space x, h b = mark x ∧ projection x ∘ h = q := by
  constructor
  · rintro ⟨f, hf⟩
    have he : projection x (mark x) = projection x (f b) :=
      (projection_mark x).trans ((congrFun hf b).trans b.property).symm
    obtain ⟨d, hd⟩ := (abelian x).1.apply_eq_iff_mem_orbit.mp he
    apply (unique_iff b hq).mp
    exact ⟨⟨d.val ∘ f, d.val.continuous.comp f.continuous⟩, hd,
      funext fun y ↦ (deck.proj_smul d (f y)).trans (congrFun hf y)⟩
  · rintro ⟨h, _, hh⟩; exact ⟨⟨h, h.continuous⟩, hh⟩

/-- **Abelianized loop classes label the marked fiber of the universal abelian cover.**

For a path-connected, locally path-connected and semilocally simply connected base $X$, the
fiber of its universal abelian cover over the chosen base point is in bijection with the
abelianization of $\pi_1(X,x)$. This labels individual sheets, not points over arbitrary base
points.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.32, p. 61, gives the coset-to-fiber bijection by lift endpoints. Identifying these sheet labels
with the abelianization is the specialization here. -/
public def sheetEquiv (x : X) :
    projection x ⁻¹' {x} ≃ Group.Abelianization (FundamentalGroup X x) :=
  ((covering x).quotientRangeEquivFiber (e x)).symm.trans
    (Subgroup.quotientEquivOfEq (marked_range x))

private lemma label_from_mark (x : X) (γ : FundamentalGroup X x) :
    sheetEquiv x ((covering x).monodromy γ.asHom (e x)) = Group.Abelianization.of γ := by
  rw [← (covering x).quotientRangeEquivFiber_mk (e x) γ]
  change Subgroup.quotientEquivOfEq (marked_range x)
    (((covering x).quotientRangeEquivFiber (e x)).symm
      (((covering x).quotientRangeEquivFiber (e x)) (QuotientGroup.mk γ))) = _
  rw [Equiv.symm_apply_apply]; rfl

/-- **The distinguished sheet has the identity abelianization label.**

For a path-connected, locally path-connected and semilocally simply connected base, the
constant-path mark of the universal abelian cover has label one in the abelianized fundamental
group.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. See the proof of
Proposition 1.32, p. 61, for the endpoint bijection. The identity coset gives the mark in these
abelianization coordinates. -/
public theorem sheetEquiv_mark (x : X) : sheetEquiv x ⟨mark x, projection_mark x⟩ = 1 := by
  have h := label_from_mark x 1
  rw [map_one, FundamentalGroup.one_def, IsCoveringMap.monodromy_refl] at h
  exact h

/-- **Loop transport multiplies every sheet label by the loop's abelianization.**

Let $X$ be path-connected, locally path-connected and semilocally simply connected. In the
universal abelian cover, starting at a sheet over $x$ labeled $a$ and lifting the based loop
class $g$ gives the sheet labeled $a[g]$ in the abelianized fundamental group.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The proof of Proposition
1.32, p. 61, identifies sheets by endpoints of lifted cosets. The displayed multiplication law is
its specialization in abelianization coordinates with forward transport. -/
public theorem sheetEquiv_monodromy (x : X) (γ : FundamentalGroup X x) (a : projection x ⁻¹' {x}) :
    sheetEquiv x ((covering x).monodromy γ.asHom a) =
      sheetEquiv x a * Group.Abelianization.of γ := by
  obtain ⟨c, rfl⟩ := ((covering x).quotientRangeEquivFiber (e x)).surjective a
  induction c using QuotientGroup.induction_on with | _ g => ?_
  rw [IsCoveringMap.quotientRangeEquivFiber_mk, label_from_mark]
  have hc : (covering x).monodromy (γ * g).asHom (e x) =
      (covering x).monodromy γ.asHom ((covering x).monodromy g.asHom (e x)) :=
    congrArg (fun z : Equiv.Perm _ ↦ z (e x)) ((covering x).monodromyPerm x |>.map_mul γ g)
  rw [← hc, label_from_mark, map_mul, mul_comm]

private def gridGroup {ι : Type*} (x : X) (w : FundamentalGroup X x ≃* FreeGroup ι) :
    Group.Abelianization (FundamentalGroup X x) ≃* Multiplicative (ι →₀ ℤ) :=
  w.abelianizationCongr.trans (AddEquiv.toMultiplicative (FreeAbelianGroup.equivFinsupp ι))

/-- **A free fundamental-group basis supplies integer coordinates on the abelian-cover fiber.**

For a path-connected, locally path-connected and semilocally simply connected base, choose an
identification of its fundamental group with the free group on $I$. The sheets of the universal
abelian cover above the base point are then in bijection with the finitely supported integer
vectors on $I$. The free basis is a hypothesis.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The basis-parametrized
fiber calculation generalizes the two- and three-generator examples asked for in the exercise.
-/
public def grid {ι : Type*} (x : X) (w : FundamentalGroup X x ≃* FreeGroup ι) :
    projection x ⁻¹' {x} ≃ (ι →₀ ℤ) :=
  ((sheetEquiv x).trans (gridGroup x w).toEquiv).trans Multiplicative.toAdd

/-- **Transport along a free generator increments its own abelian-cover coordinate.**

Assume a path-connected, locally path-connected and semilocally simply connected base has a
specified free fundamental-group basis indexed by $I$. From any sheet of the universal abelian
cover above the mark, lifting the generator $i$ adds the unit vector in coordinate $i$. For two
or three specified generators this gives the labeled square or cubic grid of sheet transitions;
no homeomorphism of geometric graph realizations is asserted.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 18, printed p. 80, for the universal abelian covering. The formula for each
supplied free generator is derived here. -/
public theorem grid_step {ι : Type*} (x : X) (w : FundamentalGroup X x ≃* FreeGroup ι)
    (a : projection x ⁻¹' {x}) (i : ι) :
    grid x w ((covering x).monodromy (w.symm (FreeGroup.of i)).asHom a) =
      grid x w a + Finsupp.single i 1 := by
  let t := w.symm (FreeGroup.of i)
  change (gridGroup x w (sheetEquiv x _)).toAdd = _
  rw [sheetEquiv_monodromy, map_mul]; apply congrArg (fun v ↦ grid x w a + v)
  change FreeAbelianGroup.toFinsupp (Additive.ofMul (w.abelianizationCongr
    (Group.Abelianization.of t))) = _
  rw [Group.abelianizationCongr_of, w.apply_symm_apply]
  exact FreeAbelianGroup.toFinsupp_of i

end AbelianCover
