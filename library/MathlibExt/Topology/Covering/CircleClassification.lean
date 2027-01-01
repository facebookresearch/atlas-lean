/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.NumberOfSheets
import MathlibExt.Topology.Covering.LiftingCriterion
import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.Topology.Covering.CyclicWedge
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Classification and subordination of connected circle coverings

The circle is measured in turns. Positive integers label the finite covers, and zero labels
the infinite real-line cover. This convention is compatible with both `Nat.card` and divisibility.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author's copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, Exercise 41.10x(1), printed p. 209.
-/

noncomputable section

namespace CircleCover

open Set Function Topology FundamentalGroup

private lemma cyclic (x : UnitAddCircle) : IsCyclic (FundamentalGroup UnitAddCircle x) :=
  (AddCircle.windingNumberIso x).isCyclic.mpr inferInstance

private lemma locallyPathConnected : LocallyPathConnectedSpace UnitAddCircle :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [ConnectedSpace E] [ConnectedSpace F]
  {p : E → UnitAddCircle} {q : F → UnitAddCircle}
  (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x : UnitAddCircle}

include hp in
private lemma paths : PathConnectedSpace E := by
  have := locallyPathConnected
  have := hp.locallyPathConnectedSpace
  exact PathConnectedSpace.of_locallyPathConnectedSpace

include hp hq in
/-- **Sheet number classifies marked connected circle coverings.**

For two circle coverings with connected total spaces, choose a point over the same base
point in each. There is a homeomorphism over the circle carrying one mark to the other exactly
when their sheet numbers agree. Here a finite fiber has its usual size, and an infinite fiber
is assigned zero.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for classification of connected circle coverings.
The criterion with prescribed marks and the zero label for the infinite cover are derived here. -/
public theorem based_equiv_iff (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    (∃ H : E ≃ₜ F, H e.val = f.val ∧ q ∘ H = p) ↔ Nat.card (p ⁻¹' {x}) = Nat.card (q ⁻¹' {x}) := by
  have := locallyPathConnected
  have := cyclic x
  have := paths hp
  have := paths hq
  rw [hp.exists_based_homeomorph_iff_range_eq hq e f, IsCyclic.subgroup_eq_iff_index_eq,
    hp.natCard_fiber_eq_index e, hq.natCard_fiber_eq_index f]

include hp hq in
/-- **Circle covers with nonempty connected total spaces are classified by sheet number.**

For two covers of the circle with nonempty connected total spaces (`ConnectedSpace`),
a homeomorphism commuting with the projections exists if and only if the fibers over one
given base point have equal size, using zero as the label for an infinite fiber. No lift of
the base point is prescribed.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209. The numerical form of this classification is
derived here. -/
public theorem equiv_iff (x : UnitAddCircle) : (∃ H : E ≃ₜ F, q ∘ H = p) ↔
    Nat.card (p ⁻¹' {x}) = Nat.card (q ⁻¹' {x}) := by
  obtain ⟨a, ha⟩ := hp.surjective x
  let e : p ⁻¹' {x} := ⟨a, ha⟩
  constructor
  · rintro ⟨H, h⟩
    let f : q ⁻¹' {x} := ⟨H a, (congrFun h a).trans ha⟩
    exact (based_equiv_iff hp hq e f).mp ⟨H, rfl, h⟩
  · intro hc
    obtain ⟨b, hb⟩ := hq.surjective x
    obtain ⟨H, _, h⟩ := (based_equiv_iff hp hq e ⟨b, hb⟩).mpr hc
    exact ⟨H, h⟩

include hp hq in
/-- **Subordination of connected circle coverings is reverse divisibility.**

Mark two connected circle coverings above the same point. A unique surjective covering
map from the first to the second commuting with the projections and preserving the marks exists
if and only if the second sheet number divides the first. An infinite fiber has label zero.
Thus the infinite cover maps to every finite one, not conversely.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for subordination of circle coverings. The arithmetic
criterion and uniqueness at prescribed marks are derived here. -/
public theorem existsUnique_factor_iff (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    (∃! H : C(E, F), H e.val = f.val ∧ q ∘ H = p ∧ IsCoveringMap H ∧ Surjective H) ↔
      Nat.card (q ⁻¹' {x}) ∣ Nat.card (p ⁻¹' {x}) := by
  have := locallyPathConnected
  have := cyclic x
  have := hp.locallyPathConnectedSpace
  have := paths hp
  have := paths hq
  rw [hp.natCard_fiber_eq_index e, hq.natCard_fiber_eq_index f,
    ← IsCyclic.subgroup_le_iff_index_dvd]
  obtain ⟨a, rfl⟩ := e
  rw [FundamentalGroup.mapOfEq_rfl]
  have h := hq.exists_lift_iff_range_map_le (f := ⟨p, hp.continuous⟩) (a₀ := a) (e₀ := f.val)
    f.property
  constructor
  · rintro ⟨H, hH, -⟩; exact h.mp ⟨H, hH.1, hH.2.1⟩
  · intro hle
    obtain ⟨H, hH, hcomm⟩ := h.mpr hle
    have hc := hq.of_comp_of_locallyConnectedSpace (hcomm.symm ▸ hp) H.continuous
    refine ⟨H, ⟨hH, hcomm, hc, hc.surjective⟩, ?_⟩
    rintro K ⟨hb, hK, -⟩
    exact DFunLike.coe_injective (hq.eq_of_comp_eq K.continuous H.continuous (hK.trans hcomm.symm)
      a (hb.trans hH.symm))

include hp hq in
/-- **Divisibility characterizes factor maps of circle covers with nonempty connected total spaces.**

For two covers of the circle with nonempty connected total spaces (`ConnectedSpace`),
there is a continuous map from the first total space to the second over the identity of the
base if and only if the target sheet number divides the source sheet number. An infinite
fiber counts as zero in this divisibility test.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for subordination. The divisibility test, including
both directions involving the real-line cover, is derived here. -/
public theorem factor_iff (x : UnitAddCircle) : (∃ H : C(E, F), q ∘ H = p) ↔
    Nat.card (q ⁻¹' {x}) ∣ Nat.card (p ⁻¹' {x}) := by
  have := locallyPathConnected
  obtain ⟨a, ha⟩ := hp.surjective x
  let e : p ⁻¹' {x} := ⟨a, ha⟩
  constructor
  · rintro ⟨H, h⟩
    let f : q ⁻¹' {x} := ⟨H a, (congrFun h a).trans ha⟩
    apply (existsUnique_factor_iff hp hq e f).mp
    have hc := hq.of_comp_of_locallyConnectedSpace (h.symm ▸ hp) H.continuous
    refine ⟨H, ⟨rfl, h, hc, hc.surjective⟩, ?_⟩
    rintro K ⟨hb, hk, -⟩
    exact DFunLike.coe_injective (hq.eq_of_comp_eq K.continuous H.continuous (hk.trans h.symm) a hb)
  · intro hd
    obtain ⟨b, hb⟩ := hq.surjective x
    obtain ⟨H, ⟨_, h, _⟩, _⟩ := (existsUnique_factor_iff hp hq e ⟨b, hb⟩).mpr hd
    exact ⟨H, h⟩

/-- **Choosing a target sheet specifies a map between subordinate circle covers.**

For two connected circle coverings, suppose the target sheet number divides the source
sheet number, with zero denoting an infinite fiber. Evaluation at a fixed source lift bijects
all continuous maps over the circle with the target fiber at that point of the base.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for equivalence and subordination. This description
of all factor maps by evaluation is derived here. -/
public def factorsEquiv (e : p ⁻¹' {x}) (hd : Nat.card (q ⁻¹' {x}) ∣ Nat.card (p ⁻¹' {x})) :
    {H : C(E, F) // q ∘ H = p} ≃ (q ⁻¹' {x}) := by
  let ev (H : {H : C(E, F) // q ∘ H = p}) : q ⁻¹' {x} :=
    ⟨H.val e.val, (congrFun H.property e.val).trans e.property⟩
  refine Equiv.ofBijective ev ⟨?_, ?_⟩
  · intro H K hk
    exact Subtype.ext (DFunLike.coe_injective (hq.eq_of_comp_eq H.val.continuous K.val.continuous
      (H.property.trans K.property.symm) e.val (congrArg Subtype.val hk)))
  · intro f
    obtain ⟨H, ⟨hm, h, _⟩, _⟩ := (existsUnique_factor_iff hp hq e f).mpr hd
    exact ⟨⟨H, h⟩, Subtype.ext hm⟩

/-- **A factor map is labeled by the image of the marked lift.**

For connected circle coverings with the target sheet number dividing the source sheet number
(zero for an infinite fiber), the label of a map over the circle is its value at the chosen
source lift, viewed in the target fiber.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for subordination of circle coverings. The labeling
of individual maps is derived here. -/
@[simp] public theorem factorsEquiv_apply (e : p ⁻¹' {x})
    (hd : Nat.card (q ⁻¹' {x}) ∣ Nat.card (p ⁻¹' {x})) (H : {H : C(E, F) // q ∘ H = p}) :
    (factorsEquiv hp hq e hd H).val = H.val e.val := by exact Eq.refl _

/-- **The winding numbers of closed lifts form the subgroup of sheet-number multiples.**

For a circle cover with connected total space, fix a lift of the base point. The winding
numbers of the projections of loops based at that lift are exactly $d\mathbb Z$, where $d$
is the number of sheets for a finite cover and zero for an infinite one.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for the circle cover classification. This normalization
by winding number is derived here. -/
public theorem winding_range (e : p ⁻¹' {x}) :
    let H := (mapOfEq ⟨p, hp.continuous⟩ e.property).range
    Subgroup.toAddSubgroup (H.map (AddCircle.windingNumberIso x).toMonoidHom) =
      AddSubgroup.zmultiples (Nat.card (p ⁻¹' {x}) : ℤ) := by
  have := paths hp
  dsimp only
  apply IsAddCyclic.addSubgroup_eq_iff_index_eq.mpr
  let N := Nat.card (p ⁻¹' {x})
  refine (Subgroup.index_map_equiv _ (AddCircle.windingNumberIso x)).trans
    ((hp.natCard_fiber_eq_index e).symm.trans ?_)
  change N = (AddSubgroup.zmultiples (N : ℤ)).index
  exact (Int.natAbs_natCast N).symm.trans (Int.index_zmultiples (N : ℤ)).symm

/-- **Standard total spaces for the coverings of a circle.**

The model with index zero has the real line as its total space. For every positive index its
total space is the circle of turns modulo one, with its usual quotient topology.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209. Exercise 41.12x, p. 210, names the real-line and
positive power covers; the indexing is chosen here. -/
public abbrev Model : ℕ → TopCat
  | 0 => TopCat.of ℝ
  | _ + 1 => TopCat.of UnitAddCircle

/-- **Standard projections of the real-line and finite circle coverings.**

For index zero the projection sends a real number to its class modulo one. For positive
index $d$ it sends the turn $t$ to $dt$ on the circle, equivalently the $d$th power in
multiplicative coordinates.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209. Exercise 41.12x, p. 210, gives the exponential
and power projections; here they are written in turns and indexed by sheet number. -/
@[expose] public def projection : (d : ℕ) → C(Model d, UnitAddCircle)
  | 0 => (⟨((↑) : ℝ → UnitAddCircle), AddCircle.continuous_mk' (1 : ℝ)⟩ : C(ℝ, UnitAddCircle))
  | n + 1 => (⟨fun t : UnitAddCircle ↦ (n + 1) • t, by fun_prop⟩ : C(UnitAddCircle, UnitAddCircle))

/-- **The zero lift in each standard circle cover.**

Over zero in the circle choose zero in the total space: the real number zero for the real-line
cover and zero modulo one for each positive-index power cover.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for the classification. The explicit marks are chosen
here. -/
@[expose] public def origin : (d : ℕ) → (projection d) ⁻¹' {(0 : UnitAddCircle)}
  | 0 => ⟨(0 : ℝ), rfl⟩
  | n + 1 => ⟨(0 : UnitAddCircle), nsmul_zero (n + 1)⟩

/-- **Each standard circle projection is a covering map.**

The real-line projection modulo one and multiplication by each positive integer on the unit
circle all define covering maps onto the circle.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.12x, printed p. 210, for regularity of the real and positive power covers.
The indexing is derived here. -/
public theorem model_covering (d : ℕ) : IsCoveringMap (projection d) := by
  cases d with
  | zero => exact AddCircle.isCoveringMap_coe (1 : ℝ)
  | succ n =>
    exact (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) (n + 1)).isCoveringMap

public instance modelPathConnected (d : ℕ) : PathConnectedSpace (Model d) := by
  cases d with
  | zero => exact inferInstanceAs (PathConnectedSpace ℝ)
  | succ _ => exact inferInstanceAs (PathConnectedSpace UnitAddCircle)

/-- **The zero and positive indices recover the sheet counts of the standard covers.**

The fiber over zero of the $d$th standard circle cover has numerical size $d$, with zero
denoting an infinite fiber. In particular index zero is not an empty covering.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for the classification. The sheet counts of these
explicit models are derived here. -/
public theorem model_card (d : ℕ) : Nat.card ((projection d) ⁻¹' {(0 : UnitAddCircle)}) = d := by
  cases d with
  | zero =>
    let e := ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fiberEquivAddGroup (origin 0)).trans
      (AddSubgroup.zmultiplesEquivInt (one_ne_zero : (1 : ℝ) ≠ 0)).toEquiv
    exact (Nat.card_congr e).trans Nat.card_eq_zero_of_infinite
  | succ n =>
    let d := n + 1
    let P := CyclicWedgeCover.projection () d
    let x := CyclicWedgeCover.baseCircle () 0
    let e : ((projection d) ⁻¹' {(0 : UnitAddCircle)}) ≃ (P ⁻¹' {x}) := {
      toFun a := ⟨CyclicWedgeCover.circlePoint () d a.val, Subtype.ext (Prod.ext a.property rfl)⟩
      invFun z := ⟨z.val.val.1, congrArg (fun w : CyclicWedgeCover.base () ↦ w.val.1) z.property⟩
      left_inv _ := rfl
      right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))) }
    exact (Nat.card_congr e).trans (CyclicWedgeCover.sheets () d x)

include hp in
/-- **Every marked connected circle cover has a unique standard index.**

A circle covering with connected total space, marked over zero, is isomorphic as a
marked covering to exactly one of these projections: the real line modulo one, with index
zero, or the circle power projection of positive index $d$. In both models the mark is zero.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(1), printed p. 209, for equivalence of connected circle coverings. The
explicit based normal form with a unique integer label is derived here. -/
public theorem existsUnique_model (e : p ⁻¹' {(0 : UnitAddCircle)}) :
    ∃! d : ℕ, ∃ H : E ≃ₜ Model d, H e.val = (origin d).val ∧ projection d ∘ H = p := by
  let s := Nat.card (p ⁻¹' {(0 : UnitAddCircle)})
  refine ⟨s, (based_equiv_iff hp (model_covering s) e (origin s)).mpr (model_card s).symm, ?_⟩
  intro d hd
  exact (model_card d).symm.trans
    (((based_equiv_iff hp (model_covering d) e (origin d)).mp hd).symm)

end CircleCover
