/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Quotient
public import MathlibExt.Topology.Covering.TorusWinding
import Mathlib.Topology.Algebra.Module.LocallyConvex
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.IntermediateFactor
import MathlibExt.Topology.Covering.LiftingCriterion

/-! # Connected covers of the two-torus

Model the base by the product of two period-one additive circles. Both positive directions
are fixed: the winding vector of a loop is the endpoint of its lift from zero in the plane.
The lattice of a cover is its subgroup of integral winding vectors, not its orbit under changes
of basis of the base torus. Here a lattice may have rank zero, one or two.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author's copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, Exercise 41.10x(5), printed p. 209, poses classification up to equivalence and
  subordination. The plane-quotient models and representative formulas are derived here.
-/

noncomputable section

open Set Function Topology FundamentalGroup
open scoped unitInterval

namespace TorusCover

local notation "T" => (UnitAddCircle × UnitAddCircle)
local notation "V" => (ℝ × ℝ)
local notation "Z" => (ℤ × ℤ)

private abbrev castZ : Z →+ V := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)
private abbrev modOne : V →+ T :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).prodMap
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))

private lemma cast_inj : Injective castZ :=
  (Int.cast_injective (α := ℝ)).prodMap (Int.cast_injective (α := ℝ))

private lemma cast_zero (n : Z) : modOne (castZ n) = 0 := by
  apply Prod.ext <;> apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  · exact ⟨n.1, by simp [castZ]⟩
  · exact ⟨n.2, by simp [castZ]⟩

private def ints : Z ≃+ modOne.ker :=
  AddEquiv.ofBijective (castZ.codRestrict _ cast_zero)
    ⟨fun _ _ h ↦ cast_inj (congrArg Subtype.val h),
    by
      rintro ⟨⟨a, b⟩, h⟩
      have eq : modOne (a, b) = 0 := h
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.fst eq)
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrArg Prod.snd eq)
      refine ⟨(m, n), Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (m : ℝ) = a; simpa using hm
      · change (n : ℝ) = b; simpa using hn⟩

private lemma planeCover : IsCoveringMap modOne :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (AddCircle.isCoveringMap_coe (1 : ℝ))
private lemma planeQuot : IsQuotientMap modOne := planeCover.isQuotientMap planeCover.surjective
private lemma disc : IsDiscrete (modOne.ker : Set V) :=
  isDiscrete_iff_discreteTopology.mpr (planeCover 0).discreteTopology_fiber
/-- **The plane quotient associated to a torus covering subgroup.**

For any additive subgroup $L$ of $\mathbb Z^2$, take the quotient of the real plane by
translations by the vectors in $L$, with the quotient topology and its induced abelian group
structure. No finite-index or full-rank condition is imposed.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The explicit plane-quotient model for each subgroup is derived here. -/
public abbrev Model (L : AddSubgroup Z) := V ⧸ L.map ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ))

/-- **Real coordinates for a point of a torus covering model.**

The coordinate map from the real plane to $\mathbb R^2/L$ sends a vector to its translation
class. It is an additive homomorphism, with the zero class as the marked lift of the base origin.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The representative notation for the models is derived here. -/
public abbrev point (L : AddSubgroup Z) : V →+ Model L := QuotientAddGroup.mk' _

/-- **The projection of a plane-quotient model to the two-torus.**

The additive map from $\mathbb R^2/L$ to the fixed torus $\mathbb R^2/\mathbb Z^2$ reduces each
coordinate modulo one. The map is defined for every subgroup $L$ of the integer plane.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The homomorphism on the concrete plane quotient is derived here. -/
public def projection (L : AddSubgroup Z) : Model L →+ T :=
  QuotientAddGroup.lift _ modOne (by rintro _ ⟨n, _, rfl⟩; exact cast_zero n)

/-- **Coordinates of the image of a point in a torus cover.**

In the model $\mathbb R^2/L$, a representative $(u,v)$ projects to $(u\bmod 1,v\bmod 1)$ in the
product of the two period-one circles. This formula fixes the coordinate convention for both
windings.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The formula on a representative is derived here. -/
public theorem projection_point (L : AddSubgroup Z) (u : V) :
    projection L (point L u) = ((u.1 : UnitAddCircle), (u.2 : UnitAddCircle)) := by rfl

private lemma downQ (L : AddSubgroup Z) : IsQuotientMap (projection L) :=
  (QuotientAddGroup.isQuotientMap_mk (L.map castZ)).of_comp_isQuotientMap planeQuot

private lemma downDisc (L : AddSubgroup Z) : IsDiscrete ((projection L).ker : Set (Model L)) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro a ha
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨u, hu, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp disc v ha
  let mk : V → Model L := QuotientAddGroup.mk
  refine ⟨mk '' u, QuotientAddGroup.isOpenMap_coe u hu, ?_⟩
  ext b
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hb⟩
    have hi : w ∈ u ∩ (modOne.ker : Set V) := ⟨hw, hb⟩
    rw [he] at hi
    exact congrArg mk (mem_singleton_iff.mp hi)
  · rintro rfl
    have hi : v ∈ u ∩ (modOne.ker : Set V) := he.symm ▸ mem_singleton v
    exact ⟨⟨v, hi.1, rfl⟩, ha⟩

private lemma translations (L : AddSubgroup Z) :
    IsAddQuotientCoveringMap (projection L) (projection L).ker :=
  (downQ L).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (downDisc L)

/-- **Every subgroup of the integer plane gives a covering of the torus.**

For every subgroup $L\leq\mathbb Z^2$ the common coordinate projection $\mathbb R^2/L\to(\mathbb
R/\mathbb Z)^2$ is a covering, including the plane when $L=0$.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
See 34.G, printed p. 180, for the standard plane cover. The verification for arbitrary translation
subgroups is derived here. -/
public theorem covering (L : AddSubgroup Z) : IsCoveringMap (projection L) :=
  (translations L).isCoveringMap

private abbrev zeroLift : modOne ⁻¹' {(0 : T)} := ⟨0, modOne.map_zero⟩

private def family : C(T, UnitAddTorus Bool) :=
  ⟨fun z i ↦ cond i z.2 z.1, continuous_pi fun i ↦ by
    cases i
    · exact continuous_fst
    · exact continuous_snd⟩

private def pair : C(UnitAddTorus Bool, T) :=
  ⟨fun x ↦ (x false, x true), (continuous_apply false).prodMk (continuous_apply true)⟩

private def loopCoords : FundamentalGroup T 0 ≃* FundamentalGroup (UnitAddTorus Bool) (family 0) where
  toFun := FundamentalGroup.map family 0
  invFun := FundamentalGroup.map pair (family 0)
  map_mul' := (FundamentalGroup.map family 0).map_mul
  left_inv γ := by
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
    obtain rfl : fromPath (.mk c) = γ := CategoryTheory.End.ext hc
    rfl
  right_inv γ := by
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
    obtain rfl : fromPath (.mk c) = γ := CategoryTheory.End.ext hc
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map (.mk c) pair) family = .mk c
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    congr 1
    ext t i
    cases i <;> rfl

private def intPair : (Bool → ℤ) ≃+ Z where
  toFun z := (z false, z true)
  invFun z i := cond i z.2 z.1
  left_inv z := by funext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Integral displacements classify based loops on the two-torus.**

For the product of two period-one circles, the based fundamental group at zero is isomorphic to
the additive group of integer pairs. The two coordinates use the displacements of a lift from the
origin of the plane.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The circle endpoint formula is posed as an exercise in 36.2 (p. 185). Corollary 36.D gives the
fundamental group of a product of circles; 36.E asks for two generating loops on the torus. The
simultaneous winding coordinates here transport `UnitAddTorus.windingEquiv` to pairs. -/
public def winding : FundamentalGroup T 0 ≃* Multiplicative Z :=
  (loopCoords.trans (UnitAddTorus.windingEquiv (family 0))).trans
    (AddEquiv.toMultiplicative intPair)

/-- **The lift of a torus loop from zero ends at its winding vector.**

If a continuous path in the real plane starts at zero and projects to a loop at the torus origin,
its final real coordinates are precisely the two integral coordinates of the loop's winding
vector. No choice of representative can change the endpoint.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The circle endpoint formula is posed as an exercise in 36.2 (p. 185). The pair of coordinates
follows from `UnitAddTorus.windingEquiv_of_lift`. -/
public theorem winding_of_lift (c : Path (0 : T) 0) (f : C(I, V)) (h0 : f 0 = 0)
    (hf : (fun u : V ↦ ((u.1 : UnitAddCircle), (u.2 : UnitAddCircle))) ∘ f = c) :
    let n := (winding (fromPath (.mk c))).toAdd
    f 1 = ((n.1 : ℝ), (n.2 : ℝ)) := by
  let g : C(I, Bool → ℝ) := ⟨fun t i ↦ cond i (f t).2 (f t).1, continuous_pi fun i ↦ by
    cases i
    · exact f.continuous.fst
    · exact f.continuous.snd⟩
  have hg : (fun z : Bool → ℝ ↦ fun i ↦ (z i : UnitAddCircle)) ∘ g = c.map family.continuous := by
    funext t i
    cases i
    · exact congrArg Prod.fst (congrFun hf t)
    · exact congrArg Prod.snd (congrFun hf t)
  have lift (i : Bool) :
      (((UnitAddTorus.windingEquiv (family 0)
        (fromPath (Path.Homotopic.Quotient.map (.mk c) family))).toAdd i : ℤ) : ℝ) = g 1 i := by
    rw [← Path.Homotopic.Quotient.mk_map]
    have gz : g 0 i = 0 := by cases i <;> simp [g, h0]
    rw [UnitAddTorus.windingEquiv_of_lift _ g hg i, gz, sub_zero]
  exact Prod.ext (lift false).symm (lift true).symm

private abbrev origin (L : AddSubgroup Z) : projection L ⁻¹' {(0 : T)} :=
  ⟨0, (projection L).map_zero⟩

/-- **Transport in a torus lattice cover adds the loop’s winding vector.**

In $\mathbb R^2/L$, transport along a based torus loop adds the class of its integral winding
vector to the initial sheet over zero. Thus the same translation describes transport from every
sheet in that fiber.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The simultaneous endpoint formula is derived here. -/
public theorem monodromy_point (L : AddSubgroup Z) (γ : FundamentalGroup T 0)
    (e : projection L ⁻¹' {(0 : T)}) :
    let n := (winding γ).toAdd
    ((covering L).monodromy γ.asHom e).val = point L ((n.1 : ℝ), (n.2 : ℝ)) + e.val := by
  obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  obtain rfl : fromPath (.mk c) = γ := CategoryTheory.End.ext hc
  let f := planeCover.liftPath c.toContinuousMap 0 (c.source.trans zeroLift.property.symm)
  have h0 : f 0 = 0 := planeCover.liftPath_zero ..
  have h1 := winding_of_lift c f h0 (planeCover.liftPath_lifts ..)
  let b : C(I, Model L) := ⟨fun t ↦ point L (f t) + e.val,
    ((QuotientAddGroup.isQuotientMap_mk _).continuous.comp f.continuous).add continuous_const⟩
  apply ((covering L).monodromy_eq_apply_one (γ := c) (e := e) (Γ := b) ?_ ?_).trans
  · exact congrArg (fun u ↦ point L u + e.val) h1
  · funext t
    change projection L (point L (f t) + e.val) = c t
    rw [map_add, show projection L e.val = 0 from e.property, add_zero]
    exact congrFun (planeCover.liftPath_lifts ..) t
  · change point L (f 0) + e.val = e.val
    rw [h0, map_zero, zero_add]

private lemma int_zero (L : AddSubgroup Z) (n : Z) : point L (castZ n) = 0 ↔ n ∈ L := by
  change QuotientAddGroup.mk (s := L.map castZ) (castZ n) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_map_iff_mem cast_inj

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {p : E → T} {q : F → T}
private abbrev R (hp : IsCoveringMap p) (e : p ⁻¹' {(0 : T)}) :=
  (mapOfEq ⟨p, hp.continuous⟩ e.property).range

private lemma onModel (L : AddSubgroup Z) (e : projection L ⁻¹' {(0 : T)})
    (γ : FundamentalGroup T 0) : γ ∈ R (covering L) e ↔ (winding γ).toAdd ∈ L := by
  rw [(covering L).mem_range_mapOfEq_iff_monodromy_eq, ← Subtype.coe_inj, monodromy_point]
  exact add_eq_right.trans (int_zero L (winding γ).toAdd)

/-- **The winding subgroup of a marked torus covering.**

Fix a lift of zero for a covering of the two-torus. Send its based fundamental group to the
fundamental group of the torus and take winding vectors: the resulting image is a subgroup of
$\mathbb Z^2$. The definition makes sense even for disconnected total spaces.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The marked winding subgroup is the invariant used here. -/
public def lattice (hp : IsCoveringMap p) (e : p ⁻¹' {(0 : T)}) : AddSubgroup Z :=
  ((R hp e).map winding.toMonoidHom).toAddSubgroup

private lemma mem_lat (hp : IsCoveringMap p) (e : p ⁻¹' {(0 : T)}) (γ : FundamentalGroup T 0) :
    (winding γ).toAdd ∈ lattice hp e ↔ γ ∈ R hp e := Subgroup.mem_map_iff_mem winding.injective
/-- **A winding vector belongs to the covering subgroup exactly when its lift closes.**

Fix a sheet over zero in a cover of the two-torus. The lift of a loop class at zero returns to
that sheet if and only if its integral winding vector belongs to the subgroup at that mark.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification and subordination of two-torus
covers. The closed-lift test in winding coordinates is derived here. -/
public theorem mem_lattice_iff (hp : IsCoveringMap p) (e : p ⁻¹' {(0 : T)})
    (γ : FundamentalGroup T 0) : (winding γ).toAdd ∈ lattice hp e ↔ hp.monodromy γ.asHom e = e :=
  (mem_lat hp e γ).trans (hp.mem_range_mapOfEq_iff_monodromy_eq e γ)

private lemma ontoW (z : Z) : ∃ γ, (winding γ).toAdd = z :=
  winding.surjective (Multiplicative.ofAdd z)

/-- **The plane-quotient torus cover realizes exactly its prescribed subgroup.**

At every lift of zero in $\mathbb R^2/L$, the winding vectors of projected loops form exactly
$L$. Changing the mark within this fiber does not change the subgroup.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The recovery formula for each mark is derived here. -/
public theorem lattice_model (L : AddSubgroup Z) (e : projection L ⁻¹' {(0 : T)}) :
    lattice (covering L) e = L := by
  ext n
  obtain ⟨γ, rfl⟩ := ontoW n
  exact (mem_lat ..).trans (onModel L e γ)

private lemma range_iff (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (e : p ⁻¹' {(0 : T)}) (f : q ⁻¹' {(0 : T)}) :
    R hp e = R hq f ↔ lattice hp e = lattice hq f := by
  constructor
  · intro h; unfold lattice; rw [h]
  · intro h; ext γ; rw [← mem_lat hp e, ← mem_lat hq f, h]

private instance : LocallyPathConnectedSpace T := planeQuot.locallyPathConnectedSpace

/-- **Every torus lattice model has path-connected total space.**

Any two points of the quotient plane $\mathbb R^2/L$ can be joined by a path, for any subgroup of
$\mathbb Z^2$, regardless of its rank or index.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
Path-connectedness of the chosen models is derived here. -/
public instance model_pathConnected (L : AddSubgroup Z) : PathConnectedSpace (Model L) :=
  Quotient.instPathConnectedSpace

private lemma paths [ConnectedSpace E] (hp : IsCoveringMap p) : PathConnectedSpace E := by
  have := hp.locallyPathConnectedSpace
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- **A marked connected torus cover is classified by its winding subgroup.**

Let the total space of a torus covering be connected and choose a point above zero. It is
homeomorphic over the fixed torus to $\mathbb R^2/L$, taking the mark to the zero class, exactly
when its winding subgroup equals $L$.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The marked plane-quotient normal form is derived here. -/
public theorem based_model_iff [ConnectedSpace E] (hp : IsCoveringMap p)
    (e : p ⁻¹' {(0 : T)}) (L : AddSubgroup Z) :
    (∃ h : E ≃ₜ Model L, h e = 0 ∧ projection L ∘ h = p) ↔ lattice hp e = L := by
  have := paths hp
  exact (hp.exists_based_homeomorph_iff_range_eq (covering L) e (origin L)).trans
    ((range_iff hp (covering L) e (origin L)).trans (by rw [lattice_model]))

/-- **Connected covers of the fixed two-torus correspond to subgroups of the integer plane.**

A torus cover with connected total space is isomorphic over the base to $\mathbb R^2/L$
precisely for the subgroup $L$ of windings of loops at a chosen lift of zero. The homeomorphism
need not preserve that mark. These are actual subgroups, not subgroups modulo a change of basis
of the base torus.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The explicit unmarked normal form is derived here. -/
public theorem model_iff [ConnectedSpace E] (hp : IsCoveringMap p)
    (e : p ⁻¹' {(0 : T)}) (L : AddSubgroup Z) :
    (∃ h : E ≃ₜ Model L, projection L ∘ h = p) ↔ lattice hp e = L := by
  have := paths hp
  constructor
  · rintro ⟨h, hh⟩
    let f : projection L ⁻¹' {(0 : T)} := ⟨h e, (congrFun hh e).trans e.property⟩
    have hc := (hp.exists_based_homeomorph_iff_range_eq (covering L) e f).mp ⟨h, rfl, hh⟩
    exact ((range_iff hp (covering L) e f).mp hc).trans (lattice_model L f)
  · intro h
    obtain ⟨j, _, hj⟩ := (based_model_iff hp e L).2 h
    exact ⟨j, hj⟩

private def intPoint (L : AddSubgroup Z) : Z →+ (projection L).ker :=
  ((point L).comp castZ).codRestrict _ (fun n ↦ cast_zero n)

/-- **The group over the torus origin is the quotient of the integer plane.**

For the plane-quotient cover attached to $L$, the kernel of its projection is isomorphic, as an
additive group, to $\mathbb Z^2/L$. Its elements translate the total space without changing the
projection.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The residue-group coordinates are derived here. -/
public def residues (L : AddSubgroup Z) : Z ⧸ L ≃+ (projection L).ker := by
  let m := intPoint L
  have hk : L = m.ker := by
    ext z; change z ∈ L ↔ m z = 0
    rw [← Subtype.coe_inj]; exact (int_zero L z).symm
  have hs : Surjective m := by
    rintro ⟨a, ha⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
    let k : modOne.ker := ⟨v, ha⟩
    exact ⟨ints.symm k, Subtype.ext (congrArg (point L) (congrArg Subtype.val
      (ints.apply_symm_apply k)))⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective m hs)

/-- **An integer representative specifies a sheet of the torus lattice model.**

Under the identification of $\mathbb Z^2/L$ with the kernel of the model projection, the coset of
the integer vector $n$ is the point represented by that same vector in the real plane quotient.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The formula on integral representatives is derived here. -/
public theorem residues_mk (L : AddSubgroup Z) (z : Z) :
    (residues L (QuotientAddGroup.mk z)).val = point L ((z.1 : ℝ), (z.2 : ℝ)) := by rfl

/-- **The sheet number of a torus lattice model is the subgroup index.**

Each fiber of $\mathbb R^2/L\to(\mathbb R/\mathbb Z)^2$ has cardinality $[\mathbb Z^2:L]$ when
the index is finite. For infinite index, both natural-number invariants in this statement are
zero, not the cardinality of an empty fiber.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
See also 40.G, p. 205, for finite sheet number as subgroup index. The winding-coordinate
formula including the infinite-index convention is derived here. -/
public theorem card_fiber (L : AddSubgroup Z) (x : T) :
    Nat.card (projection L ⁻¹' {x}) = L.index := by
  obtain ⟨a, ha⟩ := (downQ L).surjective x
  let e : projection L ⁻¹' {x} := ⟨a, ha⟩
  exact Nat.card_congr (((translations L).fiberEquivAddGroup e).trans (residues L).symm.toEquiv)

private def factor {L M : AddSubgroup Z} (h : L ≤ M) : C(Model L, Model M) :=
  ⟨AddSubgroup.quotientMapOfLE (AddSubgroup.map_mono h),
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (QuotientAddGroup.isQuotientMap_mk _).continuous⟩

private lemma factor_mk {L M : AddSubgroup Z} (h : L ≤ M) (u : V) :
    factor h (point L u) = point M u := rfl
private lemma factor_proj {L M : AddSubgroup Z} (h : L ≤ M) :
    projection M ∘ factor h = projection L := funext fun a ↦ by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
  rfl

private lemma compareRange {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {p : A → X} {q : B → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (a : p ⁻¹' {x}) (b : q ⁻¹' {x}) (F : C(A, B)) (hm : F a = b) (hc : q ∘ F = p) :
    (mapOfEq ⟨p, hp.continuous⟩ a.property).range ≤
      (mapOfEq ⟨q, hq.continuous⟩ b.property).range := by
  obtain ⟨v, rfl⟩ := a
  rw [mapOfEq_rfl]
  exact hq.range_map_le_of_lift (f := ⟨p, hp.continuous⟩) (a₀ := v) (e₀ := b.val) b.property hm hc

-- For connected covers the label is independent of the chosen point over zero.
private lemma lattice_mark [ConnectedSpace F] (hq : IsCoveringMap q)
    (f f' : q ⁻¹' {(0 : T)}) : lattice hq f = lattice hq f' :=
  (model_iff hq f _).mp ((model_iff hq f' _).mpr rfl)

private lemma basedLift {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : A → X} {q : B → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (a : p ⁻¹' {x}) (b : q ⁻¹' {x})
    (le : (mapOfEq ⟨p, hp.continuous⟩ a.property).range ≤
      (mapOfEq ⟨q, hq.continuous⟩ b.property).range) :
    ∃ u : C(A, B), q ∘ u = p := by
  obtain ⟨a, rfl⟩ := a
  rw [mapOfEq_rfl] at le
  obtain ⟨u, _, hu⟩ := (hq.exists_lift_iff_range_map_le (f := ⟨p, hp.continuous⟩)
    (a₀ := a) (e₀ := b.val) b.property).mpr le
  exact ⟨u, hu⟩

private lemma continuousFactor_iff [ConnectedSpace E] [ConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : p ⁻¹' {(0 : T)}) (f : q ⁻¹' {(0 : T)}) :
    (∃ u : C(E, F), q ∘ u = p) ↔ lattice hp e ≤ lattice hq f := by
  have range_le (z : q ⁻¹' {(0 : T)}) : R hp e ≤ R hq z ↔ lattice hp e ≤ lattice hq z := by
    change R hp e ≤ R hq z ↔ (R hp e).map winding.toMonoidHom ≤ (R hq z).map winding.toMonoidHom
    exact (Subgroup.map_le_map_iff_of_injective (f := winding.toMonoidHom) winding.injective).symm
  constructor
  · rintro ⟨u, hu⟩
    let z : q ⁻¹' {(0 : T)} := ⟨u e.val, (congrFun hu e.val).trans e.property⟩
    rw [← lattice_mark hq z f]; exact (range_le z).mp (compareRange hp hq e z u rfl hu)
  · intro h
    have := paths hp
    have := hp.locallyPathConnectedSpace
    exact basedLift hp hq e f ((range_le f).mpr h)

/-- **A connected torus cover maps to another exactly when their winding subgroups nest.**

For two coverings with connected total spaces over the fixed two-torus, a surjective covering map
from the first to the second commuting with projection exists exactly when the first winding
subgroup is contained in the second. No prescribed image of the first mark is required.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
See 40.N, p. 206, and 41.Ax, p. 207, for necessity and sufficiency of marked subgroup inclusion;
41.Fx, p. 209, identifies the orders. The unmarked test in fixed winding coordinates is derived
here. -/
public theorem factor_iff [ConnectedSpace E] [ConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : p ⁻¹' {(0 : T)}) (f : q ⁻¹' {(0 : T)}) :
    (∃ u : E → F, q ∘ u = p ∧ IsCoveringMap u ∧ Surjective u) ↔ lattice hp e ≤ lattice hq f := by
  refine Iff.trans ?_ (continuousFactor_iff hp hq e f)
  constructor
  · rintro ⟨u, hu, hc, _⟩; exact ⟨⟨u, hc.continuous⟩, hu⟩
  · rintro ⟨u, hu⟩
    have hc := hq.of_comp_of_locallyConnectedSpace (hu.symm ▸ hp) u.continuous
    exact ⟨u, hu, hc, hc.surjective⟩

private def plusMap {L M : AddSubgroup Z} (h : L ≤ M) (y : (projection M).ker) :
    C(Model L, Model M) := ⟨fun u ↦ factor h u + y.val, (factor h).continuous.add continuous_const⟩
private lemma plus_proj {L M : AddSubgroup Z} (h : L ≤ M) (y : (projection M).ker) :
    projection M ∘ plusMap h y = projection L := by
  funext x
  change projection M (factor h x + y.val) = _
  rw [map_add, show projection M y.val = 0 from y.property, add_zero]
  exact congrFun (factor_proj h) x
private lemma factor_zero {L M : AddSubgroup Z} (h : L ≤ M) : factor h 0 = 0 := by
  simpa only [map_zero] using factor_mk h 0

/-- **Maps between subordinate torus lattice models are indexed by target residues.**

Suppose $L\subseteq M$ in the integer plane. Continuous maps $\mathbb R^2/L\to\mathbb R^2/M$ over
the identity of the torus correspond bijectively to $\mathbb Z^2/M$: the residue specifies the
image of the zero class. These maps need not preserve that mark.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The parameterization of all maps, not just their existence, is derived here. -/
public def mapsEquiv {L M : AddSubgroup Z} (h : L ≤ M) :
    {f : C(Model L, Model M) // projection M ∘ f = projection L} ≃ Z ⧸ M where
  toFun f := (residues M).symm ⟨f.val 0, (congrFun f.property 0).trans (projection L).map_zero⟩
  invFun z := ⟨plusMap h (residues M z), plus_proj ..⟩
  left_inv f := by
    apply Subtype.ext
    apply DFunLike.ext'
    simp only [AddEquiv.apply_symm_apply]
    exact (covering M).eq_of_comp_eq (plusMap h _).continuous f.val.continuous
      ((plus_proj h _).trans f.property.symm) (0 : Model L) (by
        change factor h 0 + f.val 0 = f.val 0; rw [factor_zero, zero_add])
  right_inv z := by
    apply (residues M).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    change factor h 0 + _ = _
    rw [factor_zero, zero_add]

/-- **A map of torus lattice models translates representatives by its residue.**

For $L\subseteq M$, the map labeled by the coset of $n\in\mathbb Z^2$ takes a real representative
$v$ modulo $L$ to $v+n$ modulo $M$. The sign is positive in both torus coordinates.

Source: Posed as an exercise in O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Exercise 41.10x(5), printed p. 209, for classification up to equivalence and subordination.
The affine formula for each specified factor is derived here. -/
public theorem mapsEquiv_symm_mk {L M : AddSubgroup Z} (h : L ≤ M) (z : Z) (u : V) :
    ((mapsEquiv h).symm (QuotientAddGroup.mk z)).val (point L u) =
      point M (u + ((z.1 : ℝ), (z.2 : ℝ))) := (map_add (point M) ..).symm

end TorusCover
