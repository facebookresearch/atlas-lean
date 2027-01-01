/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Topology.Algebra.Module.LocallyConvex
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

/-! # Which winding subgroups occur for a product of circles?

The index set may be infinite. The fundamental group at zero has one integer winding per
coordinate, with no support condition. In contrast, a subgroup realized by a covering must
contain every vector that vanishes on some fixed finite set of coordinates. This criterion
is also sufficient, and each marked connected cover is the product of a finite-coordinate
cover with the identity on the remaining torus. An index-two subgroup defined by a free
ultrafilter on the natural numbers need not be realized by a covering.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67: subgroup realization on
  semilocally simply connected bases, and classification by the based image subgroup. The
  product-topology criterion, finite-coordinate decomposition and parity example are derived here.
-/

noncomputable section

open Set Function Topology FundamentalGroup CategoryTheory
open scoped unitInterval

namespace TorusDescent

universe u
variable {ι : Type*}

/- Product topology throughout. -/
public abbrev Windings (ι : Type*) := ι → ℤ

/- The simultaneous coordinate loops, with no finite-support requirement. -/
@[expose] public def turns (n : Windings ι) : Path (0 : UnitAddTorus ι) 0 :=
  Path.pi fun i ↦ AddCircle.zsmulLoop 1 0 (n i)

private abbrev coordinate (i : ι) : FundamentalGroup (UnitAddTorus ι) 0 →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (0 : UnitAddCircle)).toMonoidHom.comp (map ⟨_, continuous_apply i⟩ 0)

private def wind : FundamentalGroup (UnitAddTorus ι) 0 ≃* Multiplicative (Windings ι) := by
  let f : FundamentalGroup (UnitAddTorus ι) 0 →* Multiplicative (Windings ι) := {
    toFun γ := .ofAdd fun i ↦ (coordinate i γ).toAdd
    map_one' := funext fun i ↦ congrArg Multiplicative.toAdd (map_one (coordinate i))
    map_mul' γ δ := funext fun i ↦ congrArg Multiplicative.toAdd (map_mul (coordinate i) γ δ) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro γ δ h; apply End.ext
    rw [← Path.Homotopic.pi_proj γ.asHom, ← Path.Homotopic.pi_proj δ.asHom]
    congr 1; funext i
    have eq := congrFun (congrArg Multiplicative.toAdd h) i
    have eq' := (AddCircle.windingNumberIso (0 : UnitAddCircle)).injective
      (show coordinate i γ = coordinate i δ from eq)
    exact congrArg End.asHom eq'
  · intro m; refine ⟨fromPath (.mk (turns m.toAdd)), ?_⟩
    apply Multiplicative.toAdd.injective; funext i
    exact AddCircle.windingNumber_zsmulLoop 0 _

private lemma inverse_turn (n : Windings ι) : wind.symm (.ofAdd n) = fromPath (.mk (turns n)) := by
  apply wind.symm_apply_eq.mpr; symm; apply Multiplicative.toAdd.injective; funext i
  exact AddCircle.windingNumber_zsmulLoop 0 _

/- Embed integral translations in the real product. -/
public abbrev castVector : Windings ι →+ (ι → ℝ) :=
  AddMonoidHom.pi fun i ↦ (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom _ i)

private abbrev modOne : (ι → ℝ) →+ UnitAddTorus ι := AddMonoidHom.pi fun i ↦
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Pi.evalAddMonoidHom _ i)

private lemma mod_cast_zero (n : Windings ι) : modOne (castVector n) = 0 := by
  funext i; apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr; exact ⟨n i, by simp [castVector]⟩

private lemma exists_integer {v : ι → ℝ} (h : modOne v = 0) :
    ∃ n : Windings ι, castVector n = v := by
  have hh i := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun h i)
  choose n hn using hh; exact ⟨n, funext fun i ↦ by simpa using hn i⟩

private lemma cast_injective : Injective (castVector (ι := ι)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun h i)

private lemma quotient_mod : IsQuotientMap (modOne (ι := ι)) := by
  have h : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap fun _ : ι ↦ h).isQuotientMap

/-- **The real product modulo a subgroup of integral translations.**

Let $I$ be any set and $L$ an additive subgroup of $\mathbb Z^I$. The space $\mathbb R^I/L$ is
the orbit space of translation by $L$, with the quotient of the product topology on $\mathbb
R^I$. Its natural map to $(\mathbb R/\mathbb Z)^I$ reduces each coordinate modulo one. Defining
the quotient does not assume that this map is a covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. This explicit translation model is used
here. -/
public abbrev Model (L : AddSubgroup (Windings ι)) := (ι → ℝ) ⧸ L.map castVector

/- The marked point is the class of zero. -/
public abbrev point (L : AddSubgroup (Windings ι)) : (ι → ℝ) →+ Model L := QuotientAddGroup.mk' _
public def projection (L : AddSubgroup (Windings ι)) : Model L →+ UnitAddTorus ι :=
  QuotientAddGroup.lift _ modOne (by rintro _ ⟨n, _, rfl⟩; exact mod_cast_zero n)

public theorem projection_point (L : AddSubgroup (Windings ι)) (v : ι → ℝ) (i : ι) :
    projection L (point L v) i = (v i : UnitAddCircle) := by rfl

private lemma point_zero (L : AddSubgroup (Windings ι)) (n : Windings ι) :
    point L (castVector n) = 0 ↔ n ∈ L := by
  change ((castVector n : ι → ℝ) : Model L) = 0 ↔ n ∈ L
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨m, hm, he⟩ ↦ cast_injective he ▸ hm, fun h ↦ ⟨n, h, rfl⟩⟩


/-- **Fibers of the integral translation quotient are winding coset sets.**

For every additive subgroup $L$ of $\mathbb Z^I$, each fiber of coordinate reduction from
$\mathbb R^I/L$ to $(\mathbb R/\mathbb Z)^I$ bijects with the coset set $\mathbb Z^I/L$.
This is a bijection of sets and does not assume that the projection is an ordinary covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.32, printed p. 61, for the index and sheet count
of a path-connected covering. The coset count for this quotient map, even when it is not a
covering, is derived here. -/
public def fiberLabels (L : AddSubgroup (Windings ι)) (x : UnitAddTorus ι) :
    (projection L) ⁻¹' {x} ≃ (Windings ι) ⧸ L := by
  let g : Windings ι →+ (projection L).ker :=
    ((point L).comp castVector).codRestrict _ (fun n ↦ mod_cast_zero n)
  have hg : Surjective g := by
    rintro ⟨a, ha⟩; obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨n, rfl⟩ := exists_integer (show modOne v = 0 from ha)
    exact ⟨n, rfl⟩
  have hk : g.ker = L := by
    ext n; exact (show g n = 0 ↔ point L (castVector n) = 0 from Subtype.ext_iff).trans
      (point_zero L n)
  have hs : Surjective (projection L) := fun y ↦ by
    obtain ⟨v, hv⟩ := quotient_mod.surjective y; exact ⟨point L v, hv⟩
  exact (AddMonoidHom.fiberEquivKerOfSurjective hs x).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.toEquiv.trans
      (AddSubgroup.quotientEquivOfEq hk))

/- One common finite set of coordinates controls subgroup membership. -/
@[expose] public def FiniteCoordinates (L : AddSubgroup (Windings ι)) : Prop :=
  ∃ F : Finset ι, ∀ n : Windings ι, (∀ i ∈ F, n i = 0) → n ∈ L

private lemma cover_of_tail (L : AddSubgroup (Windings ι)) (hL : FiniteCoordinates L) :
    IsCoveringMap (projection L) := by
  obtain ⟨F, hF⟩ := hL
  let U : Set (ι → ℝ) := (F : Set ι).pi fun _ ↦ Ioo (-1) 1
  have ho : IsOpen U := isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_Ioo
  have hz : (0 : ι → ℝ) ∈ U := fun i _ ↦ by change (-1 : ℝ) < 0 ∧ 0 < 1; norm_num
  have hdisc : DiscreteTopology ((projection L).ker) := by
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    let V := (point L) '' U
    have eq : (Subtype.val : (projection L).ker → Model L) ⁻¹' V = {0} := by
      ext a; constructor
      · rintro ⟨v, hv, he⟩; apply Subtype.ext; change a.val = 0
        have z : modOne v = 0 := (congrArg (projection L) he).trans a.property
        obtain ⟨n, rfl⟩ := exists_integer z; rw [← he]; apply (point_zero L n).mpr
        apply hF; intro i hi; have h := hv i hi
        change (-1 : ℝ) < ↑(n i) ∧ (n i : ℝ) < 1 at h
        have hi' : (-1 : ℤ) < n i ∧ n i < 1 := by exact_mod_cast h
        omega
      · rintro rfl; exact ⟨0, hz, map_zero _⟩
    rw [← eq]; exact (QuotientAddGroup.isOpenMap_coe _ ho).preimage continuous_subtype_val
  have hq : IsQuotientMap (projection L) :=
    (QuotientAddGroup.isQuotientMap_mk (L.map castVector)).of_comp_isQuotientMap quotient_mod
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (isDiscrete_iff_discreteTopology.mpr hdisc)).isCoveringMap

private instance : LocallyPathConnectedSpace UnitAddCircle :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace

variable {E : Type*} [TopologicalSpace E] {p : E → UnitAddTorus ι}

private abbrev imageGroup (hp : IsCoveringMap p) (e : p ⁻¹' {0}) :=
  (mapOfEq ⟨p, hp.continuous⟩ (y := 0) e.property).range

/-- **The winding subgroup at a marked sheet of a product torus.**

For a covering of $T=(\mathbb R/\mathbb Z)^I$ with its product topology, fix a point over the
zero tuple. Take the image of the fundamental group at that sheet and express it in the
coordinate winding group $\mathbb Z^I$. Equivalently, its vectors are those whose simultaneous
coordinate loops lift back to the chosen sheet.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The product winding description is used
here for arbitrary index sets. -/
public def lattice (hp : IsCoveringMap p) (e : p ⁻¹' {0}) : AddSubgroup (Windings ι) :=
  Subgroup.toAddSubgroup ((imageGroup hp e).comap wind.symm.toMonoidHom)

/- Membership tested on the standard representative with simultaneous winding n. -/
public theorem mem_lattice_iff (hp : IsCoveringMap p) (e : p ⁻¹' {0}) (n : Windings ι) :
    n ∈ lattice hp e ↔ hp.monodromy (.mk (turns n)) e = e := by
  change wind.symm (.ofAdd n) ∈ imageGroup hp e ↔ _; rw [inverse_turn]
  exact hp.mem_range_mapOfEq_iff_monodromy_eq e _

/-- **Every torus covering subgroup contains all windings invisible on a finite set.**

Give $T=(\mathbb R/\mathbb Z)^I$ the product topology and choose a sheet over zero of an ordinary
cover. There is a finite set $F\subseteq I$ such that every integral winding vector vanishing on
$F$ lifts closed from that sheet. There is no restriction on the number or sizes of its other
coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The finite-coordinate necessity for a
given cover is derived here. -/
public theorem finite_coordinates (hp : IsCoveringMap p) (e : p ⁻¹' {0}) :
    FiniteCoordinates (lattice hp e) := by
  obtain ⟨_, U, hzero, hU, _, H, hH⟩ := hp 0
  obtain ⟨F, V, hV, hsub⟩ := isOpen_pi_iff.mp hU 0 hzero
  refine ⟨F, fun n hn ↦ (mem_lattice_iff hp e n).mpr ?_⟩
  let c := turns n
  have hc (t : I) : c t ∈ U := hsub fun i hi ↦ by
    change AddCircle.zsmulLoop 1 0 (n i) t ∈ V i
    simpa [AddCircle.zsmulLoop, hn i hi] using (hV i hi).2
  let z : p ⁻¹' U := ⟨e.val, by change p e.val ∈ U; rw [show p e.val = 0 from e.2]; exact hzero⟩
  let i := (H z).2
  let l : C(I, E) := ⟨fun t ↦ (H.symm (⟨c t, hc t⟩, i)).val, by fun_prop⟩
  have he : p ∘ l = c := funext fun t ↦ by
    change p (H.symm (⟨c t, hc t⟩, i)).val = c t; rw [← hH, H.apply_symm_apply]
  have hz (t : I) (hh : c t = 0) : l t = e.val := by
    have h₁ : (⟨c t, hc t⟩, i) = H z :=
      Prod.ext (Subtype.ext (hh.trans ((hH z).trans e.property).symm)) rfl
    exact congrArg (fun y : p ⁻¹' U ↦ y.val) ((congrArg H.symm h₁).trans (H.symm_apply_apply z))
  exact Subtype.ext ((hp.monodromy_eq_apply_one (Γ := l) he (hz 0 c.source)).trans (hz 1 c.target))

private abbrev origin (L : AddSubgroup (Windings ι)) : projection L ⁻¹' {0} :=
  ⟨0, (projection L).map_zero⟩

private def ray (n : Windings ι) : C(I, ι → ℝ) :=
  ⟨fun t i ↦ n i • (t : ℝ), continuous_pi fun _ ↦ by fun_prop⟩
private lemma ray_zero (n : Windings ι) : ray n 0 = 0 := funext fun _ ↦ by simp [ray]
private lemma ray_one (n : Windings ι) : ray n 1 = castVector n :=
  funext fun _ ↦ by simp [ray, castVector, zsmul_eq_mul]
private lemma ray_turns (n : Windings ι) (t : I) : modOne (ray n t) = turns n t := by
  funext i; change (↑(n i • (t : ℝ)) : UnitAddCircle) = _
  simp [turns, Path.pi, AddCircle.zsmulLoop]

/-- **Lifting simultaneous turns to an integral translation quotient.**

Let $L\leq\mathbb Z^I$ and suppose coordinate reduction from $\mathbb R^I/L$ to the product torus
is a covering. For $n\in\mathbb Z^I$ traverse the loop with coordinates $t\mapsto tn_i\bmod 1$.
Its lift from the zero class ends at the translation class of $n$, with the positive winding
convention.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The endpoint computation in this model is
derived here. -/
public theorem model_endpoint (L : AddSubgroup (Windings ι)) (h : IsCoveringMap (projection L))
    (n : Windings ι) : (h.monodromy (.mk (turns n)) ⟨0, (projection L).map_zero⟩).val =
      point L (castVector n) := by
  let path : C(I, Model L) := ⟨point L ∘ ray n, continuous_quotient_mk'.comp (ray n).continuous⟩
  have hs : path 0 = (origin L).val := (congrArg (point L) (ray_zero n)).trans (point L).map_zero
  have he : projection L ∘ path = turns n := funext (ray_turns n)
  exact (h.monodromy_eq_apply_one (Γ := path) he hs).trans (congrArg (point L) (ray_one n))

public theorem model_lattice (L : AddSubgroup (Windings ι)) (h : IsCoveringMap (projection L)) :
    lattice h ⟨0, (projection L).map_zero⟩ = L := by
  ext n; rw [mem_lattice_iff, Subtype.ext_iff, model_endpoint]; exact point_zero L n

/-- **When a real-product quotient covers the product torus.**

Give $\mathbb R^I$ and $T=(\mathbb R/\mathbb Z)^I$ their product topologies. For $L\leq\mathbb
Z^I$, coordinate reduction $\mathbb R^I/L\to T$ is an ordinary covering exactly when some finite
$F\subseteq I$ has the following property: every integer vector zero on $F$ belongs to $L$. The
coordinates outside $F$ need not be finitely supported.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The covering test for this concrete
quotient is derived here. -/
public theorem model_covering_iff (L : AddSubgroup (Windings ι)) :
    IsCoveringMap (projection L) ↔ FiniteCoordinates L := by
  refine ⟨fun h ↦ ?_, cover_of_tail L⟩
  rw [← model_lattice L h]; exact finite_coordinates h _

private lemma model_pc (L : AddSubgroup (Windings ι)) : PathConnectedSpace (Model L) :=
  (QuotientAddGroup.mk_surjective (s := L.map castVector)).pathConnectedSpace
    continuous_quotient_mk'

private lemma range_eq_iff {Y : Type*} [TopologicalSpace Y] {q : Y → UnitAddTorus ι}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : p ⁻¹' {0}) (b : q ⁻¹' {0}) :
    imageGroup hp e = imageGroup hq b ↔ lattice hp e = lattice hq b := by
  constructor
  · intro eq; change Subgroup.toAddSubgroup ((imageGroup hp e).comap _) = _; rw [eq]; rfl
  · intro eq; ext γ; have h := SetLike.ext_iff.mp eq (wind γ).toAdd
    change wind.symm (wind γ) ∈ imageGroup hp e ↔ wind.symm (wind γ) ∈ imageGroup hq b at h
    simpa only [MulEquiv.symm_apply_apply] using h

/-- **Marked connected torus covers are recognized by their integral winding subgroups.**

Let $p:E\to T$ be a path-connected cover of the product torus $T=(\mathbb R/\mathbb Z)^I$ and
mark a point over zero. Suppose $L\leq\mathbb Z^I$ contains all sequences vanishing on a fixed
finite set. A homeomorphism from $E$ to $\mathbb R^I/L$ over the fixed base taking the mark to
zero exists exactly when the marked winding subgroup is $L$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. Proposition 1.37 supplies the
equal-subgroup criterion; the model with these coordinates is derived here. -/
public theorem based_model_iff [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' {0})
    (L : AddSubgroup (Windings ι)) (hL : FiniteCoordinates L) :
    (∃ h : E ≃ₜ Model L, h e.val = 0 ∧ projection L ∘ h = p) ↔ lattice hp e = L := by
  let h := cover_of_tail L hL
  have := model_pc L
  exact (hp.exists_based_homeomorph_iff_range_eq h e (origin L)).trans
    ((range_eq_iff hp h e (origin L)).trans
      ⟨fun eq ↦ eq.trans (model_lattice L h), fun eq ↦ eq.trans (model_lattice L h).symm⟩)

/- Restriction of a winding sequence to a finite set of indices. -/
public abbrev restrictVector (F : Finset ι) : Windings ι →+ Windings F :=
  AddMonoidHom.pi fun i ↦ Pi.evalAddMonoidHom _ i.val

private lemma all_finite [Finite ι] (L : AddSubgroup (Windings ι)) : FiniteCoordinates L := by
  classical
  let := Fintype.ofFinite ι; refine ⟨Finset.univ, fun n hn ↦ ?_⟩
  simpa only [show n = 0 from funext fun i ↦ hn i (Finset.mem_univ _)] using L.zero_mem

/-- **A subgroup containing a full tail is a finite-coordinate preimage.**

For $L\leq\mathbb Z^I$, containing every vector that vanishes on a fixed finite set is equivalent
to being the full inverse image, under restriction to some finite $F\subseteq I$, of a subgroup
of $\mathbb Z^F$. Conditions on $F$ may couple its coordinates.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. This reformulation of the subgroup
condition is derived here. -/
public theorem finiteCoordinates_iff (L : AddSubgroup (Windings ι)) :
    FiniteCoordinates L ↔ ∃ (F : Finset ι) (K : AddSubgroup (Windings F)),
      L = K.comap (restrictVector F) := by
  constructor
  · rintro ⟨F, hF⟩; refine ⟨F, L.map (restrictVector F), le_antisymm (fun n hn ↦ ⟨n, hn, rfl⟩) ?_⟩
    rintro n ⟨m, hm, he⟩
    have hnm : n - m ∈ L := hF _ fun i hi ↦ sub_eq_zero.mpr ((congrFun he ⟨i, hi⟩).symm)
    simpa only [sub_add_cancel] using L.add_mem hnm hm
  · rintro ⟨F, K, rfl⟩; refine ⟨F, fun n hn ↦ ?_⟩; change restrictVector F n ∈ K
    rw [show restrictVector F n = 0 from funext fun i ↦ hn i i.property]; exact K.zero_mem

/- A path-connected marked cover realizing the specified winding subgroup. -/
@[expose] public def Realized {ι : Type u} (L : AddSubgroup (Windings ι)) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : PathConnectedSpace Y) (q : Y → UnitAddTorus ι)
    (h : IsCoveringMap q) (e : q ⁻¹' {0}), lattice h e = L

/-- **Exactly the finite-coordinate winding subgroups arise from covers of a product torus.**

Let $I$ be any set and give $T=(\mathbb R/\mathbb Z)^I$ the product topology. A subgroup
$L\leq\mathbb Z^I$ occurs as the winding image of a path-connected ordinary cover, marked over
zero, if and only if there is a finite $F\subseteq I$ such that $L$ contains every sequence zero
on $F$. The index of $L$ need not be finite.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The classification for arbitrary products
is derived here; the semilocal hypothesis of Proposition 1.36 is not imposed. -/
public theorem realized_iff {ι : Type u} (L : AddSubgroup (Windings ι)) :
    Realized L ↔ FiniteCoordinates L := by
  constructor
  · rintro ⟨Y, _, _, q, h, e, rfl⟩; exact finite_coordinates h e
  · intro h
    exact ⟨Model L, inferInstance, model_pc L, projection L, cover_of_tail L h, origin L,
      model_lattice L _⟩

private noncomputable def splitT (F : Finset ι) :
    UnitAddTorus ι ≃ₜ UnitAddTorus F × UnitAddTorus {i : ι // i ∉ F} := by
  classical
  exact Homeomorph.piEquivPiSubtypeProd (· ∈ F) (fun _ ↦ UnitAddCircle)

/- Reassemble a finite-coordinate quotient cover and the unchanged complementary coordinates. -/
public def splitProjection (F : Finset ι) (K : AddSubgroup (Windings F)) :
    Model K × UnitAddTorus {i : ι // i ∉ F} → UnitAddTorus ι :=
  (splitT F).symm ∘ Prod.map (projection K) id

open scoped Classical in
public theorem split_apply (F : Finset ι) (K : AddSubgroup (Windings F))
    (z : Model K × UnitAddTorus {i : ι // i ∉ F}) (i : ι) :
    splitProjection F K z i = if h : i ∈ F then projection K z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩ := by
  classical
  rfl

public theorem split_covering (F : Finset ι) (K : AddSubgroup (Windings F)) :
    IsCoveringMap (splitProjection F K) :=
  ((cover_of_tail K (all_finite K)).prodMap
    (Homeomorph.refl (UnitAddTorus {i : ι // i ∉ F})).isCoveringMap).homeomorph_comp (splitT F).symm

private lemma split_zero (F : Finset ι) (K : AddSubgroup (Windings F)) :
    splitProjection F K 0 = 0 := by
  apply (splitT F).injective; change splitT F ((splitT F).symm _) = _
  rw [Homeomorph.apply_symm_apply]; exact Prod.ext (projection K).map_zero rfl

private lemma split_lattice (F : Finset ι) (K : AddSubgroup (Windings F)) :
    lattice (split_covering F K) ⟨0, split_zero F K⟩ = K.comap (restrictVector F) := by
  ext n; rw [mem_lattice_iff]
  let m := restrictVector F n
  let f : C(I, Model K × UnitAddTorus {i : ι // i ∉ F}) :=
    ⟨fun t ↦ (point K (ray m t), fun i ↦ turns n t i.val), by
      apply Continuous.prodMk
      · exact continuous_quotient_mk'.comp (ray m).continuous
      · exact continuous_pi fun i ↦ (continuous_apply i.val).comp (turns n).continuous⟩
  have h₀ : f 0 = 0 := Prod.ext ((congrArg (point K) (ray_zero m)).trans (point K).map_zero)
    (funext fun i ↦ congrFun (turns n).source i.val)
  have he : splitProjection F K ∘ f = turns n := by
    funext t; apply (splitT F).injective; change splitT F ((splitT F).symm _) = _
    rw [Homeomorph.apply_symm_apply]; refine Prod.ext ?_ rfl
    exact ray_turns m t
  have h₁ : f 1 = (point K (castVector m), 0) := Prod.ext (congrArg (point K) (ray_one m))
    (funext fun i ↦ congrFun (turns n).target i.val)
  rw [Subtype.ext_iff, (split_covering F K).monodromy_eq_apply_one (Γ := f) he h₀, h₁]
  change (_, (0 : UnitAddTorus {i : ι // i ∉ F})) = (0, 0) ↔ _
  simp only [Prod.mk.injEq, and_true]; exact point_zero K m

/-- **Every connected cover of a product torus descends to finitely many coordinates.**

Let $T=(\mathbb R/\mathbb Z)^I$ have the product topology and mark a point over zero in a
path-connected covering $E\to T$. For some finite $F\subseteq I$ and some $K\leq\mathbb Z^F$,
there is a marked homeomorphism over $T$ from $E$ to $(\mathbb R^F/K)\times(\mathbb R/\mathbb
Z)^{I\setminus F}$. The covering reduces the first factor coordinatewise modulo one and is the
identity on the second factor.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The finite-coordinate product
decomposition is derived here. -/
public theorem finite_factor [PathConnectedSpace E] (hp : IsCoveringMap p) (e : p ⁻¹' {0}) :
    ∃ (F : Finset ι) (K : AddSubgroup (Windings F))
      (H : E ≃ₜ Model K × UnitAddTorus {i : ι // i ∉ F}),
      H e.val = 0 ∧ splitProjection F K ∘ H = p := by
  obtain ⟨F, K, hK⟩ := (finiteCoordinates_iff _).mp (finite_coordinates hp e)
  have := model_pc K
  let b : splitProjection F K ⁻¹' {0} := ⟨0, split_zero F K⟩
  refine ⟨F, K, (hp.exists_based_homeomorph_iff_range_eq (split_covering F K) e b).mpr ?_⟩
  exact (range_eq_iff hp (split_covering F K) e b).mpr (hK.trans (split_lattice F K).symm)

open Filter

open scoped Classical in
private def parity (n : Windings ℕ) : ZMod 2 :=
  if ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = 0 then 0 else 1

private lemma eventually_parity (n : Windings ℕ) :
    ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = parity n := by
  classical
  unfold parity; split_ifs with h
  · exact h
  · have hd : ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = 0 ∨ (n i : ZMod 2) = 1 :=
      Eventually.of_forall fun i ↦ (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
    exact (Ultrafilter.eventually_or.mp hd).resolve_left h

private lemma parity_eq {n : Windings ℕ} {z : ZMod 2}
    (hz : ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = z) : parity n = z := by
  obtain ⟨i, h, h'⟩ := ((eventually_parity n).and hz).exists; exact h.symm.trans h'

private def parityHom : Windings ℕ →+ ZMod 2 where
  toFun := parity
  map_zero' := parity_eq (Eventually.of_forall fun _ ↦ Int.cast_zero)
  map_add' a b := parity_eq (by
    filter_upwards [eventually_parity a, eventually_parity b] with i ha hb
    change ((a i + b i : ℤ) : ZMod 2) = _; rw [Int.cast_add, ha, hb])

/-- **Evenness along a free ultrafilter defines an integer-sequence subgroup.**

Fix a free ultrafilter extending the cofinite filter on $\mathbb N$. The parity subgroup of
$\mathbb Z^{\mathbb N}$ consists of sequences whose set of even entries belongs to that
ultrafilter. This is not a requirement of eventual evenness in the usual cofinite sense.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. This subgroup is constructed here to test
realization on the countable torus. -/
public def paritySubgroup : AddSubgroup (Windings ℕ) := parityHom.ker

public theorem mem_parity_iff (n : Windings ℕ) :
    n ∈ paritySubgroup ↔ ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = 0 := by
  classical
  change parity n = 0 ↔ _; unfold parity; split_ifs <;> simp_all

private lemma parity_index : paritySubgroup.index = 2 := by
  have hf : Surjective parityHom := by
    intro z; refine ⟨fun _ ↦ (z.val : ℤ), parity_eq (n := fun _ ↦ (z.val : ℤ)) ?_⟩
    exact Eventually.of_forall (fun _ ↦ by simp)
  rw [show paritySubgroup = parityHom.ker from rfl, AddSubgroup.index_ker,
    parityHom.range_eq_top.mpr hf,
    Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (ZMod 2)) ≃+ ZMod 2).toEquiv,
    Nat.card_zmod]

/-- **An index-two winding subgroup not realized by a cover of the countable torus.**

In $\mathbb Z^{\mathbb N}$ take the sequences even on a set belonging to a fixed free
ultrafilter. This subgroup has index two, but no path-connected ordinary covering of the
countable product of circles, marked over zero, has it as its winding subgroup. The circles carry
the product topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Propositions 1.36–1.37, printed pp. 66–67, for the classical
subgroup realization and marked isomorphism background. The ultrafilter counterexample is derived
here, not stated by the cited propositions. -/
public theorem parity_obstruction : paritySubgroup.index = 2 ∧ ¬ Realized paritySubgroup := by
  refine ⟨parity_index, fun h ↦ ?_⟩
  obtain ⟨F, hF⟩ := (realized_iff _).mp h
  let n (i : ℕ) : ℤ := if i ∈ F then 0 else 1
  have hm := hF n fun i hi ↦ by simp [n, hi]
  have he : ∀ᶠ i in hyperfilter ℕ, (n i : ZMod 2) = 1 := by
    filter_upwards [F.finite_toSet.compl_mem_hyperfilter] with i hi
    change i ∉ F at hi; simp [n, hi]
  exact one_ne_zero ((parity_eq he).symm.trans (show parity n = 0 from hm))

end TorusDescent
