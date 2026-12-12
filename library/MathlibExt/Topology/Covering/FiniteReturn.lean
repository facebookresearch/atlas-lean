/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.ContinuousMap.Basic

/-! # Orbit charts from finite return neighborhoods

The hypothesis concerns a neighborhood of an individual point, not a pair of compact sets.
The orbit chart is a topological one: it uses no metric, displacement gap, local compactness,
faithfulness or smooth structure. For a Hausdorff space acted on by homeomorphisms with finite
returns at every point, freeness gives a quotient covering by the specified group.
Without freeness, the orbit projection can still be an ordinary covering map.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, Exercise 23, printed p. 81.
-/

noncomputable section

namespace OrbitSlice

open Set Function Topology Filter MulAction
open scoped Pointwise Topology

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

variable (G) in
/-- **A neighborhood with finitely many returning group elements.**

A point $x$ has the finite-return property for a group action if some neighborhood $U$ of $x$
meets $gU$ for only finitely many group elements $g$. The count is of elements, not of distinct
translated sets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 23, printed p. 81, for the local hypothesis used there
to define a properly discontinuous action. -/
@[expose] public def FiniteReturn (x : X) : Prop :=
  ∃ U ∈ 𝓝 x, {g : G | (g • U ∩ U).Nonempty}.Finite

variable (G) in
/-- **An open slice at a point of a group action.**

A slice at $x$ is an open neighborhood $U$ that is invariant under the stabilizer of $x$ and
such that $gy\in U$ with $y\in U$ implies $gx=x$. In particular, elements outside the point
stabilizer cannot identify points inside this neighborhood.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for disjoint translates in the free case. The formulation
with a possibly nontrivial stabilizer is derived here. -/
public structure Slice (x : X) where
  region : SubMulAction (stabilizer G x) X
  isOpen_region : IsOpen (region : Set X)
  mem_region : x ∈ region
  fix_of_return : ∀ {g : G} {y : X}, y ∈ region → g • y ∈ region → g • x = x

variable {x : X}

private lemma finite_stab (h : FiniteReturn G x) : (stabilizer G x : Set G).Finite := by
  obtain ⟨U, hU, hg⟩ := h
  refine hg.subset fun g hg ↦ ?_
  exact ⟨x, ⟨x, mem_of_mem_nhds hU, mem_stabilizer_iff.mp hg⟩, mem_of_mem_nhds hU⟩

/-- **The returning elements of a slice are exactly the point stabilizer.**

For an open slice $U$ at $x$, the translate $gU$ meets $U$ if and only if $g$ fixes $x$.
The stabilizer need not act trivially on $U$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for the free case. The stabilizer criterion is derived here. -/
public theorem Slice.returns_iff (S : Slice G x) (g : G) :
    (g • (S.region : Set X) ∩ S.region).Nonempty ↔ g ∈ stabilizer G x := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hgy⟩; exact S.fix_of_return hy hgy
  · intro h; exact ⟨x, ⟨x, S.mem_region, mem_stabilizer_iff.mp h⟩, S.mem_region⟩

variable [ContinuousConstSMul G X]

private lemma separate [T2Space X] {g : G} (h : g • x ≠ x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g • y ∉ V := by
  obtain ⟨A, B, hA, hB, hx, hgx, hd⟩ := t2_separation h.symm
  refine ⟨A ∩ (g • ·) ⁻¹' B, hA.inter (hB.preimage (continuous_const_smul g)), ⟨hx, hgx⟩, ?_⟩
  intro y hy hgy
  exact hd.le_bot ⟨hgy.1, hy.2⟩

/-- **Finite returns give a basis of invariant slices.**

Let a group act by homeomorphisms on a Hausdorff space. If some neighborhood of $x$ meets only
finitely many of its translates counted by group elements, then every prescribed neighborhood
of $x$ contains an open slice invariant under its stabilizer and disjoint from every translate
by an element outside that stabilizer.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for the covering action conclusion when the action is free.
The invariant slice basis with isotropy is derived here. -/
public theorem exists_slice_subset [T2Space X] (h : FiniteReturn G x) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ S : Slice G x, (S.region : Set X) ⊆ N := by
  classical
  obtain ⟨U, hU, hfin⟩ := h
  let B := {g : G | (g • U ∩ U).Nonempty ∧ g • x ≠ x}
  have : Finite B := (hfin.subset fun g (hg : g ∈ B) ↦ hg.1).to_subtype
  choose V hopen hm hsep using fun g : B ↦ separate g.property.2
  obtain ⟨A, hAU, hA, hxA⟩ := mem_nhds_iff.mp (inter_mem hU hN)
  let W := A ∩ ⋂ g : B, V g
  have hw : IsOpen W := hA.inter (isOpen_iInter_of_finite hopen)
  have hxw : x ∈ W := ⟨hxA, mem_iInter.mpr hm⟩
  have hr (g : G) {y : X} (hy : y ∈ W) (hgy : g • y ∈ W) : g • x = x := by
    by_contra hne
    let b : B := ⟨g, ⟨⟨g • y, ⟨y, (hAU hy.1).1, rfl⟩, (hAU hgy.1).1⟩, hne⟩⟩
    exact hsep b y (mem_iInter.mp hy.2 b) (mem_iInter.mp hgy.2 b)
  let H := stabilizer G x
  have : Finite H := (finite_stab ⟨U, hU, hfin⟩).to_subtype
  let D : SubMulAction H X :=
    { carrier := ⋂ k : H, ((k.val • ·) : X → X) ⁻¹' W
      smul_mem' := fun k y hy ↦ mem_iInter.mpr fun j ↦ by
        change j.val • (k.val • y) ∈ W
        rw [← mul_smul]; exact mem_iInter.mp hy (j * k) }
  have hDW {y : X} (hy : y ∈ D) : y ∈ W := by
    simpa using (mem_iInter.mp hy (1 : H) : (1 : G) • y ∈ W)
  refine ⟨⟨D, isOpen_iInter_of_finite fun k ↦ hw.preimage (continuous_const_smul k.val), ?_,
    fun hy hgy ↦ hr _ (hDW hy) (hDW hgy)⟩, fun y hy ↦ (hAU (hDW hy).1).2⟩
  apply mem_iInter.mpr
  intro k
  change k.val • x ∈ W
  rw [mem_stabilizer_iff.mp k.property]; exact hxw

/-- **Finite returns are equivalent to a slice and finite isotropy.**

For an action by homeomorphisms on a Hausdorff space, a point has a neighborhood with only
finitely many returning group elements if and only if its stabilizer is finite and it admits
an open slice. Finiteness of the stabilizer is a separate requirement.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for finite returns in the free case. The local characterization
with nontrivial isotropy is derived here. -/
public theorem finiteReturn_iff [T2Space X] : FiniteReturn G x ↔
    (stabilizer G x : Set G).Finite ∧ Nonempty (Slice G x) := by
  refine ⟨fun h ↦ ⟨finite_stab h, ⟨(exists_slice_subset h (N := univ) univ_mem).choose⟩⟩, ?_⟩
  rintro ⟨hf, ⟨S⟩⟩
  refine ⟨S.region, S.isOpen_region.mem_nhds S.mem_region, hf.subset ?_⟩
  exact fun g hg ↦ (S.returns_iff g).mp hg

/-- **The image of an open slice is open in the orbit space.**

For an action by homeomorphisms the orbit projection maps an open slice to an open neighborhood
of the orbit of its center.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for the free case. Openness of the slice image with isotropy
is derived here. -/
public theorem Slice.isOpen_image (S : Slice G x) :
    IsOpen ((Quotient.mk (orbitRel G X)) '' (S.region : Set X)) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ S.isOpen_region

/-- **An open orbit neighborhood is the slice modulo the point stabilizer.**

Let a group $G$ act by homeomorphisms, let $U$ be an open slice at $x$, and write $q$ for the
orbit projection. Then $U/G_x$ is homeomorphic to the subspace $q(U)$ of $X/G$. The quotient
inside the slice uses the stabilizer of $x$; this subgroup can act nontrivially on $U$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for the free covering action. The local quotient chart with
nontrivial isotropy is derived here. -/
public def Slice.chart (S : Slice G x) : Quotient (orbitRel (stabilizer G x) S.region) ≃ₜ
    (Quotient.mk (orbitRel G X)) '' (S.region : Set X) := by
  let q := Quotient.mk (orbitRel G X)
  let Z := q '' (S.region : Set X)
  let f : C(S.region, Z) := ⟨Set.imageFactorization q (S.region : Set X),
    (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _⟩
  have hq : IsOpenQuotientMap f :=
    ⟨Set.imageFactorization_surjective, f.continuous,
      (MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp
        S.isOpen_region.isOpenMap_subtype_val).subtype_mk _⟩
  have eq (a b : S.region) : a ∈ orbit (stabilizer G x) b ↔ f a = f b := by
    constructor
    · rintro ⟨g, rfl⟩; apply Subtype.ext; exact Quotient.sound ⟨g.val, rfl⟩
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h : q a.val = q b.val)
      have ha : g • b.val ∈ S.region := by rw [show g • b.val = a.val from hg]; exact a.property
      exact ⟨⟨g, S.fix_of_return b.property ha⟩, Subtype.ext hg⟩
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker f) eq).trans hq.isQuotientMap.homeomorph

/-- **The stabilizer quotient chart on orbit representatives.**

For an action by homeomorphisms and a slice at $x$, the chart maps the stabilizer orbit of
any $y$ in the slice to its full group orbit, viewed in the image of the slice.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, for the free case. The representative normalization in the
presence of isotropy is derived here. -/
@[simp] public theorem Slice.chart_mk (S : Slice G x) (y : S.region) :
    (S.chart (Quotient.mk _ y)).val = Quotient.mk (orbitRel G X) y.val := by exact Eq.refl _

/-- **Finite returns give a covering over the open free locus.**

Suppose a group acts by homeomorphisms on a Hausdorff space and each point has a neighborhood
with finitely many returning elements. The set of points with trivial stabilizer is open, and
the orbit projection is a covering over the image of that set. No covering assertion is made
at a point with nontrivial stabilizer.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, when the whole action is free. The conclusion over just the
free locus is derived here. -/
public theorem free_locus [T2Space X] (h : ∀ x : X, FiniteReturn G x) :
    IsOpen {y : X | stabilizer G y = ⊥} ∧ IsCoveringMapOn (Quotient.mk (orbitRel G X))
      ((Quotient.mk (orbitRel G X)) '' {y : X | stabilizer G y = ⊥}) := by
  constructor
  · rw [isOpen_iff_mem_nhds]; intro y hy
    obtain ⟨S, _⟩ := exists_slice_subset (h y) (N := univ) univ_mem
    refine mem_of_superset (S.isOpen_region.mem_nhds S.mem_region) ?_
    intro z hz; apply le_antisymm _ bot_le; intro g hg
    have hgz : g • z ∈ S.region := (mem_stabilizer_iff.mp hg).symm ▸ hz
    exact (show stabilizer G y = ⊥ from hy) ▸ (show g ∈ stabilizer G y from S.fix_of_return hz hgz)
  · have hq : IsQuotientMap (Quotient.mk (orbitRel G X)) := isQuotientMap_quotient_mk'
    apply hq.isCoveringMapOn_of_smul_disjoint (G := G) (fun {_ _} ↦ Quotient.eq)
    intro y
    obtain ⟨S, _⟩ := exists_slice_subset (h y) (N := univ) univ_mem
    exact ⟨S.region, S.isOpen_region.mem_nhds S.mem_region, fun g hg ↦ (S.returns_iff g).mp hg⟩

/-- **Free finite-return actions on Hausdorff spaces are covering actions.**

Let $G$ act freely by homeomorphisms on a Hausdorff space. If every point has a neighborhood
meeting only finitely many translates counted by elements of $G$, the orbit map is a quotient
covering with acting group $G$. This includes free actions of finite groups.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 23, printed p. 81, using the finite-return-neighborhood definition there. -/
public theorem quotientCovering [T2Space X] [IsCancelSMul G X] (h : ∀ x : X, FiniteReturn G x) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel G X)) G where
  __ := isQuotientMap_quotient_mk'
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint y := by
    obtain ⟨S, _⟩ := exists_slice_subset (h y) (N := univ) univ_mem
    refine ⟨S.region, S.isOpen_region.mem_nhds S.mem_region, fun g hg ↦ ?_⟩
    exact isCancelSMul_iff_eq_one_of_smul_eq.mp ‹_› g y ((S.returns_iff g).mp hg)

end OrbitSlice
