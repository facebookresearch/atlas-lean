/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.EilenbergMacLane.Basic
public import MathlibExt.Topology.Covering.ProductCriterion
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import MathlibExt.Topology.Homotopy.HomotopyGroupPi
import MathlibExt.Topology.Homotopy.HomotopyGroupCovering

/-! # Products of Eilenberg–MacLane spaces and their covers -/

open HomotopyGroup

noncomputable section

namespace MetaMathlibExt.IsEilenbergMaclaneSpace

variable {ι : Type*} {X G : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, Group (G i)]

/-- **Products of Eilenberg–MacLane spaces in a fixed degree.**

For any family of spaces whose only possibly nontrivial homotopy group is in the same
positive degree, the product has that property with the full product of the indicated
groups. Here the assertion is about homotopy groups, including path components in degree
zero; it asserts neither CW type nor existence of a covering space.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for a binary product in
degree one. The generalization uses Proposition 4.2, printed p. 343. -/
public theorem pi (n : ℕ+) (h : ∀ i, IsEilenbergMaclaneSpace (X i) (G i) n) :
    IsEilenbergMaclaneSpace (∀ i, X i) (∀ i, G i) n := by
  classical
  refine ⟨Classical.nonempty_pi.mpr (fun i ↦ (h i).1), ?_⟩
  intro x
  constructor
  · let f := MonoidHom.pi fun i : ι ↦
      mapOfEqMonoidHom (N := Fin n.val) (ContinuousMap.eval i) (x := x) rfl
    have hf : Function.Bijective f := pi_mapOfEq_eval_bijective
    exact ⟨(MulEquiv.ofBijective f hf).trans (MulEquiv.piCongrRight fun i ↦ ((h i).2 (x i)).1.some)⟩
  · intro j hj
    have (i : ι) : Subsingleton (HomotopyGroup (Fin j) (X i) (ContinuousMap.eval i x)) :=
      ((h i).2 _).2 j hj
    exact (pi_mapOfEq_eval_bijective (N := Fin j) (x := x)).injective.subsingleton

private lemma move {A B H K : Type*} [TopologicalSpace A] [TopologicalSpace B] [Group H] [Group K]
    (n : ℕ+) (e : A ≃ₜ B) (f : H ≃* K) (h : IsEilenbergMaclaneSpace A H n) :
    IsEilenbergMaclaneSpace B K n := by
  refine ⟨h.1.map e, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact ⟨⟨(e.homotopyGroupMulEquiv (Fin n.val) x).symm.trans (((h.2 x).1.some).trans f)⟩,
    fun i hi ↦ (e.subsingleton_homotopyGroup_iff (Fin i) x).mp ((h.2 x).2 _ hi)⟩

private lemma binary (n : ℕ+) (X G : Fin 2 → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, Group (G i)]
    (h : ∀ i, IsEilenbergMaclaneSpace (X i) (G i) n) :
    IsEilenbergMaclaneSpace (X 0 × X 1) (G 0 × G 1) n := by
  let e : (∀ i, G i) ≃* G 0 × G 1 := { piFinTwoEquiv G with map_mul' := fun _ _ ↦ rfl }
  exact move n (Homeomorph.piFinTwo X) e (pi n h)

private lemma circleK : IsEilenbergMaclaneSpace (AddCircle (1 : ℝ)) (Multiplicative ℤ) 1 := by
  refine ⟨inferInstance, ?_⟩
  intro x
  refine ⟨⟨pi1MulEquivFundamentalGroup.trans (AddCircle.windingNumberIso x)⟩, ?_⟩
  intro i hi
  cases i with
  | zero =>
    have : Subsingleton (ZerothHomotopy (AddCircle (1 : ℝ))) :=
      (pathConnectedSpace_iff_zerothHomotopy.mp inferInstance).2
    exact pi0EquivZerothHomotopy.injective.subsingleton
  | succ k =>
    let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    exact (e.subsingleton_homotopyGroup_iff (Fin (k + 1)) x).mpr
      (Circle.subsingleton_homotopyGroup_pi _ (by change k + 1 ≠ 1 at hi; omega) _)

universe u v

/-- **The binary product of two Eilenberg–MacLane spaces.**

If the two factors have their homotopy groups concentrated in the same positive degree,
their binary product has homotopy groups concentrated there with group the direct product.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, in degree one. The
positive-degree version follows from Proposition 4.2, printed p. 343. -/
public theorem prod {A B : Type u} {H J : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [Group H] [Group J] (n : ℕ+) (ha : IsEilenbergMaclaneSpace A H n)
    (hb : IsEilenbergMaclaneSpace B J n) : IsEilenbergMaclaneSpace (A × B) (H × J) n := by
  let X : Fin 2 → Type u := ![A, B]
  let G : Fin 2 → Type v := ![H, J]
  let _ (i : Fin 2) : TopologicalSpace (X i) := Fin.cases (inferInstance : TopologicalSpace A)
    (Fin.cases (inferInstance : TopologicalSpace B) (fun j ↦ Fin.elim0 j)) i
  let _ (i : Fin 2) : Group (G i) := Fin.cases (inferInstance : Group H)
    (Fin.cases (inferInstance : Group J) (fun j ↦ Fin.elim0 j)) i
  have hh : ∀ i, IsEilenbergMaclaneSpace (X i) (G i) n :=
    Fin.cases ha (Fin.cases hb (fun j ↦ j.elim0))
  exact binary n X G hh

private lemma connected {A H : Type*} [TopologicalSpace A] [Group H] (n : ℕ+)
    (h : IsEilenbergMaclaneSpace A H n) : PathConnectedSpace A := by
  obtain ⟨x⟩ := h.1
  have : Subsingleton (Pi 0 A x) := (h.2 x).2 0 (Nat.ne_of_lt n.property)
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨.mk x⟩, (pi0EquivZerothHomotopy (x := x)).symm.injective.subsingleton⟩

private lemma groupCrit {A H : Type*} [TopologicalSpace A] [Group H]
    (h : IsEilenbergMaclaneSpace A H 1) :
    SimplyConnectedSpace A ↔ Subsingleton H := by
  let e (x : A) := (pi1MulEquivFundamentalGroup (x := x)).symm.trans ((h.2 x).1.some)
  constructor
  · intro hsc
    exact (e h.1.some).symm.injective.subsingleton
  · intro hs
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨connected _ h, ?_⟩
    intro x p
    have : Subsingleton (FundamentalGroup A x) := (e x).injective.subsingleton
    exact Quotient.exact (congrArg FundamentalGroup.toPath
      (Subsingleton.elim (FundamentalGroup.fromPath (.mk p)) (1 : FundamentalGroup A x)))

/-- **Universal covers of products of aspherical spaces.**

Suppose each factor has the homotopy groups of a $K(G_i, 1)$ and is locally path-connected
and semilocally simply connected. The product has a simply connected cover exactly when
only finitely many of the groups $G_i$ are nontrivial.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for the finite product;
the obstruction for an infinite family is derived from the covering criterion of §1.3,
printed pp. 63–65. -/
public theorem exists_simplyConnected_cover_iff {ι : Type u} {X : ι → Type v} {G : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Group (G i)] [∀ i, LocallyPathConnectedSpace (X i)]
    [∀ i, SemilocallySimplyConnectedSpace (X i)] (h : ∀ i, IsEilenbergMaclaneSpace (X i) (G i) 1) :
    (∃ (E : Type (max u v)) (_ : TopologicalSpace E) (p : E → ∀ i, X i),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Function.Surjective p) ↔
        {i | Nontrivial (G i)}.Finite := by
  have (i : ι) : PathConnectedSpace (X i) := connected _ (h i)
  have he : {i | ¬ SimplyConnectedSpace (X i)} = {i | Nontrivial (G i)} := by
    ext i
    exact (not_congr (groupCrit (h i))).trans not_subsingleton_iff_nontrivial
  rw [Topology.ProductCover.exists_simplyConnected_cover_iff, he]
  exact and_iff_right (fun _ ↦ inferInstance)

/-- **Among products of circles, exactly those indexed by a finite set have universal covers.**

A product of circles admits a surjective cover with simply connected total space if and
only if the index set is finite. In particular the countably infinite product has no such cover.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for finite tori; the
infinite-product nonexistence statement is derived here from §1.3, printed pp. 63–65. -/
public theorem unitTorus_cover_iff (ι : Type u) :
    (∃ (E : Type u) (_ : TopologicalSpace E) (p : E → ι → AddCircle (1 : ℝ)),
      SimplyConnectedSpace E ∧ IsCoveringMap p ∧ Function.Surjective p) ↔ Finite ι := by
  let h := AddCircle.isCoveringMap_coe (1 : ℝ)
  have : SemilocallySimplyConnectedSpace (AddCircle (1 : ℝ)) :=
    Topology.ProductCover.semilocallySimplyConnected_of_localHomeomorph
      h.isLocalHomeomorph QuotientAddGroup.mk_surjective
  have : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    (h.isQuotientMap QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  rw [exists_simplyConnected_cover_iff (G := fun _ : ι ↦ Multiplicative ℤ) (fun _ ↦ circleK)]
  rw [show {i : ι | Nontrivial (Multiplicative ℤ)} = Set.univ from
    Set.eq_univ_of_forall (fun _ ↦ inferInstanceAs (Nontrivial (Multiplicative ℤ)))]
  exact Set.finite_univ_iff

/-- **Homotopy groups of an arbitrary product of circles.**

In the homotopy-group sense, the torus indexed by any set is an Eilenberg–MacLane space
in degree one for the full product of copies of the integers, not the direct sum.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for finite tori; the
arbitrary product is derived using Proposition 4.2, printed p. 343. -/
public theorem unitTorus (ι : Type*) :
    IsEilenbergMaclaneSpace (ι → AddCircle (1 : ℝ)) (ι → Multiplicative ℤ) 1 :=
  pi 1 (fun _ ↦ circleK)

/-- **When the coordinate real projection is a covering map.**

Reduction modulo one in every coordinate of a product of real lines is a covering map
precisely for a finite index set.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.B, Example 1B.5, printed p. 88, for the finite product
of circle covers. The converse for an arbitrary index set is derived here. -/
public theorem unitTorus_projection_iff (ι : Type u) :
    IsCoveringMap (Pi.map fun _ : ι ↦ ((↑) : ℝ → AddCircle (1 : ℝ))) ↔ Finite ι := by
  constructor
  · intro h
    apply (unitTorus_cover_iff ι).mp
    refine ⟨ι → ℝ, inferInstance, _, inferInstance, h, ?_⟩
    exact Function.Surjective.piMap (fun _ ↦ QuotientAddGroup.mk_surjective)
  · intro hf
    exact IsCoveringMap.piMap (fun _ ↦ AddCircle.isCoveringMap_coe (1 : ℝ))

end MetaMathlibExt.IsEilenbergMaclaneSpace
