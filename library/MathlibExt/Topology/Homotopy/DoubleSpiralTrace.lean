/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.DoubleSpiralComponents
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
public import Mathlib.LinearAlgebra.Trace
import MathlibExt.AlgebraicTopology.SingularHomology.PathComponents
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Integral Lefschetz number of the double-limit spiral

The private identification of the complex circle with the round one-sphere uses the
orthonormal-coordinate comparison also used in `AxisTorusCoordinates.lean` (ATLAS #49212).
-/
noncomputable section
open Set Metric Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology AddCommGrpCat
open ZeroObject

namespace LimitSpiral

private abbrev Y := TopCat.of locus

private abbrev Z := of ℤ

private abbrev H (k : ℕ) := singularHomologyℤFunctor k

private def labels := components.choose

private theorem lineLabel (u : ℝ) : labels (ZerothHomotopy.mk (thread u)) = none :=
  components.choose_spec.1 u

private theorem rimLabel (b : Bool) (c : Circle) : labels (.mk (rim b c)) = some b :=
  components.choose_spec.2.1 b c

private abbrev C (i : Option Bool) := TopCat.pathComponentSubspace Y (labels.symm i)

private abbrev S (i : Option Bool) : Set locus := {z | ZerothHomotopy.mk z = labels.symm i}

private lemma line_set : S none = range thread := by
  ext z; change ZerothHomotopy.mk z = labels.symm none ↔ _
  rw [← labels.apply_eq_iff_eq, labels.apply_symm_apply]; constructor
  · intro h; rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
    · exact mem_range_self _
    · rw [rimLabel] at h; contradiction
  · rintro ⟨u, rfl⟩; exact lineLabel u

private lemma rim_set (b : Bool) : S (some b) = range (rim b) := by
  ext z; change ZerothHomotopy.mk z = labels.symm (some b) ↔ _
  rw [← labels.apply_eq_iff_eq, labels.apply_symm_apply]; constructor
  · intro h; rcases cases_point z with ⟨u, rfl⟩ | ⟨d, c, rfl⟩
    · rw [lineLabel] at h; contradiction
    · rw [rimLabel] at h; rw [Option.some.inj h]; exact mem_range_self _
  · rintro ⟨c, rfl⟩; exact rimLabel b c

private def lineHomeo : C none ≃ₜ ℝ :=
  (Homeomorph.setCongr line_set).trans components.choose_spec.2.2.2.some.symm

private def circleHomeo (b : Bool) : C (some b) ≃ₜ Circle :=
  (Homeomorph.setCongr (rim_set b)).trans (components.choose_spec.2.2.1 b).some.symm

private def round : Circle ≃ₜ TopCat.sphere.{0} 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype (fun z ↦ by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ L z ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map])
  exact e.trans Homeomorph.ulift.symm

private def circleValue (k : ℕ) (b : Bool) : (H k).obj (C (some b)) ≅
    (if k = 0 ∨ k = 1 then Z else 0) :=
  (H k).mapIso (TopCat.isoOfHomeo ((circleHomeo b).trans round)) ≪≫
    singularHomologySphereIntegralIso 1 k ≪≫ eqToIso (by simp)

private def pieces (k : ℕ) : (H k).obj Y ≃+ ∀ i : Option Bool, (H k).obj (C i) := by
  classical
  let e := (singularHomologyPathComponentsIso Y Z k).symm
  let r : (∐ fun c : ZerothHomotopy Y ↦ (H k).obj (TopCat.pathComponentSubspace Y c)) ≅
      ∐ fun i : Option Bool ↦ (H k).obj (C i) :=
    Sigma.whiskerEquiv labels (fun c ↦ eqToIso (congrArg (fun j ↦ (H k).obj
      (TopCat.pathComponentSubspace Y j)) (labels.symm_apply_apply c)))
  let F := fun i : Option Bool ↦ (H k).obj (C i)
  let split := e ≪≫ r ≪≫ (biproduct.isoCoproduct F).symm ≪≫ AddCommGrpCat.biproductIsoPi F
  exact split.addCommGroupIsoToAddEquiv

private lemma lineZero (n : ℕ) (hn : n ≠ 0) : IsZero ((H n).obj (C none)) := by
  have : ContractibleSpace (C none) := lineHomeo.contractibleSpace
  exact isZero_singularHomologyℤ_of_contractible n hn (C none)

private def zeroth : (H 0).obj Y ≃+ (Option Bool → ℤ) :=
  (pieces 0).trans (AddEquiv.piCongrRight fun i ↦ (asIso
    ((C i).singularHomology₀ε Z)).addCommGroupIsoToAddEquiv)

private def first : (H 1).obj Y ≃+ (Bool → ℤ) := by
  let D (i : Option Bool) := ((H 1).obj (C i) : Type)
  have : Subsingleton (D none) := AddCommGrpCat.subsingleton_of_isZero (lineZero 1 one_ne_zero)
  letI := uniqueOfSubsingleton (0 : D none)
  let q := (LinearEquiv.piOptionEquivProd ℤ (M := D)).toAddEquiv
  exact (pieces 1).trans (q.trans (AddEquiv.uniqueProd.trans (AddEquiv.piCongrRight fun b ↦
    (circleValue 1 b ≪≫ eqToIso (ite_eq_left (Or.inr rfl))).addCommGroupIsoToAddEquiv)))

private lemma high (n : ℕ) (hn : 2 ≤ n) : IsZero ((H n).obj Y) := by
  have hz (i : Option Bool) : IsZero ((H n).obj (C i)) := by
    cases i with
    | none => exact lineZero n (by omega)
    | some b => exact (isZero_zero _).of_iso (circleValue n b ≪≫ eqToIso (ite_eq_right (by omega)))
  have (i : Option Bool) : Subsingleton ((H n).obj (C i)) :=
    AddCommGrpCat.subsingleton_of_isZero (hz i)
  have := (pieces n).toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **Integral singular homology of the compact double-limit spiral.**
The degree-zero group is free on three generators, the degree-one group is free on two,
and all higher groups vanish. These are ordinary integral singular homology groups of
the planar subspace, not homology of a replacement by a finite complex.

Source: Follows the component calculation in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified), §2.C,
and the splitting over path components in Proposition 2.6; the results are derived here. -/
public theorem groups : Nonempty (singularHomologyℤ 0 (TopCat.of locus) ≃+ (Option Bool → ℤ)) ∧
    Nonempty (singularHomologyℤ 1 (TopCat.of locus) ≃+ (Bool → ℤ)) ∧
    ∀ k ≥ 2, IsZero (singularHomologyℤ k (TopCat.of locus)) := ⟨⟨zeroth⟩, ⟨first⟩, high⟩

private def induced (t : ℝ) (k : ℕ) :=
  ((H k).map (TopCat.ofHom (shift t : C(locus, locus)))).hom.toIntLinearMap

private lemma act (t : ℝ) (k : ℕ) : induced t k = LinearMap.id := by
  let f : Y ⟶ Y := TopCat.ofHom (shift t : C(locus, locus))
  let h : TopCat.Homotopy (𝟙 Y) f := (shift_homotopic t).some
  have eq : (H k).map f = 𝟙 _ :=
    (singularHomology_map_eq_of_homotopy AddCommGrpCat h Z k).symm.trans ((H k).map_id Y)
  apply LinearMap.ext; intro x; exact ConcreteCategory.congr_hom eq x

private lemma trace (t : ℝ) (n : ℕ) : LinearMap.trace ℤ _
    (induced t n) = if n = 0 then 3 else if n = 1 then 2 else 0 := by
  rw [act]; cases n with
  | zero =>
    let e : (H 0).obj Y ≃ₗ[ℤ] (Option Bool → ℤ) := zeroth.toIntLinearEquiv
    rw [← LinearMap.trace_conj' (LinearMap.id : Module.End ℤ _) e, e.conj_id, LinearMap.trace_id]
    norm_num
  | succ n => cases n with
    | zero =>
      let e : (H 1).obj Y ≃ₗ[ℤ] (Bool → ℤ) := first.toIntLinearEquiv
      rw [← LinearMap.trace_conj'
        (LinearMap.id : Module.End ℤ _) e, e.conj_id, LinearMap.trace_id]; norm_num
    | succ k =>
      have := AddCommGrpCat.subsingleton_of_isZero (high (k + 2) (by omega))
      rw [Subsingleton.elim (LinearMap.id : Module.End ℤ ((H (k + 2)).obj Y)) 0, map_zero]; simp

/-- **A fixed-point-free homeomorphism with Lefschetz number one.**
The planar union of the circles of radius one and three with the spiral
$(2+\tanh u)e^{iu}$ is compact. Its three path components are the two circles and
the spiral, homeomorphic to a line. Translation by one along the spiral and rotation
by one radian on both circles define a self-homeomorphism homotopic to the identity,
without fixed points. Its integral singular-homology traces are three in degree zero,
two in degree one and zero thereafter; their alternating sum is one.

Source: Follows the example after Theorem 2C.3 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified), §2.C; the results are derived here.
The displayed coordinates specify a realization of that example. -/
public theorem lefschetz_one :
    let F := TopCat.ofHom (shift 1 : C(locus, locus))
    let tr := fun n ↦ LinearMap.trace ℤ _ (((singularHomologyℤFunctor n).map F).hom.toIntLinearMap)
    IsCompact locus ∧
    (∃ labels : ZerothHomotopy locus ≃ Option Bool,
      (∀ u, labels (.mk (thread u)) = none) ∧ (∀ b c, labels (.mk (rim b c)) = some b) ∧
      (∀ b, Nonempty (Circle ≃ₜ (range (rim b)))) ∧ Nonempty (ℝ ≃ₜ (range thread))) ∧
    (∀ u, shift 1 (thread u) = thread (u + 1)) ∧
    (∀ b c, shift 1 (rim b c) = rim b (Circle.exp 1 * c)) ∧
    (ContinuousMap.id locus).Homotopic (shift 1 : C(locus, locus)) ∧
    (∀ n, tr n = if n = 0 then 3 else if n = 1 then 2 else 0) ∧
      (∑ᶠ n : ℕ, (-1 : ℤ)^n * tr n) = 1 ∧ ∀ z, shift 1 z ≠ z := by
  intro F tr
  refine ⟨compact, components, shift_thread 1, shift_rim 1, shift_homotopic 1,
    trace 1, ?_, no_fixed⟩
  have off (n : ℕ) (h : n ∉ ({0, 1} : Finset ℕ)) : (-1 : ℤ)^n * tr n = 0 := by
    have hn : n ≠ 0 ∧ n ≠ 1 := by simpa using h
    change _ * LinearMap.trace ℤ _ (induced 1 n) = _
    rw [trace, ite_eq_right hn.1, ite_eq_right hn.2, mul_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ))
    (fun n h ↦ by by_contra hn; exact h (off n hn))]; change (∑ n ∈ ({0, 1} : Finset ℕ),
    (-1 : ℤ)^n * LinearMap.trace ℤ _ (induced 1 n)) = _
  simp [trace]

end LimitSpiral
end
