/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Topology.Path
import Mathlib.Algebra.Category.Grp.Limits
import MathlibExt.Topology.Category.TopCat.Subspace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! # Endpoint charges of a relative path -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Set Function
open scoped unitInterval

namespace MarkedHomology

private abbrev Z := AddCommGrpCat.of ℤ

private abbrev H (n : ℕ) := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj Z

private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n

private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

private abbrev δ (Q : TopPair.{0}) := (relativeSingularBoundary AddCommGrpCat Z 0).app Q

variable {X : Type} [TopologicalSpace X] {A : Set X}

private abbrev ends : Set I := {0, 1}

private def start : ends := ⟨0, Or.inl rfl⟩

private def finish : ends := ⟨1, Or.inr rfl⟩

private abbrev pt (Y : TopCat.{0}) (a : Y) := pointHomologyClass Z Y a (1 : ℤ)

private lemma push_pt {Y Y' : TopCat.{0}} (f : Y ⟶ Y') (a : Y) :
    (H 0).map f (pt Y a) = pt Y' (f a) :=
      ConcreteCategory.congr_hom (pointHomologyClass_naturality Z Y Y' f a) 1

private lemma pt_eq (Y : TopCat.{0}) [PathConnectedSpace Y] (a b : Y) : pt Y a = pt Y b := by
  unfold pt pointHomologyClass; rw [Subsingleton.elim (ZerothHomotopy.mk a) (ZerothHomotopy.mk b)]

private lemma interval_contract : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

private lemma interval_class : ∃! u : (R 1).obj (P ends), δ (P ends) u = pt
    (P ends).snd finish - pt (P ends).snd start := by
  have : ContractibleSpace I := interval_contract
  let Q := P ends; let z := pt Q.snd finish - pt Q.snd start
  have : PathConnectedSpace Q.fst := inferInstanceAs (PathConnectedSpace I)
  have zz : (H 0).map Q.map z = 0 := by
    unfold z; rw [map_sub]; exact sub_eq_zero.mpr ((push_pt Q.map finish).trans
      ((pt_eq Q.fst _ _).trans (push_pt Q.map start).symm))
  have : ContractibleSpace Q.fst := interval_contract
  let f := (H 0).map Q.map
  let e := relativeSingularHomologyKernelIsoOfContractibleAmbient AddCommGrpCat Z Q 0
  let E := e ≪≫ AddCommGrpCat.kernelIsoKer f
  have read (v) : (E.hom v).val = δ Q v :=
    ConcreteCategory.congr_hom
      (relativeSingularHomologyKernelIsoOfContractibleAmbient_hom_ι AddCommGrpCat Z Q 0) v
  let w : f.hom.ker := ⟨z, zz⟩
  have spec (v) : δ Q v = z ↔ E.hom v = w := by
    rw [← read]; exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  obtain ⟨u, hu, unique⟩ := (ConcreteCategory.bijective_of_isIso E.hom).existsUnique w
  exact ⟨u, (spec u).mpr hu, fun v hv ↦ unique v ((spec v).mp hv)⟩

private def pathPair {a b : A} (γ : Path a.val b.val) : P ends ⟶ P A := by
  let f := TopCat.ofHom γ.toContinuousMap
  have ok : MapsTo γ ends A := by
    rintro t (rfl | h); · rw [γ.source]; exact a.2
    obtain rfl : t = 1 := h; rw [γ.target]; exact b.2
  exact TopPair.ofHom f (TopCat.subspaceMap f ok) (TopCat.subspaceMap_comp_subspaceIncl f ok)

/-- **The relative first homology class of a path between two marked points.**
Map the unit interval, relative to its two endpoints, into the space relative to its
marked subset along the given path. The path class is the image of the interval class
whose boundary is the final endpoint minus the initial endpoint.

Source: Derived for the finite-mark computations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132. -/
public def connector {a b : A} (γ : Path a.val b.val) :
    (relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) 1).obj
      (TopPair.ofSubset (X := TopCat.of X) A) := (R 1).map (pathPair γ) interval_class.exists.choose

/-- **The boundary of a relative path is its final mark minus its initial mark.**
The boundary homomorphism takes a connector to the difference of its two point classes
in the integral zeroth homology of the marked subset.

Source: Derived for the computations posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132. -/
public theorem connector_boundary {a b : A} (γ : Path a.val b.val) :
    (relativeSingularBoundary AddCommGrpCat (AddCommGrpCat.of ℤ) 0).app
      (TopPair.ofSubset (X := TopCat.of X) A) (connector γ) =
    pointHomologyClass (AddCommGrpCat.of ℤ) (TopCat.of A) b (1 : ℤ) -
      pointHomologyClass (AddCommGrpCat.of ℤ) (TopCat.of A) a (1 : ℤ) := by
  let f := pathPair γ; let u := interval_class.exists.choose
  have nat :=
    ConcreteCategory.congr_hom ((relativeSingularBoundary AddCommGrpCat Z 0).naturality f) u
  change δ (P A) ((R 1).map f u) = _
  have out : δ (P ends) u = _ := interval_class.exists.choose_spec
  refine nat.trans ?_
  change (H 0).map (TopPair.Hom.snd f) (δ (P ends) u) = _
  rw [out, map_sub]; exact congrArg₂ (· - ·)
    ((push_pt (TopPair.Hom.snd f) finish).trans (congrArg (pt (P A).snd) (Subtype.ext γ.target)))
    ((push_pt (TopPair.Hom.snd f) start).trans (congrArg (pt (P A).snd) (Subtype.ext γ.source)))

/-- **Maps of pairs carry a relative path class to the class of its image path.**
If the ambient map sends a path to a given target path and the map on marks sends its
endpoints to the specified target marks, the induced relative homology map sends the
connector to that target connector.

Source: Derived for the path markings in the computations posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132. -/
public theorem connector_map {Y : Type} [TopologicalSpace Y] {B : Set Y}
    (f : TopPair.ofSubset (X := TopCat.of X) A ⟶ TopPair.ofSubset (X := TopCat.of Y) B)
    {a b : A} (γ : Path a.val b.val) {c d : B} (η : Path c.val d.val)
    (h : ∀ t, TopPair.Hom.fst f (γ t) = η t) :
    (relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) 1).map f (connector γ) =
      connector η := by
  have eq : pathPair γ ≫ f = pathPair η := by
    ext
    · apply Subtype.ext
      rename_i t
      exact (ConcreteCategory.congr_hom (TopPair.Hom.w f) ((TopPair.Hom.snd (pathPair γ)) t)).trans
        (h t.val)
    · exact h _
  exact (ConcreteCategory.congr_hom ((R 1).map_comp (pathPair γ) f).symm _).trans
    (congrArg (fun m ↦ (R 1).map m interval_class.exists.choose) eq)

end MarkedHomology
end
