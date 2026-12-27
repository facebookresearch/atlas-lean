/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiscreteMarkSplitting
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic

/-! # Spheres and tori relative to a finite set of points

The private circle chart and absolute torus coordinates adapt `AxisTorusCoordinates.lean`
(ATLAS #49212) using the sphere-product splitting on main.
-/
noncomputable section
open Metric CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicTopology AddCommGrpCat

namespace MarkedHomology

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local notation "𝕋" => UnitAddCircle × UnitAddCircle

private abbrev Z := of ℤ

private abbrev F (n : ℕ) := singularHomologyℤFunctor n

private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n

private def circle : UnitAddCircle ≃ₜ TopCat.sphere.{0} 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype (fun x ↦ by
      change x ∈ Metric.sphere (0 : ℂ) 1 ↔ L x ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map])
  let toCircle := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  exact (toCircle.trans e).trans Homeomorph.ulift.symm

private def circleValue (k : ℕ) : (F k).obj (TopCat.of UnitAddCircle) ≅
    (if k = 0 ∨ k = 1 then Z else 0) :=
  (F k).mapIso (TopCat.isoOfHomeo circle) ≪≫ singularHomologySphereIntegralIso 1 k ≪≫ eqToIso
    (by simp)

private def sphereValue (k : ℕ) : (F k).obj (TopCat.of S) ≅ (if k = 0 ∨ k = 2 then Z else 0) :=
  (F k).mapIso (TopCat.isoOfHomeo Homeomorph.ulift.symm) ≪≫
    singularHomologySphereIntegralIso 2 k ≪≫ eqToIso (by simp)

private def torusSplit (k : ℕ) : (F (1 + k)).obj (TopCat.of 𝕋) ≅
    (F (1 + k)).obj (TopCat.of UnitAddCircle) ⊞ (F k).obj (TopCat.of UnitAddCircle) :=
  (F _).mapIso (TopCat.isoOfHomeo ((Homeomorph.refl UnitAddCircle).prodCongr circle)) ≪≫
    (SphereProduct.singularSplitting Z 1 k).app (TopCat.of UnitAddCircle)

private def torusOne : (F 1).obj (TopCat.of 𝕋) ≅ of (ℤ × ℤ) :=
  torusSplit 0 ≪≫ biprod.mapIso (circleValue 1 ≪≫ eqToIso (ite_eq_left (Or.inr rfl)))
    (circleValue 0 ≪≫ eqToIso (ite_eq_left (Or.inl rfl))) ≪≫ AddCommGrpCat.biprodIsoProd _ _

private def torusHigh (k : ℕ) : (F (k + 2)).obj (TopCat.of 𝕋) ≅ (if k = 0 then Z else 0) := by
  let e : (F (k + 2)).obj (TopCat.of 𝕋) ≅ _ :=
    (eqToIso (by rw [show k + 2 = 1 + (k + 1) by omega])) ≪≫ torusSplit (k + 1)
  let hz : IsZero ((F (1 + (k + 1))).obj (TopCat.of UnitAddCircle)) :=
    (isZero_zero _).of_iso (circleValue _ ≪≫ eqToIso (ite_eq_right (by omega)))
  exact e ≪≫ (isoZeroBiprod hz).symm ≪≫ circleValue (k + 1) ≪≫ eqToIso (by cases k <;> simp)

private def extra {A : Type} [Finite A] (b : A) :
    ({a : A // a ≠ b} →₀ ℤ) ≃+ (Fin (Nat.card A - 1) → ℤ) := by
  classical
  letI := Fintype.ofFinite A
  have card : Fintype.card {a : A // a ≠ b} = Nat.card A - 1 := by
    rw [Fintype.card_subtype_compl (fun a : A ↦ a = b), Nat.card_eq_fintype_card]
    simp
  let e := Fintype.equivFinOfCardEq card
  exact (Finsupp.linearEquivFunOnFinite ℤ ℤ _).toAddEquiv.trans (AddEquiv.arrowCongr e (.refl _))

private lemma first {X : Type} [TopologicalSpace X] [T1Space X] [PathConnectedSpace X]
    (A : Set X) [Finite A] : Nonempty ((R 1).obj (P A) ≃+
      (singularHomologyℤ 1 (TopCat.of X) × (Fin (Nat.card A - 1) → ℤ))) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h =>
    have : IsEmpty (P A).snd := h
    have e :=
      (singularHomologyEmptyPairObjIso AddCommGrpCat Z (P A) 1).symm.addCommGroupIsoToAddEquiv
    let : Unique (Fin (Nat.card A - 1) → ℤ) := by
      rw [Nat.card_of_isEmpty]; exact ⟨⟨0⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
    exact ⟨e.trans (AddEquiv.prodUnique).symm⟩
  | inr h =>
    let b := h.some
    obtain ⟨e, _, _⟩ := marked_split A b (fun a ↦ PathConnectedSpace.somePath b.val a.val.val)
    exact ⟨e.symm.trans ((AddEquiv.refl _).prodCongr (extra b))⟩

private def zeroGroup {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (A : Set X)
    [Finite A] :
    (R 0).obj (P A) ≅ (if Nat.card A = 0 then Z else 0) := by
  classical split_ifs with h
  · have : IsEmpty A :=
      (isEmpty_or_nonempty A).resolve_right (fun w ↦ (Nat.card_ne_zero.mpr ⟨w, inferInstance⟩) h)
    have : IsEmpty (P A).snd := inferInstanceAs (IsEmpty A)
    have : PathConnectedSpace (P A).fst := inferInstanceAs (PathConnectedSpace X)
    exact (singularHomologyEmptyPairObjIso AddCommGrpCat Z (P A) 0).symm ≪≫ asIso
      ((P A).fst.singularHomology₀ε Z)
  · have : PathConnectedSpace (P A).fst := inferInstanceAs (PathConnectedSpace X)
    exact (isZero_relativeSingularHomologyZero_of_pathConnectedSpace AddCommGrpCat Z (P A)
      ((Nat.card_ne_zero.mp h).1 : Nonempty A)).isoZero

private lemma spherePC : PathConnectedSpace S := by
  have : PathConnectedSpace (ULift.{0} S) := pathConnectedSpace_sphere.{0} 2 (by decide)
  exact (Homeomorph.ulift.{0}.surjective : Function.Surjective
    (Homeomorph.ulift : ULift S ≃ₜ S)).pathConnectedSpace Homeomorph.ulift.continuous

/-- **Integral homology of a two-sphere relative to finitely many marked points.**
With $m$ marked points on the two-sphere the relative group is infinite cyclic in
degree two and zero above degree two. In degree one it is free of rank $\max(m-1, 0)$.
Degree zero is infinite cyclic for no marks and zero otherwise.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132 (sphere case). -/
public def sphere_groups (A : Set S) [Finite A] (k : ℕ) :
    (relativeSingularHomologyFunctor AddCommGrpCat (of ℤ) k).obj
      (TopPair.ofSubset (X := TopCat.of S) A) ≅
      (if k = 0 then (if Nat.card A = 0 then of ℤ else 0)
       else if k = 1 then of (Fin (Nat.card A - 1) → ℤ)
       else if k = 2 then of ℤ else 0) := by
  have : PathConnectedSpace S := spherePC
  cases k with
  | zero => exact zeroGroup A
  | succ j => cases j with
    | zero =>
      have s : IsZero ((F 1).obj (TopCat.of S)) :=
        (isZero_zero _).of_iso (sphereValue 1 ≪≫ eqToIso (by simp))
      have : Subsingleton ((F 1).obj (TopCat.of S)) := AddCommGrpCat.subsingleton_of_isZero s
      letI := uniqueOfSubsingleton (0 : (F 1).obj (TopCat.of S))
      exact ((first A).some.trans AddEquiv.uniqueProd).toAddCommGrpIso
    | succ l =>
      have e := absolute_high A l
      exact (@asIso _ _ _ _ _ e).symm ≪≫ sphereValue (l + 2) ≪≫ eqToIso (by cases l <;> simp)

/-- **Integral homology of the two-torus relative to finitely many marked points.**
With $m$ marks, relative first homology is free of rank $2+\max(m-1, 0)$. The second
group is infinite cyclic, and all higher groups vanish. In degree zero the group is
infinite cyclic when the mark set is empty and zero when it is nonempty.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002; author's online edition, PDF dated 26 October 2022,
§2.1, Exercise 17(a), p. 132 (torus case). -/
public def torus_groups (A : Set 𝕋) [Finite A] (k : ℕ) :
    (relativeSingularHomologyFunctor AddCommGrpCat (of ℤ) k).obj
      (TopPair.ofSubset (X := TopCat.of 𝕋) A) ≅
      (if k = 0 then (if Nat.card A = 0 then of ℤ else 0)
       else if k = 1 then of ((ℤ × ℤ) × (Fin (Nat.card A - 1) → ℤ))
       else if k = 2 then of ℤ else 0) := by
  cases k with
  | zero => exact zeroGroup A
  | succ j => cases j with
    | zero => exact ((first A).some.trans (torusOne.addCommGroupIsoToAddEquiv.prodCongr
      (AddEquiv.refl _))).toAddCommGrpIso
    | succ l =>
      have e := absolute_high A l
      exact (@asIso _ _ _ _ _ e).symm ≪≫ torusHigh l ≪≫ eqToIso (by cases l <;> simp)

end MarkedHomology
end
