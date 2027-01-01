/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import MathlibExt.AlgebraicGeometry.GaloisSchemeOperatorMultiplication
public import MathlibExt.AlgebraicGeometry.Group.CharZeroSmooth
public import MathlibExt.AlgebraicGeometry.RelativeGroupLawEtale
public import MathlibExt.AlgebraicGeometry.SmoothRelDim

/-!
# Multiplication by an invertible integer on an abelian variety

Let `B` be an abelian variety over a field `K` and `n` a natural number invertible in `K`. The
multiplication by `n` on `B` is finite étale and surjective.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.AbelianSchemes

namespace AlgebraicGeometry.AbelianVarietyTate

variable {K : Type u} [Field K] (B : AbelianScheme (Spec (.of K))) (n : ℕ)

-- Multiplication by a natural number on an abelian variety is proper.
private instance instIsProperMultiplication : IsProper (B.multiplication n).left := by
  have : IsProper ((B.multiplication n).left ≫ B.model.hom) := by
    rw [Over.w]
    infer_instance
  exact .of_comp _ B.model.hom

-- An abelian variety is connected.
private instance instConnectedSpaceModel : ConnectedSpace B.model.left :=
  GeometricallyConnected.connectedSpace_of_subsingleton B.model.hom

/-- Multiplication by a natural number `n` on an abelian variety over a field in which `n` is
invertible is étale. -/
theorem etale_multiplication (hn : (n : K) ≠ 0) : Etale (B.multiplication n).left := by
  let : GrpObj (Over.mk B.model.hom) := B.group
  have : IsCommMonObj (Over.mk B.model.hom) := B.commutative
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace B.model.hom
  let G := RelativeGroupLaw.ofGrpObj B.model.hom
  have key (m : ℕ) : ((𝟙 B.model) ^ m : B.model ⟶ B.model) =
      G.nsmul B.model.hom m RelativeGroupLaw.idPoint := by
    induction m with
    | zero => exact _root_.pow_zero _
    | succ m ih =>
      rw [_root_.pow_succ, ih]
      rfl
  have h : (B.multiplication n).left = G.schemeNsmul n := by
    rw [AbelianScheme.multiplication, zpow_natCast, key]
    rfl
  rw [h]
  refine G.etale_schemeNsmul_of_isUnit (fun t x y ↦ ?_) d n (isUnit_iff_ne_zero.2 hn)
  exact _root_.mul_comm (G := Over.mk t ⟶ Over.mk B.model.hom) x y

-- An étale morphism is locally quasi-finite.
private lemma locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h : (f.appLE U V e).hom.Etale := HasRingHomProperty.appLE (P := @Etale) f inferInstance U V e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

/-- Multiplication by a natural number `n` on an abelian variety over a field in which `n` is
invertible is finite. -/
theorem isFinite_multiplication (hn : (n : K) ≠ 0) : IsFinite (B.multiplication n).left := by
  have := etale_multiplication B n hn
  have := locallyQuasiFinite_of_etale (B.multiplication n).left
  exact .of_isProper_of_locallyQuasiFinite _

/-- Multiplication by a natural number `n` on an abelian variety over a field in which `n` is
invertible is surjective. -/
theorem surjective_multiplication (hn : (n : K) ≠ 0) : Surjective (B.multiplication n).left := by
  have := etale_multiplication B n hn
  have h₁ : IsOpen (Set.range (B.multiplication n).left) :=
    (B.multiplication n).left.isOpenMap.isOpen_range
  have h₂ : IsClosed (Set.range (B.multiplication n).left) :=
    (B.multiplication n).left.isClosedMap.isClosed_range
  refine ⟨Set.range_eq_univ.1 (IsClopen.eq_univ ⟨h₂, h₁⟩ (Set.range_nonempty _))⟩

end AlgebraicGeometry.AbelianVarietyTate
