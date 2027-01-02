/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Kaehler.CoefficientEquiv
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Earned ordinary form coordinates of an actual polynomial extension tower

Actual polynomial algebra equivalences for k[I]→P and P[J]→Q construct
the differential bases over the original final coefficient algebra A.
The ordinary split is computed from those native bases. Its first inclusion
and second projection are the actual native coefficient-square maps.

The ground, both source algebras, coefficient algebra, and variable types have
independent original universes. No Flat or Projective hypothesis is used.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe uk uP uQ uA uI uJ

namespace CommAlgCat.PolynomialTower.CoefficientSplit

variable {k : Type uk} {P : Type uP} {Q : Type uQ} {A : Type uA}
  [CommRing k] [CommRing P] [CommRing Q] [CommRing A]
  [Algebra k P] [Algebra P Q] [Algebra k Q] [IsScalarTower k P Q]
  [Algebra P A] [Algebra Q A] [IsScalarTower P Q A]
  {I : Type uI} {J : Type uJ}
  (eP : MvPolynomial I k ≃ₐ[k] P) (eQ : MvPolynomial J P ≃ₐ[P] Q)

attribute [local instance] MvPolynomial.algebraMvPolynomial

local notation "B" => KaehlerDifferential.Coefficient k P A
local notation "C" => KaehlerDifferential.Coefficient P Q A
local notation "L" => KaehlerDifferential.Coefficient k Q A

/-- The native total polynomial equivalence, with relative variables before base variables. -/
def totalEquiv : MvPolynomial (J ⊕ I) k ≃ₐ[k] Q :=
  (MvPolynomial.sumAlgEquiv k J I).trans
    ((MvPolynomial.mapAlgEquiv J eP).trans (eQ.restrictScalars k))

theorem totalEquiv_X_relative (j : J) :
    totalEquiv eP eQ (MvPolynomial.X (Sum.inl j)) = eQ (MvPolynomial.X j) := by
  simp only [totalEquiv, AlgEquiv.trans_apply, MvPolynomial.sumAlgEquiv_X_inl,
    MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X]
  rfl

theorem totalEquiv_X_base (i : I) :
    totalEquiv eP eQ (MvPolynomial.X (Sum.inr i)) = algebraMap P Q (eP (MvPolynomial.X i)) := by
  simp only [totalEquiv, AlgEquiv.trans_apply, MvPolynomial.sumAlgEquiv_X_inr,
    MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C]
  exact eQ.commutes (eP (MvPolynomial.X i))

def baseBasis : Module.Basis I A B :=
  KaehlerDifferential.polynomialCoefficientBasis k A I eP

def relativeBasis : Module.Basis J A C :=
  KaehlerDifferential.polynomialCoefficientBasis P A J eQ

def absoluteBasis : Module.Basis (J ⊕ I) A L :=
  KaehlerDifferential.polynomialCoefficientBasis k A (J ⊕ I) (totalEquiv eP eQ)

/-- The actual base/relative coordinates, earned from original polynomial differential bases. -/
def ordinaryEquiv : L ≃ₗ[A] B × C :=
  (absoluteBasis (A := A) eP eQ).repr.trans
    (((relativeBasis (A := A) eQ).prod (baseBasis (A := A) eP)).repr.symm.trans
      (LinearEquiv.prodComm A C B))

theorem ordinaryEquiv_relative_basis (j : J) :
    ordinaryEquiv (A := A) eP eQ (absoluteBasis (A := A) eP eQ (Sum.inl j)) = (0, relativeBasis (A := A) eQ j) := by
  simp [ordinaryEquiv]

theorem ordinaryEquiv_base_basis (i : I) :
    ordinaryEquiv (A := A) eP eQ (absoluteBasis (A := A) eP eQ (Sum.inr i)) = (baseBasis (A := A) eP i, 0) := by
  simp [ordinaryEquiv]

/-- The actual first-ring inclusion square for original coefficient differentials. -/
def baseSquare : KaehlerDifferential.CoefficientRingSquare k k P Q A A where
  ground := RingHom.id k
  algebra := algebraMap P Q
  coefficient := RingHom.id A
  ground_commutes := (IsScalarTower.algebraMap_eq k P Q).symm
  augmentation_commutes := IsScalarTower.algebraMap_eq P Q A

def baseMap : B →ₗ[A] L :=
  KaehlerDifferential.coefficientMapOfRingSquare
    (baseSquare (k := k) (P := P) (Q := Q) (A := A))

/-- The actual projection from k-differentials to P-relative differentials. -/
def projectionSquare : KaehlerDifferential.CoefficientRingSquare k P Q Q A A where
  ground := algebraMap k P
  algebra := RingHom.id Q
  coefficient := RingHom.id A
  ground_commutes := IsScalarTower.algebraMap_eq k P Q
  augmentation_commutes := by ext q; rfl

def projection : L →ₗ[A] C :=
  KaehlerDifferential.coefficientMapOfRingSquare
    (projectionSquare (k := k) (P := P) (Q := Q) (A := A))

theorem baseMap_basis (i : I) :
    baseMap (k := k) (P := P) (Q := Q) (A := A) (baseBasis (A := A) eP i) =
      absoluteBasis (A := A) eP eQ (Sum.inr i) := by
  let m := baseMap (k := k) (P := P) (Q := Q) (A := A)
  have hBase := KaehlerDifferential.polynomialCoefficientBasis_apply k A I eP i
  have hAbsolute := KaehlerDifferential.polynomialCoefficientBasis_apply
    k A (J ⊕ I) (totalEquiv eP eQ) (Sum.inr i)
  have hMap := KaehlerDifferential.coefficientMapOfRingSquare_tmul_D
    (baseSquare (k := k) (P := P) (Q := Q) (A := A)) (1 : A) (eP (MvPolynomial.X i))
  calc
    m (baseBasis (A := A) eP i) =
        m ((1 : A) ⊗ₜ[P] KaehlerDifferential.D k P (eP (MvPolynomial.X i))) :=
      congrArg m hBase
    _ = (1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q (algebraMap P Q (eP (MvPolynomial.X i))) := hMap
    _ = absoluteBasis (A := A) eP eQ (Sum.inr i) :=
      (congrArg (fun q : Q => (1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q q)
        (totalEquiv_X_base eP eQ i).symm).trans hAbsolute.symm

theorem projection_relative_basis (j : J) :
    projection (k := k) (P := P) (Q := Q) (A := A)
        (absoluteBasis (A := A) eP eQ (Sum.inl j)) = relativeBasis (A := A) eQ j := by
  let m := projection (k := k) (P := P) (Q := Q) (A := A)
  have hAbsolute := KaehlerDifferential.polynomialCoefficientBasis_apply
    k A (J ⊕ I) (totalEquiv eP eQ) (Sum.inl j)
  have hRelative := KaehlerDifferential.polynomialCoefficientBasis_apply P A J eQ j
  have hMap := KaehlerDifferential.coefficientMapOfRingSquare_tmul_D
    (projectionSquare (k := k) (P := P) (Q := Q) (A := A)) (1 : A) (eQ (MvPolynomial.X j))
  calc
    m (absoluteBasis (A := A) eP eQ (Sum.inl j)) =
        m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q (totalEquiv eP eQ (MvPolynomial.X (Sum.inl j)))) :=
      congrArg m hAbsolute
    _ = m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q (eQ (MvPolynomial.X j))) :=
      congrArg (fun q : Q => m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q q))
        (totalEquiv_X_relative eP eQ j)
    _ = (1 : A) ⊗ₜ[Q] KaehlerDifferential.D P Q (eQ (MvPolynomial.X j)) := hMap
    _ = relativeBasis (A := A) eQ j := hRelative.symm

theorem projection_base_basis (i : I) :
    projection (k := k) (P := P) (Q := Q) (A := A)
        (absoluteBasis (A := A) eP eQ (Sum.inr i)) = 0 := by
  let m := projection (k := k) (P := P) (Q := Q) (A := A)
  have hAbsolute := KaehlerDifferential.polynomialCoefficientBasis_apply
    k A (J ⊕ I) (totalEquiv eP eQ) (Sum.inr i)
  have hMap := KaehlerDifferential.coefficientMapOfRingSquare_tmul_D
    (projectionSquare (k := k) (P := P) (Q := Q) (A := A)) (1 : A)
      (algebraMap P Q (eP (MvPolynomial.X i)))
  have hD : KaehlerDifferential.D P Q (algebraMap P Q (eP (MvPolynomial.X i))) = 0 :=
    (KaehlerDifferential.D P Q).map_algebraMap (eP (MvPolynomial.X i))
  calc
    m (absoluteBasis (A := A) eP eQ (Sum.inr i)) =
        m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q (totalEquiv eP eQ (MvPolynomial.X (Sum.inr i)))) :=
      congrArg m hAbsolute
    _ = m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q (algebraMap P Q (eP (MvPolynomial.X i)))) :=
      congrArg (fun q : Q => m ((1 : A) ⊗ₜ[Q] KaehlerDifferential.D k Q q))
        (totalEquiv_X_base eP eQ i)
    _ = (1 : A) ⊗ₜ[Q] KaehlerDifferential.D P Q (algebraMap P Q (eP (MvPolynomial.X i))) := hMap
    _ = 0 := (congrArg (fun d : KaehlerDifferential P Q => (1 : A) ⊗ₜ[Q] d) hD).trans
      (TensorProduct.tmul_zero _ _)

/-- The computed ordinary coordinates intertwine the ACTUAL first inclusion. -/
theorem ordinaryEquiv_baseMap (x : B) :
    ordinaryEquiv (A := A) eP eQ (baseMap (k := k) (P := P) (Q := Q) (A := A) x) = (x, 0) := by
  have h : (ordinaryEquiv (A := A) eP eQ).toLinearMap.comp
      (baseMap (k := k) (P := P) (Q := Q) (A := A)) = LinearMap.inl A B C := by
    apply (baseBasis (A := A) eP).ext
    intro i
    change ordinaryEquiv (A := A) eP eQ
        (baseMap (k := k) (P := P) (Q := Q) (A := A) (baseBasis (A := A) eP i)) =
      (baseBasis (A := A) eP i, 0)
    exact (congrArg (ordinaryEquiv (A := A) eP eQ) (baseMap_basis (A := A) eP eQ i)).trans
      (ordinaryEquiv_base_basis (A := A) eP eQ i)
  exact LinearMap.congr_fun h x

/-- The computed second coordinate is the ACTUAL relative differential projection. -/
theorem projection_ordinaryEquiv (x : L) :
    projection (k := k) (P := P) (Q := Q) (A := A) x = (ordinaryEquiv (A := A) eP eQ x).2 := by
  have h : projection (k := k) (P := P) (Q := Q) (A := A) =
      (LinearMap.snd A B C).comp (ordinaryEquiv (A := A) eP eQ).toLinearMap := by
    apply (absoluteBasis (A := A) eP eQ).ext
    intro s
    cases s with
    | inl j =>
      change projection (k := k) (P := P) (Q := Q) (A := A)
          (absoluteBasis (A := A) eP eQ (Sum.inl j)) =
        (ordinaryEquiv (A := A) eP eQ (absoluteBasis (A := A) eP eQ (Sum.inl j))).2
      exact (projection_relative_basis (A := A) eP eQ j).trans
        (congrArg Prod.snd (ordinaryEquiv_relative_basis (A := A) eP eQ j)).symm
    | inr i =>
      change projection (k := k) (P := P) (Q := Q) (A := A)
          (absoluteBasis (A := A) eP eQ (Sum.inr i)) =
        (ordinaryEquiv (A := A) eP eQ (absoluteBasis (A := A) eP eQ (Sum.inr i))).2
      exact (projection_base_basis (A := A) eP eQ i).trans
        (congrArg Prod.snd (ordinaryEquiv_base_basis (A := A) eP eQ i)).symm
  exact LinearMap.congr_fun h x

end CommAlgCat.PolynomialTower.CoefficientSplit

end
