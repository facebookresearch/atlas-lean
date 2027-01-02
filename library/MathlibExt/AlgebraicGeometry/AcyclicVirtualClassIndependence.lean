/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.POTVirtualPullback
import MathlibExt.AlgebraicGeometry.AcyclicVirtualClassIndependence.BundleComparison

/-!
# Invariance of the affine virtual class under acyclic stabilization

Compare the cone push and the bundle pullback by the same operation on Chow
groups, and use injectivity of the given pullback for the enlarged bundle.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.GeometricChowOperators
open MathlibExt.AlgebraicGeometry.POTVirtualPullback
open MathlibExt.AlgebraicGeometry.POTCylinder
open MathlibExt.AlgebraicGeometry.GeometricChow
open _root_.AlgebraicGeometry

section Degrees

variable {X Y : ComplexScheme} {f : Y ⟶ X} {r z : ℕ} {d : ℤ}

private def readAt (X : ComplexScheme) (hd : 0 ≤ d) (e : d.toNat = z) :
    gradedChow X d →ₗ[ℚ] ChowGroup X z :=
  chowCast X e ∘ₗ (positiveChowIso X d hd).toLinearEquiv.toLinearMap

private theorem read_injective (hd : 0 ≤ d) (e : d.toNat = z) :
    Function.Injective (readAt X hd e) := by
  subst z
  exact (positiveChowIso X d hd).toLinearEquiv.injective

private theorem read_cast (hd : 0 ≤ d) (h : (z : ℤ) = d) (e : d.toNat = z)
    (v : gradedChow X z) : readAt X hd e (gradedChowCast X h v) =
      (positiveChowIso X z (by omega)).toLinearEquiv v := by
  subst d
  rfl

private theorem cast_comp {a b c : ℕ} (ab : a = b) (bc : b = c) (v : ChowGroup X a) :
    chowCast X bc (chowCast X ab v) = chowCast X (ab.trans bc) v := by
  subst a b
  rfl

private theorem read_pull [IsNoetherian X.left] [IsNoetherian Y.left]
    (D : ChowPullbackEquivalence X Y f r) (hd : 0 ≤ d) (e : d.toNat + r = z)
    (e' : (d + r).toNat = z) (x : gradedChow X d) :
    readAt Y (by omega : 0 ≤ d + r) e' (gradedPullback _ _ _ _ D.descent d x) =
      pullAt D e ((positiveChowIso X d hd).toLinearEquiv x) := by
  rw [readAt, gradedPullback, dite_eq_left hd]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [cast_comp]
  rfl

end Degrees

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)

private theorem class_pull [IsNoetherianRing B]
    (D : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme F)
      (bundleMap F) F.negativeRank)
    (J : ClosedCycleDescent (bundleScheme F) (coneMap F)) {d : ℤ}
    (h : (F.zeroRank : ℤ) - F.negativeRank = d) (hd : 0 ≤ d)
    (e : d.toNat + F.negativeRank = F.zeroRank) :
    pullAt D e ((positiveChowIso _ d hd).toLinearEquiv
      (gradedChowCast _ h (classFromCone F D J))) = pushed J F.zeroRank := by
  subst d
  let δ := (F.zeroRank : ℤ) - F.negativeRank
  let v := (positiveChowIso (imageCone F) F.zeroRank (by omega)).toLinearEquiv.symm
    ((rationalEquivalences (imageCone F) F.zeroRank).mkQ
      (fundamentalCycleOfDimension (imageCone F).left F.zeroRank))
  have he : (F.zeroRank : ℤ) = δ + F.negativeRank := by unfold δ; omega
  have hp : gradedPullback _ _ _ _ D.descent δ (classFromCone F D J) =
      gradedChowCast _ he (gradedClosedPush _ _ J F.zeroRank v) :=
    (pullbackEquiv _ _ _ _ D δ).apply_symm_apply _
  have ht : (δ + F.negativeRank).toNat = F.zeroRank := by omega
  have eq := read_pull D hd e ht (classFromCone F D J)
  rw [hp, read_cast] at eq
  rw [gradedClosedPush, dite_eq_left (show 0 ≤ (F.zeroRank : ℤ) by omega)] at eq
  simp only [v, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at eq
  exact eq.symm

private theorem comparison [IsNoetherianRing B]
    (polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (G : ConePresentation P)
    (c : ℕ) (μ : (Fin c → B) →ₗ[B] P.Cotangent)
    (a : AcyclicStabilization F G c μ)
    (DF : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme F)
      (bundleMap F) F.negativeRank)
    (DG : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme G)
      (bundleMap G) G.negativeRank)
    (JF : ClosedCycleDescent (bundleScheme F) (coneMap F))
    (JG : ClosedCycleDescent (bundleScheme G) (coneMap G))
    (h : (G.zeroRank : ℤ) - G.negativeRank = (F.zeroRank : ℤ) - F.negativeRank) :
    let p := gradedPullback _ _ _ _ DG.descent ((F.zeroRank : ℤ) - F.negativeRank)
    p (classFromCone F DF JF) = p (gradedChowCast _ h (classFromCone G DG JG)) := by
  let δ := (F.zeroRank : ℤ) - F.negativeRank
  by_cases hd : 0 ≤ δ
  · have e : δ.toNat + F.negativeRank = F.zeroRank := by unfold δ at *; omega
    have e' : δ.toNat + G.negativeRank = G.zeroRank := by unfold δ at *; omega
    have ht : (δ + G.negativeRank).toNat = G.zeroRank := by omega
    apply read_injective (X := bundleScheme G) (by omega : 0 ≤ δ + G.negativeRank) ht
    rw [read_pull DG hd e', read_pull DG hd e']
    exact (bundle_comparison polynomial a DF DG JF JG e e' _
      (class_pull P F DF JF rfl hd e)).trans (class_pull P G DG JG h hd e').symm
  · have hz : Subsingleton (gradedChow (baseScheme (B := B)) δ) := by
      rw [gradedChow, ite_eq_right hd]
      exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    exact congrArg _ (hz.elim _ _)

/-- An actual acyclic stabilization of the POT presentation preserves the
computed virtual class, with no independently chosen class operator. -/
public theorem acyclic_virtual_class_independence [IsNoetherianRing B]
    (polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (potF : IsObstructionTheory F) (G : ConePresentation P) (potG : IsObstructionTheory G)
    (c : ℕ) (μ : (Fin c → B) →ₗ[B] P.Cotangent)
    (a : AcyclicStabilization F G c μ)
    (DF : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme F)
      (bundleMap F) F.negativeRank)
    (DG : ChowPullbackEquivalence (baseScheme (B := B)) (bundleScheme G)
      (bundleMap G) G.negativeRank)
    (JF : ClosedCycleDescent (bundleScheme F) (coneMap F))
    (JG : ClosedCycleDescent (bundleScheme G) (coneMap G)) :
    virtualClass F DF JF potF polynomial =
      gradedChowCast (baseScheme (B := B))
        ((congrArg₂ (fun x y : ℕ => (x : ℤ) - y) a.zeroRank a.negativeRank).trans
          ((congrArg₂ (· - ·) (Nat.cast_add (R := ℤ) F.zeroRank c)
            (Nat.cast_add (R := ℤ) F.negativeRank c)).trans (add_sub_add_right_eq_sub _ _ _)))
        (virtualClass G DG JG potG polynomial) := by
  apply (DG.bijective _).1
  exact comparison P F polynomial G c μ a DF DG JF JG _

end WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted
