/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels
import Mathlib.RingTheory.Localization.Integer

/-!
# The lattice associated to a represented period-group point

The matrix transports an integral basis to its image, and the same columns form a basis after
localization. Clearing denominators in the matrix and its inverse gives the two lattice bounds.

Sources: Fargues–Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459v4, §§VI.1–VI.2 (period-group positions).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open MathlibExt.LinearAlgebra.LocalizedLattices

section MatrixImage

variable {R : Type} [CommRing R] {r : R} {n : ℕ}

-- An integral multiple of every entry gives an integral multiple of every image vector.
private lemma scaled_mulVec_mem_standard (A : Matrix (Fin n) (Fin n) (FractionRing R r))
    (s : FractionRing R r) (h : ∀ i j, IsLocalization.IsInteger R (s * A i j))
    {v : Ambient R r n} (hv : v ∈ standard R r n) :
    s • A.mulVec v ∈ standard R r n := by
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hv
  choose B hB using h
  refine LinearMap.mem_range.mpr ⟨fun i ↦ ∑ j, B i j * z j, ?_⟩
  funext i
  change algebraMap R _ (∑ j, B i j * z j) = s * ∑ j, A i j * algebraMap R _ (z j)
  simp only [map_sum, map_mul, hB, Finset.mul_sum, mul_assoc]

private lemma matrixImage_bounded (A : GL (Fin n) (FractionRing R r)) :
    ∃ N, lower R r n N ≤ (standard R r n).map (A.val.mulVecLin.restrictScalars R) ∧
      (standard R r n).map (A.val.mulVecLin.restrictScalars R) ≤ upper R r n N := by
  let entries (k : Bool × Fin n × Fin n) :=
    (if k.1 then A.val else A.inv) k.2.1 k.2.2
  obtain ⟨⟨d, N, rfl⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers r) entries
  let s := algebraMap R (FractionRing R r) r ^ N
  have h (b : Bool) (i j : Fin n) : IsLocalization.IsInteger R (s * entries (b, i, j)) := by
    simpa only [Algebra.smul_def, map_pow, s] using hd (b, i, j)
  let e := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
  refine ⟨N, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨s • e.symm v, scaled_mulVec_mem_standard A.inv s (h false) hv, ?_⟩
    change e (s • e.symm v) = s • v
    rw [map_smul, LinearEquiv.apply_symm_apply]
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨s • e v, scaled_mulVec_mem_standard A.val s (h true) hv, ?_⟩
    funext i
    change IsLocalization.Away.invSelf r ^ N * (s * e v i) = e v i
    rw [← mul_assoc, mul_comm _ s, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

-- A basis whose images form a localized basis identifies the canonical localization map.
private lemma full_of_basis {P : Submodule R (Ambient R r n)} (b : Module.Basis (Fin n) R P)
    (c : Module.Basis (Fin n) (FractionRing R r) (Ambient R r n))
    (hb : ∀ i, (b i).val = c i) : Function.Bijective (localizationMap R r n P) := by
  let f := (b.baseChange (FractionRing R r)).equiv c (Equiv.refl _)
  suffices localizationMap R r n P = f.toLinearMap by rw [this]; exact f.bijective
  apply (b.baseChange (FractionRing R r)).ext
  intro i
  change _ = (b.baseChange (FractionRing R r)).equiv c (Equiv.refl _) _
  rw [Module.Basis.equiv_apply, Module.Basis.baseChange_apply, localizationMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  exact hb i

private def matrixLattice (hr : IsRegular r) (A : GL (Fin n) (FractionRing R r)) :
    {Λ : MathlibExt.LinearAlgebra.LocalizedLattices.Lattice R r n // Λ.module =
      (standard R r n).map (A.val.mulVecLin.restrictScalars R)} := by
  let e := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv
  let P := (standard R r n).map (A.val.mulVecLin.restrictScalars R)
  have hinj : Function.Injective (algebraMap R (FractionRing R r)) :=
    IsLocalization.injective (FractionRing R r) (Submonoid.powers_le.mpr hr.mem_nonZeroDivisors)
  have hstd : Function.Injective (standardMap R r n) := fun _ _ h ↦
    funext fun i ↦ hinj (congrFun h i)
  let F : (Fin n → R) ≃ₗ[R] P := (LinearEquiv.ofInjective (standardMap R r n) hstd).trans
    ((e.restrictScalars R).submoduleMap (standard R r n))
  let b : Module.Basis (Fin n) R P := (Pi.basisFun R (Fin n)).map F
  haveI : Module.Free R P := Module.Free.of_basis b
  refine ⟨{ module := P
            finite := Module.Finite.of_basis b
            projective := inferInstanceAs (Module.Projective R P)
            rank := ?_
            full := ?_
            bounded := matrixImage_bounded A }, rfl⟩
  · intro q
    let bq := b.baseChange (Localization.AtPrime q.asIdeal)
    exact ⟨Module.Free.of_basis bq, by simpa using Module.finrank_eq_card_basis bq⟩
  · apply full_of_basis b ((Pi.basisFun (FractionRing R r) (Fin n)).map e)
    intro i
    change e (standardMap R r n (Pi.basisFun R (Fin n) i)) =
      e (Pi.basisFun (FractionRing R r) (Fin n) i)
    apply congrArg e
    funext j
    by_cases h : j = i
    · subst j
      simp [Pi.basisFun_apply, standardMap]
    · simp [Pi.basisFun_apply, standardMap, h]

end MatrixImage

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

/-- The actual invertible representation matrix carries the standard lattice to a full lattice. -/
public def representedLattice (n : ℕ) (ρ : Representation E.field G n)
    (g : GenericGroup p C T L x G) : RepresentedLattice p C T L x G ρ g :=
  let Λ := matrixLattice x.regular (representationMatrix p C T L x G ρ g)
  ⟨Λ.val, Λ.property⟩

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
