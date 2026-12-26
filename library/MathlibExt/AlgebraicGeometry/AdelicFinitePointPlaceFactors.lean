/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
import Mathlib.Analysis.Normed.Unbundled.GelfandRadiusNorm
import Mathlib.Analysis.Normed.Unbundled.IsPowMulUnique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Local factors of a finite adelic point

Localizing the tensor algebra at its primes retains nilpotents. Each residue field admits a
complete norm extending the prescribed base norm: use the trivial absolute value over a discrete
field and the multiplicative Gelfand radius over a nontrivially normed complete field.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra normPlaceAlgebra

private noncomputable def tensorFactorsAt {K E : Type} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K) (v : A.places) :
    Factorization K E (A.completion v) := by
  classical
  let F := A.completion v
  let R := CompletedTensor K E F
  let : FiniteDimensional F R := Module.Finite.equiv
    (Algebra.TensorProduct.commRight K F E).toLinearEquiv
  let : IsArtinianRing R := IsArtinianRing.of_finite F R
  let : IsNoetherianRing R := IsNoetherianRing.of_finite F R
  let (p : PrimeSpectrum R) : FiniteDimensional F (Localization.AtPrime p.asIdeal) :=
    Module.Finite.of_surjective (Algebra.algHom F R (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
  exact { index := PrimeSpectrum R
          finiteIndex := Fintype.ofFinite _
          factor := fun p ↦ Localization.AtPrime p.asIdeal
          decomposition := (PrimeSpectrum.toPiLocalizationEquiv R).restrictScalars F }

private theorem existsCompleteAbs (F L : Type) [NormedField F] [CompleteSpace F]
    [Field L] [Algebra F L] [FiniteDimensional F L] :
    ∃ w : AbsoluteValue L ℝ, (letI := w.toNormedField; CompleteSpace L) ∧
      ∀ a : F, w (algebraMap F L a) = ‖a‖ := by
  classical
  rcases NormedField.discreteTopology_or_nontriviallyNormedField F with h | ⟨_, rfl⟩
  · let w : AbsoluteValue L ℝ := .trivial
    refine ⟨w, ?_, ?_⟩
    · let := w.toNormedField
      have : DiscreteTopology L := NormedField.discreteTopology_of_bddAbove_range_norm (by
        refine ⟨1, ?_⟩
        rintro _ ⟨a, rfl⟩
        by_cases ha : a = 0
        · simp [ha]
        · change w a ≤ 1
          exact (AbsoluteValue.trivial_apply ha).le)
      exact IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace L
    · intro a
      by_cases ha : a = 0
      · simp [ha]
      · rw [NormedDivisionRing.norm_eq_one_iff_ne_zero_of_discrete.mpr ha]
        apply AbsoluteValue.trivial_apply
        simpa only [map_zero] using (algebraMap F L).injective.ne ha
  · let f := (gelfandRadiusAlgNorm F L).toMulAlgebraNorm (isPowMul_gelfandRadiusAlgNorm F L)
    let w := f.toMulRingNorm.toAbsoluteValue
    have h (a : F) : w (algebraMap F L a) = ‖a‖ := by
      simp only [w, f, MulRingNorm.toAbsoluteValue_apply, MulRingNorm.toFun_eq_coe,
        MulAlgebraNorm.toMulRingNorm_apply, AlgebraNorm.coe_toMulAlgebraNorm,
        gelfandRadiusAlgNorm_algebraMap, gelfandRadiusAlgNorm_eq_norm]
    refine ⟨w, ?_, h⟩
    let := w.toNormedField
    let : NormedAlgebra F L :=
      { norm_smul_le := fun r y ↦ by
          rw [Algebra.smul_def, norm_mul]
          exact (congrArg (· * ‖y‖) (h r)).le }
    exact FiniteDimensional.completeSpace F L

private noncomputable def residueCompletions {K E F : Type} [Field K] [Field E] [NormedField F]
    [CompleteSpace F] [Algebra K E] [Algebra K F] [FiniteDimensional K E]
    (d : Factorization K E F) : CompletionData d := by
  classical
  let h (i : d.index) := existsCompleteAbs F (Residue d i)
  let w (i : d.index) := (h i).choose
  letI (i : d.index) := (w i).toNormedField
  exact { completion := Residue d
          complete := fun i ↦ (h i).choose_spec.1
          comparison := fun _ ↦ AlgEquiv.refl
          scalar_isometry := fun i ↦ (h i).choose_spec.2 }

private theorem scalarSquareAt {K E : Type} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K) (v : A.places)
    (d : Factorization K E (A.completion v)) (c : CompletionData d) (i : d.index) :
    Spec.map (CommRingCat.ofHom (completionMap d c i)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap (A.completion v) (c.completion i))) ≫
        Spec.map (CommRingCat.ofHom (A.embedding v)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext k
  let F := A.completion v
  have ht : (Algebra.TensorProduct.includeLeft : E →ₐ[K] CompletedTensor K E F)
      (algebraMap K E k) = algebraMap F (CompletedTensor K E F) (A.embedding v k) := by
    change (algebraMap K E k) ⊗ₜ[K] (1 : F) = (1 : E) ⊗ₜ[K] (algebraMap K F k)
    simpa only [Algebra.algebraMap_eq_smul_one] using TensorProduct.smul_tmul k (1 : E) (1 : F)
  change c.comparison i (IsLocalRing.residue (d.factor i) (d.decomposition
    ((Algebra.TensorProduct.includeLeft : E →ₐ[K] CompletedTensor K E F)
      (algebraMap K E k)) i)) = _
  rw [ht, d.decomposition.commutes]
  change c.comparison i (algebraMap F (Residue d i) (A.embedding v k)) = _
  exact (c.comparison i).commutes _

/-- Construct full tensor/completion factors preserving the literal base scalar square. -/
public noncomputable def placeFactors (K E : Type) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K) : PlaceFactors (E := E) A where
  factorization := tensorFactorsAt A
  completions v := residueCompletions (tensorFactorsAt A v)
  scalarSquare v := scalarSquareAt A v _ _

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
