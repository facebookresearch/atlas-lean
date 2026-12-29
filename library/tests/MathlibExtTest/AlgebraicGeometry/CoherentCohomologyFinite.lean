/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Tactic

open CategoryTheory AlgebraicGeometry TensorProduct
open MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite
open MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted.AlgebraicGeometry

-- The sheaf of the statement is the sheaf of abelian groups underlying the module sheaf.
example {X : Scheme.{0}} {M : X.Modules} :
    sheafOfModules (M := M) = (SheafOfModules.toSheaf X.ringCatSheaf).obj M := rfl

-- The hypotheses hold for the free module sheaves of finite rank on every proper scheme.
private lemma finite_free {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f]
    (r n : ℕ) : Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules
      (M := (SheafOfModules.free (R := X.ringCatSheaf) (Fin r) : X.Modules))).H n) := by
  have : SheafOfModules.IsFiniteType (SheafOfModules.free (R := X.ringCatSheaf) (Fin r)) :=
    ⟨(SheafOfModules.free.generatingSections (R := X.ringCatSheaf) (Fin r)).localGeneratorsData,
      ⟨fun _ => ⟨inferInstanceAs (Finite (Fin r))⟩⟩⟩
  exact coherent_cohomology_finite_dimensional
    (M := (SheafOfModules.free (R := X.ringCatSheaf) (Fin r) : X.Modules)) f n

-- In particular for the spectrum of the rational numbers.
example (r n : ℕ) : Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules
    (M := (SheafOfModules.free (R := (Spec (CommRingCat.of ℚ)).ringCatSheaf) (Fin r) :
      (Spec (CommRingCat.of ℚ)).Modules))).H n) :=
  finite_free (𝟙 _) r n

-- The coherent module sheaves of rank one that dévissage asks for exist on proper schemes.
example (ξ : Spec (CommRingCat.of ℚ)) : ∃ G : (Spec (CommRingCat.of ℚ)).Modules, IsRankOne G ξ :=
  (exists_isRankOne_acyclic (𝟙 (Spec (CommRingCat.of ℚ))) ξ).imp fun _ h => h.1

-- Over an affine open subset, the sections of the module sheaf spanned by `1` in the residue field
-- at `ξ` are the values at `ξ` of the functions.
example {X : Scheme.{0}} {ξ : X} {U : X.Opens} (hU : IsAffineOpen U) (h : ξ ∈ U)
    (w : X.residueField ξ) :
    (∃ s : Γ(spanSheaf ξ ({1} : Set (X.residueField ξ)), U), valueAt s h = w) ↔
      w ∈ valueSubring ξ U h := by
  rw [exists_valueAt_eq_iff hU h, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ => by simp [← ha, Subring.smul_def],
    fun hw => ⟨⟨w, hw⟩, by simp [Subring.smul_def]⟩⟩

-- The signs of the alternating differential for two indices.
example {K : Type*} [Field K] (x : Finset (Fin 2) → K) :
    alternatingDiff (1 : Fin 2 → K) x {0, 1} = x {1} - x {0} := by
  have h0 : faceSign (0 : Fin 2) {0, 1} = 1 := by decide
  have h1 : faceSign (1 : Fin 2) {0, 1} = -1 := by decide
  have e0 : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [alternatingDiff_apply, Finset.sum_pair (by decide), h0, h1, e0, e1]
  simp [sub_eq_add_neg]

-- The quotient of two members of a family is a fraction of degree zero.
example {K : Type*} [Field K] (f : Fin 2 → K) (h : f 0 ≠ 0) :
    f 1 / f 0 ∈ degreeFractions f {0} 0 := by
  refine ⟨1, ?_⟩
  have h1 := self_pow_mem_powerProducts f 1 1
  simpa [h] using h1
