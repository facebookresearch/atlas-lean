/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.SobolevMorrey
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Representing weak derivatives by integrals

We take the infimum of the norms of all representatives of an action on test functions.
Subadditivity and homogeneity then apply without assuming that the infimum is attained.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open MeasureTheory
open scoped ENNReal ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (weakDerivNorm IsWeakDerivOn)

variable {d : ℕ} {U : Set (E d)} {p : ℝ≥0∞}

noncomputable section

/-- The infimum of the norms of all representatives of an action on test functions. -/
def representationNorm (U : Set (E d)) (p : ℝ≥0∞) (k : ℕ) (L : (E d → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (g : E d → ℝ) (_ : MemLp g p (volume.restrict U) ∧
    ∀ ψ, IsTestFunctionOn U ψ → L ψ = (-1) ^ k * ∫ x in U, g x * ψ x),
    eLpNorm g p (volume.restrict U)

/-- On a compact set, an integrable representative can be tested against any continuous function. -/
lemma integrableOn_of_memLp (hU : IsCompact U) (hp : 1 ≤ p) {g : E d → ℝ}
    (hg : MemLp g p (volume.restrict U)) : IntegrableOn g U := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  exact hg.integrable hp

/-- With an integrable input, restricting to finite-norm representatives leaves the infimum
unchanged. The convention for an empty set of representatives is infinity. -/
lemma weakDerivNorm_eq_representationNorm (hU : IsCompact U) (hp : 1 ≤ p)
    {f : E d → ℝ} (hf : MemLp f p (volume.restrict U)) (α : Fin d → ℕ) :
    weakDerivNorm U p α f = representationNorm U p (∑ i, α i)
      (fun ψ => ∫ x in U, f x * mixedDeriv α ψ x) := by
  unfold weakDerivNorm representationNorm
  refine le_antisymm (le_iInf₂ fun g hg => iInf₂_le g ?_) (le_iInf₂ fun g hg => ?_)
  · exact ⟨hg.1.aestronglyMeasurable, (integrableOn_of_memLp hU hp hf).locallyIntegrableOn,
      (integrableOn_of_memLp hU hp hg.1).locallyIntegrableOn, hg.2⟩
  · by_cases h : eLpNorm g p (volume.restrict U) = ⊤
    · exact h ▸ le_top
    · exact iInf₂_le g ⟨lt_top_iff_ne_top.mpr h, hg.2.2.2⟩

variable {k : ℕ} {L K : (E d → ℝ) → ℝ}

private lemma representationNorm_zero (U : Set (E d)) (p : ℝ≥0∞) (k : ℕ) :
    representationNorm U p k 0 ≤ 0 := by
  refine iInf₂_le_of_le (0 : E d → ℝ) ⟨MemLp.zero, ?_⟩ ?_
  · simp
  · simp

private lemma representationNorm_add (hU : IsCompact U) (hp : 1 ≤ p)
    (k : ℕ) (L K : (E d → ℝ) → ℝ) :
    representationNorm U p k (L + K) ≤ representationNorm U p k L +
      representationNorm U p k K := by
  unfold representationNorm
  rw [ENNReal.iInf₂_add]
  refine le_iInf₂ fun g hg => ?_
  rw [ENNReal.add_iInf₂]
  refine le_iInf₂ fun h hh => iInf₂_le_of_le (g + h) ⟨hg.1.add hh.1, ?_⟩
    (eLpNorm_add_le hp)
  intro ψ hψ
  have ig := (integrableOn_of_memLp hU hp hg.1).mul_continuousOn hψ.1.continuous.continuousOn hU
  have ih := (integrableOn_of_memLp hU hp hh.1).mul_continuousOn hψ.1.continuous.continuousOn hU
  simp only [Pi.add_apply, hg.2 ψ hψ, hh.2 ψ hψ, add_mul, integral_add ig ih, mul_add]

private lemma representationNorm_smul (U : Set (E d)) (p : ℝ≥0∞) (k : ℕ) (c : ℝ)
    (L : (E d → ℝ) → ℝ) :
    representationNorm U p k (c • L) ≤ ENNReal.ofReal |c| * representationNorm U p k L := by
  by_cases hc : c = 0
  · simpa [hc] using representationNorm_zero U p k
  have hc' : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
  unfold representationNorm
  simp only [ENNReal.mul_iInf_of_ne hc' ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun g hg => iInf₂_le_of_le (c • g) ⟨hg.1.const_smul c, ?_⟩ ?_
  · intro ψ hψ
    simp only [Pi.smul_apply, smul_eq_mul, hg.2 ψ hψ, mul_assoc, integral_const_mul]
    ring
  · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]

/-- A finite linear combination on test functions gives the corresponding weighted bound. -/
lemma representationNorm_sum (hU : IsCompact U) (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (A : ι → (E d → ℝ) → ℝ)
    (heq : ∀ ψ, IsTestFunctionOn U ψ → L ψ = ∑ j ∈ s, c j * A j ψ) :
    representationNorm U p k L ≤
      ∑ j ∈ s, ENNReal.ofReal |c j| * representationNorm U p k (A j) := by
  classical
  have hcongr : representationNorm U p k L ≤ representationNorm U p k (∑ j ∈ s, c j • A j) := by
    unfold representationNorm
    refine le_iInf₂ fun g hg => iInf₂_le g ⟨hg.1, ?_⟩
    intro ψ hψ
    rw [heq ψ hψ, ← hg.2 ψ hψ]
    simp [Finset.sum_apply]
  refine hcongr.trans ?_
  clear heq hcongr
  induction s using Finset.induction_on with
  | empty => simpa using representationNorm_zero U p k
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (representationNorm_add hU hp _ _ _).trans
      (add_le_add (representationNorm_smul U p k (c j) (A j)) ih)

end

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
