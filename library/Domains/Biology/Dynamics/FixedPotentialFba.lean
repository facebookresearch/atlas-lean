/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.Dynamics.ThermodynamicallyFeasibleFlux
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs

/-!
# Flux balance with fixed chemical potentials

With the chemical potentials fixed in advance, thermodynamic feasibility only
tightens the flux bounds: the thermodynamically constrained problem is an
ordinary flux balance problem with tightened bounds (`tightenedLower`,
`tightenedUpper`) and inherits attainment, strong duality and concavity of the
optimal value.
-/

@[expose] public section

open Matrix

namespace WantedExt.Biology.FixedPotentialFbaWanted

open MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted

open Classical in
/-- The lower flux bounds tightened by fixed chemical potentials `μ`: `l` outside
the internal reactions `I`; for `r ∈ I` with Gibbs energy `(Sᵀ *ᵥ μ) r`, `l r`
when the energy is positive and `max (l r) 0` otherwise. -/
noncomputable def tightenedLower {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (I : Set (Fin n)) (μ : Fin m → ℝ) (l : Fin n → ℝ) : Fin n → ℝ :=
  fun r => if r ∈ I then (if 0 < (Sᵀ *ᵥ μ) r then l r else max (l r) 0) else l r

open Classical in
/-- The upper flux bounds tightened by fixed chemical potentials `μ`: `u` outside
the internal reactions `I`; for `r ∈ I` with Gibbs energy `(Sᵀ *ᵥ μ) r`, `u r`
when the energy is negative and `min (u r) 0` otherwise. -/
noncomputable def tightenedUpper {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (I : Set (Fin n)) (μ : Fin m → ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun r => if r ∈ I then (if (Sᵀ *ᵥ μ) r < 0 then u r else min (u r) 0) else u r

/-- A flux is feasible for the original bounds and thermodynamically feasible for `μ` exactly
when it lies within the tightened bounds and satisfies `S v = b`. -/
private lemma mem_tightened_iff {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin n))
    (μ : Fin m → ℝ) (l u : Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ) :
    (v ∈ fbaFeasible S l u b ∧ IsThermodynamicallyFeasibleFor S I μ v) ↔
      v ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b := by
  classical
  have hT : ∀ r, (S.transpose.mulVec μ) r = (Sᵀ *ᵥ μ) r := fun _ => rfl
  constructor
  · rintro ⟨⟨hSv, hlv, hvu⟩, hth⟩
    refine ⟨hSv, fun r => ?_, fun r => ?_⟩
    · have hlr := hlv r
      by_cases hr : r ∈ I
      · have h := hth r hr
        rw [hT] at h
        simp only [tightenedLower, hr, ↓reduceIte]
        split_ifs with hg
        · exact hlr
        · refine max_le hlr ?_
          by_contra hneg
          replace hneg := not_le.mp hneg
          have := h hneg.ne
          nlinarith
      · simp only [tightenedLower, hr, ↓reduceIte]
        exact hlr
    · have hur := hvu r
      by_cases hr : r ∈ I
      · have h := hth r hr
        rw [hT] at h
        simp only [tightenedUpper, hr, ↓reduceIte]
        split_ifs with hg
        · exact hur
        · refine le_min hur ?_
          by_contra hpos
          replace hpos := not_le.mp hpos
          have := h hpos.ne'
          nlinarith
      · simp only [tightenedUpper, hr, ↓reduceIte]
        exact hur
  · rintro ⟨hSv, hlv, hvu⟩
    refine ⟨⟨hSv, fun r => ?_, fun r => ?_⟩, fun r hr hv0 => ?_⟩
    · have := hlv r
      simp only [tightenedLower] at this
      split_ifs at this
      · exact this
      · exact (le_max_left _ _).trans this
      · exact this
    · have := hvu r
      simp only [tightenedUpper] at this
      split_ifs at this
      · exact this
      · exact this.trans (min_le_left _ _)
      · exact this
    · rw [hT]
      have hl := hlv r
      have hu := hvu r
      simp only [tightenedLower, tightenedUpper, hr, ↓reduceIte] at hl hu
      rcases lt_trichotomy ((Sᵀ *ᵥ μ) r) 0 with hg | hg | hg
      · have hng : ¬ 0 < (Sᵀ *ᵥ μ) r := not_lt.mpr hg.le
        simp only [hng, ↓reduceIte] at hl
        have hv : 0 < v r := lt_of_le_of_ne ((le_max_right _ _).trans hl) (Ne.symm hv0)
        exact mul_neg_of_pos_of_neg hv hg
      · have hng : ¬ 0 < (Sᵀ *ᵥ μ) r := by rw [hg]; exact lt_irrefl 0
        have hng' : ¬ (Sᵀ *ᵥ μ) r < 0 := by rw [hg]; exact lt_irrefl 0
        simp only [hng, ↓reduceIte] at hl
        simp only [hng', ↓reduceIte] at hu
        exact absurd (le_antisymm (hu.trans (min_le_right _ _))
          ((le_max_right _ _).trans hl)) hv0
      · have hng' : ¬ (Sᵀ *ᵥ μ) r < 0 := not_lt.mpr hg.le
        simp only [hng', ↓reduceIte] at hu
        have hv : v r < 0 := lt_of_le_of_ne (hu.trans (min_le_right _ _)) hv0
        exact mul_neg_of_neg_of_pos hv hg

/-- A box whose upper bound lies below its lower bound in some coordinate is infeasible. -/
private lemma fbaFeasible_eq_empty {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (l u : Fin n → ℝ) (b : Fin m → ℝ) (r : Fin n) (hr : u r < l r) :
    fbaFeasible S l u b = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hl, hu⟩
  exact absurd ((hl r).trans (hu r)) (not_le.mpr hr)

/-- **Flux balance with fixed chemical potentials is a bounded linear program.**
With the chemical potentials `μ` fixed in advance, thermodynamic feasibility only
tightens the flux bounds: the feasible fluxes that are thermodynamically feasible
for `μ` are exactly the feasible set of the ordinary flux balance problem with
bounds `tightenedLower` and `tightenedUpper`; when that tightened feasible set is
nonempty, the maximum is attained and strong duality holds; the optimal value is
concave in the right-hand side over the right-hand sides whose tightened feasible
set is nonempty; and the tightened problem is empty when some tightened lower
bound exceeds its upper bound.

Source: A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of
thermodynamic constraints in metabolic network models", BMC Bioinformatics 7
(2006), article 512, doi:10.1186/1471-2105-7-512, Results, Equation (1) and
"Thermodynamic facts-based assignment" (the reaction Gibbs energy and the
direction rule only; the paper does not state the linear-program conclusions). -/
theorem fixedPotentialFba_spec {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin n)) (μ : Fin m → ℝ)
    (l u c : Fin n → ℝ) (b : Fin m → ℝ) :
    ({v : Fin n → ℝ | v ∈ fbaFeasible S l u b ∧
        IsThermodynamicallyFeasibleFor S I μ v} =
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b) ∧
    ((fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b).Nonempty →
      ∃ v ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b,
        fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b = c ⬝ᵥ v ∧
        ∀ w ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b,
          c ⬝ᵥ w ≤ c ⬝ᵥ v) ∧
    ((fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b).Nonempty →
      ∃ y α β, fbaDualFeasible S c y α β ∧
        fbaDualValue (tightenedLower S I μ l) (tightenedUpper S I μ u) b y α β =
          fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b) ∧
    (∀ b₁ b₂ : Fin m → ℝ,
      (fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b₁).Nonempty →
      (fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b₂).Nonempty →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t * fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b₁ +
          (1 - t) * fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b₂ ≤
          fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c
            (t • b₁ + (1 - t) • b₂)) ∧
    ((∃ r : Fin n, tightenedUpper S I μ u r < tightenedLower S I μ l r) →
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b = ∅) ∧
    (∀ r ∈ I, 0 < (Sᵀ *ᵥ μ) r → 0 < l r →
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b = ∅) := by
  refine ⟨?_, fun h => exists_fbaValue_eq h, fun h => exists_fbaDualValue_eq h,
    fun b₁ b₂ h₁ h₂ t ht₀ ht₁ => fbaValue_concave h₁ h₂ ht₀ ht₁,
    fun ⟨r, hr⟩ => fbaFeasible_eq_empty S _ _ b r hr, fun r hrI hg hl => ?_⟩
  · ext v
    exact mem_tightened_iff S I μ l u b v
  · refine fbaFeasible_eq_empty S _ _ b r ?_
    have hng : ¬ (Sᵀ *ᵥ μ) r < 0 := not_lt.mpr hg.le
    simp only [tightenedLower, tightenedUpper, hrI, hg, hng, ↓reduceIte]
    exact (min_le_right _ _).trans_lt hl

end WantedExt.Biology.FixedPotentialFbaWanted
