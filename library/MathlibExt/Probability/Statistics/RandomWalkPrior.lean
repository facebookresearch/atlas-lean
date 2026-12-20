/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Combinatorics.SimpleGraph.PathGraphLaplacian

/-!
# The first-order random-walk prior

For a precision `τ > 0`, the first-order random-walk prior on `x : Fin (n + 1) → ℝ` has the
unnormalized density `τ ^ (n / 2) · exp (-τ / 2 · ∑_{i < n} (x_{i + 1} - x_i)²)`
(`randomWalkPriorDensity`). It is the prior that Gill et al. (2013, equation (13)) put on the log
population sizes of the skygrid model, which they call a Gaussian Markov random field (GMRF)
prior; for `τ > 0` it is improper (`not_integrable_randomWalkPriorDensity`).

## Main results

* `randomWalkPriorDensity_eq_lapMatrix`: the density is `τ ^ (n / 2) · exp (-τ / 2 · xᵀ Q x)`,
  where `Q` is the Laplacian matrix of the path graph on `Fin (n + 1)` (Gill et al. 2013,
  equation (14)); Mathlib's `SimpleGraph.lapMatrix_mulVec_one_eq_zero` gives `Q 1 = 0`.
* `randomWalkPriorDensity_add_const`: adding the same constant to every coordinate does not change
  the density.
* `not_integrable_randomWalkPriorDensity`: for `τ > 0` the density is not integrable for the
  Lebesgue measure on `Fin (n + 1) → ℝ`, so the prior is improper; `randomWalkPriorDensity_nonneg`:
  for `τ ≥ 0` it is nonnegative.

## References

* M. S. Gill, P. Lemey, N. R. Faria, A. Rambaut, B. Shapiro and M. A. Suchard, *Improving
  Bayesian population dynamics inference: a coalescent-based model for multiple loci*,
  Mol. Biol. Evol. 30 (2013), 713–724, doi:10.1093/molbev/mss265, equations (13) and (14).
-/

@[expose] public section

open Real MeasureTheory Finset Matrix

namespace ProbabilityTheory

/-- The unnormalized density of the **first-order random-walk prior** with precision `τ` on
`x : Fin (n + 1) → ℝ`: `τ ^ (n / 2) * exp (-(τ / 2) * ∑_{i < n} (x (i + 1) - x i) ^ 2)`, with the
real power `τ ^ (n / 2)`; the precision is meant to be positive. -/
noncomputable def randomWalkPriorDensity (n : ℕ) (τ : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  τ ^ ((n : ℝ) / 2) * exp (-(τ / 2) * ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2)

/-- **Matrix form of the first-order random-walk prior**: its density is
`τ ^ (n / 2) * exp (-(τ / 2) * xᵀ Q x)`, where `Q` is the Laplacian matrix of the path graph on
`Fin (n + 1)`. -/
theorem randomWalkPriorDensity_eq_lapMatrix (n : ℕ) (τ : ℝ) (x : Fin (n + 1) → ℝ) :
    randomWalkPriorDensity n τ x = τ ^ ((n : ℝ) / 2) *
      exp (-(τ / 2) * (x ⬝ᵥ ((SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ *ᵥ x))) := by
  rw [randomWalkPriorDensity, SimpleGraph.dotProduct_lapMatrix_pathGraph_mulVec]

/-- **The first-order random-walk prior ignores the overall level**: adding the same constant
`c` to every coordinate does not change its density. -/
theorem randomWalkPriorDensity_add_const (n : ℕ) (τ c : ℝ) (x : Fin (n + 1) → ℝ) :
    randomWalkPriorDensity n τ (fun i => x i + c) = randomWalkPriorDensity n τ x := by
  simp only [randomWalkPriorDensity, add_sub_add_right_eq_sub]

/-- For `τ ≥ 0`, the density of the first-order random-walk prior is nonnegative. -/
theorem randomWalkPriorDensity_nonneg {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin (n + 1) → ℝ) :
    0 ≤ randomWalkPriorDensity n τ x :=
  mul_nonneg (rpow_nonneg hτ _) (exp_pos _).le

/-- For `τ > 0`, on a box `[m, m + 1) ^ (n + 1)`, consecutive coordinates differ by at most `1`,
so the density is at least `τ ^ (n / 2) * exp (-(τ / 2) * n)`. -/
private lemma le_randomWalkPriorDensity_of_mem_box {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (m : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ Set.univ.pi fun _ => Set.Ico m (m + 1)) :
    τ ^ ((n : ℝ) / 2) * exp (-(τ / 2) * n) ≤ randomWalkPriorDensity n τ x := by
  have hd : ∀ i : Fin n, (x i.succ - x i.castSucc) ^ 2 ≤ 1 := by
    intro i
    have h1 := hx i.succ (Set.mem_univ _)
    have h2 := hx i.castSucc (Set.mem_univ _)
    simp only [Set.mem_Ico] at h1 h2
    nlinarith
  have hsum : ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 ≤ n := by
    calc ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          sum_le_sum fun i _ => hd i
      _ = n := by simp
  unfold randomWalkPriorDensity
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  nlinarith

/-- **The first-order random-walk prior is improper**: for `τ > 0` its density is not
integrable for the Lebesgue measure on `Fin (n + 1) → ℝ`. -/
theorem not_integrable_randomWalkPriorDensity {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ¬ Integrable (randomWalkPriorDensity n τ) := by
  intro hint
  set c : ℝ := τ ^ ((n : ℝ) / 2) * exp (-(τ / 2) * n) with hc_def
  have hc : 0 < c := by positivity
  let B : ℕ → Set (Fin (n + 1) → ℝ) := fun m => Set.univ.pi fun _ => Set.Ico (m : ℝ) (m + 1)
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hB_vol : ∀ m, volume (B m) = 1 := by
    intro m
    simp [B, volume_pi_pi, Real.volume_Ico]
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro m m' hmm'
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    have h1 := hx 0 (Set.mem_univ _)
    have h2 := hx' 0 (Set.mem_univ _)
    simp only [Set.mem_Ico] at h1 h2
    have h3 : (m : ℝ) < m' + 1 := h1.1.trans_lt h2.2
    have h4 : (m' : ℝ) < m + 1 := h2.1.trans_lt h1.2
    have h5 : m < m' + 1 := by exact_mod_cast h3
    have h6 : m' < m + 1 := by exact_mod_cast h4
    exact hmm' (by omega)
  have hU : volume (⋃ m, B m) = ⊤ := by
    rw [measure_iUnion hB_disj hB_meas]
    simp only [hB_vol]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hle : (⋃ m, B m).indicator (fun _ => ENNReal.ofReal c) ≤
      fun x => ‖randomWalkPriorDensity n τ x‖ₑ := by
    intro x
    by_cases hx : x ∈ ⋃ m, B m
    · rw [Set.indicator_of_mem hx]
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      change ENNReal.ofReal c ≤ ‖randomWalkPriorDensity n τ x‖ₑ
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((le_randomWalkPriorDensity_of_mem_box hτ m hm).trans (le_abs_self _))
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hlint : ∫⁻ x, (⋃ m, B m).indicator (fun _ => ENNReal.ofReal c) x = ⊤ := by
    rw [lintegral_indicator_const (MeasurableSet.iUnion hB_meas), hU,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  have hfin := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  exact absurd ((hlint.symm.trans_le (lintegral_mono hle)).trans_lt hfin) (lt_irrefl _)

end ProbabilityTheory
