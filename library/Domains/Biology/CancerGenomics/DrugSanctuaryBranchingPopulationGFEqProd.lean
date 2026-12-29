/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
import Domains.Biology.CancerGenomics.JumpHoldBackward
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Branching property for the drug-sanctuary process

Let `Fₖ(x, t)` be the generating function at time `t` for a lineage started from one type-`k` cell.
For parameters satisfying `P.IsValid`, dummy variables `x ∈ [0, 1]⁴`, arbitrary initial counts
`n₀` and time `t ≥ 0`, the population generating function is `∏ k, Fₖ(x, t) ^ (n₀ k)`.
-/

noncomputable section

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open MathlibExt.Probability.Process MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal ENNReal

/-! ### The one-step law and non-explosion -/

open EventJumpHold

private abbrev Counts := CellType → ℕ

variable {P : Params} {x : CellType → ℝ} {F : ℝ → CellType → ℝ}

private lemma jump_mean (hP : P.IsValid) (n : Counts) (f : Counts → ℝ) :
    holdRate (eventRate P) n *
      ((∫ y, f y ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure) - f n) =
      ∑ e, eventRate P e n * (f (successor e n) - f n) := by
  by_cases h : totalRate (eventRate P) n = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun e _ => eventRate_nonneg hP e n)).mp h
    simp [jumpPMF, h, PMF.toMeasure_pure, fun e => hz e (Finset.mem_univ e)]
  · have hm : Measurable (fun e => successor e n) := measurable_of_countable _
    rw [jumpPMF, dite_eq_right h, ← PMF.toMeasure_map _ _ hm,
      integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      PMF.integral_eq_sum, holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h, mul_sub,
      Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnn : 0 ≤ totalRate (eventRate P) n := Fintype.sum_nonneg fun i => eventRate_nonneg hP i n
    rw [eventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal
      (div_nonneg (eventRate_nonneg hP e n) hnn), smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ h]

-- Every event adds at most one cell in each coordinate. Hence the increase in the total
-- rate is bounded by the total rate of the vector of ones, independently of the counts.
private lemma ae_jumpTime_population (hP : P.IsValid) (n : Counts) :
    ∀ᵐ ω ∂stepLaw P hP, Tendsto (JumpHold.jumpTime (holdRate (eventRate P)) n ω) atTop atTop := by
  let r := totalRate (eventRate P)
  have hr (y : Counts) : 0 ≤ r y := Fintype.sum_nonneg fun e => eventRate_nonneg hP e y
  let V : Counts → ℝ≥0 := fun y => ⟨r y + 1, by linarith [hr y]⟩
  have hq (y : Counts) : holdRate (eventRate P) y ≤ (V y : ℝ) := by
    change _ ≤ r y + 1
    unfold holdRate
    split_ifs
    · linarith [hr y]
    · exact le_add_of_nonneg_right zero_le_one
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := V)
    (holdRate_pos _ (eventRate_nonneg hP)) (hr 1) ?_ ?_ n
  · intro y
    let K := jumpPMF (eventRate P) successor (eventRate_nonneg hP) y
    have hs : ∀ᵐ z ∂K.toMeasure, z ∈ K.support := by
      rw [← K.restrict_toMeasure_support]
      exact ae_restrict_mem K.support_countable.measurableSet
    have hb : ∫⁻ z, (V z : ℝ≥0∞) ∂K.toMeasure ≤ ENNReal.ofReal ((V y : ℝ) + r 1) := by
      refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((V y : ℝ) + r 1)) ?_)
        (by simp)
      filter_upwards [hs] with z hz
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change r z + 1 ≤ r y + 1 + r 1
      have hzy : z ≤ y + 1 := by
        unfold K jumpPMF at hz
        split_ifs at hz
        · simp only [PMF.support_pure, mem_singleton_iff] at hz
          subst z
          exact le_self_add
        · obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
          intro i
          simp only [successor, Pi.add_apply, Pi.one_apply]
          split_ifs <;> simp [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split_ifs <;> omega
      suffices r z ≤ r y + r 1 by linarith
      unfold r totalRate
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have he (w : Counts) : eventRate P e w = (w e.1 : ℝ) * eventRate P e 1 := by
        simp [eventRate]
      rw [he z, he y, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show z e.1 ≤ y e.1 + 1 from hzy _))
        (eventRate_nonneg hP _ _)
    have hp := (holdRate_pos _ (eventRate_nonneg hP) y).le
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (add_nonneg hp (hr 1))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right (hq y) (hr 1)])
  · exact fun m => ⟨m, fun y hy => (hq y).trans (by exact_mod_cast hy.le)⟩

/-! ### Lifting the four equations to the count space -/

private def weight (z : CellType → ℝ) (n : Counts) : ℝ := ∏ i, z i ^ n i

private lemma weight_add_cell (z : CellType → ℝ) (n : Counts) (k : CellType) :
    weight z (n + Pi.single k 1) = weight z n * z k := by
  simp only [weight, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, pow_ite]

-- Factor out the contribution of all but the acting cell, without dividing by `z k`:
-- zeros among the dummy variables are allowed.
private lemma contribution (P : Params) (z : CellType → ℝ) (n : Counts) (k : CellType) :
    (∑ i : Fin 4, eventRate P (k, i) n * (weight z (successor (k, i) n) - weight z n)) =
      (∏ j ∈ Finset.univ.erase k, z j ^ n j) *
        ((n k : ℝ) * z k ^ (n k - 1) * backwardField P z k) := by
  by_cases hk : n k = 0
  · simp [eventRate, hk]
  have hle : Pi.single k 1 ≤ n := by
    intro j
    by_cases hj : j = k
    · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hk
    · simp [hj]
  have hsplit : weight z n = weight z (n - Pi.single k 1) * z k := by
    rw [← weight_add_cell]
    exact congrArg (weight z) (funext fun j => (Nat.sub_add_cancel (hle j)).symm)
  have hrest : weight z (n - Pi.single k 1) =
      (∏ j ∈ Finset.univ.erase k, z j ^ n j) * z k ^ (n k - 1) := by
    unfold weight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    · simp
  rw [Fin.sum_univ_four]
  norm_num only [eventRate, successor, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  simp only [weight_add_cell, hsplit, hrest, backwardField]
  ring

private lemma weight_backward (hP : P.IsValid) (hF : IsBackwardSolution P x F)
    (n : Counts) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => weight (F t) n)
      (holdRate (eventRate P) n * ((∫ y, weight (F s) y
        ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure) - weight (F s) n))
      (Ici s) s := by
  rw [jump_mean hP n (weight (F s)), Fintype.sum_prod_type]
  simp only [contribution]
  simpa only [weight, smul_eq_mul] using HasDerivWithinAt.fun_finsetProd
    (u := Finset.univ) (f := fun k t => F t k ^ n k)
    (f' := fun k => (n k : ℝ) * F s k ^ (n k - 1) * backwardField P (F s) k)
    (fun k _ => (hasDerivWithinAt_pi.mp (hF.2.2 s hs) k).fun_pow (n k))

private lemma populationGF_weight (hP : P.IsValid) (hF : IsBackwardSolution P x F)
    (hbox : ∀ t ∈ Ici (0 : ℝ), F t ∈ Icc 0 1) (n : Counts) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n t = weight (F t) n := by
  let φ := fun (y : Counts) (s : ℝ) => weight (F s) y
  have hc (y : Counts) : ContinuousOn (φ y) (Ici 0) := by
    unfold φ weight
    exact continuousOn_finsetProd _ fun k _ => (continuousOn_pi.mp hF.2.1 k).pow _
  have hb (y : Counts) (s : ℝ) (hs : 0 ≤ s) : ‖φ y s‖ ≤ 1 := by
    have h0 (k : CellType) : 0 ≤ F s k := (hbox s hs).1 k
    have h1 (k : CellType) : F s k ≤ 1 := (hbox s hs).2 k
    unfold φ weight
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun k _ => pow_nonneg (h0 k) _))]
    exact Finset.prod_le_one₀ (fun k _ => pow_nonneg (h0 k) _)
      (fun k _ => pow_le_one₀ (h0 k) (h1 k))
  let K := jumpPMF (eventRate P) successor (eventRate_nonneg hP)
  have hm (y : Counts) : ContinuousOn (fun s => ∫ z, φ z s ∂(K y).toMeasure) (Ici 0) := by
    have hq := holdRate_pos _ (eventRate_nonneg hP) y
    have he : (fun s => ∫ z, φ z s ∂(K y).toMeasure) = fun s =>
        (∑ e, eventRate P e y * (φ (successor e y) s - φ y s)) / holdRate (eventRate P) y +
          φ y s := by
      funext s
      rw [← jump_mean hP y (fun z => φ z s), mul_div_cancel_left₀ _ hq.ne', sub_add_cancel]
    rw [he]
    exact ((continuousOn_finsetSum _ fun e _ =>
      continuousOn_const.mul ((hc (successor e y)).sub (hc y))).div_const _).add (hc y)
  have h := JumpHold.integral_indicator_path_of_backward (A := ∅) (g := fun y => φ y 0)
    (holdRate_pos _ (eventRate_nonneg hP)) hc hb (by simp) (fun _ _ => rfl) hm
    (fun y _ => weight_backward hP hF y) n ht (ae_jumpTime_population hP n)
  simpa [φ, hF.1] using! h

/-- **Branching property of the drug-sanctuary model.** For parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`), dummy variables `x ∈ [0, 1]⁴`, initial counts `n₀` and a
time `t ≥ 0`, the generating function of the population started from `n₀` is the product
`∏_k F_k(X; t) ^ n₀_k` of the generating functions of the lineages of one cell.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" and "Generating function approach"; S1 Text,
section "Analysis", Eq. (6). -/
public theorem populationGF_eq_prod (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (hx : x ∈ Icc 0 1) (n₀ : CellType → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n₀ t = ∏ k, generatingFunction P hP x k t ^ n₀ k := by
  obtain ⟨F, hF, hbox⟩ := exists_isBackwardSolution hP hx
  have hcell (k : CellType) : generatingFunction P hP x k t = F t k := by
    rw [generatingFunction, populationGF_weight hP hF hbox _ ht]
    simp [weight, Pi.single_apply, pow_ite]
  simp only [hcell]
  exact populationGF_weight hP hF hbox _ ht

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
