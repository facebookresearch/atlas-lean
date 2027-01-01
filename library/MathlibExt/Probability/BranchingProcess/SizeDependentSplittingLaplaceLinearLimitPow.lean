/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting

import Mathlib.Probability.Independence.Integration

/-!
# Branching property of the linear replication limit

`laplace_linearLimit_pow` follows from the generating function identity at each generation
by dominated convergence.
-/

@[expose] public section

namespace WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → ℕ → Ω → ℝ}

/-- Truncating the array after the first n rows leaves generation n unchanged. -/
private lemma count_indep_row (hU : IsUniformArray U μ) (v : ℝ) (z n : ℕ) :
    IndepFun (process (fun _ => v) U z n) (fun ω j => U n j ω) μ := by
  let S := {i : ℕ × ℕ | i.1 < n}
  let T := {i : ℕ × ℕ | i.1 = n}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun _ hi hj =>
    (ne_of_lt (show _ < n from hi)) hj
  let V : ℕ → ℕ → (S → ℝ) → ℝ := fun k j x => if h : k < n then x ⟨(k, j), h⟩ else 0
  have hm : ∀ k j, Measurable (V k j) := by
    intro k j
    by_cases h : k < n
    · simp only [V, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [V, dite_eq_right h]
      exact measurable_const
  let X : Ω → S → ℝ := fun ω i => U i.val.1 i.val.2 ω
  have he : ∀ k ≤ n, process (fun _ => v) V z k ∘ X = process (fun _ => v) U z k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      funext ω
      have h := congrFun (ih (Nat.le_of_succ_le hk)) ω
      simp only [Function.comp_apply] at h
      simp only [Function.comp_apply, process, h, successes, V,
        dite_eq_left (show k < n from hk), X]
  rw [← he n le_rfl]
  exact (hU.indep.indepFun_set S T hd (fun i => hU.measurable i.1 i.2)).comp
    (measurable_process hm _ _ _)
    (show Measurable (fun x : T → ℝ => fun j : ℕ => x ⟨(n, j), rfl⟩) from
      measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨(n, j), rfl⟩ : T))

variable [IsProbabilityMeasure μ]

/-- Average over the fresh row first, with the population held fixed. -/
private lemma pgf_step (hU : IsUniformArray U μ) (v t : ℝ) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    ∃ b : ℝ, ‖b‖ ≤ 1 ∧ ∀ z : ℕ,
      ∫ ω, t ^ process (fun _ => v) U z (n + 1) ω ∂μ =
        ∫ ω, b ^ process (fun _ => v) U z n ω ∂μ := by
  let F := fun x : ℝ => t * (if x ≤ v then t else 1)
  have hF : Measurable F :=
    measurable_const.mul (measurable_const.piecewise measurableSet_Iic measurable_const)
  have hle (x : ℝ) : ‖F x‖ ≤ 1 := by
    unfold F
    split_ifs
    · rw [norm_mul]
      simpa using mul_le_mul ht ht (norm_nonneg _) zero_le_one
    · simpa using ht
  let R := fun ω j => U n j ω
  have hR : Measurable R := by
    apply measurable_pi_iff.mpr
    exact hU.measurable n
  let b := ∫ ω, F (U n 0 ω) ∂μ
  refine ⟨b, ?_, ?_⟩
  · simpa [b] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun ω => F (U n 0 ω)) (ae_of_all _ fun _ => hle _)
  intro z
  let Z := process (fun _ => v) U z n
  have hZ : Measurable Z := measurable_process hU.measurable _ _ _
  let H : ℕ × (ℕ → ℝ) → ℝ := fun p => ∏ j : Fin p.1, F (p.2 j)
  have hH : Measurable H := by
    apply measurable_from_prod_countable_right
    intro k
    change Measurable (fun x : ℕ → ℝ => ∏ j : Fin k, F (x j))
    exact Finset.measurable_fun_prod _ fun j _ => hF.comp (measurable_pi_apply j.val)
  have hi : Integrable H ((μ.map Z).prod (μ.map R)) := by
    refine Integrable.of_bound hH.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    simp only [H, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hle _)
  have hrow (k : ℕ) : (∫ x, H (k, x) ∂μ.map R) = b ^ k := by
    have hind : iIndepFun (fun j : Fin k => U n j) μ :=
      hU.indep.precomp (g := fun j : Fin k => (n, j.val))
        (fun _ _ e => Fin.ext (congrArg Prod.snd e))
    have he (j : ℕ) : (∫ ω, F (U n j ω) ∂μ) = b := by
      unfold b
      rw [← integral_map (hU.measurable n j).aemeasurable hF.aestronglyMeasurable,
        ← integral_map (hU.measurable n 0).aemeasurable hF.aestronglyMeasurable,
        hU.map_eq, hU.map_eq]
    rw [integral_map (f := fun x => H (k, x)) hR.aemeasurable
      (hH.comp ((measurable_const (a := k)).prodMk measurable_id)).aestronglyMeasurable]
    change (∫ ω, ∏ j : Fin k, F (U n j ω) ∂μ) = _
    rw [hind.integral_fun_prod_comp (f := fun _ => F)
      (fun j => (hU.measurable n j).aemeasurable) (fun _ => hF.aestronglyMeasurable)]
    simp [he]
  have hrepr (ω : Ω) : t ^ process (fun _ => v) U z (n + 1) ω = H (Z ω, R ω) := by
    change t ^ (Z ω + successes (fun _ => v) U n (Z ω) ω) =
      ∏ j : Fin (Z ω), F (U n j ω)
    rw [Fin.prod_univ_eq_prod_range (fun j => F (U n j ω)), pow_add]
    simp only [F, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
      Finset.card_range, successes]
  simp_rw [hrepr]
  rw [← integral_map (hZ.prodMk hR).aemeasurable hH.aestronglyMeasurable,
    (count_indep_row hU v z n).map_prod_eq_prod_map_map hZ.aemeasurable hR.aemeasurable,
    integral_prod H hi]
  simp_rw [hrow]
  exact integral_map hZ.aemeasurable
    (measurable_from_nat (f := fun k => b ^ k)).aestronglyMeasurable

private lemma pgf_pow (hU : IsUniformArray U μ) (v : ℝ) (z n : ℕ) (t : ℝ) (ht : ‖t‖ ≤ 1) :
    ∫ ω, t ^ process (fun _ => v) U z n ω ∂μ =
      (∫ ω, t ^ process (fun _ => v) U 1 n ω ∂μ) ^ z := by
  induction n generalizing t with
  | zero => simp [process]
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := pgf_step hU v t ht n
    rw [h z, h 1, ih b hb]

end Helpers

/-- **Branching property of the linear replication limit.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ` and `0 < v ≤ 1`. For every initial
number `z₀` and `s ≥ 0`,
`∫ exp (-s linearLimit v U z₀) dμ = (∫ exp (-s linearLimit v U 1) dμ) ^ z₀`: the limit started from
`z₀` individuals has the Laplace transform of a sum of `z₀` independent copies of the limit started
from one.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the display
`W(Z₀) = ∑_{i=1}^{Z₀} W_i` after Eq. (4), https://doi.org/10.1007/s00285-017-1154-1. -/
public theorem laplace_linearLimit_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) (z₀ : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * linearLimit v U z₀ ω) ∂μ =
      (∫ ω, Real.exp (-s * linearLimit v U 1 ω) ∂μ) ^ z₀
    := by
  let t := fun n : ℕ => Real.exp (-s / (1 + v) ^ n)
  have ht (n : ℕ) : ‖t n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity)
  have conv (z : ℕ) :
      Tendsto (fun n => ∫ ω, t n ^ process (fun _ => v) U z n ω ∂μ) atTop
        (𝓝 (∫ ω, Real.exp (-s * linearLimit v U z ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => ((measurable_from_nat (f := fun k => t n ^ k)).comp
        (measurable_process hU.measurable _ _ _)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with ω
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (ht n)
    · filter_upwards [ae_tendsto_linearLimit hU hv0 hv1 z] with ω hω
      convert (hω.const_mul (-s)).rexp using 1
      funext n
      unfold t
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  apply tendsto_nhds_unique (conv z₀)
  simp_rw [pgf_pow hU v z₀ _ _ (ht _)]
  exact (conv 1).pow z₀

end WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted
