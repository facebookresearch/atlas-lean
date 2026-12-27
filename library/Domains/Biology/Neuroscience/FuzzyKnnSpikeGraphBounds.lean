/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.FuzzyKnnSpikeGraphExistsUniqueLocalScaleAndFuzzyGraph

/-!
# Scale equations and edge bounds for the fuzzy spike graph

At each vertex `i`, if fewer than `log₂ k` neighbours lie within the local radius `ρᵢ`, the scale
sum increases strictly from the within-radius count (as `σ → 0⁺`) toward `k` (as `σ → ∞`) and
reaches `log₂ k` at exactly one positive scale. The inference `k ≥ 3` requires `N > 0`; when
`N = 0`, the hypotheses on vertices are vacuous.

Each symmetrized edge weight lies in `[0, 1]` and is at least as large as either directed weight.

## References

- [E. K. Lee et al., *Non-linear dimensionality reduction on extracellular waveforms reveals cell
  type diversity in premotor cortex* (Appendix 1, Graph construction)][lee2021waveforms].
-/

namespace WantedExt.Biology.FuzzyKnnSpikeGraphWanted

open Filter Topology

variable {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (i : Fin N) (h : (posNbrs x nbrs i).Nonempty)

-- At least one neighbour has positive excess distance; its summand increases strictly.
private theorem scaleSum_strictMonoOn
    (hlt : ((nbrs i).filter (fun j => dist (x i) (x j) ≤ localScale x nbrs i h)).card <
      (nbrs i).card) : StrictMonoOn (scaleSum x nbrs i h) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hfar : localScale x nbrs i h < dist (x i) (x j) := by
    simpa [Finset.mem_filter, hj] using hj'
  intro a ha b _ hab
  apply Finset.sum_lt_sum
  · exact fun _ _ => Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_left (le_max_left 0 _) ha hab.le))
  · exact ⟨j, hj, Real.exp_lt_exp.mpr (neg_lt_neg
      (div_lt_div_of_pos_left ((sub_pos.mpr hfar).trans_le (le_max_right 0 _)) ha hab))⟩

-- At the lower endpoint, a neighbour contributes exactly its within-radius indicator.
private theorem weight_tendsto_zero_right (d ρ : ℝ) :
    Tendsto (fun σ : ℝ => Real.exp (-(max 0 (d - ρ) / σ))) (𝓝[>] 0)
      (𝓝 (if d ≤ ρ then 1 else 0)) := by
  by_cases hd : d ≤ ρ
  · simp [hd]
  · have hpos := sub_pos.mpr (lt_of_not_ge hd)
    simpa only [ite_eq_right hd, max_eq_right hpos.le, div_eq_mul_inv, ← neg_mul, Function.comp_def]
      using Real.tendsto_exp_atBot.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos))

private theorem scaleSum_tendsto_zero_right : Tendsto (scaleSum x nbrs i h) (𝓝[>] 0)
    (𝓝 (((nbrs i).filter (fun j => dist (x i) (x j) ≤ localScale x nbrs i h)).card : ℝ)) := by
  unfold scaleSum
  simpa only [Finset.sum_boole] using tendsto_finsetSum (nbrs i)
    (fun j _ => weight_tendsto_zero_right (dist (x i) (x j)) (localScale x nbrs i h))

private theorem scaleSum_tendsto_atTop :
    Tendsto (scaleSum x nbrs i h) atTop (𝓝 ((nbrs i).card : ℝ)) := by
  have hone (c : ℝ) : Tendsto (fun σ : ℝ => Real.exp (-(c / σ))) atTop (𝓝 1) := by
    simpa only [id_eq, neg_zero, Real.exp_zero] using (tendsto_id.const_div_atTop c).neg.rexp
  unfold scaleSum
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using tendsto_finsetSum (nbrs i)
    (fun j _ => hone (max 0 (dist (x i) (x j) - localScale x nbrs i h)))

-- Taking the probabilistic union cannot decrease either weight.
private theorem union_bounds {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - a) * (1 - b) ∈ Set.Icc (0 : ℝ) 1 ∧ max a b ≤ 1 - (1 - a) * (1 - b) := by
  have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr ha.2) (sub_le_self 1 hb.1)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr hb.2) (sub_le_self 1 ha.1)
  have hmax := max_le (le_sub_comm.mp h₁) (le_sub_comm.mp h₂)
  exact ⟨⟨ha.1.trans ((le_max_left _ _).trans hmax),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))⟩, hmax⟩

/-- **The local scales and the bounds of the fuzzy k-nearest-neighbour graph of spike
waveforms.** Let `xᵢ` be waveforms in a pseudometric space, each with a set of `k` neighbours,
let `ρᵢ = min {d(xᵢ, xⱼ) : xⱼ a neighbour of xᵢ, d(xᵢ, xⱼ) > 0}`, and assume that every point
has a neighbour at positive distance and that fewer than `log₂ k` of its neighbours lie within
distance `ρᵢ`; then `k ≥ 3`, since the neighbour at distance `ρᵢ` is one of those within distance
`ρᵢ`, so that `1 < log₂ k`. Then at each `i` the function
`σ ↦ ∑ⱼ exp(-max(0, d(xᵢ, xⱼ) - ρᵢ)/σ)` over the neighbours of `xᵢ` is strictly increasing and
continuous on `(0, ∞)`, tends to the number of neighbours within distance `ρᵢ` as `σ → 0⁺` and to
`k` as `σ → ∞`, and takes the value `log₂ k` at a unique `σᵢ > 0`. For any scales `σᵢ > 0`
solving these equations, with `a_{ij}` and `B = A + Aᵀ - A ∘ Aᵀ` as in
`exists_unique_localScale_and_fuzzyGraph`, every entry of `B` lies in `[0, 1]` and
`b_{ij} ≥ max(a_{ij}, a_{ji})`.

Derived here, not stated in the source: E. K. Lee et al., "Non-linear dimensionality reduction on
extracellular waveforms reveals cell type diversity in premotor cortex", eLife 10 (2021), e67490,
`https://doi.org/10.7554/eLife.67490`, Appendix 1, "UMAP dimensionality reduction", "Graph
construction", set `σᵢ` "such that" the equation holds, without stating that it has a solution or
a unique one, and state no bounds on the entries of `B`. -/
public theorem localScale_properties_and_fuzzyGraph_bounds
    {N : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : Fin N → X) (nbrs : Fin N → Finset (Fin N)) (k : ℕ)
    (hcard : ∀ i, (nbrs i).card = k)
    (hpos : ∀ p, (posNbrs x nbrs p).Nonempty)
    (hcount : ∀ p, (((nbrs p).filter
      (fun j => dist (x p) (x j) ≤ localScale x nbrs p (hpos p))).card : ℝ) <
      Real.logb 2 (k : ℝ)) :
    (∀ i, StrictMonoOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, ContinuousOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) (𝓝[>] (0 : ℝ))
        (𝓝 ((((nbrs i).filter
          (fun j => dist (x i) (x j) ≤ localScale x nbrs i (hpos i))).card : ℝ))))
    ∧ (∀ i, Tendsto (scaleSum x nbrs i (hpos i)) atTop (𝓝 (k : ℝ)))
    ∧ (∀ i, ∃! σ : ℝ, 0 < σ ∧ scaleSum x nbrs i (hpos i) σ = Real.logb 2 (k : ℝ))
    ∧ (∀ σ : Fin N → ℝ,
        (∀ i, 0 < σ i ∧ scaleSum x nbrs i (hpos i) (σ i) = Real.logb 2 (k : ℝ)) →
        (∀ p q, fuzzyGraph x nbrs hpos σ p q ∈ Set.Icc (0 : ℝ) 1)
        ∧ ∀ p q, max (dirMatrix x nbrs hpos σ p q) (dirMatrix x nbrs hpos σ q p) ≤
            fuzzyGraph x nbrs hpos σ p q) := by
  have hlog (i : Fin N) : Real.logb 2 (k : ℝ) < k := by
    have hk : 0 < k := hcard i ▸ Finset.card_pos.mpr ((hpos i).mono (Finset.filter_subset _ _))
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) (Nat.cast_pos.mpr hk)).2
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have hmono (i) : StrictMonoOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)) := by
    apply scaleSum_strictMonoOn
    rw [hcard i]
    exact_mod_cast (hcount i).trans (hlog i)
  have hcont (i) : ContinuousOn (scaleSum x nbrs i (hpos i)) (Set.Ioi (0 : ℝ)) := by
    apply continuousOn_finsetSum
    exact fun _ _ => (continuousOn_const.div continuousOn_id fun _ hσ => ne_of_gt hσ).neg.rexp
  have htop (i) : Tendsto (scaleSum x nbrs i (hpos i)) atTop (𝓝 (k : ℝ)) := by
    simpa only [hcard i] using scaleSum_tendsto_atTop x nbrs i (hpos i)
  have hzero (i) := scaleSum_tendsto_zero_right x nbrs i (hpos i)
  refine ⟨hmono, hcont, hzero, htop, ?_, ?_⟩
  · intro i
    obtain ⟨σ, hσ, heq⟩ := isPreconnected_Ioi.intermediate_value_Ioo (l₁ := 𝓝[>] (0 : ℝ))
      inf_le_right (le_principal_iff.mpr (eventually_gt_atTop 0)) (hcont i) (hzero i) (htop i)
      ⟨hcount i, hlog i⟩
    exact ⟨σ, ⟨hσ, heq⟩, fun τ hτ => (hmono i).injOn hτ.1 hσ (hτ.2.trans heq.symm)⟩
  · intro σ hσ
    have hA := (exists_unique_localScale_and_fuzzyGraph x nbrs k hcard hpos hcount σ hσ).1
    have hB (p q) := union_bounds (hA p q) (hA q p)
    exact ⟨fun p q => (hB p q).1, fun p q => (hB p q).2⟩

end WantedExt.Biology.FuzzyKnnSpikeGraphWanted
