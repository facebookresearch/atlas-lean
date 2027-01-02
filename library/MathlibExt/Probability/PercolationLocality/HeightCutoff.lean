/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HeightTailBound

/-! # Uniform upper-height cutoffs below criticality -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter Topology
open scoped NNReal

universe u v

/-- **Uniform upper-height cutoff.** For fixed degree bound, exponential growth lower bound,
positive lower density bound and tolerance, one finite threshold $H$ for the modular weight works
for every subcritical graph in this class. No confinement of the paths and no unimodularity
assumption are imposed.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_uniform_upper_cutoff (d : ℕ) {g b ε : ℝ} (hg : 1 < g) (hb : 0 < b) (hε : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {V : Type u} {A : Type v} [Countable V] (G : SimpleGraph V)
      [G.LocallyFinite] (m : V → V → A), G.Connected → MarkTransitive G m → ∀ o : V,
      (∀ z, G.degree z ≤ d) → (∀ r : ℕ, g^r ≤ (({z | G.dist o z ≤ r} : Set V).ncard : ℝ)) →
      ∀ (p : ℝ≥0) (hp : p ≤ 1), b ≤ p → (p : ℝ) < criticalProb G →
      (bernoulliProductMeasure p hp).real
        (unrestrictedHit G (modularRatio (markedAut G m)) o H) < ε := by
  let δ := ε^3 / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have decay : Tendsto (fun k : ℕ => 1/g^k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hg)
  obtain ⟨k,hk⟩ := (decay.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨l,hl⟩ := (decay.eventually (gt_mem_nhds (mul_pos hδ (pow_pos hb k)))).exists
  let C := ((d : ℝ)+1)^(k+l)
  let N := (d+1)^(k+l+(k+l))
  have hC : 1 ≤ C := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  let a := C + 1 + (N : ℝ)/(δ*b^N)
  have hn₀ : 0 ≤ (N : ℝ)/(δ*b^N) := div_nonneg (Nat.cast_nonneg _) (mul_pos hδ (pow_pos hb N)).le
  have ha : C < a := by dsimp only [a]; linarith
  have ha₀ : 0 < a := zero_lt_one.trans (hC.trans_lt ha)
  have hn : (N : ℝ)/a/b^N ≤ δ := by
    rw [div_le_iff₀ (pow_pos hb N), div_le_iff₀ ha₀, mul_comm (δ*b^N)]
    apply (div_le_iff₀ (mul_pos hδ (pow_pos hb N))).mp
    dsimp only [a]; linarith
  refine ⟨C*a, one_le_mul_of_one_le_of_one_le hC (hC.trans ha.le), ?_⟩
  intro V A hCount G hLocal m hc ht o hd hv p hp hbp hsub
  have bound := unrestricted_cube_le G m hc ht o hd (zero_lt_one.trans hg) hv p hp hsub
    hb hbp hδ k l hk hl a ha
  by_contra! h
  have hpow := pow_le_pow_left₀ hε.le h 3
  apply (show 4*δ < ε^3 by dsimp [δ]; linarith only [show 0 < ε^3 by positivity]).not_ge
  exact hpow.trans (bound.trans ((add_le_add le_rfl hn).trans_eq (by ring)))

end MathlibExt.Probability.PercolationLocality
