/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.LocalSurvival
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Locality from a uniform two-cluster estimate at a fixed density -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech Filter Topology ProductBondPercolation
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

/-- **Locality from a vanishing two-cluster bound.** Suppose countable locally finite connected
transitive graphs converge locally, with uniform
ball-volume lower bound $g^r$ for some $g>1$. Fix a density $p$ strictly between the limit's
critical probability and one. If, on subcritical approximants, the probability that an edge
separates two clusters of at least $n$ vertices is bounded eventually by $Q_n\to0$, then the
approximating thresholds are eventually at most $p$.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem eventually_pc_le_of_separation {V : ℕ → Type*} {W : Type*} [∀ i, Countable (V i)]
    [Countable W] [Infinite W] (Gs : ∀ i, SimpleGraph (V i)) (G : SimpleGraph W)
    [∀ i, (Gs i).LocallyFinite] [G.LocallyFinite] (hc : G.Connected) (ht : G.IsVertexTransitive)
    (hcs : ∀ i, (Gs i).Connected) (hts : ∀ i, (Gs i).IsVertexTransitive)
    (hloc : ConvergesLocally Gs G) (o : W) (os : ∀ i, V i) {g : ℝ} (hg : 1 < g)
    (hvol : ∀ᶠ i in atTop, ∀ r : ℕ, g ^ r ≤ (({v | (Gs i).dist (os i) v ≤ r} : Set _).ncard : ℝ))
    (p : ℝ≥0) (hp : (p : ℝ) < 1) (hpG : criticalProb G < (p : ℝ)) (Q : ℕ → ℝ)
    (hQ : ∀ n, 0 ≤ Q n) (hlim : Tendsto Q atTop (𝓝 0))
    (hsep : ∀ n, ∀ᶠ i in atTop, (p : ℝ) < criticalProb (Gs i) →
      ∀ x y, (Gs i).Adj x y → (bernoulliProductMeasure (E := Sym2 (V i)) p hp.le).real
        (separateLarge (Gs i) x y n) ≤ Q n) : ∀ᶠ i in atTop, criticalProb (Gs i) ≤ (p : ℝ) := by
  classical
  let θ := rootSurvival G p hp.le o
  have hpos := (criticalProb_mem_unit G).1.trans_lt hpG
  have hden := mul_pos hpos (sub_pos.mpr (hpG.trans hp))
  have hθ : 0 < θ := (div_pos (sub_pos.mpr hpG) hden).trans_le
    (meanField_rootSurvival G hc ht o p hp.le hpG)
  by_contra h
  have hbad := (not_eventually.mp h).mono fun i hi => lt_of_not_ge hi
  have hbound (k r : ℕ) : θ ^ 2 ≤ 1 / g ^ k + (p : ℝ) * Q (r + 1) / (1 - p) / (p : ℝ) ^ k := by
    obtain ⟨N, hN⟩ := hloc r
    obtain ⟨i, hi, hiN, hvi, hsi⟩ :=
      (hbad.and_eventually ((eventually_ge_atTop N).and (hvol.and (hsep (r + 1))))).exists
    obtain ⟨e, he⟩ := hN i hiN (os i) o
    have hx : e ⟨os i, by simp⟩ = ⟨o, by simp⟩ := Subtype.ext he
    have htail := survival_le_tail_of_ball_iso hc e.symm (by simp [← hx]) p hp.le
    exact (pow_le_pow_left₀ hθ.le htail 2).trans (clusterTail_sq_le (Gs i) (hcs i) (hts i)
      (os i) (zero_lt_one.trans hg) hvi p hpos hp hi (hQ _) (hsi hi) k)
  have hk (k : ℕ) : θ ^ 2 ≤ 1 / g ^ k := by
    have hh := ((((hlim.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).div_const
      (1 - (p : ℝ))).div_const ((p : ℝ) ^ k)).const_add (1 / g ^ k)
    simpa only [mul_zero, zero_div, add_zero] using
      ge_of_tendsto hh (Eventually.of_forall (hbound k))
  have hg0 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hg)
  exact (sq_pos_of_pos hθ).not_ge (ge_of_tendsto hg0 (Eventually.of_forall fun k => by
    change θ ^ 2 ≤ (g ^ k)⁻¹
    rw [← one_div]
    exact hk k))

end MathlibExt.Probability.PercolationLocality
