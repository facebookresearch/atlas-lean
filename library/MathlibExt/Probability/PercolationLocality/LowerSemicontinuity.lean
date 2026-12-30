/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.LocalFlux
public import MathlibExt.Probability.PercolationLocality.TransitiveSharpness
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Lower semicontinuity of the critical probability and subcritical two-point decay -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open Filter ProductBondPercolation ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

/-- **Lower semicontinuity of the bond threshold.** For a locally convergent sequence of
countable, connected, locally finite, vertex-transitive graphs with a limit having the same
properties, the thresholds satisfy $p_c(G)\le\liminf_n p_c(G_n)$.

Source: The nearest-neighbor semicontinuity conclusion in [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.2, equation (1.4))][DuminilCopinTassion2016Sharpness], expressed in bond density. -/
theorem criticalProb_le_liminf {V : ℕ → Type*} {W : Type*} {Gs : ∀ n, SimpleGraph (V n)}
    {G : SimpleGraph W} [∀ n, Countable (V n)] [∀ n, (Gs n).LocallyFinite] [Countable W]
    [G.LocallyFinite] (hconn : ∀ n, (Gs n).Connected) (hc : G.Connected)
    (htrans : ∀ n, (Gs n).IsVertexTransitive) (ht : G.IsVertexTransitive)
    (hloc : ConvergesLocally Gs G) :
    criticalProb G ≤ liminf (fun n => criticalProb (Gs n)) atTop := by
  classical
  obtain ⟨o⟩ := hc.nonempty
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n => (criticalProb_mem_unit (Gs n)).2)
  by_cases hpos : 0 ≤ a
  · let p : ℝ≥0 := ⟨a, hpos⟩
    have hp : p ≤ 1 := (ha.trans_le (criticalProb_mem_unit G).2).le
    rw [← fluxThreshold_eq_criticalProb G ht o] at ha
    obtain ⟨S, ho, hφ⟩ := exists_flux_lt_one_of_lt_threshold G o p hp ha
    let r := S.sup (G.dist o)
    obtain ⟨N, hN⟩ := hloc (r + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨v⟩ := (hconn n).nonempty
    obtain ⟨e, he⟩ := hN n hn v o
    have hroot : e ⟨v, by simp⟩ = ⟨o, by simp⟩ := Subtype.ext he
    obtain ⟨T, hv, heq⟩ := transfer_flux_certificate hc (hconn n) p hp S ho
      (fun x hx => Finset.le_sup (f := G.dist o) hx) e.symm (by simp [← hroot])
    exact le_criticalProb_of_flux_lt_one (Gs n) (htrans n) p hp T hv (heq.trans_lt hφ)
  · exact Eventually.of_forall fun n => (le_of_not_ge hpos).trans (criticalProb_mem_unit (Gs n)).1

/-- **Subcritical two-point decay at the growth rate.** If a connected countable locally
finite vertex-transitive graph has radius-$n$ ball volumes at least $g^n$ around $o$, then
at every density strictly below $p_c$ the infimum of the two-point function on pairs at
distance at most $k$ is at most $g^{-k}$.

Source: Local proof for lower semicontinuity of the percolation threshold; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.2, equation (1.4))][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem inf_twoPoint_le_of_lt_criticalProb {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (hc : G.Connected) (ht : G.IsVertexTransitive) (o : V) {g : ℝ} (hg : 0 < g)
    (hvol : ∀ n : ℕ, g ^ n ≤ (({y | G.dist o y ≤ n} : Set V).ncard : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hlt : (p : ℝ) < criticalProb G) (k : ℕ) :
    (⨅ xy : {z : V × V // G.dist z.1 z.2 ≤ k}, twoPoint G p hp xy.val.1 xy.val.2) ≤ 1 / g ^ k :=
  inf_twoPoint_le_of_summable G p hp hc o hg hvol
    (summable_twoPoint_of_lt_criticalProb G ht o p hp hlt) k

end MathlibExt.Probability.PercolationLocality
