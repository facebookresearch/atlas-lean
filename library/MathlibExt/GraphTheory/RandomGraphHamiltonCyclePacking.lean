/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Packing Hamilton cycles in random graphs (Oberwolfach Reports 1/2011)

Oberwolfach workshop Combinatorics (2011), problem session, M. Krivelevich (conjecture of A. Frieze
and M. Krivelevich): for every `p = p(n)`, with high probability `G ~ G(n, p)` contains `⌊δ(G)/2⌋`
edge-disjoint Hamilton cycles.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes
public import MathlibExt.GraphTheory.HamiltonCyclePacking.NearComplete

import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.EndNumbers
import MathlibExt.GraphTheory.HamiltonCyclePacking.EndErrors
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogPacking
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open SimpleGraph MeasureTheory Measure unitInterval ProbabilityTheory Filter Topology

/-- For each `ε > 0`, eventually `packProb n p ≥ 1 - ε` for every edge probability with `0.49 log
n < n (1 - p) < (log n) ^ 70`. -/
private theorem packProb_dense_end (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, (49 / 100) * Real.log n / n < 1 - (p : ℝ) →
      (1 - (p : ℝ)) * n < Real.log n ^ 70 → 1 - ε ≤ packProb n p := by
  classical
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [pr_no_dense_cycles (ε / 2) (by positivity), pr_not_adaptable_of_size,
    end_errors hε, eventually_ge_atTop 100, hL.eventually_ge_atTop (10 ^ 12),
    hL.eventually_ge_atTop (Real.exp 40000),
    hL.eventually (eventually_pow_le_exp 1 402 (by norm_num : (0 : ℝ) < 1)),
    hL.eventually (eventually_pow_le_exp 100 402 (by norm_num : (0 : ℝ) < 3 / 4))]
    with n hbase had herr hn hl hx hpow hsmall p hq hq'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpw : Real.log n ^ 402 ≤ n := by
    change 1 * Real.log n ^ 402 ≤ Real.exp (1 * Real.log n) at hpow
    rwa [one_mul, one_mul, Real.exp_log hn0] at hpow
  obtain ⟨m, r, s, hs, he, h1, h2, h3, h4⟩ := end_size hn (l := Real.log n) rfl hl hx hpw
    ((div_lt_iff₀ hn0).mp hq).le hq'.le
  have hpre := hbase ⟨1 - r, by linarith [hs.r1], by linarith [hs.r0]⟩ h1
    (by change Real.log n ^ 70 ≤ (1 - (1 - r)) * n; rw [sub_sub_cancel]; exact h2)
  have hlog : 0 < Real.log n := by change 10 ^ 12 ≤ Real.log n at hl; linarith
  have hsub0 : 0 < r * (1 - s) := pos_of_mul_pos_left
    ((by positivity : 0 < Real.log n ^ 400 / 2).trans_le h3) hn0.le
  have hsub1 : r * (1 - s) ≤ 1 := (mul_le_of_le_one_right hs.r0.le
    (by linarith [hs.s0])).trans hs.r1
  obtain ⟨j, A, M, κ, c, hsize, hprob⟩ := exists_layer_size hl rfl hpw hsmall hsub0 hsub1 h3 h4
  have hfail := (hs.failure hpre (had hsize hprob)).trans herr
  rw [← he, ← pr_compl _ _ (fun S => ¬ Optimal S), sub_sub_cancel] at hfail
  refine le_packProb_of_pr p (le_trans (pr_mono p.2.1 p.2.2 fun S _ hbad hgood => ?_) hfail)
  obtain ⟨x, hmin, hcycles⟩ := hgood
  exact hbad ⟨x, hmin, hcycles.hasHamPacking (by omega)⟩

/-- For each `ε > 0`, eventually `packProb n p ≥ 1 - ε` uniformly over edge probabilities such
that `n p > 0.9 log n` and `n (1 - p) > 0.49 log n`. -/
private theorem packProb_bulk (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, (9 / 10) * Real.log n / n < (p : ℝ) →
      (49 / 100) * Real.log n / n < 1 - (p : ℝ) → 1 - ε ≤ packProb n p := by
  filter_upwards [packProb_sparse_range ε hε, packProb_dense_polylog ε hε, packProb_dense_end ε hε]
    with n h1 h2 h3 p hp hp'
  rcases lt_or_ge ((p : ℝ) * n) (Real.log n ^ 70) with h4 | h4
  · exact h1 p hp h4
  rcases lt_or_ge ((1 - (p : ℝ)) * n) (Real.log n ^ 70) with h5 | h5
  · exact h3 p hp' h5
  · exact h2 p h4 h5

/-- For every `ε > 0` there is an `N` such that `packProb n p ≥ 1 - ε` for every `n ≥ N` and
every edge probability `p ∈ [0, 1]`. -/
private theorem packProb_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : I, 1 - ε ≤ packProb n p := by
  filter_upwards [packProb_low ε hε, packProb_bulk ε hε, packProb_high ε hε] with n h1 h2 h3 p
  rcases le_or_gt (p : ℝ) ((9 / 10) * Real.log n / n) with hp | hp
  · exact h1 p hp
  rcases lt_or_ge ((49 / 100) * Real.log n / n) (1 - (p : ℝ)) with hp' | hp'
  · exact h2 p hp hp'
  · exact h3 p hp'

/-- For every sequence of edge probabilities `p`, the probability that `G(n, p n)` has `⌊δ / 2⌋`
pairwise edge-disjoint Hamiltonian spanning subgraphs tends to one, where `δ` denotes its minimum
degree. -/
theorem packing_tendsto (p : ℕ → I) : Tendsto (fun n => packProb n (p n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (packProb_uniform (ε / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn.le (p n)
  have h2 := packProb_le_one n (p n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking

namespace MathlibExt.GraphTheory.RandomGraphHamiltonCyclePackingOWR4791Problem008Wanted

/-!
Source: M. Krivelevich, problem session, in Combinatorics, Oberwolfach Reports 8 (2011), no. 1, p.
75, DOI 10.4171/OWR/2011/01. UnsolvedMath record UM-30001652 (`OWR-4791-008`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`G(n, p)` is Mathlib's binomial random graph `SimpleGraph.binomialRandom (Fin n) p`, for every `p :
ℕ → [0, 1]`. Hamilton cycles are `SimpleGraph.Walk.IsHamiltonianCycle` and edge-disjointness
compares edge lists.
-/

open Filter Topology unitInterval

/-- `G` contains `r` pairwise edge-disjoint Hamilton cycles. -/
def HasEdgeDisjointHamiltonCycles {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ (v : Fin r → Fin n) (C : ∀ i, G.Walk (v i) (v i)), (∀ i, (C i).IsHamiltonianCycle) ∧
    ∀ i j, i ≠ j → ∀ e ∈ (C i).edges, e ∉ (C j).edges

open Classical in
/-- The conjecture of Frieze and Krivelevich (Oberwolfach Report 1/2011, p. 75): for every edge
probability `p = p(n)`, with probability tending to `1` the binomial random graph
`G ~ G(n, p)` (Mathlib's `SimpleGraph.binomialRandom`) contains `⌊δ(G) / 2⌋` edge-disjoint
Hamilton cycles. -/
def hamiltonCyclePacking : Prop :=
  ∀ p : ℕ → I,
    Tendsto (fun n => (SimpleGraph.binomialRandom (Fin n) (p n)).real
      {G | HasEdgeDisjointHamiltonCycles G (G.minDegree / 2)}) atTop (𝓝 1)

open MeasureTheory MathlibExt.GraphTheory.HamiltonCyclePacking

/--
Resolved true: Kühn and Osthus (Theorem 1.10), combining their very dense case with the results of
Knox, Kühn and Osthus and of Krivelevich and Samotij, proved that for any `p = p(n)` asymptotically
almost surely `G(n, p)` contains `⌊δ/2⌋` edge-disjoint Hamilton cycles. Source: M. Krivelevich,
problem session, in Combinatorics, Oberwolfach Reports 8 (2011), no. 1, p. 75, DOI
10.4171/OWR/2011/01; resolution: D. Kühn and D. Osthus, Hamilton decompositions of regular
expanders: applications, J. Combin. Theory Ser. B 104 (2014), 1-27, arXiv:1203.0659, Theorem 1.10:
for any p = p(n), a.a.s. G_{n,p} contains ⌊δ(G_{n,p})/2⌋ edge-disjoint Hamilton cycles; the authors
credit the main contribution to Knox, Kühn and Osthus (Random Structures Algorithms 46 (2015)) and
Krivelevich and Samotij (SIAM J. Discrete Math. 26 (2012)), https://arxiv.org/abs/1203.0659.
-/
public theorem hamiltonCyclePacking_holds : hamiltonCyclePacking := by
  intro p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (packing_tendsto p) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact measureReal_mono fun G hG => hG.exists_walks hn

end MathlibExt.GraphTheory.RandomGraphHamiltonCyclePackingOWR4791Problem008Wanted
