/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.AntipodalGrid.TwoGridGraph
import MathlibExt.GraphTheory.AntipodalGrid.GridParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MathlibExt.GraphTheory.AntipodalGrid

/-!
# Ramsey–Turán graphs from finite grids

We give counterexamples for arbitrarily large orders, as needed to refute the eventual
claim. We do not formalize the stronger asymptotic result cited in the statement.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.RamseyTuranKFourErdosProblem615Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #615, https://www.erdosproblems.com/615 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006952 (`EP-615`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The claim is required only for all sufficiently large `n` (weaker than for every `n`, so its
refutation is stronger); `log` is the natural logarithm and `indepNum` is Mathlib's independence
number. Compared with the formal-conjectures statement `ErdosProblems/615.lean` (equivalent; no code
imported).
-/

/-- Erdős Problem 615 (Erdős, Hajnal, Simonovits, Sós and Szemerédi): there is `c > 0` such that
for all large `n` every graph on `n` vertices with at least `(1/8 - c) n²` edges contains a `K₄` or
an independent set of at least `n / log n` vertices. -/
def ramseyTuranKFourLogIndependence : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
    (1 / 8 - c) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard →
      ¬ G.CliqueFree 4 ∨ (n : ℝ) / Real.log n ≤ G.indepNum

/--
Resolved false: Fox, Loh and Zhao proved `rt(n; 4, n e^{-f(n)}) ≥ (1/8 - o(1)) n²` whenever `f(n) =
o(√(log n / log log n))`; with `f(n) = log log n` this gives, for every `c > 0` and all large `n`,
`K₄`-free graphs with at least `(1/8 - c) n²` edges and no independent set of `n / log n` vertices;
erdosproblems.com/615 lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem
#615, https://www.erdosproblems.com/615 (status DISPROVED (LEAN)); resolution: J. Fox, P.-S. Loh and
Y. Zhao, The critical window for the classical Ramsey-Turán problem, Combinatorica (2015), 435-476,
erdosproblems.com/615: the answer is no; rt(n; 4, n e^{-f(n)}) ≥ (1/8 - o(1)) n² whenever f(n) =
o(√(log n / log log n)), https://www.erdosproblems.com/615.
-/
public theorem ramseyTuranKFourLogIndependence_refuted : ¬ ramseyTuranKFourLogIndependence := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  obtain ⟨t, d, ht, hd, hbig, hsize, hgap, hr⟩ := grid_parameters hc N
  obtain ⟨n, hn, hn', G, hfree, hi, he⟩ := two_grid (by omega : 0 < t) hd hr
  have he' : (1 / 8 - c) * (n : ℝ) ^ 2 ≤ G.edgeSet.ncard := by
    have h₁ : (↑(t - 3) : ℝ) * (n : ℝ) ^ 2 ≤ 8 * (t : ℝ) * G.edgeSet.ncard := by
      exact_mod_cast he
    rw [Nat.cast_sub ht, Nat.cast_ofNat] at h₁
    have ht' : 0 < t := by omega
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * (t : ℝ))
    linarith only [h₁, mul_le_mul_of_nonneg_right hgap (sq_nonneg (n : ℝ))]
  exact (below_log hbig hn hn' hi).not_ge ((hN n (hsize.trans hn) G he').resolve_left
    (not_not.mpr hfree))

end MathlibExt.GraphTheory.RamseyTuranKFourErdosProblem615Wanted
