/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace WantedExt.Biology.AstralFourTaxonLowerBoundWanted

open scoped BigOperators

open Classical in
/-- **Four-taxon lower bound for exact ASTRAL.** For every $\epsilon \in [0,1/2)$ there
are constants $f_0>0$ and $d_\epsilon>0$ such that, for every species quartet with
merged internal branch length $0<f\le f_0$ in coalescent units and every nonnegative
integer $m\le \frac{d_\epsilon}{f^2}$, exact ASTRAL returns a wrong quartet with
probability at least $\epsilon$.

The $m$ gene quartets are independent and observed without error. Each of the two
discordant topologies has probability $q=\frac{e^{-f}}{3}$, and the species topology
has probability $1-2q$. Exact ASTRAL selects a topology of maximum observed count,
choosing uniformly among maximizers in a tie.

Source: Shubhanshu Shekhar, Sebastien Roch, and Siavash Mirarab, “Species Tree
Estimation Using ASTRAL: How Many Genes Are Enough?”, IEEE/ACM Transactions on
Computational Biology and Bioinformatics 15 (2018), 1738–1747; arXiv:1704.06831v2,
Theorem 2.2. -/
theorem_wanted four_taxon_error_lower_bound (ε : ℝ)
    (_hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2 : ℝ)) :
    ∃ f₀ dε : ℝ, 0 < f₀ ∧ 0 < dε ∧
      ∀ (s : Fin 3) (f : ℝ) (_hf : 0 < f) (_hf₀ : f ≤ f₀)
        (m : ℕ) (_hm : (m : ℝ) ≤ dε / f ^ 2),
        let q : ℝ := Real.exp (-f) / 3
        let mass (x : Fin m → Fin 3) : ℝ :=
          ∏ i : Fin m, if x i = s then 1 - 2 * q else q
        let score (x : Fin m → Fin 3) (t : Fin 3) : ℕ :=
          (Finset.univ.filter (fun i : Fin m => x i = t)).card
        let winners (x : Fin m → Fin 3) : Finset (Fin 3) :=
          Finset.univ.filter (fun t : Fin 3 => ∀ u : Fin 3, score x u ≤ score x t)
        ε ≤ ∑ x : Fin m → Fin 3,
          mass x * ((((winners x).erase s).card : ℝ) / ((winners x).card : ℝ))

end WantedExt.Biology.AstralFourTaxonLowerBoundWanted
