/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import Domains.Biology.Phylogenetics.AstralQuartetModel

@[expose] public section

namespace WantedExt.Biology.AstralManyTaxonLowerBoundWanted

open scoped BigOperators Interval

open Domains.Biology.Phylogenetics.AstralQuartetModel

-- A tree is observed through its displayed quartet splits, not through a rooting.
local notation "QuartetData" => (fun n : ℕ => Finset (Fin n × Fin n × Fin n × Fin n))

open Classical in
/-- **Many-taxon lower bound for exact ASTRAL.** For every $\rho,a\in(0,1)$
there are $f_0>0$ and an integer $n_0\ge 4$ such that, for every integer
$n\ge n_0$, every $0<f\le f_0$, and any fixed choice among quartet-score
maximizers, there is a binary species tree on $n$ leaves with shortest
unrooted branch $f$ for which the following holds. For every positive integer
$m\le (a/5)(\log(n)/f^2)$, exact ASTRAL on $m$ independent, error-free
unrooted gene trees from the multispecies coalescent returns an incorrect
unrooted topology with probability at least $1-\rho$. Here $\log$ is natural.

Shubhanshu Shekhar, Sebastien Roch, and Siavash Mirarab, “Species Tree
Estimation Using ASTRAL: How Many Genes Are Enough?”, arXiv:1704.06831,
Theorem 2.3; IEEE/ACM Transactions on Computational Biology and
Bioinformatics 15 (2018), 1738–1747. -/
theorem_wanted astralStar_many_taxa_lower_bound
    (ρ a : ℝ) (_hρ : ρ ∈ Set.Ioo 0 1) (_ha : a ∈ Set.Ioo 0 1) :
    ∃ f₀ : ℝ, 0 < f₀ ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ f : ℝ, 0 < f → f ≤ f₀ →
      ∀ estimate : (m : ℕ) → (Fin m → QuartetData n) → QuartetData n,
        IsExactAstral estimate →
        ∃ (t : List (Finset (Fin n))) (len : Finset (Fin n) → ℝ),
          IsBinaryHierarchy t ∧ HasShortestUnrootedBranch t len f ∧
          ∀ m : ℕ, 0 < m →
            (m : ℝ) ≤ (a / 5) * (Real.log (n : ℝ) / f ^ 2) →
            1 - ρ ≤ ∑ g : Fin m → QuartetData n,
              if estimate m g = unrootedQuartets t.toFinset then (0 : ℝ)
              else ∏ i : Fin m, mscGeneProbability t len (g i)

end WantedExt.Biology.AstralManyTaxonLowerBoundWanted
