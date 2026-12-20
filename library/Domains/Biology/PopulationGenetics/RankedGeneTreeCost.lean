/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.PopulationGenetics.RankedGeneTree

/-!
# Arithmetic cost of ranked-tree probability evaluation

The input consists of the two labeled merger orders and the species divergence ages, not
precomputed rates, LCAs, transition weights or rankings. A finite program independent of
input size has random access to an initially zero work memory. One instruction costs one
step, including exact real arithmetic, exponential, comparison and indexed memory access.
This is an arithmetic-operation model: no assertion about bit lengths, numerical stability,
accuracy or the bit complexity of evaluating exponential functions is implicit.

Source: T. Stadler and J. H. Degnan, Algorithms for Molecular Biology 7, 7 (2012),
Corollaries 4–5 and “An algorithm” (not read; unverified). <https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree.Cost

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- Input layout: word zero holds `n`; each successive block of five words contains the
smaller/larger indices of the next pair in each of the species and gene histories, then the
divergence age. Other words start at zero. A single ordering of a tree also presents its
unranked topology; the unranked algorithm is not given the list of its rankings. -/
noncomputable def input {n : ℕ} (S : DatedTree n) (G : RankedHistory n) : ℕ → ℝ
  | 0 => n
  | a + 1 => if h : a / 5 < n - 1 then
      let i : Fin (n - 1) := ⟨a / 5, h⟩
      let s := (S.history i).1.map Fin.valEmbedding
      let g := (G i).1.map Fin.valEmbedding
      match a % 5 with
      | 0 => s.min.getD 0
      | 1 => s.max.getD 0
      | 2 => g.min.getD 0
      | 3 => g.max.getD 0
      | _ => S.age i
    else 0

/-- Row-major output-table address (digits bounded by `n`). Tags separate tables from one
another and from word zero, which holds the final probability. -/
def slot (n tag i j k : ℕ) : ℕ := 1 + ((tag * (n + 1) + i) * (n + 1) + j) * (n + 1) + k

/-- The RAM has output the ranked probability, LCA bounds, counts per population, total
rates, finite transition weights and DP rows. Within an epoch the state depends only on the
total prefix length `q`, not on how many of those events fell in earlier epochs. -/
def Outputs {n : ℕ} (S : DatedTree n) (G : RankedHistory n) (mem : ℕ → ℝ) : Prop :=
  mem 0 = rankedProbability S G ∧
  (∀ r < n - 1, mem (slot n 0 r 0 0) = minimumLineages S G r) ∧
  (∀ (e : Fin (n - 2)) (q : ℕ), q < n → fits (epoch S e).1 G q →
    (∀ z < (epoch S e).1.length,
      mem (slot n 1 e q z) = occupancy G q (((epoch S e).1).getD z ∅)) ∧
    mem (slot n 2 e q 0) = totalRate (epoch S e).1 G q ∧
    (∀ m, q + m < n → mem (slot n 3 e q m) = intervalMass (epoch S e).1 G q m (epoch S e).2)) ∧
  ∀ r < n - 1, ∀ ℓ ∈ Finset.Icc 1 n, mem (slot n 4 r ℓ 0) = boundaryMass S G r ℓ

end Domains.Biology.PopulationGenetics.RankedGeneTree.Cost
