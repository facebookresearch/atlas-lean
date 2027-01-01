/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List linear Hadwiger conjecture
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ListHadwigerLinearBoundWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OPG-59943`), CC BY 4.0. -/

/-- A branch-set model of a complete graph minor: `t` nonempty, connected, pairwise disjoint
vertex sets, with an edge between each two distinct branch sets. -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ branch : Fin t → Set V,
    (∀ i, (branch i).Nonempty) ∧
      (∀ i, (G.induce (branch i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (branch i) (branch j)) ∧
      ∀ i j, i ≠ j →
        ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

/-- A graph is `k`-list-colorable when every assignment of lists of exactly `k` natural-number
colors admits a proper coloring chosen from those lists. -/
def IsListColorable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ lists : V → Finset ℕ, (∀ v, (lists v).card = k) →
    ∃ color : V → ℕ,
      (∀ v, color v ∈ lists v) ∧
        ∀ u v, G.Adj u v → color u ≠ color v

/-- The linear list Hadwiger conjecture: there is an absolute constant `c ≥ 1` such that, for every
`t ≥ 1`, every finite `K_t`-minor-free graph is `c * t`-list-colorable.

The constant is taken to be a natural number. The conventional parameter range is `1 ≤ t`.
-/
def conjecture : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        ¬ HasCliqueMinor G t → IsListColorable G (c * t)

/--
`conjecture` in full, as a statement: there is a natural number `c ≥ 1` such that, for every
`t ≥ 1`, every finite graph with no `K_t` minor (`HasCliqueMinor`) is `c * t`-list-colorable
(`IsListColorable`).

Kawarabayashi and Mohar (2007) posed it; their 2005 preprint (IMFM Ljubljana Preprint Series 43,
979) numbers it Conjecture 1.3. Norin and Postle (2023, abstract) write: "While Hadwiger's
conjecture does not hold for list-coloring, the linear weakening is conjectured to be true." and
prove that every graph with no `K_t` minor is `O(t (log t)^β)`-list-colorable for every `β > 1/4`.
OpenAI's manuscript "A linear list-coloring bound in terms of the Hadwiger number" (23 September
2026, released in the openai/math repository, unrefereed) writes in its abstract: "This resolves the
Linear List Hadwiger conjecture affirmatively." The preprint of Gu and Xu (arXiv:2610.01946v2,
October 2026, unrefereed) writes in its abstract: "we obtain a shorter and somewhat more accessible
proof of the conjecture."

Source: K. Kawarabayashi and B. Mohar, A relaxed Hadwiger's Conjecture for list colorings, J.
Combin. Theory Ser. B 97 (2007), no. 4, 647–651, https://doi.org/10.1016/j.jctb.2006.11.002
(Conjecture 1.3 in the preprint version, IMFM Ljubljana Preprint Series 43 (2005), 979); S. Norin
and L. Postle, Connectivity and choosability of graphs with no `K_t` minor, J. Combin. Theory Ser. B
158 (2023), 283–300, https://doi.org/10.1016/j.jctb.2021.02.001, abstract; OpenAI, A linear
list-coloring bound in terms of the Hadwiger number (manuscript, 23 September 2026), openai/math
commit 231fff3d84,
https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/A-linear-list-coloring-bound-in-terms-of-the-Hadwiger-number-September-23-2026/paper.pdf,
abstract; Y. Gu and R. Xu, A shorter proof of the linear list Hadwiger conjecture,
arXiv:2610.01946v2 (2026), abstract.

Sources: One of the sources given here is OpenAI's published material (the openai/math repository at revision 231fff3d), which we have not read, so we have not checked the statement against it. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ListHadwigerLinearBoundWanted
