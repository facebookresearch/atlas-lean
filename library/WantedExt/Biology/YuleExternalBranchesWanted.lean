/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorial.Basic
public import WantedExt.Biology.SpeciationCountsWanted

/-!
# External branch lengths of Yule histories

A *history* of size `n` is a full binary rooted tree with `n` leaves whose `n - 1` internal nodes
carry distinct ranks `1, …, n - 1`, decreasing along every path from the root to a leaf; an
*ordered history* also orders the two subtrees of each internal node. A split history
`h : SplitHistory n` of `WantedExt.Biology.SpeciationCountsWanted` encodes an ordered history:
`yuleTree n h` starts from one leaf and, for `e = 0, …, n - 2` in turn, splits the leaf of index
`h e` (from the left) into an internal node labelled `e + 1` with two leaves. Under the Yule model
a history of size `n` is the shape of a uniformly random ordered history.

The internal node of `yuleTree n h` labelled `a` has rank `n - a`, and the length of an external
branch, one that ends in a leaf, is the rank of its parent.

Forgetting the left-right order of the subtrees takes an ordered history to its history, which
is a ranked tree shape of `MathlibExt.Biology.PopulationGenetics.Coalescent`. A history `t` with
`c` cherries has `2 ^ (n - 1 - c)` plane embeddings: exchanging the two subtrees at a cherry leaves
an ordered history unchanged, while exchanging them at any other internal node changes it, the
internal ranks being distinct.

## Main definitions

* `externalLengths n t`: the distinct external branch lengths `ℓ₁ > ℓ₂ > ⋯`, in decreasing order.
* `yuleProb n E`: the Yule probability of a property `E` of split histories of size `n`.
* `toRankedHistory n h`: the ranked labelled history of the ordered history `yuleTree n h`.
* `yuleShape m h`: the ranked tree shape of `yuleTree (m + 1) h`, its history with the left-right
  order of the subtrees forgotten.

## Main statements

* `longest_external_branch_law`: the distribution function and the point probabilities of the
  longest external branch length `ℓ₁`, a recurrence for the joint law of `ℓ₁, …, ℓ_k`, and the
  range `⌈n/2⌉ ≤ ℓ₁ ≤ n - 1`.
* `card_yuleShape_eq`: a ranked tree shape with `m + 1` leaves and `c` cherries is the history of
  exactly `2 ^ (m - c)` ordered histories, and its Yule probability is `2 ^ (m - c) / m!`.

## References

* F. Disanto and M. Fuchs, *Distribution of External Branch Lengths in Yule Histories*, The
  Electronic Journal of Combinatorics 30(3) (2023), #P3.23, https://doi.org/10.37236/11438;
  preprint arXiv:2208.04804v1, Sections 2 and 3 and Equation (12). Section 2 states the number of
  plane embeddings and the Yule probability of a history, citing N. A. Rosenberg, Ann. Comb. 10
  (2006), 129–146.
-/

@[expose] public section

namespace WantedExt.Biology.YuleExternalBranchesWanted

open WantedExt.Biology.SpeciationCountsWanted (SplitHistory yuleTree lineage)
open MathlibExt.Biology.PopulationGenetics.Coalescent (RankedHistory RankedTreeShape)

/-- **External branch lengths of a Yule history.** For a binary tree `t` whose internal nodes are
labelled by natural numbers, `externalLengths n t` lists, in decreasing order, the numbers `ℓ < n`
for which some leaf `i < n` of `t` has its parent labelled `n - ℓ`, the label of the parent of the
`i`-th leaf being the last entry of `lineage t i`. For the ordered history `yuleTree n h`, whose
internal node labelled `a` has rank `n - a` (the root is labelled `1` and has rank `n - 1`, and
ranks decrease along every path from the root to a leaf), the length of an external branch, one
that ends in a leaf, is the rank of its parent; so `externalLengths n (yuleTree n h)` lists the
distinct external branch lengths `ℓ₁ > ℓ₂ > ⋯` of the history. The two leaves of a cherry give one
length.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23; arXiv:2208.04804v1, Section 2. -/
def externalLengths (n : ℕ) (t : BinaryTree ℕ) : List ℕ :=
  (List.range n).reverse.filter fun ℓ => ∃ i < n, (lineage t i).getLast? = some (n - ℓ)

/-- **Yule probability of a property of split histories.** `yuleProb n E` is the number of split
histories `h : SplitHistory n` with the property `E`, divided by `(n - 1)!`. A split history
encodes an ordered history, the plane-embedded history `yuleTree n h`, and there are `(n - 1)!`
split histories, a count that `longest_external_branch_law` states. Under the Yule model a
history of size `n` is the shape of a uniformly random ordered history, so for a property of the
history that does not depend on the left-right order of the subtrees, `yuleProb n E` is its
probability `p_n(E)` under the Yule model.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23; arXiv:2208.04804v1, Sections 2
and 3. -/
noncomputable def yuleProb (n : ℕ) (E : SplitHistory n → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (n - 1).factorial

/-- **Laws of the external branch lengths of a Yule history.** For `n ≥ 3`, let `ℓ₁ > ℓ₂ > ⋯` be
the distinct external branch lengths `externalLengths n (yuleTree n h)` of the ordered history
encoded by a split history `h`, and write `p_n` for the Yule probability `yuleProb n`, under which
`h` is uniform. There are `(n - 1)!` split histories, and:

1. for `⌈n/2⌉ ≤ u ≤ n - 1`, `p_n(ℓ₁ ≤ u) = u! (u - 1)! / ((2u - n)! (n - 1)!)`, the event
   `ℓ₁ ≤ u` being that every external branch length is at most `u`;
2. for `⌈n/2⌉ ≤ s ≤ n - 1`,
   `p_n(ℓ₁ = s) = (s - 1)! (s - 2)! (4ns + s - n² - n - 3s²) / ((2s - n)! (n - 1)!)`;
3. for `k ≥ 2` and `n > s₁ > s₂ > ⋯ > s_k`, the event `ℓ₁ = s₁, …, ℓ_k = s_k` being that
   `s₁, …, s_k` are the first `k` lengths,
   `p_n(ℓ₁ = s₁, …, ℓ_k = s_k) = 2 (n - s₁) / (n - 1) · p_{n-1}(ℓ₁ = s₂, …, ℓ_{k-1} = s_k)
   + (n - s₁) (n - s₁ - 1) / ((n - 1) (n - 2)) · p_{n-2}(ℓ₁ = s₂, …, ℓ_{k-1} = s_k)`;
4. for `k ≥ 1`, `p_n(ℓ_k = s)` is the sum of `p_n(ℓ₁ = s₁, …, ℓ_{k-1} = s_{k-1}, ℓ_k = s)` over
   `n > s₁ > ⋯ > s_{k-1} > s`;
5. every history has an external branch and `⌈n/2⌉ ≤ ℓ₁ ≤ n - 1`, with `ℓ₁ = n - 1` exactly when a
   child of the root is a leaf, and both bounds are attained.

Here `⌈n/2⌉` is `(n + 1) / 2`.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23, https://doi.org/10.37236/11438;
read in the preprint arXiv:2208.04804v1: Section 2 (histories, ordered histories and their
number, and the length of an external branch), Section 3 (Equations (3)–(9), Proposition 1, and
the bounds on `ℓ₁` stated after Equation (5)) and Equation (12) of Section 4. The
characterization of `ℓ₁ = n - 1` and the attainment of both bounds are derived here. -/
public theorem_wanted longest_external_branch_law (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (SplitHistory n) = (n - 1).factorial ∧
    (∀ u : ℕ, (n + 1) / 2 ≤ u → u ≤ n - 1 →
      yuleProb n (fun h => ∀ s ∈ externalLengths n (yuleTree n h), s ≤ u) =
        (u.factorial : ℝ) * (u - 1).factorial /
          (((2 * u - n).factorial : ℝ) * (n - 1).factorial)) ∧
    (∀ s : ℕ, (n + 1) / 2 ≤ s → s ≤ n - 1 →
      yuleProb n (fun h => [s] <+: externalLengths n (yuleTree n h)) =
        ((s - 1).factorial : ℝ) * (s - 2).factorial *
            (4 * (n : ℝ) * s + s - (n : ℝ) ^ 2 - n - 3 * (s : ℝ) ^ 2) /
          (((2 * s - n).factorial : ℝ) * (n - 1).factorial)) ∧
    (∀ (s₁ s₂ : ℕ) (rest : List ℕ), (s₁ :: s₂ :: rest).Pairwise (· > ·) → s₁ < n →
      yuleProb n (fun h => (s₁ :: s₂ :: rest) <+: externalLengths n (yuleTree n h)) =
        2 * ((n : ℝ) - s₁) / ((n : ℝ) - 1) *
            yuleProb (n - 1)
              (fun h => (s₂ :: rest) <+: externalLengths (n - 1) (yuleTree (n - 1) h)) +
          ((n : ℝ) - s₁) * ((n : ℝ) - s₁ - 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) *
            yuleProb (n - 2)
              (fun h => (s₂ :: rest) <+: externalLengths (n - 2) (yuleTree (n - 2) h))) ∧
    (∀ k s : ℕ, 1 ≤ k →
      yuleProb n (fun h => (externalLengths n (yuleTree n h))[k - 1]? = some s) =
        ∑ T ∈ (Finset.Ioo s n).powersetCard (k - 1),
          yuleProb n (fun h => (T.sort (· ≥ ·) ++ [s]) <+: externalLengths n (yuleTree n h))) ∧
    (∀ h : SplitHistory n, ∃ ℓ₁ : ℕ, (externalLengths n (yuleTree n h)).head? = some ℓ₁ ∧
      (n + 1) / 2 ≤ ℓ₁ ∧ ℓ₁ ≤ n - 1 ∧
      (ℓ₁ = n - 1 ↔
        ∃ (a : ℕ) (t : BinaryTree ℕ),
          yuleTree n h = .node a .nil t ∨ yuleTree n h = .node a t .nil)) ∧
    (∃ h : SplitHistory n, (externalLengths n (yuleTree n h)).head? = some ((n + 1) / 2)) ∧
    (∃ h : SplitHistory n, (externalLengths n (yuleTree n h)).head? = some (n - 1))

/-- **The ranked labelled history of an ordered history.** Label the `n` leaves of the ordered
history `yuleTree n h` by `0, …, n - 1` from left to right. Read backward in time, the
coalescence at step `i < n - 1`, among `n - i` lineages ordered from left to right, undoes the
split `e = n - 2 - i`: it merges the adjacent lineages at positions `h e` and `h e + 1`.
`toRankedHistory n h` records these pairs in the encoding of `RankedHistory n`, where the merged
lineage takes the smaller position and the other lineages keep their order.

Source: introduced here, to read the ordered histories of F. Disanto and M. Fuchs, "Distribution
of External Branch Lengths in Yule Histories", The Electronic Journal of Combinatorics 30(3)
(2023), #P3.23; arXiv:2208.04804v1, Section 2, as ranked labelled histories. -/
def toRankedHistory (n : ℕ) (h : SplitHistory n) : RankedHistory n := fun i =>
  have hi := i.isLt
  have hp : (h ⟨n - 2 - i, by omega⟩ : ℕ) < n - 1 - i := by
    have := (h ⟨n - 2 - i, by omega⟩).isLt
    simp only at this
    omega
  ⟨{⟨h ⟨n - 2 - i, by omega⟩, by omega⟩, ⟨h ⟨n - 2 - i, by omega⟩ + 1, by omega⟩},
    Finset.card_pair (by simp [Fin.ext_iff])⟩

/-- **The ranked tree shape of an ordered history.** `yuleShape m h` is the ranked tree shape of
the ranked labelled history `toRankedHistory (m + 1) h`: the history of the ordered history
`yuleTree (m + 1) h`, with the left-right order of its subtrees forgotten, as a ranked tree shape
with `m + 1` leaves sampled at the same time.

Source: introduced here, for the histories of F. Disanto and M. Fuchs, "Distribution of External
Branch Lengths in Yule Histories", The Electronic Journal of Combinatorics 30(3) (2023), #P3.23;
arXiv:2208.04804v1, Section 2. -/
def yuleShape (m : ℕ) (h : SplitHistory (m + 1)) : RankedTreeShape (m + 1) 1 :=
  (toRankedHistory (m + 1) h).rankedTreeShape

open scoped Classical in
/-- **Plane embeddings and Yule probability of a history.** Let `t` be a ranked tree shape with
`m + 1` leaves and `c = t.cherries` cherries. Exactly `2 ^ (m - c)` split histories `h` of size
`m + 1`, that is ordered histories `yuleTree (m + 1) h`, have the history `t`
(`yuleShape m h = t`), and consequently the Yule probability of the history `t` is
`yuleProb (m + 1) (yuleShape m · = t) = 2 ^ (m - c) / m!`. This is the probability of the history
with its ranks and without left-right orientation, not that of one ordered history and not that
of a shape without ranks.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23, https://doi.org/10.37236/11438;
read in the preprint arXiv:2208.04804v1, Section 2: for a history `t` of `n` leaves with `c(t)`
cherries, `2^{n-1-c(t)}` is the number of plane embeddings of `t` and `2^{n-1-c(t)}/(n-1)!` its Yule
probability, which the authors cite from N. A. Rosenberg, Ann. Comb. 10 (2006), 129–146. Here
`n = m + 1`. -/
public theorem_wanted card_yuleShape_eq (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    (Finset.univ.filter fun h : SplitHistory (m + 1) => yuleShape m h = t).card =
        2 ^ (m - t.cherries) ∧
      yuleProb (m + 1) (fun h => yuleShape m h = t) = (2 : ℝ) ^ (m - t.cherries) / m.factorial

/-! ### Small cases -/

-- There are `3! = 6` split histories of size `4`.
example : Fintype.card (SplitHistory 4) = (4 - 1).factorial := by decide

-- Always splitting the leftmost leaf gives a caterpillar, with lengths `3 > 2 > 1`.
example : externalLengths 4 (yuleTree 4 fun _ => 0) = [3, 2, 1] := by decide

-- Splitting both children of the root gives the balanced history, with lengths `2 > 1`.
example : externalLengths 4 (yuleTree 4 fun e => if e.val = 2 then 2 else 0) = [2, 1] := by
  decide

-- Both histories of size `3` have lengths `2 > 1`.
example : ∀ h : SplitHistory 3, externalLengths 3 (yuleTree 3 h) = [2, 1] := by decide

-- For `n = 4`, two of the six ordered histories have `ℓ₁ ≤ 2`: `2! 1! / (0! 3!) = 1 / 3`.
example : (Finset.univ.filter fun h : SplitHistory 4 =>
    ∀ s ∈ externalLengths 4 (yuleTree 4 h), s ≤ 2).card = 2 := by decide

-- For `n = 4`, four of the six ordered histories have `ℓ₁ = 3`: `2! 1! 4 / (2! 3!) = 2 / 3`.
example : (Finset.univ.filter fun h : SplitHistory 4 =>
    [3] <+: externalLengths 4 (yuleTree 4 h)).card = 4 := by decide

-- The same probability through `yuleProb`.
example : yuleProb 4 (fun h => [3] <+: externalLengths 4 (yuleTree 4 h)) = 2 / 3 := by
  have h : (Finset.univ.filter fun h : SplitHistory 4 =>
      [3] <+: externalLengths 4 (yuleTree 4 h)).card = 4 := by decide
  rw [yuleProb, h]
  norm_num [Nat.factorial]

-- The caterpillar of size `4` has one cherry: `card_yuleShape_eq` counts `2 ^ (3 - 1) = 4` plane
-- embeddings of its history.
example : (toRankedHistory 4 fun _ => 0).cherries = 1 := by decide

-- The balanced history of size `4` has two cherries: `card_yuleShape_eq` counts `2 ^ (3 - 2) = 2`
-- plane embeddings of it.
example : (toRankedHistory 4 fun e => if e.val = 2 then 2 else 0).cherries = 2 := by decide

end WantedExt.Biology.YuleExternalBranchesWanted
