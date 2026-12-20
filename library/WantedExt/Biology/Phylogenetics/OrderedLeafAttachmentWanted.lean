/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.OrderedLeafAttachment
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ordered leaf attachment: bijection, restriction and sampling

`ola_bijection` asks for one equivalence realising both algorithms, not just an equality of
cardinalities. Its domain forgets the order of children, but its two specifications quantify
over every drawing. The tree count alone is `nat_card_rootedBinaryTree`.

`ola_prefix` identifies each entry in the smaller tree where the corresponding leaf arrives.
`ola_linear` concerns the indexed operations, not evaluation of Lean functions. For the Gibbs
walk, `ola_gibbs_uniform` conditions on the slot choices, and `ola_gibbs_mean` averages over
those choices. The time is a stopping time, not a deterministic mixing cutoff.
-/

public section

namespace Domains.Biology.Phylogenetics.OrderedLeafAttachment

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped Nat

/-- On a drawing with each of `0,…,n-1` occurring once, `n ≥ 2`, the list of internal labels
is a permutation of `-1,…,-(n-1)`: no missing labels and no repetitions.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.2.1, Proposition 6)][richman2025ola]. -/
theorem_wanted ola_internalLabels (n : ℕ) (t : PlaneTree.On (Finset.range n)) :
    2 ≤ n → (indexClades t.val {}).2.2.splits.Perm
      ((List.range (n - 1)).map fun j => -((j : ℤ) + 1))

/-- **Ordered leaf attachment bijection.** For `n ≥ 2`, unordered rooted binary topologies
with leaves labelled bijectively by `0,…,n-1` correspond to integer vectors with entry `i`
strictly between `-i` and `i`, for `1 ≤ i < n`. On every drawing, the forward map reads the
sibling labels on successive deletions. Its inverse sends a vector to precisely the topology
whose parent and sibling table is built by the indicated insertions. The first entry is zero;
the two cardinalities are the product of the first `n-1` odd numbers, or `(2n-3)!!`.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§2.2, Eq. (1) and Theorem 1; §§4.3–4.4, Theorems 7 and
9)][richman2025ola]. -/
theorem_wanted ola_bijection (n : ℕ) (hn : 2 ≤ n) :
    (∃ Φ : RootedBinaryTree (Finset.range n) ≃ Code n,
      (∀ t : PlaneTree.On (Finset.range n), ∀ j : Fin (n - 1),
        (Φ (Quotient.mk _ t) j).val = (encodeOLA n t.val).1 j) ∧
      (∀ (a : Code n) (t : PlaneTree.On (Finset.range n)),
        Φ.symm a = Quotient.mk _ t ↔ (decodeOLA a).links = (indexClades t.val {}).2.2.links)) ∧
    (∀ a : Code n, (a ⟨0, by omega⟩).val = 0) ∧
    Nat.card (RootedBinaryTree (Finset.range n)) = Nat.card (Code n) ∧
    Nat.card (Code n) = ∏ j ∈ Finset.range (n - 1), (2 * j + 1) ∧
    (∏ j ∈ Finset.range (n - 1), (2 * j + 1)) = (2 * n - 3)‼

/-- For a drawing on `0,…,n-1` with `n ≥ 2`, restriction to the first `k` leaves, `1 ≤ k ≤ n`,
gives a drawing on those leaves whose code is the first `k-1` entries of the original code.
If `k ≥ 2`, the last leaf `i = k-1` in this restriction has parent `-i` and its sibling is
labelled by entry `i` of the original code. At `k = 1` the prefix is empty.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.2.1, proof of Proposition 6; §4.3, Algorithm 2 and
Proposition 8)][richman2025ola]. -/
theorem_wanted ola_prefix (n : ℕ) (t : PlaneTree.On (Finset.range n)) (k : ℕ) (hkn : k ≤ n) :
    2 ≤ n → 1 ≤ k →
    ∃ u : PlaneTree.On (Finset.range k), restrictLeavesBelow k t.val = some u.val ∧
      (∀ j : Fin (k - 1), (encodeOLA k u.val).1 j =
        (encodeOLA n t.val).1 ⟨j.val, by omega⟩) ∧
      ∀ j : Fin (n - 1), j.val + 2 = k →
        (indexClades u.val {}).2.2.links (j.val + 1) =
          some (-((j.val : ℤ) + 1), (encodeOLA n t.val).1 j)

/-- With direct addressing by signed labels, one constant times `n` bounds the work of both
encoding any tree on `n ≥ 2` taxa (including indexing it) and decoding any valid code.
Work counts vertex visits, loop iterations and link writes, each a bounded number of word
operations. The counters use a fused traversal for the two labelling rules.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (§4.5, Theorems 10 and 11)][richman2025ola]. -/
theorem_wanted ola_linear :
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      (∀ t : PlaneTree.On (Finset.range n), (encodeOLA n t.val).2 ≤ C * n) ∧
      (∀ a : Code n, (decodeOLA a).work ≤ C * n)

/-- Start with any code for `n ≥ 2` leaves. Conditional on any schedule of `t` updates visiting
all entries `2,…,n-1`, independent uniform redraws in the respective integer intervals give
each unordered topology probability `1 / (number of topologies)`. Count draw sequences for
one representative of the target, not the different drawings of that topology. For `n = 2`
no update is needed.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (Appendix C.1, Theorem 12 and proof)][richman2025ola]. -/
theorem_wanted ola_gibbs_uniform (n : ℕ) (a : Code n) (t : ℕ)
    (s : Fin t → Fin (n - 1)) (target : PlaneTree.On (Finset.range n)) :
    2 ≤ n → CoversFreeEntries (n := n) s →
    (Nat.card {draw : (u : Fin t) → Entry ((s u).val + 1) //
      (decodeOLA (resampleOLA a s draw)).links = (indexClades target.val {}).2.2.links} : ℝ) /
      Nat.card ((u : Fin t) → Entry ((s u).val + 1)) =
        1 / (Nat.card (RootedBinaryTree (Finset.range n)) : ℝ)

/-- Choose one of the `n-1` slots independently and uniformly at each step, including the
forced first slot. For each `n ≥ 2` the expected time to cover slots `2,…,n-1` is the
convergent sum over `t ≥ 0` of the fractions of length-`t` schedules still missing such a slot.
These expectations grow as `Θ(n log n)`; at `n = 2` the sum is zero.

Source: [H. Richman, C. Zhang and F. A. Matsen IV, *Vector encoding of phylogenetic trees by
ordered leaf attachment* (Appendix C.1, Theorem 12 and proof)][richman2025ola]. -/
theorem_wanted ola_gibbs_mean :
    ∃ E : ℕ → ℝ, (∀ n : ℕ, 2 ≤ n → HasSum (fun t : ℕ =>
      (Nat.card {s : Fin t → Fin (n - 1) // ¬ CoversFreeEntries (n := n) s} : ℝ) /
        Nat.card (Fin t → Fin (n - 1))) (E n)) ∧
      E =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n)

end Domains.Biology.Phylogenetics.OrderedLeafAttachment
