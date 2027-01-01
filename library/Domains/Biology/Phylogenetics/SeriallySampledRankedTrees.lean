/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Domains.Biology.Phylogenetics.RankedTreeChildNetworks
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting fully ranked trees with serial samples

We use the backwards-in-time history encoding: tips carry fixed labels within each sampling
epoch, and binary vertices carry the order in which their two lineages merge. Positions in the
active list distinguish lineages, not an ordering of the children of a binary vertex. A merger
replaces the smaller position by the parent and removes the larger position. At a sampling epoch,
put the older samples first in label order, then the unmatched survivors in their previous order.
A matched sample is the unary parent of its assigned surviving subtree; an unmatched sample is a
new leaf. Thus the event data reconstruct the labeled tree, including the order of its branching
and sampling events. Conversely, cutting a ranked tree at its successive sampling epochs reads
off these same unordered pairs and partial bijections.

The cardinalities below count these data, not evaluations of a recursively postulated counting
formula. In particular, selecting two subsets does not specify a matching between them.
-/

@[expose] public section

open Finset MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.Phylogenetics.RankedTreeChildNetworks
  (rankedTreeCount rankedTreeCount_eq_card_rankedHistory)

namespace Domains.Biology.Phylogenetics.SeriallySampledRankedTrees

/-- For `n` lineages let `R(n)` be the product of `choose(k,2)` for `2 ≤ k ≤ n`; the empty
product is one. For a positive sample size this counts contemporaneous ranked labeled histories.

Sources: Gavryushkina, Welch and Drummond, *Recursive algorithms for phylogenetic tree counting*
(2013), “Serial sampling”, Definition 1 and the formula for `R`, doi:10.1186/1748-7188-8-26. -/
private theorem rankedTreeCount_eq_prod (n : ℕ) :
    rankedTreeCount n = ∏ k ∈ Icc 2 n, k.choose 2 := by
  rw [rankedTreeCount_eq_card_rankedHistory, card_rankedHistory]

/-- With `i` survivors after `d` binary coalescences, record the unordered pair at each step,
starting from `i+d` distinguishable lineages. With no steps the record is empty.

Sources: Gavryushkina, Welch and Drummond (2013), proof of Eq. (1), doi:10.1186/1748-7188-8-26. -/
def Mergers (i : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => LineagePair (i + d + 1) × Mergers i d

/-- The merger records for any fixed numbers of survivors and steps form a finite type.

Sources: Gavryushkina, Welch and Drummond (2013), proof of Eq. (1), doi:10.1186/1748-7188-8-26. -/
instance (i d : ℕ) : Finite (Mergers i d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ d _ =>
    exact inferInstanceAs (Finite (LineagePair (i + d + 1) × Mergers i d))

private theorem rankedCount_pos (i : ℕ) : 0 < rankedTreeCount i := by
  rw [rankedTreeCount_eq_prod]
  exact Finset.prod_pos fun _ hk => Nat.choose_pos (Finset.mem_Icc.mp hk).1

private theorem card_mergers_mul (i d : ℕ) (hi : 0 < i) :
    Nat.card (Mergers i d) * rankedTreeCount i = rankedTreeCount (i + d) := by
  induction d with
  | zero => simp [Mergers]
  | succ d ih =>
    change Nat.card (LineagePair (i + d + 1) × Mergers i d) * _ = _
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := LineagePair _), card_lineagePair,
      Nat.mul_assoc, ih]
    rw [← Nat.add_assoc]
    simp only [rankedTreeCount_eq_prod]
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ i + d + 1), Nat.mul_comm]

/-- For `1 ≤ i` surviving lineages, the number of ordered merger histories from `i+d` to `i`
is the exact natural quotient `R(i+d) / R(i)`, including `d=0`.

Sources: Gavryushkina, Welch and Drummond (2013), proof of Eq. (1), doi:10.1186/1748-7188-8-26. -/
theorem card_mergers (i d : ℕ) (hi : 0 < i) :
    Nat.card (Mergers i d) = rankedTreeCount (i + d) / rankedTreeCount i := by
  rw [← card_mergers_mul i d hi, Nat.mul_div_cancel _ (rankedCount_pos i)]

/-- A matching of size `j` between `i` distinguishable surviving lineages and `a` distinguishable
older labels is a pair of `j`-element subsets together with a bijection from the first to the
second. If either side has fewer than `j` elements the type is empty.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3, doi:10.1186/1748-7188-8-26.
The explicit label assignment is retained here. -/
abbrev Matching (i a j : ℕ) :=
  (s : {u : Finset (Fin i) // u.card = j}) ×
  (t : {v : Finset (Fin a) // v.card = j}) × (s.val ≃ t.val)

/-- For any numbers `i` of surviving lineages, `a` of older labels and `j` of matches, there are
`choose(i,j) choose(a,j) j!` partial matchings of size `j`; the factorial counts the bijections.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3, doi:10.1186/1748-7188-8-26.
The matching factor is derived here, not asserted by their Eq. (2). -/
theorem card_matching (i a j : ℕ) :
    Nat.card (Matching i a j) = i.choose j * a.choose j * j.factorial := by
  classical
  have h (s : {u : Finset (Fin i) // u.card = j}) (t : {v : Finset (Fin a) // v.card = j}) :
      Nat.card (s.val ≃ t.val) = j.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (s.val.equivOfCardEq (s.2.trans t.2.symm)),
      Fintype.card_coe, s.2]
  simp only [Matching, Nat.card_sigma, h, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

/-- After adding `a > 0` older samples to `i` survivors with `j ≤ i` matches there are
`a+(i-j)` active lineages. Natural subtraction truncates if invoked outside that range.

Sources: Gavryushkina, Welch and Drummond (2013), proof of Eq. (2), doi:10.1186/1748-7188-8-26. -/
def active (a : ℕ+) (i j : ℕ) : ℕ+ := ⟨a.val + (i - j), Nat.add_pos_left a.property _⟩

/-- At the boundary between a younger cohort of size `n > 0` and an older cohort of size `a > 0`,
a history with exactly `j` sampled ancestors consists of `q+1` survivors (`0 ≤ q < n`), their
ordered merger events, a size-`j` label matching, and a continuation `K` on the resulting lineages.

Sources: Gavryushkina, Welch and Drummond (2013), proofs of Eqs. (1)–(2),
doi:10.1186/1748-7188-8-26; the bijection in the matching is explicit here. -/
abbrev Boundary (K : ℕ+ → Type) (a n : ℕ+) (j : ℕ) :=
  (q : Fin n.val) × Mergers (q.val + 1) (n.val - (q.val + 1)) ×
    Matching (q.val + 1) a.val j × K (active a (q.val + 1) j)

/-- Fully ranked labeled trees, encoded by events backwards in time. The youngest cohort has
size `n > 0`; the positive sizes in `older` run from next youngest to oldest. With no older
epoch the history is an ordinary ranked labeled history. Otherwise choose the number `j` of
sampled ancestors (zero if `allow` is false, at most the smaller cohort size otherwise), record
the binary mergers and the matching at the boundary, then continue at the older epoch.

Sources: Gavryushkina, Welch and Drummond (2013), Definitions 1–3 and the backwards-time
decomposition in “Serial sampling”, doi:10.1186/1748-7188-8-26. -/
def History (allow : Bool) : List ℕ+ → ℕ+ → Type
  | [], n => RankedHistory n.val
  | a :: rest, n => (j : Fin ((if allow then min n.val a.val else 0) + 1)) ×
      Boundary (History allow rest) a n j.val

/-- At any positive youngest sample size and any finite list of earlier positive sample sizes,
both ordinary and sampled-ancestor ranked histories form a finite type.

Sources: Gavryushkina, Welch and Drummond (2013), “Serial sampling”, doi:10.1186/1748-7188-8-26. -/
instance (allow : Bool) (older : List ℕ+) (n : ℕ+) : Finite (History allow older n) := by
  induction older generalizing n with
  | nil => exact inferInstanceAs (Finite (RankedHistory n.val))
  | cons a rest ih =>
    let (k : ℕ+) : Finite (History allow rest k) := ih k
    unfold History
    infer_instance

/-- With one sampling epoch of any positive size `n`, both kinds of labeled trees have cardinality
`R(n)`. There is no later sample for a label at that epoch to be an ancestor of. At `n = 1` we
count the single labeled root with no mergers, so `S(1) = 1`. This is a base-case convention:
the isolated root has degree zero, so it is not among the vertices labeled by Definition 3's
literal degree rule.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3 and the base cases of Eqs. (1)–(2),
doi:10.1186/1748-7188-8-26. -/
theorem card_single_epoch (allow : Bool) (n : ℕ+) :
    Nat.card (History allow [] n) = rankedTreeCount n.val := by
  change Nat.card (RankedHistory n.val) = _
  rw [Nat.card_eq_fintype_card, rankedTreeCount_eq_card_rankedHistory]

/-- For `a,n > 0`, `j ≥ 0` and finite continuation types `K(k)` at every positive lineage count,
the number of boundary histories with exactly `j` sampled ancestors is the sum over `i=1,…,n`
of `R(n)/R(i)` times `choose(i,j) choose(a,j) j!` times the continuation count at `a+(i-j)`.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3 and the decomposition before
Eq. (2), doi:10.1186/1748-7188-8-26. The factor `j!` is derived here. -/
theorem card_boundary (K : ℕ+ → Type) [∀ k, Finite (K k)] (a n : ℕ+) (j : ℕ) :
    Nat.card (Boundary K a n j) = ∑ q : Fin n.val,
      rankedTreeCount n.val / rankedTreeCount (q.val + 1) *
        ((q.val + 1).choose j * a.val.choose j * j.factorial) *
        Nat.card (K (active a (q.val + 1) j)) := by
  rw [Boundary, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  have h : q.val + 1 + (n.val - (q.val + 1)) = n.val := by have := q.isLt; omega
  rw [Nat.card_prod, Nat.card_prod, card_matching, card_mergers _ _ (by omega), h]
  simp only [Nat.mul_assoc]

/-- For two successive positive cohort sizes `n` (younger) and `a` (older) and any list `rest`
of earlier positive cohorts in reverse chronological order, the ordinary tree count is the sum
for `i=1,…,n` of `R(n)/R(i)` times the ordinary count with `a+i` active lineages.

Sources: Gavryushkina, Welch and Drummond (2013), Eq. (1), doi:10.1186/1748-7188-8-26. -/
theorem card_ordinary (rest : List ℕ+) (a n : ℕ+) :
    Nat.card (History false (a :: rest) n) = ∑ q : Fin n.val,
      rankedTreeCount n.val / rankedTreeCount (q.val + 1) *
        Nat.card (History false rest (active a (q.val + 1) 0)) := by
  rw [History, Nat.card_sigma]
  change (∑ j : Fin 1, Nat.card (Boundary (History false rest) a n j.val)) = _
  simpa using card_boundary (History false rest) a n 0

/-- For two successive positive cohort sizes `n` (younger) and `a` (older), and any list `rest`
of earlier positive cohorts in reverse chronological order, sum over `i=1,…,n` and then
`j=0,…,min(i,a)`. Each term is `R(n)/R(i)` times `choose(i,j) choose(a,j) j!` times the
sampled-ancestor tree count on `a+(i-j)` active lineages and the remaining older cohorts.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3, doi:10.1186/1748-7188-8-26.
This corrects Eq. (2): the two selected sets must also be matched bijectively. -/
theorem card_sampled_ancestors (rest : List ℕ+) (a n : ℕ+) :
    Nat.card (History true (a :: rest) n) = ∑ q : Fin n.val,
      ∑ j ∈ range (min (q.val + 1) a.val + 1),
        rankedTreeCount n.val / rankedTreeCount (q.val + 1) *
          ((q.val + 1).choose j * a.val.choose j * j.factorial) *
          Nat.card (History true rest (active a (q.val + 1) j)) := by
  rw [History, Nat.card_sigma]
  simp only [card_boundary]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  let f (j : ℕ) := rankedTreeCount n.val / rankedTreeCount (q.val + 1) *
    ((q.val + 1).choose j * a.val.choose j * j.factorial) *
    Nat.card (History true rest (active a (q.val + 1) j))
  change (∑ j : Fin (min n.val a.val + 1), f j.val) = ∑ j ∈ range (min (q.val + 1) a.val + 1), f j
  rw [Fin.sum_univ_eq_sum_range f]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · exact Finset.range_mono (by have := q.isLt; omega)
  · intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_range] at hj
    have h : q.val + 1 < j := by omega
    simp [f, Nat.choose_eq_zero_of_lt h]
  · intros; rfl

/-- With two older and two younger labeled samples, exactly 21, 14 and 2 histories have zero,
one and two sampled ancestors, respectively. The total is 37. The double sum of the printed
Eq. (2), with its one-epoch base `R` but without the matching factorial, evaluates to 36.

Sources: Gavryushkina, Welch and Drummond (2013), Definition 3 and Eq. (2),
doi:10.1186/1748-7188-8-26. The counterexample is derived here. -/
theorem two_by_two_counterexample :
    Nat.card (Boundary (History true []) 2 2 0) = 21 ∧
    Nat.card (Boundary (History true []) 2 2 1) = 14 ∧
    Nat.card (Boundary (History true []) 2 2 2) = 2 ∧
    Nat.card (History true [2] 2) = 37 ∧
    (∑ q : Fin 2, ∑ j ∈ range (min (q.val + 1) 2 + 1),
      rankedTreeCount 2 / rankedTreeCount (q.val + 1) * ((q.val + 1).choose j * (2 : ℕ).choose j) *
        rankedTreeCount (2 + (q.val + 1 - j))) = 36 := by
  simp only [card_boundary, card_sampled_ancestors, card_single_epoch]
  decide

end Domains.Biology.Phylogenetics.SeriallySampledRankedTrees
