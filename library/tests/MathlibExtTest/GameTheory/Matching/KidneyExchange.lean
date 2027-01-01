/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.KidneyExchange
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Tests for kidney exchange pools, allocations and individual rationality

The compatibility graph of Figure 1 of Ashlagi and Roth (Theoretical Economics 9 (2014), p. 824):
hospital `a` has the pairs `a₁` and `a₂`, hospital `b` the pairs `b₁` and `b₂`. Pair number `i`
is `(i, i)`, patient `i` with donor `i`, and donor `i` is compatible with patient `j` for `(i, j)`
among `(a₁, a₂)`, `(a₂, a₁)`, `(a₂, b₁)`, `(b₁, b₂)` and `(b₂, a₂)`. So `[a₁, a₂]` is an exchange
of size 2 and `[a₂, b₁, b₂]` an exchange of size 3, and they share `a₂`.

* The four pairs form an exchange pool, and its compatibility graph has exactly the five edges
  above.
* `[a₁, a₂]` and `[a₂, b₁, b₂]` are exchanges; `[a₁, b₁]` (no edge), `[a₁]` (too short),
  `[a₁, a₂, a₁]` (a repeated pair) and `[a₂, b₂, b₁]` (edges against their direction) are not.
* Each of the two exchanges alone is an allocation, but not both together; they match three and
  two pairs.
* `{[a₁, a₂]}` is not `3`-efficient in the whole pool, since `{[a₂, b₁, b₂]}` matches more
  pairs; in hospital `a`'s pool it is `3`-efficient, hence `3`-maximal. The empty allocation is
  not `3`-maximal.
* With size limit `3`, the allocation `{[a₂, b₁, b₂]}` is not individually rational: hospital
  `a` can match both of its pairs on its own, while the allocation matches only `a₂` among them.
* The allocation `{[a₁, a₂]}` is individually rational for every size limit, since the
  compatibility graph of hospital `b`'s pool has no exchange.
* The set of pairs `a₂`, `b₁` and `b₂` matched by `{[a₂, b₁, b₂]}` is the vertex set of a family
  of vertex-disjoint cycles of lengths between `2` and `3`, but of no family of vertex-disjoint
  cycles of length `2`: a cycle of length `2` through `b₁` would need an edge back from `b₂` to
  `b₁`.
-/

namespace MathlibExtTest.GameTheory.Matching.KidneyExchange

open MathlibExt.GameTheory.Matching.KidneyExchange
open MathlibExt.Combinatorics.CyclePacking (IsPackable)

-- Patient–donor pairs: patient `i` with donor `i`.
abbrev Pair := Fin 4 × Fin 4

-- The pairs of Figure 1.
abbrev a₁ : Pair := (0, 0)
abbrev a₂ : Pair := (1, 1)
abbrev b₁ : Pair := (2, 2)
abbrev b₂ : Pair := (3, 3)

-- Donor `d` can give a kidney to patient `p`.
def compatible (d p : Fin 4) : Prop :=
  (d, p) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 0), (1, 2), (2, 3), (3, 1)]

instance instDecidableRelCompatible : DecidableRel compatible :=
  fun d p => by unfold compatible; infer_instance

-- The hospitals' pools and the program.
def poolA : Finset Pair := {a₁, a₂}
def poolB : Finset Pair := {b₁, b₂}

def program : KidneyExchangeProgram (Fin 2) (Fin 4) (Fin 4) where
  pool h := if h = 0 then poolA else poolB
  pairwise_disjoint_pool := by
    intro h h' hne
    fin_cases h <;> fin_cases h' <;> first | exact absurd rfl hne | decide

def twoCycle : List Pair := [a₁, a₂]
def threeCycle : List Pair := [a₂, b₁, b₂]

example : program.pairs = {a₁, a₂, b₁, b₂} := by decide

example : IsExchangePool compatible program.pairs := by decide

-- The compatibility graph of the pool has exactly the five edges of Figure 1.
example (u v : Pair) : (compatibilityGraph compatible program.pairs).Adj u v ↔
    (u, v) ∈ [(a₁, a₂), (a₂, a₁), (a₂, b₁), (b₁, b₂), (b₂, a₂)] := by
  revert u v
  decide

example : IsExchange (compatibilityGraph compatible program.pairs) twoCycle := by decide
example : IsExchange (compatibilityGraph compatible program.pairs) threeCycle := by decide
example : ¬ IsExchange (compatibilityGraph compatible program.pairs) [a₁, b₁] := by decide
example : ¬ IsExchange (compatibilityGraph compatible program.pairs) [a₁] := by decide
example : ¬ IsExchange (compatibilityGraph compatible program.pairs) [a₁, a₂, a₁] := by decide
example : ¬ IsExchange (compatibilityGraph compatible program.pairs) [a₂, b₂, b₁] := by decide

example : IsAllocation (compatibilityGraph compatible program.pairs) {twoCycle} := by decide
example : IsAllocation (compatibilityGraph compatible program.pairs) {threeCycle} := by decide
example : ¬ IsAllocation (compatibilityGraph compatible program.pairs) {twoCycle, threeCycle} := by
  decide

example : (matched {threeCycle} program.pairs).card = 3 := by decide
example : (matched {twoCycle} program.pairs).card = 2 := by decide
example : matched {threeCycle} poolA = {a₂} := by decide

-- `{[a₁, a₂]}` is not `3`-efficient in the whole pool: `{[a₂, b₁, b₂]}` matches more pairs.
example : ¬ IsKEfficient compatible program.pairs 3 {twoCycle} :=
  fun h => h.2.2 {threeCycle} (by decide) (by decide) (by decide)

-- In hospital `a`'s pool, `{[a₁, a₂]}` matches both pairs, so it is `3`-efficient and `3`-maximal.
theorem twoCycle_isKEfficient_poolA : IsKEfficient compatible poolA 3 {twoCycle} := by
  refine ⟨by decide, by decide, fun M' _ _ => ?_⟩
  have h₁ : (matched M' poolA).card ≤ 2 := (Finset.card_le_card (matched_subset M' poolA)).trans
    (by decide)
  have h₂ : (matched {twoCycle} poolA).card = 2 := by decide
  omega

example : IsKMaximal compatible poolA 3 {twoCycle} := twoCycle_isKEfficient_poolA.isKMaximal

-- The empty allocation is not `3`-maximal.
example : ¬ IsKMaximal compatible program.pairs 3 ∅ :=
  fun h => h.2.2 {twoCycle} (by decide) (by decide) (by decide)

-- `{[a₂, b₁, b₂]}` is not individually rational: hospital `a` matches both pairs on its own.
example : ¬ program.IsIndividuallyRational compatible 3 {threeCycle} := by
  rintro ⟨-, h⟩
  exact h 0 {twoCycle} (by decide) (by decide) (by decide)

-- In the compatibility graph of hospital `b`'s pool only `b₁` has an outgoing edge.
theorem eq_b₁_of_adj_poolB :
    ∀ u v : Pair, (compatibilityGraph compatible poolB).Adj u v → u = b₁ := by
  decide

-- So hospital `b`'s pool has no exchange: all pairs of one would be `b₁`.
theorem not_isExchange_poolB (c : List Pair) :
    ¬ IsExchange (compatibilityGraph compatible poolB) c := by
  rintro ⟨hlen, hnd, hadj⟩
  have h₀ := eq_b₁_of_adj_poolB _ _ (hadj 0 (by omega))
  have h₁ := eq_b₁_of_adj_poolB _ _ (hadj 1 (by omega))
  have := (hnd.getElem_inj_iff (hi := (by omega : 0 < c.length))
    (hj := (by omega : 1 < c.length))).1 (h₀.trans h₁.symm)
  omega

-- `{[a₁, a₂]}` is individually rational for every size limit.
example (k : ℕ) : program.IsIndividuallyRational compatible k {twoCycle} := by
  refine ⟨by decide, fun h Mₕ hMₕ _ => ?_⟩
  fin_cases h
  · -- Hospital `a`: the allocation already matches both of its pairs.
    have h₁ : (matched Mₕ poolA).card ≤ 2 :=
      (Finset.card_le_card (matched_subset Mₕ poolA)).trans (by decide)
    have h₂ : (matched {twoCycle} poolA).card = 2 := by decide
    change ¬ (matched {twoCycle} poolA).card < (matched Mₕ poolA).card
    omega
  · -- Hospital `b`: its pool has no exchange, so `Mₕ` matches none of its pairs.
    change IsAllocation (compatibilityGraph compatible poolB) Mₕ at hMₕ
    have hempty : matched Mₕ poolB = ∅ := by
      ext v
      simp only [mem_matched, Finset.notMem_empty, iff_false, not_and, not_exists]
      exact fun _ c hc _ => not_isExchange_poolB c (hMₕ.1 c hc)
    change ¬ (matched {twoCycle} poolB).card < (matched Mₕ poolB).card
    simp [hempty]

-- The pairs matched by `{[a₂, b₁, b₂]}` are packed by cycles of lengths between `2` and `3`.
example : IsPackable (compatibilityGraph compatible program.pairs) 3
    (({a₂, b₁, b₂} : Finset Pair) : Set Pair) :=
  (isPackable_iff_exists_isAllocation _ 3 _).2 ⟨{threeCycle}, by decide, by decide, by decide⟩

-- With size limit `2` they are not: `b₁` would lie on an exchange of size `2`, whose other pair is
-- both the head of the edge out of `b₁`, so `b₂`, and the tail of the edge into `b₁`, so `a₂`.
example : ¬ IsPackable (compatibilityGraph compatible program.pairs) 2
    (({a₂, b₁, b₂} : Finset Pair) : Set Pair) := by
  rw [isPackable_iff_exists_isAllocation]
  rintro ⟨M, hM, hk, hS⟩
  obtain ⟨c, hc, hb₁⟩ := (hS b₁).1 (by decide)
  obtain ⟨hlen, -, hadj⟩ := hM.1 c hc
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 (le_antisymm (hk c hc) hlen)
  have h₀ := hadj 0 (by simp)
  have h₁ := hadj 1 (by simp)
  clear hadj hlen hc hS hk hM
  revert x y
  decide

end MathlibExtTest.GameTheory.Matching.KidneyExchange
