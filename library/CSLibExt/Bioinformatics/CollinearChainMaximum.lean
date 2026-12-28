/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.CollinearChaining
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Ring

/-!
# Maximum total score of a collinear chain

The score table maximizes the sum of match scores plus the signed penalty times the sum of
consecutive gaps at each endpoint, with a quadratic bound on predecessor inspections.
-/

set_option autoImplicit false

namespace Cslib.Bioinformatics.CollinearChaining

private theorem chainScore_eq_sums (penalty : ℤ) (v : Anchor) (rest : List Anchor) :
    chainScore penalty v rest = ((v :: rest).map Anchor.weight).sum +
      penalty * ((List.zipWith gaps rest (v :: rest)).sum : ℕ) := by
  induction rest generalizing v with
  | nil => simp [chainScore]
  | cons u rest ih =>
    rw [chainScore, extension, ih]
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons, Nat.cast_add]
    ring

/-- For a finite set of matched rank pairs listed by nonincreasing first rank, the unique
score recorded at each anchor `v` is the maximum of the total match score plus the gap penalty
times the total number of gaps. Chains are listed backwards from `v`; in forward order both
ranks increase strictly and the larger number of intervening ranks at each step is below the
nonnegative integer `gapLimit`. A singleton is allowed even when `gapLimit = 0`.
For an anchor set `A`, the cost is at most `|A|²` predecessor inspections, excluding sorting
and bit costs. Distinct rank pairs, positive ranks, positive integer match scores and a negative
integer gap penalty specify the scoring setting; optimality and the cost bound hold without
these restrictions. Both conclusions are derived here.

The reporting convention is inclusive: a score equal to the threshold `θ` qualifies, including
250 when `θ = 250`. The theorem concerns scores, not block extraction.

Source: [Y. Wang et al., *MCScanX: a toolkit for detection and evolutionary analysis of gene
synteny and collinearity* (Materials and Methods, the MCScanX algorithm)][wang2012mcscanx]
(not read; unverified) -/
public theorem scoreTable_isGreatest_and_time_le_sq (gapLimit : ℕ) (penalty : ℤ)
    (anchors : List Anchor) (sorted : anchors.Pairwise (fun v u => u.first ≤ v.first))
    (_distinct : (anchors.map fun v => (v.first, v.second)).Nodup)
    (_positive : ∀ v ∈ anchors, 0 < v.first ∧ 0 < v.second ∧ 0 < v.weight)
    (_negative : penalty < 0) :
    let table := scoreTable gapLimit penalty anchors
    (∀ v ∈ anchors, ∃ s, (∀ t, (v, t) ∈ table.ret ↔ t = s) ∧
      IsGreatest {t : ℤ | ∃ rest : List Anchor, (∀ u ∈ rest, u ∈ anchors) ∧
        (v :: rest).IsChain (fun b a => Admissible gapLimit a b) ∧
        ((v :: rest).map Anchor.weight).sum +
          penalty * ((List.zipWith gaps rest (v :: rest)).sum : ℕ) = t} s) ∧
    table.time ≤ anchors.length ^ 2 := by
  obtain ⟨sound, complete⟩ := scoreTable_spec gapLimit penalty anchors sorted
  constructor
  · intro v hv
    obtain ⟨s, hs⟩ := complete v hv
    obtain ⟨⟨rest, hm, hc, he⟩, bound⟩ := (sound v s hs).2
    refine ⟨s, ?_, ⟨rest, hm, hc, (chainScore_eq_sums penalty v rest).symm.trans he⟩, ?_⟩
    · intro t
      constructor
      · intro ht
        obtain ⟨⟨ys, hy, cy, ey⟩, bound'⟩ := (sound v t ht).2
        exact le_antisymm (ey ▸ bound ys hy cy) (he ▸ bound' rest hm hc)
      · rintro rfl
        exact hs
    · rintro t ⟨xs, hx, hchain, rfl⟩
      rw [← chainScore_eq_sums]
      exact bound xs hx hchain
  · rw [sq]
    have h := scoreTable_time gapLimit penalty anchors
    have hle := Nat.mul_le_mul_left anchors.length (Nat.sub_le anchors.length 1)
    omega

end Cslib.Bioinformatics.CollinearChaining
