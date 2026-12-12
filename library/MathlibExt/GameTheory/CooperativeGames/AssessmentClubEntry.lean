/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Coordinated entry into a fixed assessment pool -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssessmentClubEntry
open Finset

/-- **Profitable entry by a nonempty group of outside members.** The existing club has
positive assessment weight $W$. Each outside member $i$ has weight $w_i>0$ and values
membership at $v_i$. All entrants join at once. The club collects deficit $D>0$ in
proportion to weights of all members *after* entry. An entrant must strictly improve
over remaining outside for zero. Existing members' bills fall; their separate approval
is not a constraint. The empty group is not an entry proposal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, concerns financing a public
project. The weighted assessment and group-entry rule are defined here. -/
def willing {I : Type*} (w v : I → ℝ) (W D : ℝ) (S : Finset I) :=
  S.Nonempty ∧ ∀ i ∈ S, D * w i / (W+∑ j ∈ S, w j) < v i

/-- **Which groups can overcome individual reluctance to enter the pool?** In a finite
outside roster, take any positive headcount $k$. For each actual per-weight benefit
$r_i=v_i/w_i>0$ with at least $k$ candidates of at least that ratio, consider the
largest combined weight of $k$ such candidates. A profitable group of that size exists
exactly if some tested ratio times the existing weight plus its eligible maximal weight
(in parentheses) is strictly greater than the deficit. A maximizing eligible roster
at a passing ratio suffices even if it does not contain the candidate defining that
ratio. Thus the least passing size is the least headcount of a profitable group. It may
exceed one even though every member of that group strictly prefers the joint move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, treats project financing.
The joint entry-size test with heterogeneous weights is derived here. -/
theorem threshold {I : Type*} (pool : Finset I) (v w : I → ℝ) (W D : ℝ)
    (weight : ∀ i ∈ pool, 0 < w i) (old : 0 < W) (deficit : 0 < D) :
    let r := fun i => v i / w i; let E := fun i => pool.filter fun j => r i ≤ r j
    let size := fun S : Finset I => ∑ j ∈ S, w j
    let fits := fun k => ∃ S ⊆ pool, S.card=k ∧ willing w v W D S
    let passes := fun k => 0 < k ∧ ∃ i ∈ pool, 0 < r i ∧
      ∃ T ∈ (E i).powersetCard k, (∀ U ∈ (E i).powersetCard k, size U ≤ size T) ∧
        D < r i * (W + size T)
    (∀ k, fits k ↔ passes k) ∧
      (∀ k i, 0 < k → i ∈ pool → 0 < r i → ∀ T ∈ (E i).powersetCard k,
        D < r i * (W + size T) → willing w v W D T) ∧
      ∀ k, IsLeast {j | fits j} k ↔ passes k ∧ ∀ j < k,¬passes j := by
  classical
  intro r E size fits passes
  have pos S (inside : S ⊆ pool) : 0 < W + size S := add_pos_of_pos_of_nonneg old
    (sum_nonneg (fun i hi => (weight i (inside hi)).le))
  have law S (inside : S ⊆ pool) i (mem : i ∈ S) :
      D * w i / (W + size S) < v i ↔ D < r i * (W + size S) := by
    rw [div_lt_iff₀ (pos S inside)]; dsimp only [r]; have wp := weight i (inside mem)
    constructor
    · intro l; apply lt_of_mul_lt_mul_right (a := w i) _ wp.le
      calc D * w i < v i * (W + size S) := l
           _ = v i / w i * (W + size S) * w i := by field_simp
    · intro l; have h := mul_lt_mul_of_pos_right l wp
      have e : v i / w i * (W + size S) * w i=v i * (W + size S) := by field_simp
      linarith only [h, e]
  have good k i (kp : 0 < k) (_ : i ∈ pool) (_ : 0 < r i) T (et : T ∈ (E i).powersetCard k)
      (enough : D < r i * (W + size T)) : willing w v W D T := by
    obtain ⟨te, card⟩ := mem_powersetCard.mp et
    have inc : T ⊆ pool := fun j hj => (mem_filter.mp (te hj)).1
    refine ⟨card_pos.mp (card ▸ kp), ?_⟩; intro j hj
    exact (law T inc j hj).2 (enough.trans_le (mul_le_mul_of_nonneg_right
      (mem_filter.mp (te hj)).2 (pos T inc).le))
  have eq k : fits k ↔ passes k := by
    constructor
    · rintro ⟨S, inc, card, ne, all⟩; obtain ⟨i, si, least⟩ := exists_min_image S r ne
      have valid := (law S inc i si).1 (all i si)
      have rp : 0 < r i := pos_of_mul_pos_left (deficit.trans valid) (pos S inc).le
      have cand : S ∈ (E i).powersetCard k := mem_powersetCard.mpr
        ⟨fun j sj => mem_filter.mpr ⟨inc sj, least _ sj⟩, card⟩
      obtain ⟨T, mem, mx⟩ := exists_max_image ((E i).powersetCard k) size ⟨S, cand⟩
      exact ⟨card ▸ card_pos.mpr ne, i, inc si, rp, T, mem, mx, valid.trans_le
        (mul_le_mul_of_nonneg_left (by linarith only [mx S cand]) rp.le)⟩
    · rintro ⟨kp, i, wi, rp, T, et, _, enough⟩; obtain ⟨te, card⟩ := mem_powersetCard.mp et
      exact ⟨T, fun j hj => (mem_filter.mp (te hj)).1, card, good _ _ kp wi rp _ et enough⟩
  refine ⟨eq, good, ?_⟩; intro k; constructor
  · rintro ⟨yes, minimal⟩; exact ⟨(eq _).1 yes, fun j lt hit => lt.not_ge (minimal ((eq _).2 hit))⟩
  · rintro ⟨yes, minimal⟩; refine ⟨(eq _).2 yes, ?_⟩
    intro j hit; exact le_of_not_gt (fun lt => minimal j lt ((eq _).1 hit))

end MathlibExt.GameTheory.AssessmentClubEntry
