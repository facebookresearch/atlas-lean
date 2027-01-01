/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic

/-!
# Relations with evenly distributed pairs: expansion and closure of bad sets
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*}

open Classical in
/-- The number of ordered pairs `(x, y)` in `X × Y` for which `Q x y` holds. -/
noncomputable def pairCount (Q : V → V → Prop) (X Y : Finset V) : ℕ :=
  #{e ∈ X ×ˢ Y | Q e.1 e.2}

open Classical in
/-- The ordered pair count is the sum over first coordinates of the numbers of related second
coordinates. -/
theorem pairCount_eq_sum (Q : V → V → Prop) (X Y : Finset V) :
    pairCount Q X Y = ∑ x ∈ X, #{y ∈ Y | Q x y} := by
  unfold pairCount
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

open Classical in
/-- The ordered pair count is the sum over second coordinates of the numbers of related first
coordinates. -/
theorem pairCount_eq_sum' (Q : V → V → Prop) (X Y : Finset V) :
    pairCount Q X Y = ∑ y ∈ Y, #{x ∈ X | Q x y} := by
  unfold pairCount
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- Enlarging a relation can only increase its ordered pair counts. -/
theorem pairCount_mono {Q Q' : V → V → Prop} (h : ∀ x y, Q x y → Q' x y) (X Y : Finset V) :
    pairCount Q X Y ≤ pairCount Q' X Y := by
  classical
  unfold pairCount
  refine card_le_card fun e he => ?_
  rw [mem_filter] at he ⊢
  exact ⟨he.1, h _ _ he.2⟩

open Classical in
/-- If every related pair from `X` to `Y` gives an unordered pair in `F`, the ordered count is at
most twice the size of `F`. -/
theorem pairCount_le_of_mem {n : ℕ} {Q : Fin n → Fin n → Prop} {F : Finset (Sym2 (Fin n))}
    {X Y : Finset (Fin n)} (h : ∀ x ∈ X, ∀ y ∈ Y, Q x y → s(x, y) ∈ F) :
    pairCount Q X Y ≤ 2 * #F := by
  unfold pairCount
  refine card_le_mul_card_image_of_maps_to (f := fun e : Fin n × Fin n => s(e.1, e.2))
    (fun e he => ?_) 2 fun e _ => ?_
  · obtain ⟨h3, h4⟩ := mem_filter.mp he
    obtain ⟨h5, h6⟩ := mem_product.mp h3
    exact h e.1 h5 e.2 h6 h4
  · induction e with | _ a b
    refine (card_le_card (t := {(a, b), (b, a)}) fun e he => ?_).trans card_le_two
    have h3 := (mem_filter.mp he).2
    rw [mem_insert, mem_singleton]
    rcases Sym2.eq_iff.mp h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact .inl (Prod.ext h4 h5)
    · exact .inr (Prod.ext h4 h5)

/-- For every two vertex sets `X, Y`, the number of ordered pairs in `X × Y` satisfying `Q` is at
most `β |X| |Y| + τ (|X| + |Y|)`. -/
def UpperPairs (Q : V → V → Prop) (β τ : ℝ) : Prop :=
  ∀ X Y : Finset V, (pairCount Q X Y : ℝ) ≤ β * #X * #Y + τ * (#X + #Y)

/-- Whenever both `X` and `Y` have size at least `κ`, at least `β′ |X| |Y|` ordered pairs in `X ×
Y` satisfy `Q`. -/
def LowerPairs (Q : V → V → Prop) (β' : ℝ) (κ : ℕ) : Prop :=
  ∀ X Y : Finset V, κ ≤ #X → κ ≤ #Y → β' * #X * #Y ≤ (pairCount Q X Y : ℝ)

/-- An upper bound on all ordered pair counts passes to any subrelation. -/
theorem UpperPairs.mono {Q Q' : V → V → Prop} {β τ : ℝ} (h : ∀ x y, Q x y → Q' x y)
    (hQ : UpperPairs Q' β τ) : UpperPairs Q β τ :=
  fun X Y => le_trans (by exact_mod_cast pairCount_mono h X Y) (hQ X Y)

open Classical in
/-- Under the upper cut bound and the stated size and degree conditions, `S` has at least `5 * #S`
neighbours in `W`. -/
theorem UpperPairs.expand {Q : V → V → Prop} {β τ : ℝ} (hQ : UpperPairs Q β τ) (hβ : 0 ≤ β)
    (hτ : 0 ≤ τ) {W S : Finset V} {m κ : ℕ} (hS : ∀ v ∈ S, m ≤ #{p ∈ W | Q v p}) (hκ : #S ≤ κ)
    (hm : 5 * β * κ + 6 * τ < m) : 5 * #S ≤ #{p ∈ W | ∃ a ∈ S, Q a p} := by
  by_contra hno
  push Not at hno
  set N : Finset V := {p ∈ W | ∃ a ∈ S, Q a p} with hN
  have hS0 : 0 < #S := by omega
  have h1 : m * #S ≤ pairCount Q S N := by
    rw [pairCount_eq_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => (hS v hv).trans (card_le_card fun p hp => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1, v, hv, h2⟩, h2⟩
  have h2 := hQ S N
  have h3 : (m : ℝ) * #S ≤ pairCount Q S N := by exact_mod_cast h1
  have h4 : (#N : ℝ) ≤ 5 * #S := by exact_mod_cast hno.le
  have h5 : (0 : ℝ) < #S := by exact_mod_cast hS0
  have h6 : (#S : ℝ) ≤ κ := by exact_mod_cast hκ
  have h7 : (m : ℝ) * #S ≤ (5 * β * κ + 6 * τ) * #S := by
    calc (m : ℝ) * #S ≤ β * #S * #N + τ * (#S + #N) := h3.trans h2
      _ ≤ β * #S * (5 * κ) + τ * (#S + 5 * #S) := by gcongr; linarith
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_right h7 h5
  linarith

variable [Fintype V] [DecidableEq V]

open Classical in
/-- Under the cut, degree, neighbourhood and size bounds, a set `D` of size at most `2M` suffices
for every vertex outside `D` to have at least `m` neighbours in each `C i` whose prescribed
neighbourhoods miss `D`. -/
theorem exists_closure {Q : V → V → Prop} {β τ : ℝ} {κ M m : ℕ} (h1 : UpperPairs Q β τ)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {ι : Type*} [Fintype ι] (C : ι → Finset V)
    (hC : ∀ i, #{v | #{p ∈ C i | Q v p} < 2 * m} ≤ κ) (nb : V → Finset V)
    (hnb : ∀ s, #{p | s ∈ nb p} ≤ 3) (hM0 : 0 < M) (hM : Fintype.card ι * κ ≤ M)
    (hm : 6 * β * M + 7 * τ < m) :
    ∃ D : Finset V, #D ≤ 2 * M ∧ ∀ v ∉ D, ∀ i, m ≤ #{p ∈ C i | Q v p ∧ ∀ s ∈ nb p, s ∉ D} := by
  -- the vertices with few neighbours in some `C i`
  let T : ι → Finset V := fun i => {v | #{p ∈ C i | Q v p} < 2 * m}
  have hT : ∀ i, #(T i) ≤ κ := hC
  set D₀ := univ.biUnion T with hD₀
  have hD₀c : #D₀ ≤ M := by
    refine card_biUnion_le.trans (le_trans ?_ hM)
    calc ∑ i, #(T i) ≤ ∑ _i : ι, κ := sum_le_sum fun i _ => hT i
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  -- the pivots close to a set
  let Y : Finset V → Finset V := fun D => {p | ∃ s ∈ nb p, s ∈ D}
  have hY : ∀ D, #(Y D) ≤ 3 * #D := by
    intro D
    have h3 : Y D ⊆ D.biUnion fun s => {p | s ∈ nb p} := by
      intro p hp
      obtain ⟨s, hs, hsD⟩ := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨s, hsD, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun s _ => hnb s).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
  have hYmono : ∀ {D D' : Finset V}, D ⊆ D' → Y D ⊆ Y D' := by
    intro D D' h p hp
    obtain ⟨s, hs, hsD⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, s, hs, h hsD⟩
  let good : Finset (Finset V) := {X | #X ≤ M ∧ ∀ v ∈ X, m ≤ #{p ∈ Y (D₀ ∪ X) | Q v p}}
  obtain ⟨X, hX, hmax⟩ := exists_max_image good card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp, by simp⟩⟩
  obtain ⟨hXM, hXm⟩ := (mem_filter.mp hX).2
  have hD : #(D₀ ∪ X) ≤ 2 * M := (card_union_le _ _).trans (by omega)
  have hXlt : #X < M := by
    refine lt_of_le_of_ne hXM fun hXe => ?_
    have h3 : m * #X ≤ pairCount Q X (Y (D₀ ∪ X)) := by
      rw [pairCount_eq_sum, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hXm
    have h4 := h1 X (Y (D₀ ∪ X))
    have h5 : (m : ℝ) * #X ≤ pairCount Q X (Y (D₀ ∪ X)) := by exact_mod_cast h3
    have h6 : (#(Y (D₀ ∪ X)) : ℝ) ≤ 6 * M := by
      have := (hY (D₀ ∪ X)).trans (Nat.mul_le_mul_left 3 hD)
      have h7 : #(Y (D₀ ∪ X)) ≤ 6 * M := by omega
      exact_mod_cast h7
    have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
    rw [hXe] at h4 h5
    have h7 : (m : ℝ) * M ≤ (6 * β * M + 7 * τ) * M := by
      calc (m : ℝ) * M ≤ β * M * #(Y (D₀ ∪ X)) + τ * (M + #(Y (D₀ ∪ X))) := h5.trans h4
        _ ≤ β * M * (6 * M) + τ * (M + 6 * M) := by gcongr
        _ = _ := by ring
    have h8 := le_of_mul_le_mul_right h7 hM0'
    linarith
  refine ⟨D₀ ∪ X, hD, fun v hv i => ?_⟩
  rw [mem_union, not_or] at hv
  have hfew : #{p ∈ Y (D₀ ∪ X) | Q v p} < m := by
    by_contra hno
    push Not at hno
    have h3 : insert v X ∈ good := by
      refine mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem hv.2]; omega, ?_⟩
      have h4 : Y (D₀ ∪ X) ⊆ Y (D₀ ∪ insert v X) :=
        hYmono (union_subset_union_right (subset_insert _ _))
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact hno.trans (card_le_card (filter_subset_filter _ h4))
      · exact (hXm w hw).trans (card_le_card (filter_subset_filter _ h4))
    have h5 := hmax _ h3
    rw [card_insert_of_notMem hv.2] at h5
    omega
  have hmany : 2 * m ≤ #{p ∈ C i | Q v p} := by
    by_contra hno
    push Not at hno
    exact hv.1 (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hno⟩⟩)
  have hsplit : ({p ∈ C i | Q v p} : Finset V) ⊆
      ({p ∈ C i | Q v p ∧ ∀ s ∈ nb p, s ∉ D₀ ∪ X} : Finset V) ∪ {p ∈ Y (D₀ ∪ X) | Q v p} := by
    intro p hp
    obtain ⟨h3, h4⟩ := mem_filter.mp hp
    rw [mem_union, mem_filter, mem_filter]
    by_cases h5 : ∀ s ∈ nb p, s ∉ D₀ ∪ X
    · exact .inl ⟨h3, h4, h5⟩
    · push Not at h5
      exact .inr ⟨mem_filter.mpr ⟨mem_univ _, h5⟩, h4⟩
  have := (card_le_card hsplit).trans (card_union_le _ _)
  omega

end MathlibExt.GraphTheory.HamiltonCyclePacking
