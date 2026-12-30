/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Rotation

import Mathlib.Tactic

/-!
# The number of heads reached by rotations with a restricted set of pivots
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*}

/-- The vertices that can become heads: the first head, the pivots and their neighbours. -/
def headRange (W : Set V) (P : List V) : Set V :=
  {v | P.head? = some v ∨ v ∈ W ∨ ∃ p ∈ W, Consec P v p}

private theorem isChain_consec (P : List V) : P.IsChain (Consec P) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ h
  exact .inl ⟨l₁, l₂, by rw [h]; simp⟩

/-- After rotations the head, if present, belongs to the initial head range for the allowed pivots.
-/
theorem RotReach.head_mem {Q : V → V → Prop} {W : Set V} {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') : ∀ a, P'.head? = some a → a ∈ headRange W P := by
  have key : P'.IsChain (fun x y => Consec P x y ∨ (x ∈ headRange W P ∧ y ∈ headRange W P)) ∧
      ∀ a, P'.head? = some a → a ∈ headRange W P := by
    induction h with
    | zero => exact ⟨(isChain_consec P).imp fun _ _ h => .inl h, fun a ha => .inl ha⟩
    | @succ j P' P'' h1 h2 ih =>
      refine ⟨h2.isChain (fun x y h => h.imp Consec.symm And.symm) ih.1
        fun a p ha hp _ => .inr ⟨ih.2 a ha, .inr (.inl hp)⟩, ?_⟩
      obtain ⟨l, z, p, l', a, rfl, ha, hp, hap, rfl⟩ := h2
      intro b hb
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst hb
      have h3 := (List.isChain_append.mp ih.1).2.1
      rw [List.isChain_cons_cons] at h3
      rcases h3.1 with h4 | h4
      · exact .inr (.inr ⟨p, hp, h4⟩)
      · exact h4.1
  exact key.2

/-- Every head attainable within `j` rotations belongs to the initial head range for the allowed
pivots. -/
theorem rotHeads_subset {Q : V → V → Prop} {W : Set V} {P : List V} {j : ℕ} :
    rotHeads Q W P j ⊆ headRange W P :=
  fun _ ⟨_, _, _, h, h2⟩ => h.head_mem _ h2

/-- A sequence of rotations preserves a chain for a symmetric relation containing the allowed
rotation pairs. -/
theorem RotReach.isChain {Q : V → V → Prop} {W : Set V} {E : V → V → Prop}
    (hE : ∀ x y, E x y → E y x) {P P' : List V} {j : ℕ} (h : RotReach Q W P j P')
    (hP : P.IsChain E) (hQ : ∀ a p, a ∈ headRange W P → p ∈ W → Q a p → E a p) :
    P'.IsChain E := by
  induction h with
  | zero => exact hP
  | succ h1 h2 ih => exact h2.isChain hE ih fun a p ha hp => hQ a p (h1.head_mem a ha) hp

/-- If the permitted pivots are enlarged and the head and activity conditions hold, a rotation
sequence gives a `RotRev` sequence after appending the common suffix. -/
theorem RotReach.rotRev {Q : V → V → Prop} {W W' A : Set V} (hW : W ⊆ W') {P P' : List V} {j : ℕ}
    (h : RotReach Q W P j P') (hA : ∀ a, a ∈ headRange W P → a ∈ A) (R : List V) (hP : P ≠ []) :
    RotRev Q W' A (P ++ R) (P' ++ R) := by
  induction h with
  | zero => exact .refl
  | @succ j P' P'' h1 h2 ih =>
    refine ih.step (fun a ha => ?_) ((h2.append R).mono hW)
    have hne : P' ≠ [] := fun h => hP (by
      have := h1.perm; rw [h] at this; exact List.nil_perm.mp this)
    rw [List.head?_append_of_ne_nil _ hne] at ha
    exact hA a (h1.head_mem a ha)

open Classical in
/-- In a duplicate-free list over a finite type, each vertex has at most two consecutive
neighbours. -/
theorem card_consec_le [Fintype V] {P : List V} (hP : P.Nodup) (s : V) :
    #{p | Consec P s p} ≤ 2 := by
  have hs : ({p | Consec P s p} : Finset V) ⊆ ({p | [s, p] <:+: P} : Finset V) ∪
      ({p | [p, s] <:+: P} : Finset V) := by
    intro p hp
    rw [mem_union, mem_filter, mem_filter]
    exact ((mem_filter.mp hp).2).imp (fun h => ⟨mem_univ _, h⟩) fun h => ⟨mem_univ _, h⟩
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have h1 : #{p | [s, p] <:+: P} ≤ 1 := by
    rw [card_le_one]
    intro y hy y' hy'
    obtain ⟨A, B, hAB⟩ := (mem_filter.mp hy).2
    obtain ⟨A', B', hAB'⟩ := (mem_filter.mp hy').2
    have hr : P.reverse.Nodup := List.nodup_reverse.mpr hP
    have h1 : B.reverse ++ y :: s :: A.reverse = P.reverse := by rw [← hAB]; simp
    have h2 : B'.reverse ++ y' :: s :: A'.reverse = P.reverse := by rw [← hAB']; simp
    exact nodup_pred_unique (by rw [h1]; exact hr) (h1.trans h2.symm)
  have h2 : #{p | [p, s] <:+: P} ≤ 1 := by
    rw [card_le_one]
    intro y hy y' hy'
    obtain ⟨A, B, hAB⟩ := (mem_filter.mp hy).2
    obtain ⟨A', B', hAB'⟩ := (mem_filter.mp hy').2
    have h1 : A ++ y :: s :: B = P := by rw [← hAB]; simp
    have h2 : A' ++ y' :: s :: B' = P := by rw [← hAB']; simp
    exact nodup_pred_unique (by rw [h1]; exact hP) (h1.trans h2.symm)
  omega

open Classical in
/-- For a duplicate-free path with interior pivots, the pivots joined to heads attainable within
`j` rotations number at most the current head count plus twice the next head count. -/
theorem card_pivots_le [Fintype V] {Q : V → V → Prop} {W : Finset V} {P : List V} (hP : P.Nodup)
    (hW : ∀ p ∈ W, ∃ u w, u ≠ w ∧ Consec P u p ∧ Consec P p w) (j : ℕ) :
    #{p ∈ W | ∃ a ∈ rotHeads Q W P j, Q a p} ≤
      #{a | a ∈ rotHeads Q W P j} + 2 * #{a | a ∈ rotHeads Q W P (j + 1)} := by
  have hs : ({p ∈ W | ∃ a ∈ rotHeads Q W P j, Q a p} : Finset V) ⊆
      ({a | a ∈ rotHeads Q W P j} : Finset V) ∪
        ({a | a ∈ rotHeads Q W P (j + 1)} : Finset V).biUnion fun s => {p | Consec P s p} := by
    intro p hp
    obtain ⟨hpW, a, ⟨i, hi, P', hP', ha⟩, hap⟩ := mem_filter.mp hp
    obtain ⟨u, w, huw, hu, hw⟩ := hW p hpW
    have hmono : ∀ {i j : ℕ}, i ≤ j → rotHeads Q (W : Set V) P i ⊆ rotHeads Q (W : Set V) P j :=
      fun h => rotHeads_mono h
    rw [mem_union, mem_filter, mem_biUnion]
    rcases posa_step hP hP' ha hpW hap hu hw huw with h | h | h
    · exact .inl ⟨mem_univ _, hmono hi h⟩
    · exact .inr ⟨u, mem_filter.mpr ⟨mem_univ _, hmono (by omega) h⟩,
        mem_filter.mpr ⟨mem_univ _, hu⟩⟩
    · exact .inr ⟨w, mem_filter.mpr ⟨mem_univ _, hmono (by omega) h⟩,
        mem_filter.mpr ⟨mem_univ _, hw.symm⟩⟩
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
  refine (sum_le_sum fun s _ => card_consec_le hP s).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- For a nonempty duplicate-free path with interior pivots and the stated expansion property, the
number of attainable heads within `j` rotations is at least `2 ^ j` or exceeds `κ`. -/
theorem card_rotHeads [Fintype V] {Q : V → V → Prop} {W : Finset V} {P : List V} (hP : P.Nodup)
    (hne : P ≠ []) (hW : ∀ p ∈ W, ∃ u w, u ≠ w ∧ Consec P u p ∧ Consec P p w) {κ : ℕ}
    (hexp : ∀ S : Finset V, (∀ v ∈ S, ∃ i P', RotReach Q W P i P' ∧ P'.head? = some v) →
      #S ≤ κ → 5 * #S ≤ #{p ∈ W | ∃ a ∈ S, Q a p}) (j : ℕ) :
    2 ^ j ≤ #{a | a ∈ rotHeads Q W P j} ∨ κ < #{a | a ∈ rotHeads Q W P j} := by
  induction j with
  | zero =>
    refine .inl ?_
    obtain ⟨a, ha⟩ : ∃ a, P.head? = some a := by
      cases P with
      | nil => exact absurd rfl hne
      | cons a l => exact ⟨a, rfl⟩
    rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, 0, le_rfl, P, .zero, ha⟩⟩
  | succ j ih =>
    have hmono : #{a | a ∈ rotHeads Q W P j} ≤ #{a | a ∈ rotHeads Q W P (j + 1)} :=
      card_le_card fun a ha => mem_filter.mpr
        ⟨mem_univ _, rotHeads_mono (by omega) (mem_filter.mp ha).2⟩
    by_cases hκ : κ < #{a | a ∈ rotHeads Q W P j}
    · exact .inr (hκ.trans_le hmono)
    have h1 := ih.resolve_right hκ
    have h2 := hexp {a | a ∈ rotHeads Q W P j}
      (fun v hv => by
        obtain ⟨i, -, P', h2, h3⟩ := (mem_filter.mp hv).2
        exact ⟨i, P', h2, h3⟩) (by omega)
    have h3 := card_pivots_le (Q := Q) hP hW j
    have h4 : #{p ∈ W | ∃ a ∈ ({a | a ∈ rotHeads Q W P j} : Finset V), Q a p} =
        #{p ∈ W | ∃ a ∈ rotHeads Q W P j, Q a p} := by
      congr 1
      ext p
      simp
    refine .inl ?_
    rw [pow_succ]
    omega

end MathlibExt.GraphTheory.HamiltonCyclePacking
