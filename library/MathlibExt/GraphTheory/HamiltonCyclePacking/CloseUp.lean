/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import MathlibExt.GraphTheory.HamiltonCyclePacking.RotationCount

import Mathlib.Tactic

/-!
# Closing a path into a cycle on the same vertices with a restricted set of active vertices
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*}

/-- Consecutive vertices of a contiguous block are consecutive in the whole list. -/
theorem Consec.of_infix {P B : List V} {x y : V} (h : B <:+: P) (hxy : Consec B x y) :
    Consec P x y :=
  hxy.imp (fun h1 => h1.trans h) fun h1 => h1.trans h

/-- Reversing a list preserves unordered consecutive pairs. -/
theorem Consec.reverse {P : List V} {x y : V} (h : Consec P x y) : Consec P.reverse x y := by
  rcases h with h | h
  · exact .inr (by simpa using List.reverse_infix.mpr h)
  · exact .inl (by simpa using List.reverse_infix.mpr h)

/-- In a chain for a symmetric relation, either ordering of a consecutive pair satisfies the
relation. -/
theorem Consec.of_isChain {P : List V} {R : V → V → Prop} (hR : ∀ x y, R x y → R y x)
    (hP : P.IsChain R) {x y : V} (h : Consec P x y) : R x y := by
  have key : ∀ x y, [x, y] <:+: P → R x y := by
    rintro x y ⟨s, t, rfl⟩
    have h1 := (List.isChain_append.mp (List.isChain_append.mp hP).1).2.1
    simpa using h1
  exact h.elim (key x y) fun h => hR _ _ (key y x h)

/-- The interior members of a list. -/
def Interior (B : List V) (p : V) : Prop := ∃ u w, [u, p, w] <:+: B

/-- In a duplicate-free list containing a block in either orientation, an interior vertex of the
block has two distinct neighbours and all its neighbours lie next to it in the block. -/
theorem Interior.consec {B P : List V} (hP : P.Nodup) (hB : B <:+: P ∨ B.reverse <:+: P) {p : V}
    (h : Interior B p) : ∃ u w, u ≠ w ∧ Consec P u p ∧ Consec P p w ∧
      ∀ v, Consec P v p → Consec B v p := by
  have key : ∀ u w, [u, p, w] <:+: P → u ≠ w ∧ Consec P u p ∧ Consec P p w ∧
      ∀ v, Consec P v p → v = u ∨ v = w := by
    rintro u w ⟨s, t, hst⟩
    have h1 : P = s ++ u :: p :: w :: t := by rw [← hst]; simp
    have hr : P.reverse = t.reverse ++ w :: p :: u :: s.reverse := by rw [h1]; simp
    have hn : P.reverse.Nodup := List.nodup_reverse.mpr hP
    refine ⟨?_, .inl ⟨s, w :: t, by rw [h1]; simp⟩, .inl ⟨s ++ [u], t, by rw [h1]; simp⟩, ?_⟩
    · rintro rfl
      rw [h1] at hP
      simp [List.nodup_append] at hP
    · rintro v (⟨A, C, hv⟩ | ⟨A, C, hv⟩)
      · refine .inl (nodup_pred_unique (A := A) (B := C) (A' := s) (B' := w :: t) (p := p) ?_ ?_)
        · rw [show A ++ v :: p :: C = P by rw [← hv]; simp]; exact hP
        · rw [← h1, ← hv]; simp
      · refine .inr (nodup_pred_unique (A := C.reverse) (B := A.reverse) (A' := t.reverse)
          (B' := u :: s.reverse) (p := p) ?_ ?_)
        · rw [show C.reverse ++ v :: p :: A.reverse = P.reverse by rw [← hv]; simp]; exact hn
        · rw [← hr, ← hv]; simp
  obtain ⟨u, w, h⟩ := h
  have hu : Consec B u p := .inl (List.IsInfix.trans ⟨[], [w], by simp⟩ h)
  have hw : Consec B w p := .inr (List.IsInfix.trans ⟨[u], [], by simp⟩ h)
  rcases hB with hB | hB
  · obtain ⟨h1, h2, h3, h4⟩ := key u w (h.trans hB)
    exact ⟨u, w, h1, h2, h3, fun v hv => (h4 v hv).elim (fun h => h ▸ hu) fun h => h ▸ hw⟩
  · have h5 : [w, p, u] <:+: B.reverse := by simpa using List.reverse_infix.mpr h
    obtain ⟨h1, h2, h3, h4⟩ := key w u (h5.trans hB)
    exact ⟨w, u, h1, h2, h3, fun v hv => (h4 v hv).elim (fun h => h ▸ hw) fun h => h ▸ hu⟩

open Classical in
/-- At most two distinct elements of `U` appearing in a list fail to be interior vertices. -/
theorem card_interior [Finite V] (U : Finset V) (B : List V) :
    #{p ∈ U | p ∈ B} ≤ #{p ∈ U | Interior B p} + 2 := by
  let := Fintype.ofFinite V
  have h : ({p ∈ U | p ∈ B} : Finset V) ⊆ ({p ∈ U | Interior B p} : Finset V) ∪
      (({p | B.head? = some p} : Finset V) ∪ ({p | B.getLast? = some p} : Finset V)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    simp only [mem_union, mem_filter, mem_univ, true_and]
    obtain ⟨s, t, rfl⟩ := List.append_of_mem h2
    rcases List.eq_nil_or_concat s with rfl | ⟨s, u, rfl⟩
    · exact .inr (.inl rfl)
    · cases t with
      | nil => exact .inr (.inr (by simp))
      | cons w t => exact .inl ⟨h1, u, w, s, t, by simp⟩
  have h1 : #{p | B.head? = some p} ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    exact Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have h2 : #{p | B.getLast? = some p} ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    exact Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have h3 := (card_le_card h).trans (card_union_le _ _)
  have h4 := card_union_le ({p | B.head? = some p} : Finset V) {p | B.getLast? = some p}
  omega

open Classical in
/- A list cut into pieces with many members of `U`. -/
private theorem exists_blocks (U : Finset V) {k c : ℕ} (hk : 0 < k) :
    ∀ {P : List V}, P.Nodup → k * c ≤ #{p ∈ U | p ∈ P} →
      ∃ L : List (List V), L.flatten = P ∧ L.length = k ∧ ∀ B ∈ L, c ≤ #{p ∈ U | p ∈ B} := by
  -- a prefix with `c` members
  have hsplit : ∀ {P : List V}, P.Nodup → ∀ c, c ≤ #{p ∈ U | p ∈ P} →
      ∃ A B, P = A ++ B ∧ #{p ∈ U | p ∈ A} = c := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ c hc
      have h0 : #{p ∈ U | p ∈ ([] : List V)} = 0 := by simp
      exact ⟨[], [], rfl, by omega⟩
    | append_singleton P x ih =>
      intro hn c hc
      by_cases h1 : c ≤ #{p ∈ U | p ∈ P}
      · obtain ⟨A, B, h2, h3⟩ := ih (List.nodup_append.mp hn).1 c h1
        exact ⟨A, B ++ [x], by rw [h2]; simp, h3⟩
      · refine ⟨P ++ [x], [], by simp, le_antisymm ?_ hc⟩
        have h2 : ({p ∈ U | p ∈ P ++ [x]} : Finset V) ⊆ insert x {p ∈ U | p ∈ P} := by
          intro p hp
          obtain ⟨h3, h4⟩ := mem_filter.mp hp
          rw [List.mem_append, List.mem_singleton] at h4
          rw [mem_insert, mem_filter]
          exact h4.elim (fun h => .inr ⟨h3, h⟩) .inl
        have := (card_le_card h2).trans (card_insert_le _ _)
        omega
  induction k, hk using Nat.le_induction with
  | base =>
    intro P _ hP
    exact ⟨[P], by simp, rfl, fun B hB => by
      rw [List.mem_singleton] at hB; subst hB; simpa using hP⟩
  | succ k hk ih =>
    intro P hn hP
    obtain ⟨A, B, rfl, hA⟩ := hsplit hn c (le_trans (by nlinarith) hP)
    have h1 : #{p ∈ U | p ∈ A ++ B} ≤ #{p ∈ U | p ∈ A} + #{p ∈ U | p ∈ B} := by
      refine le_trans (card_le_card fun p hp => ?_) (card_union_le _ _)
      obtain ⟨h3, h4⟩ := mem_filter.mp hp
      rw [mem_union, mem_filter, mem_filter]
      exact (List.mem_append.mp h4).imp (fun h => ⟨h3, h⟩) fun h => ⟨h3, h⟩
    obtain ⟨L, h2, h3, h4⟩ := ih (P := B) (List.nodup_append.mp hn).2.1 (by
      have : (k + 1) * c = k * c + c := by ring
      omega)
    refine ⟨A :: L, by rw [List.flatten_cons, h2], by simp [h3], fun B' hB' => ?_⟩
    rcases List.mem_cons.mp hB' with rfl | h
    · exact hA.ge
    · exact h4 B' h

open Classical in
/- Many heads for a path that contains an intact piece `B` with many good pivots. -/
private theorem exists_many_heads [Finite V] {Q : V → V → Prop} {β τ : ℝ} {κ m : ℕ}
    (h1 : UpperPairs Q β τ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {G A W' : Set V} (hGA : G ⊆ A)
    {P B : List V} (hP : P.Nodup) (hB : B <:+: P ∨ B.reverse <:+: P) {y : V}
    (hy : P.head? = some y) (hyG : y ∈ G) {W : Finset V} (hWW : (W : Set V) ⊆ W')
    (hWB : ∀ p ∈ W, Interior B p) (hWG : ∀ p ∈ W, p ∈ G)
    (hWn : ∀ p ∈ W, ∀ s, Consec P s p → s ∈ G)
    (hdeg : ∀ v ∈ G, m ≤ #{p ∈ W | Q v p}) (hm : 5 * β * κ + 6 * τ < m) :
    ∃ H : Finset V, κ < #H ∧ ∀ h ∈ H, h ∈ G ∧ ∃ P' : List V,
      (∀ R, RotRev Q W' A (P ++ R) (P' ++ R)) ∧ P'.head? = some h := by
  let := Fintype.ofFinite V
  have hGr : ∀ v, v ∈ headRange (W : Set V) P → v ∈ G := by
    rintro v (h | h | ⟨p, hp, h⟩)
    · rw [hy] at h
      obtain rfl := Option.some.inj h
      exact hyG
    · exact hWG v h
    · exact hWn p hp v h
  have hne : P ≠ [] := fun h => by rw [h] at hy; simp at hy
  have hcount := card_rotHeads (Q := Q) (W := W) (κ := κ) hP hne
    (fun p hp => by
      obtain ⟨u, w, h2, h3, h4, -⟩ := (hWB p hp).consec hP hB
      exact ⟨u, w, h2, h3, h4⟩)
    (fun S hS hκ => h1.expand hβ hτ (fun v hv => hdeg v (hGr v (by
      obtain ⟨i, P', h2, h3⟩ := hS v hv
      exact h2.head_mem v h3))) hκ hm) (κ + 1)
  refine ⟨({a | a ∈ rotHeads Q W P (κ + 1)} : Finset V), ?_, fun h hh => ?_⟩
  · rcases hcount with h2 | h2
    · exact lt_of_lt_of_le ((Nat.lt_succ_self κ).trans (Nat.lt_two_pow_self)) h2
    · exact h2
  · have hh' := (mem_filter.mp hh).2
    refine ⟨hGr h (rotHeads_subset hh'), ?_⟩
    obtain ⟨i, -, P', hP', h3⟩ := hh'
    exact ⟨P', fun R => hP'.rotRev hWW (fun a ha => hGA (hGr a ha)) R hne, h3⟩

/- Two different members of a list, up to reversal, in one of the two orders. -/
private theorem exists_split_two {L : List (List V)} {C₁ C₂ : List V} (h1 : C₁ ∈ L) (h2 : C₂ ∈ L)
    (hne : C₁ ≠ C₂) :
    ∃ L₁ L₂ : List (List V), ∃ C C' : List V, L = L₁ ++ L₂ ∧ C ∈ L₁ ∧ C' ∈ L₂ ∧
      ((C = C₁ ∧ C' = C₂) ∨ (C = C₂ ∧ C' = C₁)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h1
  rw [List.mem_append, List.mem_cons] at h2
  rcases h2 with h2 | h2 | h2
  · exact ⟨s, C₁ :: t, C₂, C₁, rfl, h2, by simp, .inr ⟨rfl, rfl⟩⟩
  · exact absurd h2.symm hne
  · exact ⟨s ++ [C₁], t, C₁, C₂, by simp, by simp, h2, .inl ⟨rfl, rfl⟩⟩

private theorem infix_flatten {L : List (List V)} {C : List V} (h : C ∈ L) : C <:+: L.flatten := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatten, t.flatten, by simp⟩

/-- Neighbours of pivots are active. -/
def NearActive (U : Finset V) (A : Set V) (x y : V) : Prop := (y ∈ U → x ∈ A) ∧ (x ∈ U → y ∈ A)

open Classical in
/-- Under the stated path, pivot, degree and size hypotheses, more than `M` heads are attainable
within `j` rotations at interior pivots while retaining the path conditions. -/
theorem exists_head_set [Finite V] {Q : V → V → Prop} {β τ : ℝ} {M m j : ℕ}
    (h1 : UpperPairs Q β τ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {A : Set V} {U : Finset V}
    (hUA : ∀ p ∈ U, p ∈ A) {P₁ : List V} (hn₁ : P₁.Nodup) (hne : P₁ ≠ [])
    (hch : P₁.IsChain (NearActive U A)) (hhead : ∀ a, P₁.head? = some a → a ∈ A)
    (hdeg : ∀ (P' : List V) v, RotRev Q U A P₁ P' → P'.head? = some v → v ∈ A →
      m + 2 ≤ #{p ∈ U | p ∈ P₁ ∧ Q v p}) (hj : M < 2 ^ j)
    (hm : 5 * β * M + 6 * τ < m) : ∃ H : Finset V, M < #H ∧ ∀ x ∈ H, ∃ i ≤ j, ∃ P₂,
      RotReach Q ({p ∈ U | Interior P₁ p} : Finset V) P₁ i P₂ ∧ RotRev Q U A P₁ P₂ ∧
      P₂.IsChain (NearActive U A) ∧ P₂.head? = some x ∧ x ∈ A := by
  let := Fintype.ofFinite V
  have hEs : ∀ x y, NearActive U A x y → NearActive U A y x := fun x y h => ⟨h.2, h.1⟩
  have hrange : ∀ v, v ∈ headRange (({p ∈ U | Interior P₁ p} : Finset V) : Set V) P₁ →
      v ∈ A := by
    rintro v (h | h | ⟨p, hp, h⟩)
    · exact hhead v h
    · exact hUA v (mem_filter.mp h).1
    · exact (h.of_isChain hEs hch).1 (mem_filter.mp hp).1
  have hWU : (({p ∈ U | Interior P₁ p} : Finset V) : Set V) ⊆ U := fun p hp => (mem_filter.mp hp).1
  have hrev : ∀ i P₂, RotReach Q ({p ∈ U | Interior P₁ p} : Finset V) P₁ i P₂ →
      RotRev Q U A P₁ P₂ := fun i P₂ h => by simpa using h.rotRev hWU hrange [] hne
  have hcount := card_rotHeads (Q := Q) (W := {p ∈ U | Interior P₁ p}) (κ := M) hn₁ hne
    (fun p hp => by
      obtain ⟨u, w, h3, h4, h5, -⟩ := (mem_filter.mp hp).2.consec hn₁ (.inl (List.infix_refl _))
      exact ⟨u, w, h3, h4, h5⟩)
    (fun S hS hκ => h1.expand hβ hτ (m := m) (fun v hv => by
      obtain ⟨i, P', h7, h8⟩ := hS v hv
      have h3 := hdeg P' v (hrev i P' h7) h8 (hrange v (h7.head_mem v h8))
      have h4 := card_interior ({p ∈ U | Q v p} : Finset V) P₁
      have h5 : #{p ∈ ({p ∈ U | Q v p} : Finset V) | p ∈ P₁} = #{p ∈ U | p ∈ P₁ ∧ Q v p} := by
        congr 1; ext p
        simp only [mem_filter]
        tauto
      have h6 : #{p ∈ ({p ∈ U | Q v p} : Finset V) | Interior P₁ p} =
          #{p ∈ ({p ∈ U | Interior P₁ p} : Finset V) | Q v p} := by
        congr 1; ext p
        simp only [mem_filter]
        tauto
      omega) hκ hm) j
  have hbig : M < #{a | a ∈ rotHeads Q ({p ∈ U | Interior P₁ p} : Finset V) P₁ j} := by
    rcases hcount with h | h
    · exact hj.trans_le h
    · exact h
  refine ⟨_, hbig, fun x hx => ?_⟩
  obtain ⟨i, hi, P₂, hP₂, hx₂⟩ := (mem_filter.mp hx).2
  exact ⟨i, hi, P₂, hP₂, hrev i P₂ hP₂, hP₂.isChain hEs hch fun a p ha hp _ =>
    ⟨fun _ => hrange a ha, fun _ => hUA p (mem_filter.mp hp).1⟩, hx₂,
    hrange x (hP₂.head_mem x hx₂)⟩

open Classical in
/- A phase of rotations that moves the head of a path outside a small set. -/
private theorem exists_good_head [Finite V] {Q : V → V → Prop} {β τ : ℝ} {M m j : ℕ}
    (h1 : UpperPairs Q β τ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {A : Set V} {U : Finset V}
    (hUA : ∀ p ∈ U, p ∈ A) {P₁ : List V} (hn₁ : P₁.Nodup) (hne : P₁ ≠ [])
    (hch : P₁.IsChain (NearActive U A)) (hhead : ∀ a, P₁.head? = some a → a ∈ A)
    (hdeg : ∀ (P' : List V) v, RotRev Q U A P₁ P' → P'.head? = some v → v ∈ A →
      m + 2 ≤ #{p ∈ U | p ∈ P₁ ∧ Q v p}) (hj : M < 2 ^ j)
    (hm : 5 * β * M + 6 * τ < m) {D : Finset V} (hD : #D ≤ M) : ∃ i ≤ j, ∃ P₂,
      RotReach Q ({p ∈ U | Interior P₁ p} : Finset V) P₁ i P₂ ∧ RotRev Q U A P₁ P₂ ∧
      P₂.IsChain (NearActive U A) ∧ ∃ x, P₂.head? = some x ∧ x ∈ A ∧ x ∉ D := by
  obtain ⟨H, hH, hH'⟩ := exists_head_set h1 hβ hτ hUA hn₁ hne hch hhead hdeg hj hm
  obtain ⟨x, hx, hxD⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt hH)
  obtain ⟨i, hi, P₂, h3, h4, h5, h6, h7⟩ := hH' x hx
  exact ⟨i, hi, P₂, h3, h4, h5, x, h6, h7, hxD⟩

open Classical in
/- If few pieces are broken, two pieces are intact, and a cut separates them. -/
private theorem exists_two_intact {L L₂ : List (List V)} (hP : L.flatten.Nodup)
    (hne : ∀ B ∈ L, ∃ z, z ∈ B) {X : List (List V)} (hX : X.length + 2 ≤ L.length)
    (hI : ∀ B ∈ L, B ∉ X → B.reverse ∉ X → B ∈ L₂ ∨ B.reverse ∈ L₂) :
    ∃ M₁ M₂ : List (List V), ∃ B B' : List V, L₂ = M₁ ++ M₂ ∧ B ∈ L ∧ B' ∈ L ∧
      (B ∈ M₁ ∨ B.reverse ∈ M₁) ∧ (B' ∈ M₂ ∨ B'.reverse ∈ M₂) := by
  have hdisj : ∀ i i' : Fin L.length, ∀ z, z ∈ L.get i → z ∈ L.get i' → i = i' := by
    intro i i' z hz hz'
    have h3 : L.Pairwise List.Disjoint := (List.nodup_flatten.mp hP).2
    rw [List.pairwise_iff_get] at h3
    rcases lt_trichotomy i i' with h | h | h
    · exact absurd hz' (h3 i i' h hz)
    · exact h
    · exact absurd hz (h3 i' i h hz')
  have hmemB : ∀ i : Fin L.length, ∃ z, z ∈ L.get i := fun i => hne _ (List.get_mem L i)
  obtain ⟨i, i', hii', hiI, hiI'⟩ : ∃ i i' : Fin L.length, i ≠ i' ∧
      (L.get i ∈ L₂ ∨ (L.get i).reverse ∈ L₂) ∧ (L.get i' ∈ L₂ ∨ (L.get i').reverse ∈ L₂) := by
    let Br : Finset (Fin L.length) :=
      {i | L.get i ∈ X.toFinset ∨ (L.get i).reverse ∈ X.toFinset}
    have hBr : #Br ≤ X.length := by
      have h3 : Br ⊆ X.toFinset.biUnion fun C => {i | L.get i = C ∨ (L.get i).reverse = C} := by
        intro i hi
        rw [mem_biUnion]
        rcases (mem_filter.mp hi).2 with h | h
        · exact ⟨_, h, mem_filter.mpr ⟨mem_univ _, .inl rfl⟩⟩
        · exact ⟨_, h, mem_filter.mpr ⟨mem_univ _, .inr rfl⟩⟩
      refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
      calc ∑ C ∈ X.toFinset, #{i | L.get i = C ∨ (L.get i).reverse = C} ≤
            ∑ _C ∈ X.toFinset, 1 := by
            refine sum_le_sum fun C _ => ?_
            rw [card_le_one]
            intro i hi i' hi'
            have hm : ∀ i, (L.get i = C ∨ (L.get i).reverse = C) → ∀ z, z ∈ L.get i ↔ z ∈ C := by
              rintro i (h | h) z
              · rw [h]
              · rw [← h, List.mem_reverse]
            obtain ⟨z, hz⟩ := hmemB i
            exact hdisj i i' z hz ((hm i' (mem_filter.mp hi').2 z).mpr
              ((hm i (mem_filter.mp hi).2 z).mp hz))
        _ = #X.toFinset := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ X.length := List.toFinset_card_le _
    have h4 : 1 < #(univ \ Br) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨i, hi, i', hi', hne⟩ := one_lt_card.mp h4
    have h5 : ∀ i ∈ univ \ Br, L.get i ∈ L₂ ∨ (L.get i).reverse ∈ L₂ := by
      intro i hi
      have h6 := (mem_sdiff.mp hi).2
      simp only [Br, mem_filter, mem_univ, true_and, List.mem_toFinset, not_or] at h6
      exact hI _ (List.get_mem L i) h6.1 h6.2
    exact ⟨i, i', hne, h5 i hi, h5 i' hi'⟩
  obtain ⟨C₁, hC₁, e1⟩ : ∃ C₁ ∈ L₂, C₁ = L.get i ∨ C₁ = (L.get i).reverse :=
    hiI.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
  obtain ⟨C₂, hC₂, e2⟩ : ∃ C₂ ∈ L₂, C₂ = L.get i' ∨ C₂ = (L.get i').reverse :=
    hiI'.elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
  have hne : C₁ ≠ C₂ := by
    rintro rfl
    obtain ⟨z, hz⟩ := hmemB i
    refine hii' (hdisj i i' z hz ?_)
    have h3 : z ∈ C₁ := by
      rcases e1 with h | h
      · rwa [h]
      · rwa [h, List.mem_reverse]
    rcases e2 with h | h
    · rwa [h] at h3
    · rwa [h, List.mem_reverse] at h3
  obtain ⟨M₁, M₂, C, C', hM, hC, hC', h | h⟩ := exists_split_two hC₁ hC₂ hne
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨M₁, M₂, _, _, hM, List.get_mem L i, List.get_mem L i',
      e1.elim (fun h => .inl (h ▸ hC)) fun h => .inr (h ▸ hC),
      e2.elim (fun h => .inl (h ▸ hC')) fun h => .inr (h ▸ hC')⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨M₁, M₂, _, _, hM, List.get_mem L i', List.get_mem L i,
      e2.elim (fun h => .inl (h ▸ hC)) fun h => .inr (h ▸ hC),
      e1.elim (fun h => .inl (h ▸ hC')) fun h => .inr (h ▸ hC')⟩

open Classical in
/- Joining two parts. Both ends of a path in two parts are rotated inside their parts, and a pair
of the closing relation joins the new ends. -/
private theorem exists_cycle_of_parts [Fintype V] {Q Qc : V → V → Prop} {β τ : ℝ} {κ m' : ℕ}
    (h1 : UpperPairs Q β τ) (h2 : ∀ X Y : Finset V, κ ≤ #X → κ ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, Qc x y)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) {A : Set V} {U : Finset V} (hUA : ∀ p ∈ U, p ∈ A) {P : List V}
    (hUn : ∀ p ∈ U, ∀ s, Consec P s p → s ∈ A) {D : Finset V} {R₁ R₂ B B' : List V} {x y : V}
    (hn : (R₁ ++ R₂).Nodup) (hR₁ : R₁.head? = some y)
    (hR₂ : R₂.getLast? = some x) (hyA : y ∈ A) (hyD : y ∉ D) (hxA : x ∈ A) (hxD : x ∉ D)
    (hBP : B <:+: P) (hBP' : B' <:+: P) (hB : B <:+: R₁ ∨ B.reverse <:+: R₁)
    (hB' : B' <:+: R₂ ∨ B'.reverse <:+: R₂)
    (hDeg : ∀ v ∉ D, m' ≤ #{p ∈ ({p ∈ U | Interior B p} : Finset V) |
      Q v p ∧ ∀ s, s = p ∨ Consec P s p → s ∉ D})
    (hDeg' : ∀ v ∉ D, m' ≤ #{p ∈ ({p ∈ U | Interior B' p} : Finset V) |
      Q v p ∧ ∀ s, s = p ∨ Consec P s p → s ∉ D})
    (hm' : 5 * β * κ + 6 * τ < m') :
    ∃ C : List V, RotRev Q U A (R₁ ++ R₂) C ∧ ∃ a b, C.head? = some a ∧ C.getLast? = some b ∧
      a ∈ A ∧ b ∈ A ∧ Qc a b := by
  rw [List.nodup_append] at hn
  have part : ∀ (R B : List V) (y : V), R.Nodup → B <:+: P →
      (B <:+: R ∨ B.reverse <:+: R) → R.head? = some y → y ∈ A → y ∉ D →
      (∀ v ∉ D, m' ≤ #{p ∈ ({p ∈ U | Interior B p} : Finset V) |
        Q v p ∧ ∀ s, s = p ∨ Consec P s p → s ∉ D}) →
      ∃ H : Finset V, κ < #H ∧ ∀ h ∈ H, h ∈ {v | v ∈ A ∧ v ∉ D} ∧ ∃ P' : List V,
        (∀ S, RotRev Q U A (R ++ S) (P' ++ S)) ∧ P'.head? = some h := by
    intro R B y hR hBP hRB hRy hyA hyD hDeg
    refine exists_many_heads (Q := Q) (m := m') h1 hβ hτ (G := {v | v ∈ A ∧ v ∉ D})
      (fun v hv => hv.1) hR hRB
      hRy ⟨hyA, hyD⟩ (W := {p ∈ ({p ∈ U | Interior B p} : Finset V) |
        ∀ s, s = p ∨ Consec P s p → s ∉ D})
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
      (fun p hp => ⟨hUA p (mem_filter.mp (mem_filter.mp hp).1).1,
        (mem_filter.mp hp).2 p (.inl rfl)⟩)
      (fun p hp s hs => ?_) (fun v hv => ?_) hm'
    · obtain ⟨u, w, -, -, -, h3⟩ := (mem_filter.mp (mem_filter.mp hp).1).2.consec hR hRB
      have h4 : Consec P s p := (h3 s hs).of_infix hBP
      exact ⟨hUn p (mem_filter.mp (mem_filter.mp hp).1).1 s h4, (mem_filter.mp hp).2 s (.inr h4)⟩
    · refine (hDeg v hv.2).trans (card_le_card fun p hp => ?_)
      obtain ⟨h3, h4, h5⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3, h5⟩, h4⟩
  obtain ⟨H₁, hH₁, hH₁'⟩ := part R₁ B y hn.1 hBP hB hR₁ hyA hyD hDeg
  obtain ⟨H₂, hH₂, hH₂'⟩ := part R₂.reverse B' x (List.nodup_reverse.mpr hn.2.1) hBP'
    (by
      rcases hB' with h | h
      · exact .inr (List.reverse_infix.mpr h)
      · refine .inl ?_
        have := List.reverse_infix.mpr h
        rwa [List.reverse_reverse] at this)
    (by rw [List.head?_reverse]; exact hR₂) hxA hxD hDeg'
  obtain ⟨h, hh, h', hh', hhh'⟩ := h2 H₁ H₂ hH₁.le hH₂.le
  obtain ⟨hG, P₃, e1, e2⟩ := hH₁' h hh
  obtain ⟨hG', P₄, f1, f2⟩ := hH₂' h' hh'
  have hP₃ne : P₃ ≠ [] := fun h => by rw [h] at e2; simp at e2
  have hP₄ne : P₄.reverse ≠ [] := fun h => by
    rw [List.reverse_eq_nil_iff] at h; rw [h] at f2; simp at f2
  refine ⟨P₃ ++ P₄.reverse, ?_, h, h', ?_, ?_, hG.1, hG'.1, hhh'⟩
  · have g1 := (e1 R₂).rev
    rw [List.reverse_append] at g1
    have g2 := (g1.trans (f1 P₃.reverse)).rev
    rwa [List.reverse_append, List.reverse_reverse] at g2
  · rw [List.head?_append_of_ne_nil _ hP₃ne, e2]
  · rw [List.getLast?_append_of_ne_nil _ hP₄ne, List.getLast?_reverse, f2]

open Classical in
/-- Under the stated degree, cut, pivot and size conditions, a nonempty admissible path can be
rotated and reversed to have active endpoints joined by the closing relation. -/
theorem exists_cycle_of_path [Fintype V] {Q Qc : V → V → Prop} {β τ : ℝ}
    {κ κ' m m' k j c : ℕ} (h1 : UpperPairs Q β τ)
    (h2 : ∀ X Y : Finset V, κ' ≤ #X → κ' ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, Qc x y)
    {U : Finset V} (h3 : ∀ C ⊆ U, c ≤ #C → #{v | #{p ∈ C | Q v p} < 2 * m'} ≤ κ)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hκ0 : 0 < κ) {A : Set V} (hUA : ∀ p ∈ U, p ∈ A) {P : List V}
    (hP : P.Nodup) (hne : P ≠ [])
    (ha₀ : ∀ a, P.head? = some a → a ∈ A) (hb₀ : ∀ b, P.getLast? = some b → b ∈ A)
    (hUn : ∀ p ∈ U, ∀ s, Consec P s p → s ∈ A)
    (hdeg : ∀ (P' : List V) v, RotRev Q U A P P' → P'.head? = some v → v ∈ A →
      m + 2 ≤ #{p ∈ U | p ∈ P ∧ Q v p})
    (hU : k * (c + 2) ≤ #{p ∈ U | p ∈ P})
    (hk : 2 * j + 2 ≤ k) (hj : 2 * (k * κ) < 2 ^ j)
    (hm : 10 * β * (k * κ) + 6 * τ < m) (hm' : 6 * β * (k * κ) + 7 * τ < m')
    (hm'' : 5 * β * κ' + 6 * τ < m') :
    ∃ C : List V, RotRev Q U A P C ∧ ∃ a b, C.head? = some a ∧ C.getLast? = some b ∧
      a ∈ A ∧ b ∈ A ∧ Qc a b := by
  have hk0 : 0 < k := by omega
  -- the pieces
  obtain ⟨L, hLP, hLk, hLc⟩ := exists_blocks U hk0 hP hU
  have hLinfix : ∀ B ∈ L, B <:+: P := fun B hB => hLP ▸ infix_flatten hB
  -- the bad set
  let nb : V → Finset V := fun p => {s | s = p ∨ Consec P s p}
  have hnb : ∀ s, #{p | s ∈ nb p} ≤ 3 := by
    intro s
    have h3 : ({p | s ∈ nb p} : Finset V) ⊆ {s} ∪ ({p | Consec P s p} : Finset V) := by
      intro p hp
      have h4 := (mem_filter.mp ((mem_filter.mp hp).2)).2
      rw [mem_union, mem_singleton, mem_filter]
      exact h4.imp Eq.symm fun h => ⟨mem_univ _, h⟩
    refine (card_le_card h3).trans ((card_union_le _ _).trans ?_)
    have := card_consec_le hP s
    rw [card_singleton]; omega
  let I : List V → Finset V := fun B => {p ∈ U | Interior B p}
  have hIc : ∀ B ∈ L, c ≤ #(I B) := fun B hB => by
    have h3 := card_interior U B
    have h4 := hLc B hB
    simp only [I]
    omega
  obtain ⟨D, hD, hDeg⟩ := exists_closure (κ := κ) (M := k * κ) (m := m') h1 hβ hτ
    (ι := Fin L.length) (fun i => I (L.get i))
    (fun i => h3 _ (filter_subset _ _) (hIc _ (List.get_mem L i))) nb hnb (Nat.mul_pos hk0 hκ0)
    (by rw [Fintype.card_fin, hLk]) (by push_cast; linarith)
  have hDeg' : ∀ B ∈ L, ∀ v ∉ D, m' ≤ #{p ∈ ({p ∈ U | Interior B p} : Finset V) |
      Q v p ∧ ∀ s, s = p ∨ Consec P s p → s ∉ D} := by
    intro B hB v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hB
    refine (hDeg v hv i).trans (card_le_card fun p hp => ?_)
    obtain ⟨h3, h4, h5⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h3, h4, fun s hs => h5 s (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩
  have hchain' : P.IsChain (NearActive U A) := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b l₁ l₂ h
    exact ⟨fun hb => hUn b hb a (.inl ⟨l₁, l₂, by rw [h]; simp⟩),
      fun ha => hUn a ha b (.inr ⟨l₁, l₂, by rw [h]; simp⟩)⟩
  have hdegP : ∀ P₁ : List V, RotRev Q U A P P₁ → ∀ (P' : List V) v, RotRev Q U A P₁ P' →
      P'.head? = some v → v ∈ A → m + 2 ≤ #{p ∈ U | p ∈ P₁ ∧ Q v p} := by
    intro P₁ h P' v h3 h5 h6
    refine (hdeg P' v (h.trans h3) h5 h6).trans (card_le_card fun p hp => ?_)
    obtain ⟨h3, h4, h5⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h3, h.perm.mem_iff.mpr h4, h5⟩
  -- both ends become good
  obtain ⟨i₁, hi₁, P₁, hP₁, hr₁, hch₁, x, hx, hxA, hxD⟩ := exists_good_head h1 hβ hτ hUA hP hne
    hchain' ha₀ (hdegP P .refl) hj (by push_cast; linarith) hD
  have hrevch : P₁.reverse.IsChain (NearActive U A) := by
    rw [List.isChain_reverse]
    exact hch₁.imp fun x y h => ⟨h.2, h.1⟩
  have hperm₁ : P₁.reverse.Perm P := P₁.reverse_perm.trans hP₁.perm
  obtain ⟨i₂, hi₂, P₂, hP₂, hr₂, hch₂, y, hy, hyA, hyD⟩ := exists_good_head h1 hβ hτ hUA
    (hperm₁.nodup_iff.mpr hP) (fun h => hne (by rw [h] at hperm₁; exact List.nil_perm.mp hperm₁))
    hrevch (fun a ha => by
      rw [List.head?_reverse, hP₁.getLast?] at ha
      exact hb₀ a ha) (hdegP _ hr₁.rev) hj (by push_cast; linarith) hD
  have hlast₂ : P₂.getLast? = some x := by rw [hP₂.getLast?, List.getLast?_reverse, hx]
  have hperm₂ : P₂.Perm P := hP₂.perm.trans hperm₁
  -- the intact pieces
  obtain ⟨L₁, hL₁, X₁, hX₁, hI₁⟩ := hP₁.pieces hLP
  have hL₁r : (L₁.map List.reverse).reverse.flatten = P₁.reverse := by
    rw [← hL₁, List.reverse_flatten]
  obtain ⟨L₂, hL₂, X₂, hX₂, hI₂⟩ := hP₂.pieces hL₁r
  obtain ⟨M₁, M₂, B, B', hM, hBL, hBL', hB, hB'⟩ := exists_two_intact (L := L) (L₂ := L₂)
    (X := X₁ ++ X₂) (by rw [hLP]; exact hP)
    (fun B hB => by
      have h3 := hLc _ hB
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #{p ∈ U | p ∈ B})
      exact ⟨z, (mem_filter.mp hz).2⟩)
    (by rw [List.length_append, hLk]; omega)
    (fun B hB h3 h4 => by
      rw [List.mem_append, not_or] at h3 h4
      refine hI₂ B ?_ h3.2 h4.2
      have h5 := hI₁ B (.inl hB) h3.1 h4.1
      simp only [List.mem_reverse, List.mem_map]
      rcases h5 with h5 | h5
      · exact .inr ⟨B, h5, rfl⟩
      · exact .inl ⟨B.reverse, h5, List.reverse_reverse B⟩)
  have hP₂e : P₂ = M₁.flatten ++ M₂.flatten := by rw [← hL₂, hM, List.flatten_append]
  have hmem : ∀ B ∈ L, ∀ M : List (List V), (B ∈ M ∨ B.reverse ∈ M) → M.flatten ≠ [] := by
    intro B hB M hM h
    have h3 := hLc _ hB
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #{p ∈ U | p ∈ B})
    have h4 := (mem_filter.mp hz).2
    refine List.ne_nil_of_mem (a := z) ?_ h
    rcases hM with h | h
    · exact (infix_flatten h).subset h4
    · exact (infix_flatten h).subset (List.mem_reverse.mpr h4)
  obtain ⟨C, hC, hC'⟩ := exists_cycle_of_parts h1 h2 hβ hτ hUA hUn (D := D)
    (R₁ := M₁.flatten) (R₂ := M₂.flatten) (B := B) (B' := B') (x := x) (y := y) (m' := m')
    (by rw [← hP₂e]; exact hperm₂.nodup_iff.mpr hP)
    (by rw [hP₂e, List.head?_append_of_ne_nil _ (hmem B hBL M₁ hB)] at hy; exact hy)
    (by
      rw [hP₂e, List.getLast?_append_of_ne_nil _ (hmem B' hBL' M₂ hB')] at hlast₂
      exact hlast₂) hyA hyD hxA hxD (hLinfix B hBL) (hLinfix B' hBL')
    (hB.imp infix_flatten infix_flatten) (hB'.imp infix_flatten infix_flatten)
    (hDeg' B hBL) (hDeg' B' hBL') hm''
  rw [← hP₂e] at hC
  exact ⟨C, (hr₁.rev.trans hr₂).trans hC, hC'⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
