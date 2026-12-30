/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Original formalization by Tsutomu Okano (@toskua) with Meta Muse;
ported with permission.
-/

module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

namespace Finpartition

/-- **Product over block sizes.** For a partition $P$ of a finite set $s$, a commutative monoid
$R$ and a function $f : \mathbb{N} \to R$, the block-size product of $f$ over $P$ is
$\prod_{B \in P} f(|B|)$, the product over the blocks $B$ of $P$ of $f$ applied to the
cardinality of $B$. -/
def cardProd {R : Type*} [CommMonoid R] (P : Finpartition s) (f : ℕ → R) : R :=
  ∏ B ∈ P.parts, f B.card

@[simp]
theorem cardProd_empty {R : Type*} [CommMonoid R] {P : Finpartition (∅ : Finset α)}
    (f : ℕ → R) : P.cardProd f = 1 := by
  have h : P.parts = ∅ := parts_eq_empty_iff.mpr rfl
  simp [cardProd, h]

/-- **Blocks are no larger than the ground set.** If $P$ is a partition of a finite set $s$
and $B$ is a block of $P$, then $|B| \le |s|$. -/
theorem card_le_of_mem_parts (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) :
    B.card ≤ s.card :=
  card_le_card (P.subset hB)

/-- **Blocks are nonempty.** Every block $B$ of a partition of a finite set $s$ satisfies
$|B| \ge 1$. -/
theorem one_le_card_of_mem_parts (P : Finpartition s) {B : Finset α}
    (hB : B ∈ P.parts) : 1 ≤ B.card := by
  have hne : B.Nonempty := P.nonempty_of_mem_parts hB
  exact one_le_card.mpr hne

/-!
### Top recognition and strict bound
-/

private theorem top_parts_eq_singleton_of_ne_bot {s : Finset α}
    (hs : s ≠ ⊥) : (⊤ : Finpartition s).parts = {s} := by
  have hsub : (⊤ : Finpartition s).parts ⊆ {s} := parts_top_subset s
  have hmem : s ∈ (⊤ : Finpartition s).parts := by
    obtain ⟨a, ha⟩ := parts_nonempty (⊤ : Finpartition s) hs
    have ha_eq : a = s := mem_singleton.mp (hsub ha)
    rwa [ha_eq] at ha
  rw [eq_singleton_iff_unique_mem]
  exact ⟨hmem, fun t ht => mem_singleton.mp (hsub ht)⟩

private theorem parts_eq_singleton_of_mem_eq_carrier {s : Finset α}
    (P : Finpartition s) {B : Finset α} (hB : B ∈ P.parts) (hBs : B = s) :
    P.parts = {s} := by
  have h_s_mem : s ∈ P.parts := hBs ▸ hB
  rw [eq_singleton_iff_unique_mem]
  constructor
  · exact h_s_mem
  · intro C hC
    by_cases heq : C = B
    · rw [heq, hBs]
    · exfalso
      have hC_sub : C ⊆ s := P.subset hC
      have hC_sub_B : C ⊆ B := hBs ▸ hC_sub
      have h_disj : Disjoint B C := P.disjoint hB hC (Ne.symm heq)
      have hC_le_bot : C ≤ (⊥ : Finset α) := h_disj hC_sub_B le_rfl
      have hC_eq_bot : C = ⊥ := le_antisymm hC_le_bot bot_le
      exact P.bot_notMem (hC_eq_bot ▸ hC)

private theorem eq_top_of_mem_eq_s (P : Finpartition s) {B : Finset α}
    (hB : B ∈ P.parts) (hBs : B = s) : P = ⊤ := by
  by_cases hs : s = ⊥
  · have h_parts_empty : P.parts = ∅ := parts_eq_empty_iff.mpr hs
    rw [h_parts_empty] at hB
    exact absurd hB (notMem_empty B)
  · have h_parts_eq : P.parts = {s} := parts_eq_singleton_of_mem_eq_carrier P hB hBs
    have h_top_parts : (⊤ : Finpartition s).parts = {s} :=
      top_parts_eq_singleton_of_ne_bot hs
    exact Finpartition.ext (by rw [h_parts_eq, h_top_parts])

/-- **Blocks of a partition other than the coarsest are smaller than the ground set.** Let $P$
be a partition of a finite set $s$ that is not the coarsest partition $\top$ of $s$ (the one
whose only block is $s$ when $s$ is nonempty). Then every block $B$ of $P$ satisfies
$|B| < |s|$. -/
theorem card_lt_of_ne_top (P : Finpartition s) (h_ne_top : P ≠ ⊤)
    {B : Finset α} (hB : B ∈ P.parts) : B.card < s.card := by
  by_contra h_not_lt
  have h_le : s.card ≤ B.card := Nat.le_of_not_lt h_not_lt
  have h_eq : B = s := eq_of_subset_of_card_le (P.subset hB) h_le
  exact h_ne_top (eq_top_of_mem_eq_s P hB h_eq)

/-- **Recognizing the one-block partition.** If $P$ is a partition of a nonempty finite set
$s$, then $P$ is the coarsest partition $\top$ of $s$, whose only block is $s$, if and only if
$P$ has exactly one block. -/
theorem eq_top_iff_card_parts_eq_one (P : Finpartition s) (hs : s.Nonempty) :
    P = ⊤ ↔ P.parts.card = 1 := by
  constructor
  · intro h
    have hs' : s ≠ ⊥ := by
      intro hbot
      rw [bot_eq_empty] at hbot
      exact hs.ne_empty hbot
    rw [h, top_parts_eq_singleton_of_ne_bot hs', card_singleton]
  · intro h_card
    have h_nonempty : P.parts.Nonempty := by
      rw [← card_pos, h_card]
      exact Nat.zero_lt_one
    obtain ⟨B, hB⟩ := h_nonempty
    have h_single : P.parts = {B} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h_card
      have hB_eq : B = a := mem_singleton.mp (ha ▸ hB)
      calc P.parts = {a} := ha
        _ = {B} := by rw [hB_eq]
    have h_sup : P.parts.sup id = s := P.sup_parts
    rw [h_single] at h_sup
    simp only [sup_singleton] at h_sup
    exact eq_top_of_mem_eq_s P hB h_sup

/-!
### Bottom recognition and general bounds
-/

/-- **A partition has a block exactly when its ground set is nonempty.** A partition $P$ of a
finite set $s$ has at least one block, that is, its number of blocks is positive, if and only
if $s$ is nonempty. -/
theorem card_parts_pos_iff (P : Finpartition s) :
    0 < P.parts.card ↔ s.Nonempty := by
  rw [card_pos, parts_nonempty_iff, nonempty_iff_ne_empty, Ne, bot_eq_empty]

theorem one_le_card_parts_of_nonempty (P : Finpartition s) (hs : s.Nonempty) :
    1 ≤ P.parts.card :=
  (card_parts_pos_iff P).mpr hs

/-- **Recognizing the partition into singletons by its number of blocks.** A partition $P$ of a
finite set $s$ is the finest partition $\bot$ of $s$, whose blocks are the singletons $\{a\}$
for $a \in s$, if and only if the number of blocks of $P$ equals $|s|$. -/
theorem eq_bot_iff_card_parts_eq_card (P : Finpartition s) :
    P = ⊥ ↔ P.parts.card = s.card := by
  constructor
  · intro h
    rw [h, card_bot]
  · intro h
    refine eq_bot_iff.2 fun B hB => ?_
    have h_one : ∀ B ∈ P.parts, 1 = B.card :=
      (sum_eq_sum_iff_of_le fun B => one_le_card_of_mem_parts P).1
        (by rw [← card_eq_sum_ones, sum_card_parts, h])
    obtain ⟨a, rfl⟩ := card_eq_one.1 (h_one B hB).symm
    exact ⟨{a}, mem_bot_iff.2 ⟨a, P.subset hB (mem_singleton_self a), rfl⟩, le_rfl⟩

@[simp]
theorem cardProd_bot {R : Type*} [CommMonoid R] (f : ℕ → R) (s : Finset α) :
    (⊥ : Finpartition s).cardProd f = (f 1) ^ s.card := by
  unfold cardProd
  rw [parts_bot]
  let e : α ↪ Finset α := ⟨singleton, singleton_injective⟩
  have h_one : ∀ a ∈ s, f (card (e a)) = f 1 := by
    intro a _
    simp [e]
  calc ∏ a ∈ s.map ⟨singleton, singleton_injective⟩, f (card a)
      = ∏ a ∈ s.map e, f (card a) := rfl
    _ = ∏ a ∈ s, f (card (e a)) := by rw [prod_map]
    _ = ∏ _ ∈ s, f 1 := by apply prod_congr rfl h_one
    _ = (f 1) ^ s.card := by rw [prod_const]

theorem cardProd_top {R : Type*} [CommMonoid R] (hs : s.Nonempty) (f : ℕ → R) :
    (⊤ : Finpartition s).cardProd f = f s.card := by
  have hs' : s ≠ ⊥ := by
    intro h
    rw [bot_eq_empty] at h
    exact hs.ne_empty h
  rw [cardProd, top_parts_eq_singleton_of_ne_bot hs', prod_singleton]

/-- **Monoid homomorphisms preserve block-size products.** Let $P$ be a partition of a finite
set $s$, let $R$ and $S$ be commutative monoids, let $f : \mathbb{N} \to R$, and let
$g : R \to S$ be a monoid homomorphism. Then
$g\bigl(\prod_{B \in P} f(|B|)\bigr) = \prod_{B \in P} g(f(|B|))$, where both products run
over the blocks $B$ of $P$. -/
theorem cardProd_mapMonoidHom {R S : Type*} [CommMonoid R] [CommMonoid S]
    (P : Finpartition s) (f : ℕ → R) (g : R →* S) :
    g (P.cardProd f) = P.cardProd (g ∘ f) := by
  simp [cardProd, map_prod]

/-! ### Bell numbers count finpartitions -/

/-- Adjoining the block `insert a t` to a partition of `s.erase a \ t`, for `t ⊆ s.erase a`,
gives every partition of `s` exactly once. -/
private theorem extend_bijective {a : α} (ha : a ∈ s) :
    Function.Bijective fun x : (t : (s.erase a).powerset) × Finpartition (s.erase a \ t.1) =>
      (x.2.extend (insert_ne_empty a x.1.1) (c := s)
        (disjoint_insert_right.2 ⟨by simp, sdiff_disjoint⟩)
        (by simp [insert_erase ha, sdiff_union_of_subset (mem_powerset.1 x.1.2)]) :
        Finpartition s) := by
  constructor
  · rintro ⟨⟨t, ht⟩, Q⟩ ⟨⟨t', ht'⟩, Q'⟩ h
    have h_notMem {u v : Finset α} (R : Finpartition (s.erase a \ u)) : insert a v ∉ R.parts :=
      fun hv => by simpa using R.subset hv (mem_insert_self a v)
    have h_parts : insert (insert a t) Q.parts = insert (insert a t') Q'.parts := congrArg parts h
    have h_part : insert a t = insert a t' :=
      (mem_insert.1 (h_parts ▸ mem_insert_self _ _)).resolve_right (h_notMem Q')
    obtain rfl : t = t' := by
      rw [← erase_insert (fun hat => notMem_erase a s (mem_powerset.1 ht hat)), h_part,
        erase_insert (fun hat => notMem_erase a s (mem_powerset.1 ht' hat))]
    obtain rfl : Q = Q' := Finpartition.ext <| by
      rw [← erase_insert (h_notMem Q), h_parts, erase_insert (h_notMem Q')]
    rfl
  · intro P
    refine ⟨⟨⟨(P.part a).erase a, mem_powerset.2 (erase_subset_erase a (P.part_subset a))⟩,
      P.ofSubset (erase_subset (P.part a) _) ?_⟩, Finpartition.ext ?_⟩
    · ext x
      have h_mem := congrArg (x ∈ ·) P.sup_parts
      simp only [mem_sup, mem_erase, mem_sdiff, id] at h_mem ⊢
      grind [P.mem_part ha, P.part_mem.2 ha, P.eq_of_mem_parts]
    · simp [P.mem_part ha, P.part_mem.2 ha]

/-- **Bell numbers count set partitions.** The number of partitions of a finite set `s` into
nonempty, pairwise disjoint blocks whose union is `s` (Mathlib's `Finpartition s`, whose parts
exclude `∅`) is the Bell number `Nat.bell (#s)`, where `Nat.bell` is defined by `B 0 = 1` and
`B (n + 1) = ∑ i ≤ n, (n choose i) * B (n - i)`. This is the counting statement left as a TODO
in `Mathlib.Combinatorics.Enumerative.Bell`. -/
theorem card_eq_bell {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.card (Finpartition s) = s.card.bell := by
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact (Fintype.card_unique (α := Finpartition (⊥ : Finset α))).trans Nat.bell_zero.symm
    · rw [← Fintype.card_of_bijective (extend_bijective ha), Fintype.card_sigma,
        sum_coe_sort _ fun t => Fintype.card (Finpartition (s.erase a \ t)),
        sum_congr rfl fun t ht => (ih _ (sdiff_subset.trans_ssubset (erase_ssubset ha))).trans
          (by rw [card_sdiff_of_subset (mem_powerset.1 ht)]),
        sum_powerset_apply_card fun k => ((s.erase a).card - k).bell, Nat.range_succ_eq_Iic,
        ← card_erase_add_one ha, Nat.bell_succ]
      simp only [smul_eq_mul]

end Finpartition
