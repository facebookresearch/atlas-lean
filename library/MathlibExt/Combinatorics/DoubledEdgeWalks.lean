/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Walks that traverse every edge at least twice

A walk of length `2 q` in a finite set `V` is a sequence `w 0, …, w (2 q)` with consecutive
entries distinct; its `t`-th edge is the unordered pair `s(w t, w (t + 1))`. If every edge of the
walk is traversed at least twice and the walk visits exactly `v` distinct points, then the number
of such walks is at most `|V| ^ v * 9 ^ q * v ^ (4 (q + 1 - v))`. The walks need not be closed.
The moment method for the spectral norm of a random matrix with independent entries uses this
count for closed walks.

The proof classifies each step as a step to a new point, an unambiguous second traversal (the
edge is traversed for the second time and it is the only edge at the current point traversed
exactly once so far), or any other step. Given the types, a step to a new point has at most `|V|`
targets, an unambiguous second traversal has one, and any other step has at most `v`. A potential
argument bounds the number of other steps by `4 (q + 1 - v)`.
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.DoubledWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

-- A walk `w : Fin (2 q + 1) → V` of length `2 q` with consecutive points distinct in which every
-- edge `s(w t, w (t + 1))` occurs at least twice among the `2 q` steps.
def IsDoubledWalk {q : ℕ} (w : Fin (2 * q + 1) → V) : Prop :=
  (∀ t : Fin (2 * q), w t.castSucc ≠ w t.succ) ∧
    ∀ t : Fin (2 * q), ∃ s : Fin (2 * q), s ≠ t ∧
      s(w s.castSucc, w s.succ) = s(w t.castSucc, w t.succ)

instance {q : ℕ} (w : Fin (2 * q + 1) → V) : Decidable (IsDoubledWalk w) := by
  unfold IsDoubledWalk; infer_instance

/-! ### Walks indexed by `ℕ` -/

-- The edge traversed at step `t` of `W`.
private def edge (W : ℕ → V) (t : ℕ) : Sym2 V := s(W t, W (t + 1))

-- The number of steps before `t` that traverse `f`.
private def mult (W : ℕ → V) (t : ℕ) (f : Sym2 V) : ℕ :=
  ((range t).filter fun s => edge W s = f).card

-- The number of `y` such that `s(x, y)` is traversed exactly once before step `t`.
private def openDeg (W : ℕ → V) (t : ℕ) (x : V) : ℕ :=
  (univ.filter fun y => mult W t s(x, y) = 1).card

-- The type of step `t`: `0` for a step to a new point, `1` for an unambiguous second traversal,
-- `2` for any other step.
private def stepType (W : ℕ → V) (t : ℕ) : Fin 3 :=
  if W (t + 1) ∉ (range (t + 1)).image W then 0
  else if mult W t (edge W t) = 1 ∧ openDeg W t (W t) = 1 then 1 else 2

private lemma card_filter_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ a ∈ s, if p a then 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter]

omit [Fintype V] in
private lemma mult_zero (W : ℕ → V) (f : Sym2 V) : mult W 0 f = 0 := by
  simp [mult]

omit [Fintype V] in
private lemma mult_succ (W : ℕ → V) (t : ℕ) (f : Sym2 V) :
    mult W (t + 1) f = mult W t f + if edge W t = f then 1 else 0 := by
  unfold mult
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rw [add_zero]

omit [Fintype V] in
private lemma mult_congr {W W' : ℕ → V} {t : ℕ} (h : ∀ i ≤ t, W i = W' i) (f : Sym2 V) :
    mult W t f = mult W' t f := by
  unfold mult edge
  congr 1
  refine filter_congr fun s hs => ?_
  have hs := mem_range.1 hs
  rw [h s (by omega), h (s + 1) (by omega)]

omit [Fintype V] in
private lemma image_congr_range {W W' : ℕ → V} {t : ℕ} (h : ∀ i ≤ t, W i = W' i) :
    (range (t + 1)).image W = (range (t + 1)).image W' :=
  image_congr fun i hi => h i (Nat.lt_succ_iff.1 (mem_range.1 hi))

omit [Fintype V] in
private lemma mult_eq_zero_of_notMem {W : ℕ → V} {t : ℕ} {y : V}
    (hy : y ∉ (range (t + 1)).image W) {f : Sym2 V} (hf : y ∈ f) : mult W t f = 0 := by
  unfold mult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs hsf
  have hs := mem_range.1 hs
  subst hsf
  rcases Sym2.mem_iff.1 hf with h | h
  · exact hy (mem_image.2 ⟨s, mem_range.2 (by omega), h.symm⟩)
  · exact hy (mem_image.2 ⟨s + 1, mem_range.2 (by omega), h.symm⟩)

private lemma openDeg_eq_zero_of_notMem {W : ℕ → V} {t : ℕ} {y : V}
    (hy : y ∉ (range (t + 1)).image W) : openDeg W t y = 0 := by
  unfold openDeg
  rw [card_eq_zero, filter_eq_empty_iff]
  intro u _ hu
  rw [mult_eq_zero_of_notMem hy (Sym2.mem_mk_left y u)] at hu
  exact zero_ne_one hu

private lemma openDeg_succ_of_forall_ne {W : ℕ → V} {t : ℕ} {z : V}
    (h : ∀ u, edge W t ≠ s(z, u)) : openDeg W (t + 1) z = openDeg W t z := by
  unfold openDeg
  congr 1
  exact filter_congr fun u _ => by rw [mult_succ, ite_eq_right (h u), add_zero]

private lemma openDeg_succ {W : ℕ → V} {t : ℕ} {z a : V}
    (h : ∀ u, edge W t = s(z, u) ↔ u = a) :
    openDeg W (t + 1) z + (if mult W t s(z, a) = 1 then 1 else 0) =
      openDeg W t z + (if mult W t s(z, a) = 0 then 1 else 0) := by
  unfold openDeg
  rw [card_filter_eq_sum, card_filter_eq_sum, ← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_univ a)]
  have hrest : ∑ u ∈ univ.erase a, (if mult W (t + 1) s(z, u) = 1 then 1 else 0) =
      ∑ u ∈ univ.erase a, (if mult W t s(z, u) = 1 then 1 else 0) := by
    refine sum_congr rfl fun u hu => ?_
    have hne : (if edge W t = s(z, u) then 1 else 0) = 0 :=
      ite_eq_right fun he => ne_of_mem_erase hu ((h u).1 he)
    rw [mult_succ, hne, add_zero]
  rw [hrest, mult_succ, ite_eq_left ((h a).2 rfl)]
  split_ifs <;> omega

/-! ### The potential -/

-- The potential `Σ_y (o y - 2) + [o (W t) ≥ 2]`, where `o` is `openDeg W t`.
private def pot (W : ℕ → V) (t : ℕ) : ℕ :=
  (∑ z, (openDeg W t z - 2)) + if 2 ≤ openDeg W t (W t) then 1 else 0

private lemma pot_zero (W : ℕ → V) : pot W 0 = 0 := by
  have h : ∀ z, openDeg W 0 z = 0 := fun z => by simp [openDeg, mult_zero]
  simp [pot, h]

-- Indicator of an ambiguous second traversal.
private def isSa (W : ℕ → V) (t : ℕ) : ℕ :=
  if mult W t (edge W t) = 1 ∧ 2 ≤ openDeg W t (W t) then 1 else 0

-- Indicator of a first traversal to an old point.
private def isF (W : ℕ → V) (t : ℕ) : ℕ :=
  if W (t + 1) ∈ (range (t + 1)).image W ∧ mult W t (edge W t) = 0 then 1 else 0

-- Indicator of a third or later traversal.
private def isM (W : ℕ → V) (t : ℕ) : ℕ :=
  if 2 ≤ mult W t (edge W t) then 1 else 0

-- Indicator of a step to a new point.
private def isN (W : ℕ → V) (t : ℕ) : ℕ :=
  if W (t + 1) ∈ (range (t + 1)).image W then 0 else 1

-- Indicator of a step of type `2`.
private def isX (W : ℕ → V) (t : ℕ) : ℕ :=
  if stepType W t = 2 then 1 else 0

-- Indicator of a traversal of an edge already traversed exactly `j` times.
private def isMult (W : ℕ → V) (j t : ℕ) : ℕ :=
  if mult W t (edge W t) = j then 1 else 0

-- One step raises the potential by at most `2` at a first traversal to an old point and by at
-- most `1` at a third or later traversal, and lowers it by at least `1` at an ambiguous second
-- traversal.
private lemma pot_step (W : ℕ → V) (t : ℕ) (hne : W t ≠ W (t + 1)) :
    pot W (t + 1) + isSa W t ≤ pot W t + 2 * isF W t + isM W t := by
  have hx := openDeg_succ (W := W) (t := t) (z := W t) (a := W (t + 1))
    (fun u => by rw [edge, Sym2.congr_right, eq_comm])
  have hy := openDeg_succ (W := W) (t := t) (z := W (t + 1)) (a := W t)
    (fun u => by rw [edge, Sym2.eq_swap, Sym2.congr_right, eq_comm])
  rw [Sym2.eq_swap] at hy
  change openDeg W (t + 1) (W t) + (if mult W t (edge W t) = 1 then 1 else 0) =
    openDeg W t (W t) + (if mult W t (edge W t) = 0 then 1 else 0) at hx
  change openDeg W (t + 1) (W (t + 1)) + (if mult W t (edge W t) = 1 then 1 else 0) =
    openDeg W t (W (t + 1)) + (if mult W t (edge W t) = 0 then 1 else 0) at hy
  have hother : ∀ z ∈ (univ.erase (W t)).erase (W (t + 1)),
      openDeg W (t + 1) z - 2 = openDeg W t z - 2 := by
    intro z hz
    have h1 := ne_of_mem_erase hz
    have h2 := ne_of_mem_erase (mem_of_mem_erase hz)
    rw [openDeg_succ_of_forall_ne fun u he => ?_]
    have hz' : z ∈ edge W t := he ▸ Sym2.mem_mk_left z u
    rcases Sym2.mem_iff.1 hz' with h | h
    · exact h2 h
    · exact h1 h
  have hsplit : ∀ g : V → ℕ, ∑ z, g z = g (W t) + (g (W (t + 1)) +
      ∑ z ∈ (univ.erase (W t)).erase (W (t + 1)), g z) := fun g => by
    rw [add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩), add_sum_erase _ _ (mem_univ _)]
  unfold pot isSa isF isM
  rw [hsplit, hsplit (fun z => openDeg W t z - 2), sum_congr rfl hother]
  by_cases hold : W (t + 1) ∈ (range (t + 1)).image W
  · simp only [hold, true_and]
    split_ifs at hx hy ⊢ <;> omega
  · have h1 : mult W t (edge W t) = 0 := mult_eq_zero_of_notMem hold (Sym2.mem_mk_right _ _)
    have h2 : openDeg W t (W (t + 1)) = 0 := openDeg_eq_zero_of_notMem hold
    simp only [hold, false_and]
    split_ifs at hx hy ⊢ <;> omega

-- There are at most twice as many ambiguous second traversals as first traversals to old points,
-- plus the number of third or later traversals.
private lemma sum_isSa_le (W : ℕ → V) (n : ℕ) (hne : ∀ t < n, W t ≠ W (t + 1)) :
    ∑ t ∈ range n, isSa W t ≤ 2 * ∑ t ∈ range n, isF W t + ∑ t ∈ range n, isM W t := by
  suffices h : ∀ k ≤ n, pot W k + ∑ t ∈ range k, isSa W t ≤
      2 * ∑ t ∈ range k, isF W t + ∑ t ∈ range k, isM W t by
    have := h n le_rfl
    omega
  intro k hk
  induction k with
  | zero => simp [pot_zero]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have h1 := pot_step W k (hne k (by omega))
    have h2 := ih (by omega)
    omega

/-! ### Counting identities -/

-- The steps that traverse an edge already traversed exactly `j` times correspond to the edges
-- traversed more than `j` times.
omit [Fintype V] in
private lemma sum_isMult (W : ℕ → V) (j n : ℕ) :
    ∀ k ≤ n, ∑ t ∈ range k, isMult W j t =
      (((range n).image (edge W)).filter fun f => j < mult W k f).card := by
  intro k hk
  induction k with
  | zero => simp [mult_zero]
  | succ k ih =>
    have hmem : edge W k ∈ (range n).image (edge W) :=
      mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩
    rw [sum_range_succ, ih (by omega), card_filter_eq_sum, card_filter_eq_sum,
      ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
    have hrest : ∑ f ∈ ((range n).image (edge W)).erase (edge W k),
        (if j < mult W (k + 1) f then 1 else 0) =
        ∑ f ∈ ((range n).image (edge W)).erase (edge W k),
          (if j < mult W k f then 1 else 0) :=
      sum_congr rfl fun f hf => by
        have hne : (if edge W k = f then 1 else 0) = 0 :=
          ite_eq_right fun h => ne_of_mem_erase hf h.symm
        rw [mult_succ, hne, add_zero]
    rw [hrest, mult_succ, ite_eq_left rfl]
    unfold isMult
    split_ifs <;> omega

omit [Fintype V] in
private lemma card_filter_pos_mult (W : ℕ → V) (n : ℕ) :
    (((range n).image (edge W)).filter fun f => 0 < mult W n f).card =
      ((range n).image (edge W)).card := by
  congr 1
  refine filter_true_of_mem fun f hf => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
  exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, rfl⟩⟩

omit [Fintype V] in
private lemma card_filter_one_lt_mult (W : ℕ → V) (n : ℕ)
    (hd : ∀ t < n, ∃ s < n, s ≠ t ∧ edge W s = edge W t) :
    (((range n).image (edge W)).filter fun f => 1 < mult W n f).card =
      ((range n).image (edge W)).card := by
  congr 1
  refine filter_true_of_mem fun f hf => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
  obtain ⟨s, hs, hst, hse⟩ := hd t (mem_range.1 ht)
  exact one_lt_card.2 ⟨s, mem_filter.2 ⟨mem_range.2 hs, hse⟩, t, mem_filter.2 ⟨ht, rfl⟩, hst⟩

omit [Fintype V] in
private lemma card_image_range (W : ℕ → V) (k : ℕ) :
    ((range (k + 1)).image W).card = 1 + ∑ t ∈ range k, isN W t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range_add_one (n := k + 1), image_insert, sum_range_succ, ← add_assoc, ← ih]
    unfold isN
    split_ifs with h
    · rw [insert_eq_of_mem h, add_zero]
    · rw [card_insert_of_notMem h]

omit [Fintype V] in
private lemma isMult_zero_eq (W : ℕ → V) (t : ℕ) : isMult W 0 t = isN W t + isF W t := by
  unfold isMult isN isF
  by_cases h : W (t + 1) ∈ (range (t + 1)).image W
  · simp only [h, true_and]
    split_ifs <;> omega
  · rw [mult_eq_zero_of_notMem (f := edge W t) h (Sym2.mem_mk_right _ _)]
    simp [h]

omit [Fintype V] in
private lemma isMult_split (W : ℕ → V) (t : ℕ) : 1 = isMult W 0 t + isMult W 1 t + isM W t := by
  unfold isMult isM
  split_ifs <;> omega

private lemma stepType_eq_zero_iff (W : ℕ → V) (t : ℕ) :
    stepType W t = 0 ↔ W (t + 1) ∉ (range (t + 1)).image W := by
  unfold stepType
  split_ifs <;> simp_all

private lemma stepType_eq_one_iff (W : ℕ → V) (t : ℕ) :
    stepType W t = 1 ↔ W (t + 1) ∈ (range (t + 1)).image W ∧
      mult W t (edge W t) = 1 ∧ openDeg W t (W t) = 1 := by
  unfold stepType
  split_ifs <;> simp_all

private lemma stepType_eq_two_iff (W : ℕ → V) (t : ℕ) :
    stepType W t = 2 ↔ W (t + 1) ∈ (range (t + 1)).image W ∧
      ¬ (mult W t (edge W t) = 1 ∧ openDeg W t (W t) = 1) := by
  unfold stepType
  split_ifs <;> simp_all

private lemma isX_le (W : ℕ → V) (t : ℕ) : isX W t ≤ isF W t + isM W t + isSa W t := by
  unfold isX
  split_ifs with h2
  · obtain ⟨hold, hne⟩ := (stepType_eq_two_iff W t).1 h2
    have hpos : 1 ≤ openDeg W t (W t) ∨ mult W t (edge W t) ≠ 1 := by
      by_cases h : mult W t (edge W t) = 1
      · exact Or.inl (card_pos.2 ⟨W (t + 1), mem_filter.2 ⟨mem_univ _, h⟩⟩)
      · exact Or.inr h
    have hne' : openDeg W t (W t) ≠ 1 ∨ mult W t (edge W t) ≠ 1 := by tauto
    unfold isF isM isSa
    simp only [hold, true_and]
    split_ifs <;> omega
  · exact Nat.zero_le _

private lemma ite_stepType_zero (W : ℕ → V) (t : ℕ) :
    (if stepType W t = 0 then 1 else 0) = isN W t := by
  unfold isN
  by_cases h : W (t + 1) ∈ (range (t + 1)).image W
  · rw [ite_eq_right (fun h' => (stepType_eq_zero_iff W t).1 h' h), ite_eq_left h]
  · rw [ite_eq_left ((stepType_eq_zero_iff W t).2 h), ite_eq_right h]

-- The counts of steps of type `0` and `2` of a doubled walk.
private lemma type_counts (W : ℕ → V) (q : ℕ) (hne : ∀ t < 2 * q, W t ≠ W (t + 1))
    (hd : ∀ t < 2 * q, ∃ s < 2 * q, s ≠ t ∧ edge W s = edge W t) :
    (∑ t ∈ range (2 * q), isN W t) + 1 = ((range (2 * q + 1)).image W).card ∧
      ∑ t ∈ range (2 * q), isX W t ≤ 4 * (q + 1 - ((range (2 * q + 1)).image W).card) := by
  have hv := card_image_range W (2 * q)
  have h0 := sum_isMult W 0 (2 * q) (2 * q) le_rfl
  have h1 := sum_isMult W 1 (2 * q) (2 * q) le_rfl
  rw [card_filter_pos_mult] at h0
  rw [card_filter_one_lt_mult W _ hd] at h1
  have hSa := sum_isSa_le W (2 * q) hne
  have hX : ∑ t ∈ range (2 * q), isX W t ≤ ∑ t ∈ range (2 * q), isF W t +
      ∑ t ∈ range (2 * q), isM W t + ∑ t ∈ range (2 * q), isSa W t := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun t _ => isX_le W t
  have hNF : ∑ t ∈ range (2 * q), isMult W 0 t =
      ∑ t ∈ range (2 * q), isN W t + ∑ t ∈ range (2 * q), isF W t := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => isMult_zero_eq W t
  have hsplit : ∑ t ∈ range (2 * q), 1 = ∑ t ∈ range (2 * q), isMult W 0 t +
      ∑ t ∈ range (2 * q), isMult W 1 t + ∑ t ∈ range (2 * q), isM W t := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => isMult_split W t
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at hsplit
  constructor <;> omega

omit [Fintype V] in
private lemma card_image_le_nat (W : ℕ → V) (L : ℕ) :
    ((range (L + 1)).image W).card ≤ ((range L).image (edge W)).card + 1 := by
  have hv := card_image_range W L
  have h0 := sum_isMult W 0 L L le_rfl
  rw [card_filter_pos_mult] at h0
  have : ∑ t ∈ range L, isN W t ≤ ∑ t ∈ range L, isMult W 0 t :=
    sum_le_sum fun t _ => by rw [isMult_zero_eq]; omega
  omega

omit [Fintype V] in
private lemma card_edges_le_nat (W : ℕ → V) (q : ℕ)
    (hd : ∀ t < 2 * q, ∃ s < 2 * q, s ≠ t ∧ edge W s = edge W t) :
    ((range (2 * q)).image (edge W)).card ≤ q := by
  have h0 := sum_isMult W 0 (2 * q) (2 * q) le_rfl
  have h1 := sum_isMult W 1 (2 * q) (2 * q) le_rfl
  rw [card_filter_pos_mult] at h0
  rw [card_filter_one_lt_mult W _ hd] at h1
  have hsplit : ∑ t ∈ range (2 * q), 1 = ∑ t ∈ range (2 * q), isMult W 0 t +
      ∑ t ∈ range (2 * q), isMult W 1 t + ∑ t ∈ range (2 * q), isM W t := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => isMult_split W t
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at hsplit
  omega

/-! ### Counting walks step by step -/

-- `trunc k W` agrees with `W` up to `k` and is constant from `k` on.
private def trunc (k : ℕ) (W : ℕ → V) : ℕ → V := fun i => W (min i k)

omit [Fintype V] [DecidableEq V] in
private lemma trunc_trunc (a b : ℕ) (W : ℕ → V) : trunc a (trunc b W) = trunc (min a b) W := by
  funext i
  simp only [trunc]
  congr 1
  omega

-- If all walks in `S` are constant from `n` on and, for `k < n`, given the earlier points, the
-- point after step `k` of a walk in `S` takes at most `c k` values, then `S` has at most
-- `|V| * ∏ k < n, c k` elements.
omit [DecidableEq V] in
private lemma card_le_of_branching (S : Finset (ℕ → V)) (n : ℕ) (c : ℕ → ℕ)
    (hfr : ∀ W ∈ S, ∀ i, n ≤ i → W i = W n)
    (hbr : ∀ k < n, ∀ W ∈ S, ∃ T : Finset V, T.card ≤ c k ∧
      ∀ W' ∈ S, (∀ i ≤ k, W' i = W i) → W' (k + 1) ∈ T) :
    S.card ≤ Fintype.card V * ∏ k ∈ range n, c k := by
  classical
  have key : ∀ k ≤ n, (S.image (trunc k)).card ≤ Fintype.card V * ∏ j ∈ range k, c j := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [range_zero, prod_empty, mul_one, ← card_univ]
      calc (S.image (trunc 0)).card
          ≤ ((univ : Finset V).image fun x : V => fun _ : ℕ => x).card := by
            refine card_le_card fun p hp => ?_
            obtain ⟨W, -, rfl⟩ := mem_image.1 hp
            exact mem_image.2 ⟨W 0, mem_univ _, funext fun i => by simp [trunc]⟩
        _ ≤ (univ : Finset V).card := card_image_le
    | succ k ih =>
      intro hk
      have hmaps : ∀ p ∈ S.image (trunc (k + 1)), trunc k p ∈ S.image (trunc k) := by
        intro p hp
        obtain ⟨W, hW, rfl⟩ := mem_image.1 hp
        exact mem_image.2 ⟨W, hW, by rw [trunc_trunc, min_eq_left (by omega)]⟩
      have hfib : ∀ a ∈ S.image (trunc k),
          ((S.image (trunc (k + 1))).filter fun p => trunc k p = a).card ≤ c k := by
        intro a ha
        obtain ⟨W₀, hW₀, rfl⟩ := mem_image.1 ha
        obtain ⟨T, hTc, hT⟩ := hbr k (by omega) W₀ hW₀
        refine le_trans (card_le_card_of_injOn (fun p => p (k + 1)) ?_ ?_) hTc
        · intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨W, hW, rfl⟩ := mem_image.1 hp1
          rw [trunc_trunc, min_eq_left (by omega)] at hp2
          have hagree : ∀ i ≤ k, W i = W₀ i := fun i hi => by
            have := congrFun hp2 i
            simpa [trunc, min_eq_left hi] using this
          have := hT W hW hagree
          simpa [trunc] using this
        · intro p hp p' hp' hpp'
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨hp1', hp2'⟩ := mem_filter.1 hp'
          obtain ⟨W, -, rfl⟩ := mem_image.1 hp1
          obtain ⟨W', -, rfl⟩ := mem_image.1 hp1'
          rw [trunc_trunc, min_eq_left (by omega)] at hp2 hp2'
          simp only [trunc, min_self] at hpp'
          funext i
          simp only [trunc]
          by_cases hi : i ≤ k
          · have h1 := congrFun hp2 i
            have h2 := congrFun hp2' i
            simp only [trunc, min_eq_left hi] at h1 h2
            rw [min_eq_left (by omega : i ≤ k + 1), h1, h2]
          · rw [min_eq_right (by omega : k + 1 ≤ i)]
            exact hpp'
      calc (S.image (trunc (k + 1))).card ≤ c k * (S.image (trunc k)).card :=
            card_le_mul_card_image_of_maps_to hmaps (c k) hfib
        _ ≤ c k * (Fintype.card V * ∏ j ∈ range k, c j) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = Fintype.card V * ∏ j ∈ range (k + 1), c j := by rw [prod_range_succ]; ac_rfl
  have hS : S.image (trunc n) = S := by
    conv_rhs => rw [← image_id (s := S)]
    refine image_congr fun W hW => funext fun i => ?_
    simp only [trunc, id]
    rcases le_total i n with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hfr W hW i h]
  simpa [hS] using key n le_rfl

private lemma prod_types (σ : ℕ → Fin 3) (a b n : ℕ) :
    ∏ k ∈ range n, (if σ k = 0 then a else if σ k = 1 then 1 else b) =
      a ^ (∑ k ∈ range n, if σ k = 0 then 1 else 0) *
        b ^ (∑ k ∈ range n, if σ k = 2 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, sum_range_succ, ih, pow_add, pow_add]
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 (σ n) with h | h | h <;> simp [h, mul_comm, mul_left_comm, mul_assoc]

private lemma card_fin_fun_le (n : ℕ) : Fintype.card (Fin n → Fin 3) ≤ 3 ^ n := by
  induction n with
  | zero => exact le_of_eq rfl
  | succ n ih =>
    rw [← card_univ]
    calc (univ : Finset (Fin (n + 1) → Fin 3)).card
        ≤ 3 * (univ.image fun τ : Fin (n + 1) → Fin 3 => (Fin.tail τ : Fin n → Fin 3)).card := by
          refine card_le_mul_card_image _ 3 fun b _ => ?_
          calc (univ.filter fun τ : Fin (n + 1) → Fin 3 => (Fin.tail τ : Fin n → Fin 3) = b).card
              ≤ (univ : Finset (Fin 3)).card := by
                refine card_le_card_of_injOn (fun τ => τ 0) (fun _ _ => mem_univ _) ?_
                intro τ hτ τ' hτ' h
                rw [← Fin.cons_self_tail τ, ← Fin.cons_self_tail τ']
                simp only at h
                rw [h, (mem_filter.1 hτ).2, (mem_filter.1 hτ').2]
            _ = 3 := by simp
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left _ ((card_le_univ _).trans ih)
      _ = 3 ^ (n + 1) := (pow_succ' 3 n).symm

/-! ### From `Fin` to `ℕ` -/

-- The walk `w` extended to `ℕ` by its last point.
private def ext {L : ℕ} (w : Fin (L + 1) → V) (t : ℕ) : V :=
  w ⟨min t L, Nat.lt_succ_of_le (min_le_right t L)⟩

omit [Fintype V] [DecidableEq V] in
private lemma ext_of_le {L : ℕ} (w : Fin (L + 1) → V) {t : ℕ} (ht : t ≤ L) :
    ext w t = w ⟨t, Nat.lt_succ_of_le ht⟩ :=
  congrArg w (Fin.ext (min_eq_left ht))

omit [Fintype V] [DecidableEq V] in
private lemma ext_castSucc {L : ℕ} (w : Fin (L + 1) → V) (t : Fin L) :
    w t.castSucc = ext w t := by
  rw [ext_of_le w (by omega : (t : ℕ) ≤ L)]
  exact congrArg w (Fin.ext rfl)

omit [Fintype V] [DecidableEq V] in
private lemma ext_succ {L : ℕ} (w : Fin (L + 1) → V) (t : Fin L) :
    w t.succ = ext w (t + 1) := by
  rw [ext_of_le w (by omega : (t : ℕ) + 1 ≤ L)]
  exact congrArg w (Fin.ext rfl)

omit [Fintype V] in
private lemma image_eq_ext {L : ℕ} (w : Fin (L + 1) → V) :
    univ.image w = (range (L + 1)).image (ext w) := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, by rw [ext_of_le w (Nat.lt_succ_iff.1 i.2)]⟩
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, rfl⟩

omit [Fintype V] in
private lemma edges_eq_ext {L : ℕ} (w : Fin (L + 1) → V) :
    (univ.image fun t : Fin L => s(w t.castSucc, w t.succ)) = (range L).image (edge (ext w)) := by
  ext f
  simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, by rw [edge, ext_castSucc w, ext_succ w]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by rw [ext_castSucc w, ext_succ w]; rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma ext_injective {L : ℕ} : Function.Injective (ext (V := V) (L := L)) := by
  intro w w' h
  funext i
  have := congrFun h i
  rwa [ext_of_le w (Nat.lt_succ_iff.1 i.2), ext_of_le w' (Nat.lt_succ_iff.1 i.2)] at this

omit [Fintype V] [DecidableEq V] in
private lemma doubled_ext {q : ℕ} {w : Fin (2 * q + 1) → V} (hw : IsDoubledWalk w) :
    (∀ t < 2 * q, ext w t ≠ ext w (t + 1)) ∧
      ∀ t < 2 * q, ∃ s < 2 * q, s ≠ t ∧ edge (ext w) s = edge (ext w) t := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := hw.1 ⟨t, ht⟩
    rwa [ext_castSucc w, ext_succ w] at this
  · obtain ⟨s, hs, he⟩ := hw.2 ⟨t, ht⟩
    rw [ext_castSucc w, ext_succ w, ext_castSucc w, ext_succ w] at he
    exact ⟨s, s.2, fun h => hs (Fin.ext h), he⟩

-- The main estimate for walks indexed by `ℕ`.
private lemma card_le_nat (q v : ℕ) (S : Finset (ℕ → V))
    (hS : ∀ W ∈ S, (∀ i, 2 * q ≤ i → W i = W (2 * q)) ∧ (∀ t < 2 * q, W t ≠ W (t + 1)) ∧
      (∀ t < 2 * q, ∃ s < 2 * q, s ≠ t ∧ edge W s = edge W t) ∧
      ((range (2 * q + 1)).image W).card = v) :
    S.card ≤ Fintype.card V ^ v * 9 ^ q * v ^ (4 * (q + 1 - v)) := by
  let τ : (ℕ → V) → (Fin (2 * q) → Fin 3) := fun W k => stepType W k
  have hfib : ∀ τ₀ ∈ S.image τ, (S.filter fun W => τ W = τ₀).card ≤
      Fintype.card V ^ v * v ^ (4 * (q + 1 - v)) := by
    intro τ₀ hτ₀
    obtain ⟨W₀, hW₀, rfl⟩ := mem_image.1 hτ₀
    obtain ⟨-, hne₀, hd₀, hv₀⟩ := hS W₀ hW₀
    obtain ⟨hN, hX⟩ := type_counts W₀ q hne₀ hd₀
    rw [hv₀] at hN hX
    have hv1 : 0 < v := by omega
    have hτ : ∀ W ∈ S.filter (fun W => τ W = τ W₀), ∀ k < 2 * q,
        stepType W k = stepType W₀ k := fun W hW k hk =>
      congrFun (mem_filter.1 hW).2 ⟨k, hk⟩
    have hbr := card_le_of_branching (S.filter fun W => τ W = τ W₀) (2 * q)
      (fun k => if stepType W₀ k = 0 then Fintype.card V
        else if stepType W₀ k = 1 then 1 else v)
      (fun W hW => (hS W (mem_filter.1 hW).1).1) (by
        intro k hk W hW
        refine ⟨if stepType W₀ k = 0 then univ else if stepType W₀ k = 1 then
            univ.filter (fun y => mult W k s(W k, y) = 1) else (range (k + 1)).image W,
          ?_, ?_⟩
        · have hWk := hτ W hW k hk
          split_ifs with h0 h1
          · exact card_univ.le
          · rw [h1] at hWk
            exact ((stepType_eq_one_iff W k).1 hWk).2.2.le
          · rw [← (hS W (mem_filter.1 hW).1).2.2.2]
            exact card_le_card (image_subset_image (range_subset_range.2 (by omega)))
        · intro W' hW' hagree
          have h' := hτ W' hW' k hk
          split_ifs with h0 h1
          · exact mem_univ _
          · rw [h1] at h'
            obtain ⟨-, hm, -⟩ := (stepType_eq_one_iff W' k).1 h'
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rw [← mult_congr hagree, ← hagree k le_rfl]
            exact hm
          · have h2 : stepType W' k = 2 := by omega
            rw [← image_congr_range hagree]
            exact ((stepType_eq_two_iff W' k).1 h2).1)
    refine hbr.trans ?_
    rw [prod_types (fun k => stepType W₀ k)]
    have hN' : ∑ k ∈ range (2 * q), (if stepType W₀ k = 0 then 1 else 0) =
        ∑ k ∈ range (2 * q), isN W₀ k := sum_congr rfl fun k _ => ite_stepType_zero W₀ k
    rw [hN']
    calc Fintype.card V * (Fintype.card V ^ (∑ k ∈ range (2 * q), isN W₀ k) *
          v ^ (∑ k ∈ range (2 * q), isX W₀ k))
        = Fintype.card V ^ ((∑ k ∈ range (2 * q), isN W₀ k) + 1) *
          v ^ (∑ k ∈ range (2 * q), isX W₀ k) := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ Fintype.card V ^ v * v ^ (4 * (q + 1 - v)) := by
        rw [hN]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 hX)
  calc S.card ≤ (Fintype.card V ^ v * v ^ (4 * (q + 1 - v))) * (S.image τ).card :=
        card_le_mul_card_image S _ hfib
    _ ≤ (Fintype.card V ^ v * v ^ (4 * (q + 1 - v))) * 9 ^ q := by
        refine Nat.mul_le_mul_left _ ?_
        calc (S.image τ).card ≤ Fintype.card (Fin (2 * q) → Fin 3) := card_le_univ _
          _ ≤ 3 ^ (2 * q) := card_fin_fun_le _
          _ = 9 ^ q := by rw [pow_mul, show (3 : ℕ) ^ 2 = 9 from rfl]
    _ = Fintype.card V ^ v * 9 ^ q * v ^ (4 * (q + 1 - v)) := Nat.mul_right_comm _ _ _

theorem card_doubledWalks_le (q v : ℕ) :
    (univ.filter fun w : Fin (2 * q + 1) → V =>
        IsDoubledWalk w ∧ (univ.image w).card = v).card ≤
      Fintype.card V ^ v * 9 ^ q * v ^ (4 * (q + 1 - v)) := by
  classical
  rw [← card_image_of_injective _ ext_injective]
  refine card_le_nat q v _ fun W hW => ?_
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hW
  obtain ⟨hd, hv⟩ := (mem_filter.1 hw).2
  refine ⟨fun i hi => ?_, (doubled_ext hd).1, (doubled_ext hd).2, ?_⟩
  · simp only [ext, min_eq_right hi, min_self]
  · rw [← image_eq_ext, hv]

-- The number of distinct points of a walk is at most one more than its number of distinct edges.
omit [Fintype V] in
theorem card_image_le_card_edges_add_one {L : ℕ} (w : Fin (L + 1) → V) :
    (univ.image w).card ≤ (univ.image fun t : Fin L => s(w t.castSucc, w t.succ)).card + 1 := by
  rw [image_eq_ext, edges_eq_ext]
  exact card_image_le_nat _ L

-- A walk of length `2 q` in which every edge occurs twice has at most `q` distinct edges.
omit [Fintype V] in
theorem card_edges_le_of_isDoubledWalk {q : ℕ} {w : Fin (2 * q + 1) → V}
    (hw : IsDoubledWalk w) :
    (univ.image fun t : Fin (2 * q) => s(w t.castSucc, w t.succ)).card ≤ q := by
  rw [edges_eq_ext]
  exact card_edges_le_nat _ q (doubled_ext hw).2

end MathlibExt.Combinatorics.DoubledWalk
