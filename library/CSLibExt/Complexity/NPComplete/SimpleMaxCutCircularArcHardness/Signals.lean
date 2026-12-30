/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Signals for the interval construction

Positions zero and one are anchors. An edge of the input graph contributes a triangle
on the first anchor and its two vertices. Use a dummy triangle through both anchors
for every other ordered pair, keeping both the number and the total span of links fixed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget

open Cslib.Complexity.Karp

/-- A pair of positions, also used for a closed interval. -/
abbrev Pair := ℕ × ℕ

/-- Sum over occurrences, including repetitions. -/
def tally {α : Type} (xs : List α) (f : α → ℕ) : ℕ := (xs.map f).sum

variable {α β : Type}

/-- `List.sum_nil` for `tally`. -/
@[simp] theorem tally_nil (f : α → ℕ) : tally [] f = 0 := List.sum_nil

/-- `List.sum_cons` for `tally`. -/
@[simp] theorem tally_cons (x : α) (xs : List α) (f : α → ℕ) :
    tally (x :: xs) f = f x + tally xs f := List.sum_cons

/-- `List.sum_append` for `tally`. -/
@[simp] theorem tally_append (xs ys : List α) (f : α → ℕ) :
    tally (xs ++ ys) f = tally xs f + tally ys f := by simp [tally]

/-- `List.map_map` under the sum defining `tally`. -/
@[simp] theorem tally_map (xs : List α) (g : α → β) (f : β → ℕ) :
    tally (xs.map g) f = tally xs (fun x => f (g x)) := congrArg List.sum List.map_map

/-- `List.sum_flatten` for `tally` over a `flatMap`. -/
theorem tally_flatMap (xs : List α) (g : α → List β) (f : β → ℕ) :
    tally (xs.flatMap g) f = tally xs (fun x => tally (g x) f) := by
  rw [tally, List.map_flatMap]
  exact List.sum_flatten.trans (congrArg List.sum List.map_map)

/-- `List.sum_replicate` for a constant summand in `tally`. -/
@[simp] theorem tally_const (xs : List α) (c : ℕ) :
    tally xs (fun _ => c) = xs.length * c := by simp [tally, List.map_const']

/-- `List.sum_map_add` for `tally`. -/
theorem tally_add (xs : List α) (f g : α → ℕ) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := List.sum_map_add

/-- `List.sum_map_mul_left` for `tally`. -/
theorem tally_mul (xs : List α) (m : ℕ) (f : α → ℕ) :
    tally xs (fun x => m * f x) = m * tally xs f := List.sum_map_mul_left xs f m

/-- `List.sum_le_sum` for `tally`. -/
theorem tally_le {xs : List α} {f g : α → ℕ} (h : ∀ x ∈ xs, f x ≤ g x) :
    tally xs f ≤ tally xs g := List.sum_le_sum h

/-- `List.map_congr_left` under the sum defining `tally`. -/
theorem tally_congr {xs : List α} {f g : α → ℕ} (h : ∀ x ∈ xs, f x = g x) :
    tally xs f = tally xs g := congrArg List.sum (List.map_congr_left h)

/-- `Multiset.sum_map_sum_map` for `tally`, with repetitions preserved. -/
theorem tally_comm (xs : List α) (ys : List β) (f : α → β → ℕ) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) :=
  Multiset.sum_map_sum_map (xs : Multiset α) (ys : Multiset β) (f := f)

/-- `List.sum_toFinset` on the duplicate-free list `List.range n`. -/
private theorem tally_range (n : ℕ) (f : ℕ → ℕ) :
    tally (List.range n) f = ∑ i ∈ Finset.range n, f i := by
  rw [tally, ← List.sum_toFinset f List.nodup_range, List.toFinset_range]

/-- Contribution of an edge of a two-coloring. -/
def diff (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Cut size of a list of links between signal positions. -/
def signalScore (es : List Pair) (s : ℕ → Bool) := tally es fun e => diff (s e.1) (s e.2)

/-- The three pairs `(0, b)`, `(b, c)`, `(0, c)`, increasing when `0 < b < c`. -/
def triangle (b c : ℕ) : List Pair := [(0, b), (b, c), (0, c)]

/-- One link per occurrence. Repeated pairs give distinct vertices with identical intervals. -/
def links (n : ℕ) (adj : ℕ → ℕ → Bool) : List Pair :=
  List.replicate (n + 1) (0, 1) ++ (List.range n).map (fun i => (1, i + 2)) ++
    (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      triangle (if i < j ∧ adj i j then i + 2 else 1) (j + 2)

/-- Total number of links. -/
def linkCount (n : ℕ) := n + 1 + n + n * (n * 3)

/-- Number of gaps from the first position to the second, zero for a reversed link. -/
def span (e : Pair) := e.2 - e.1

/-- Sum of the spans, independent of the answers to the adjacency tests. -/
def totalSpan (n : ℕ) := n + 1 + tally (List.range n) (fun i => i + 1) +
  n * tally (List.range n) (fun j => 2 * (j + 2))

/-- Baseline with opposite anchors and no selected vertices. -/
def baseline (n : ℕ) := n + 1 + n * (n * 2)

variable (n : ℕ) (adj : ℕ → ℕ → Bool)

theorem links_length : (links n adj).length = linkCount n := by
  simp [links, triangle, linkCount, List.length_flatMap, List.map_const', Nat.add_assoc]

private theorem triangle_span {b c : ℕ} (h : b ≤ c) :
    tally (triangle b c) span = 2 * c := by
  simp [triangle, span]
  omega

theorem links_span : tally (links n adj) span = totalSpan n := by
  have h (i j : ℕ) : tally (triangle (if i < j ∧ adj i j then i + 2 else 1) (j + 2)) span =
      2 * (j + 2) := triangle_span (by split <;> omega)
  have rep : tally (List.replicate (n + 1) (0, 1)) span = n + 1 := by simp [tally, span]
  simp only [links, totalSpan, tally_append, tally_map, tally_flatMap, h, rep, tally_const,
    List.length_range]
  rfl

theorem links_valid : ∀ e ∈ links n adj, e.1 < e.2 ∧ e.2 < n + 2 := by
  intro e h
  simp only [links, List.mem_append, List.mem_map, List.mem_replicate, List.mem_flatMap,
    List.mem_range] at h
  rcases h with ((⟨_, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, he⟩)
  · simp
  · simp
    omega
  · simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp <;> (try split_ifs) <;> omega

private def tri (s : ℕ → Bool) (i j : ℕ) :=
  signalScore (triangle (if i < j ∧ adj i j then i + 2 else 1) (j + 2)) s

private def row (s : ℕ → Bool) (i : Fin n) : ℕ :=
  diff (s 1) (s (i.val + 2)) + ∑ j : Fin n, tri adj s i j

private theorem score_rows (s : ℕ → Bool) :
    signalScore (links n adj) s =
      (n + 1) * diff (s 0) (s 1) + ∑ i : Fin n, row n adj s i := by
  have rep (f : Pair → ℕ) : tally (List.replicate (n + 1) (0, 1)) f =
      (n + 1) * f (0, 1) := by simp [tally]
  simp only [signalScore, links, tally_append, tally_map, tally_flatMap, rep,
    tally_range, ← Fin.sum_univ_eq_sum_range, row, Finset.sum_add_distrib, Nat.add_assoc]
  rfl

private theorem tri_eq (s : ℕ → Bool) (i j : ℕ) :
    tri adj s i j = if s (if i < j ∧ adj i j then i + 2 else 1) = s 0 ∧
      s (j + 2) = s 0 then 0 else 2 := by
  unfold tri signalScore triangle
  simp only [tally_cons, tally_nil]
  generalize s (if i < j ∧ adj i j then i + 2 else 1) = b
  cases s 0 <;> cases b <;> cases s (j + 2) <;> rfl

private theorem tri_le (s : ℕ → Bool) (i j : ℕ) : tri adj s i j ≤ 2 := by
  rw [tri_eq]; split_ifs <;> decide

private theorem row_le (s : ℕ → Bool) (i : Fin n) :
    row n adj s i ≤ n * 2 + diff (s 1) (s (i.val + 2)) := by
  rw [row, Nat.add_comm]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun j _ => tri_le adj s i j)
  simpa using h

private theorem good_rows (s : ℕ → Bool) (k : ℕ)
    (h : baseline n + k ≤ signalScore (links n adj) s) :
    s 0 ≠ s 1 ∧ k ≤ (Finset.univ.filter fun i : Fin n => n * 2 < row n adj s i).card := by
  rw [score_rows, baseline] at h
  let P := fun i : Fin n => n * 2 < row n adj s i
  have hsum : (∑ i : Fin n, row n adj s i) ≤ n * (n * 2) +
      (Finset.univ.filter P).card := by
    have h' : ∀ i : Fin n, row n adj s i ≤ n * 2 + (if P i then 1 else 0) := by
      intro i
      have hi := row_le n adj s i
      unfold P
      unfold diff at hi
      split_ifs at * <;> omega
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h' i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id] using this
  have hc : (Finset.univ.filter P).card ≤ n := by
    simpa using (Finset.card_filter_le Finset.univ P)
  unfold diff at h
  change s 0 ≠ s 1 ∧ k ≤ (Finset.univ.filter P).card
  split at h
  · rw [Nat.mul_zero] at h
    omega
  · rename_i hne
    rw [Nat.mul_one] at h
    exact ⟨hne, by omega⟩

private theorem good_independent (s : ℕ → Bool) (h : s 0 ≠ s 1) (i j : Fin n)
    (hi : n * 2 < row n adj s i) (hj : n * 2 < row n adj s j) (hij : i < j) :
    adj i j = false := by
  have sel (u : Fin n) (hu : n * 2 < row n adj s u) : s (u.val + 2) = s 0 := by
    have ht := row_le n adj s u
    by_contra hn
    have eq : s (u.val + 2) = s 1 := by
      revert hn h
      cases s (u.val + 2) <;> cases s 0 <;> cases s 1 <;> simp
    simp [diff, eq] at ht
    omega
  by_contra! hadj
  have hz : tri adj s i j = 0 := by
    rw [tri_eq]
    simp [show i.val < j.val from hij, hadj, sel i hi, sel j hj]
  have lt := Finset.sum_lt_sum (s := Finset.univ) (f := fun j : Fin n => tri adj s i j)
    (g := fun _ => 2) (fun j _ => tri_le adj s i j) ⟨j, Finset.mem_univ _, by simp [hz]⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lt
  unfold row diff at hi
  split at hi <;> omega

theorem signals_iff (k : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) = true ↔
      ∃ s, baseline n + k ≤ signalScore (links n (adjBits n bs)) s := by
  rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl, KGVerify.indep_iff]
  let f := adjBits n bs
  constructor
  · rintro ⟨S, hk, hS⟩
    let s : ℕ → Bool
      | 0 => true
      | 1 => false
      | i + 2 => decide (i ∈ S.image Fin.val)
    have hs (i : Fin n) : s (i.val + 2) = true ↔ i ∈ S := by simp [s, Fin.val_inj]
    have ht (i j : Fin n) : tri f s i j = 2 := by
      rw [tri_eq]
      split
      · rename_i h
        split
        · rename_i h'
          have he := hS i j h.1
          simp [KGVerify.Mode.ok, (hs i).mp h'.1, (hs j).mp h'.2,
            show adjBits n bs i j = true from h.2] at he
        · rfl
      · simp [s]
    have hr (i : Fin n) : row n f s i = (if i ∈ S then 1 else 0) + n * 2 := by
      unfold row
      rw [show s 1 = false by rfl, show diff false (s (i.val + 2)) =
        (if i ∈ S then 1 else 0) by simp only [← hs i]; cases s (i.val + 2) <;> rfl]
      simp [ht]
    refine ⟨s, ?_⟩
    rw [score_rows, show diff (s 0) (s 1) = 1 from rfl]
    change baseline n + k ≤ (n + 1) * 1 + ∑ i : Fin n, row n f s i
    simp [hr, baseline, Finset.sum_add_distrib, hk]
    omega
  · rintro ⟨s, h⟩
    obtain ⟨hne, hcard⟩ := good_rows n f s k h
    obtain ⟨S, hS, hk⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S, hk, fun i j hij => ?_⟩
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hz := good_independent n f s hne i j (Finset.mem_filter.mp (hS hi)).2
          (Finset.mem_filter.mp (hS hj)).2 hij
        simp [KGVerify.Mode.ok, show adjBits n bs i j = false from hz]
      · simp [KGVerify.Mode.ok, hj]
    · simp [KGVerify.Mode.ok, hi]

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc.Gadget
