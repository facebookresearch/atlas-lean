/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BALL SORT PUZZLE is NP-complete

Source:
T. Ito, J. Kawahara, S. Minato, Y. Otachi, T. Saitoh, A. Suzuki, R. Uehara, T. Uno,
K. Yamanaka and R. Yoshinaka, "Sorting balls and water: equivalence and computational
complexity", Theoretical Computer Science 978 (2023), 114158, doi:10.1016/j.tcs.2023.114158,
Theorem 9 (BSP); arXiv:2202.09495.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BallSortPuzzleDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to BALL SORT PUZZLE

INSTANCE: a capacity `h`, a number `k` of empty bins, and a list of full bins, each holding `h`
balls whose colors are natural numbers.
QUESTION: is there a sequence of ball moves after which every bin is empty or holds `h` balls of
one color? A ball move takes the top ball of a bin to another bin that holds fewer than `h` balls
and is empty or has a top ball of the same color.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module proves the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `ballSortPuzzle_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.BallSortPuzzleMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open Finset Relation
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyConst polyEncode)

/-! ### Configurations as functions on the positions of the bins -/

-- The configuration of `N` bins whose bin at position `x` is `f x`.
private def board (N : ℕ) (f : ℕ → List ℕ) : List (List ℕ) := (List.range N).map f

-- A ball move with capacity `h` between two configurations of `N` bins.
private def Move (N h : ℕ) (f f' : ℕ → List ℕ) : Prop :=
  ∃ a < N, ∃ b < N, a ≠ b ∧ ∃ (c : ℕ) (r : List ℕ), f a = r ++ [c] ∧
    (f b = [] ∨ (f b).getLast? = some c) ∧ (f b).length + 1 ≤ h ∧
    f' = Function.update (Function.update f a r) b (f b ++ [c])

private theorem set_board (N : ℕ) (f : ℕ → List ℕ) (a : ℕ) (r : List ℕ) :
    (board N f).set a r = board N (Function.update f a r) := by
  refine List.ext_getElem (by simp [board]) fun i h₁ h₂ => ?_
  simp [board, List.getElem_set, Function.update_apply, eq_comm]

private theorem ballMove_board {N h : ℕ} {f : ℕ → List ℕ} {s : List (List ℕ)} :
    BallMove h (board N f) s ↔ ∃ f', Move N h f f' ∧ s = board N f' := by
  have hlen : (board N f).length = N := by simp [board]
  have hget : ∀ (i : ℕ) (hi : i < (board N f).length), (board N f)[i] = f i := by
    simp [board]
  constructor
  · rintro ⟨a, b, hab, c, r, ha, hb, hl, rfl⟩
    simp only [Fin.getElem_fin, hget] at ha hb hl ⊢
    refine ⟨_, ⟨a, a.2.trans_eq hlen, b, b.2.trans_eq hlen, Fin.val_ne_of_ne hab, c, r, ha, hb, hl,
      rfl⟩, ?_⟩
    rw [set_board, set_board]
  · rintro ⟨_, ⟨a, ha', b, hb', hab, c, r, ha, hb, hl, rfl⟩, rfl⟩
    refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, by simpa using hab, c, r, ?_, ?_, ?_, ?_⟩
    · simpa only [Fin.getElem_fin, hget] using ha
    · simpa only [Fin.getElem_fin, hget] using hb
    · simpa only [Fin.getElem_fin, hget] using hl
    · simp only [Fin.getElem_fin, hget, set_board]

private theorem reach_board {N h : ℕ} {f : ℕ → List ℕ} {s : List (List ℕ)} :
    ReflTransGen (BallMove h) (board N f) s ↔
      ∃ f', ReflTransGen (Move N h) f f' ∧ s = board N f' := by
  constructor
  · intro hs
    induction hs with
    | refl => exact ⟨f, .refl, rfl⟩
    | tail _ hm ih =>
      obtain ⟨f₁, hr, rfl⟩ := ih
      obtain ⟨f₂, hm', rfl⟩ := ballMove_board.1 hm
      exact ⟨f₂, hr.tail hm', rfl⟩
  · rintro ⟨f', hr, rfl⟩
    induction hr with
    | refl => exact .refl
    | tail _ hm ih => exact ih.tail (ballMove_board.2 ⟨_, hm, rfl⟩)

private theorem feasible_board {i : BallSortPuzzleInstance} {N : ℕ} {f : ℕ → List ℕ}
    (hi : initial i = board N f) :
    BallSortPuzzleFeasible i ↔ ∃ f', ReflTransGen (Move N i.1) f f' ∧
      ∀ x < N, f' x = [] ∨ ∃ c, f' x = List.replicate i.1 c := by
  have hsort : ∀ f', Sorted i.1 (board N f') ↔
      ∀ x < N, f' x = [] ∨ ∃ c, f' x = List.replicate i.1 c := by
    simp [Sorted, board]
  unfold BallSortPuzzleFeasible
  rw [hi]
  constructor
  · rintro ⟨s, hr, hs⟩
    obtain ⟨f', hr', rfl⟩ := reach_board.1 hr
    exact ⟨f', hr', (hsort f').1 hs⟩
  · rintro ⟨f', hr, hs⟩
    exact ⟨_, reach_board.2 ⟨f', hr, rfl⟩, (hsort f').2 hs⟩

/-! ### Sorting the bins of three items -/

-- The full bin of an item of size `s`: `h - s` balls of color `0` under `s` balls of color `1`.
private def itemBin (h s : ℕ) : List ℕ := List.replicate (h - s) 0 ++ List.replicate s 1

-- The bins of the items, then an empty bin at position `n`.
private def start (n h : ℕ) (s : ℕ → ℕ) (x : ℕ) : List ℕ := if x < n then itemBin h (s x) else []

private theorem top_replicate (k c : ℕ) :
    List.replicate k c = [] ∨ (List.replicate k c).getLast? = some c := by
  cases k with
  | zero => exact .inl rfl
  | succ k => exact .inr (by rw [List.replicate_succ', List.getLast?_concat])

-- The top `k` balls of bin `a`, all of color `c`, move to bin `b`.
private theorem pour {N h a b : ℕ} (haN : a < N) (hbN : b < N) (hab : a ≠ b) (c : ℕ)
    (r : List ℕ) (k : ℕ) :
    ∀ f : ℕ → List ℕ, f a = r ++ List.replicate k c → (f b = [] ∨ (f b).getLast? = some c) →
      (f b).length + k ≤ h → ∃ f', ReflTransGen (Move N h) f f' ∧ f' a = r ∧
        f' b = f b ++ List.replicate k c ∧ ∀ x, x ≠ a → x ≠ b → f' x = f x := by
  induction k with
  | zero => exact fun f ha _ _ => ⟨f, .refl, by simpa using ha, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro f ha hb hl
    obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ = Function.update
        (Function.update f a (r ++ List.replicate k c)) b (f b ++ [c]) := ⟨_, rfl⟩
    have hm : Move N h f f₁ := ⟨a, haN, b, hbN, hab, c, _, by
      rw [ha, List.replicate_succ', List.append_assoc], hb, by omega, hf₁⟩
    have h₁ : f₁ b = f b ++ [c] := by rw [hf₁, Function.update_self]
    obtain ⟨f', hr, ha', hb', hx⟩ := ih f₁
      (by rw [hf₁, Function.update_of_ne hab, Function.update_self])
      (.inr (by rw [h₁, List.getLast?_concat]))
      (by rw [h₁, List.length_append, List.length_singleton]; omega)
    refine ⟨f', .head hm hr, ha', ?_, fun x hxa hxb => ?_⟩
    · rw [hb', h₁, List.append_assoc, List.singleton_append, ← List.replicate_succ]
    · rw [hx x hxa hxb, hf₁, Function.update_of_ne hxb, Function.update_of_ne hxa]

-- Three bins whose items have total size `h` are sorted with the help of an empty bin, and one
-- of them becomes empty.
private theorem sort_three {N h s₁ s₂ s₃ i j k e : ℕ} (hs : s₁ + s₂ + s₃ = h) (hi : i < N)
    (hj : j < N) (hk : k < N) (he : e < N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hie : i ≠ e) (hje : j ≠ e) (hke : k ≠ e) {f : ℕ → List ℕ} (fi : f i = itemBin h s₁)
    (fj : f j = itemBin h s₂) (fk : f k = itemBin h s₃) (fe : f e = []) :
    ∃ f', ReflTransGen (Move N h) f f' ∧ f' i = List.replicate h 0 ∧
      f' j = List.replicate h 0 ∧ f' k = [] ∧ f' e = List.replicate h 1 ∧
      ∀ x, x ≠ i → x ≠ j → x ≠ k → x ≠ e → f' x = f x := by
  -- The balls of color `1` fill the empty bin.
  obtain ⟨f₁, r₁, i₁, e₁, o₁⟩ := pour (h := h) hi he hie 1 _ s₁ f fi (.inl fe)
    (by rw [fe, List.length_nil]; omega)
  rw [fe, List.nil_append] at e₁
  obtain ⟨f₂, r₂, j₂, e₂, o₂⟩ := pour (h := h) hj he hje 1 _ s₂ f₁
    ((o₁ j hij.symm hje).trans fj) (e₁ ▸ top_replicate _ _)
    (by rw [e₁, List.length_replicate]; omega)
  rw [e₁, ← List.replicate_add] at e₂
  obtain ⟨f₃, r₃, k₃, e₃, o₃⟩ := pour (h := h) hk he hke 1 _ s₃ f₂
    (((o₂ k hjk.symm hke).trans (o₁ k hik.symm hke)).trans fk) (e₂ ▸ top_replicate _ _)
    (by rw [e₂, List.length_replicate]; omega)
  rw [e₂, ← List.replicate_add, hs] at e₃
  have i₃ : f₃ i = List.replicate (h - s₁) 0 := by rw [o₃ i hik hie, o₂ i hij hie, i₁]
  have j₃ : f₃ j = List.replicate (h - s₂) 0 := by rw [o₃ j hjk hje, j₂]
  have k₃' : f₃ k = List.replicate s₂ 0 ++ List.replicate s₁ 0 := by
    rw [k₃, ← List.replicate_add]; congr 1; omega
  -- The balls of color `0` of the third bin fill the first two.
  obtain ⟨f₄, r₄, k₄, i₄, o₄⟩ := pour (h := h) hk hi hik.symm 0 _ s₁ f₃ k₃'
    (i₃ ▸ top_replicate _ _) (by rw [i₃, List.length_replicate]; omega)
  have j₄ : f₄ j = List.replicate (h - s₂) 0 := by rw [o₄ j hjk hij.symm, j₃]
  obtain ⟨f₅, r₅, k₅, j₅, o₅⟩ := pour (h := h) hk hj hjk.symm 0 [] s₂ f₄ k₄
    (j₄ ▸ top_replicate _ _) (by rw [j₄, List.length_replicate]; omega)
  refine ⟨f₅, (((r₁.trans r₂).trans r₃).trans r₄).trans r₅, ?_, ?_, k₅, ?_,
    fun x xi xj xk xe => ?_⟩
  · rw [o₅ i hik hij, i₄, i₃, ← List.replicate_add]; congr 1; omega
  · rw [j₅, j₄, ← List.replicate_add]; congr 1; omega
  · rw [o₅ e hke.symm hje.symm, o₄ e hke.symm hie.symm, e₃]
  · rw [o₅ x xk xj, o₄ x xk xi, o₃ x xk xe, o₂ x xj xe, o₁ x xi xe]

-- If the items fall into `m` groups of three of total size `h`, then the bins of the first `T`
-- groups can be sorted, with one empty bin left.
private theorem sort_groups {n m h : ℕ} {s g : ℕ → ℕ}
    (hg : ∀ t < m, #{i ∈ range n | g i = t} = 3 ∧ ∑ i ∈ range n with g i = t, s i = h) (T : ℕ) :
    T ≤ m → ∃ f e, ReflTransGen (Move (n + 1) h) (start n h s) f ∧ e ≤ n ∧ f e = [] ∧
      (∀ i < n, T ≤ g i → i ≠ e ∧ f i = itemBin h (s i)) ∧
      ∀ x ≤ n, x ≠ e → (x < n → g x < T) → ∃ c, f x = List.replicate h c := by
  induction T with
  | zero =>
    refine fun _ => ⟨_, n, .refl, le_rfl, by simp [start],
      fun i hi _ => ⟨hi.ne, by simp [start, hi]⟩, fun x hx hxn hT => ?_⟩
    exact absurd (hT (lt_of_le_of_ne hx hxn)) (Nat.not_lt_zero _)
  | succ T ih =>
    intro hT
    obtain ⟨f, e, hr, he, fe, hu, hd⟩ := ih (by omega)
    obtain ⟨hc, hs⟩ := hg T hT
    obtain ⟨i, j, k, hij, hik, hjk, hS⟩ := card_eq_three.1 hc
    have hmem : ∀ x, x ∈ ({i, j, k} : Finset ℕ) ↔ x < n ∧ g x = T := fun x => by
      rw [← hS, mem_filter, mem_range]
    have mi := (hmem i).1 (by simp)
    have mj := (hmem j).1 (by simp)
    have mk := (hmem k).1 (by simp)
    rw [hS, sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton,
      ← add_assoc] at hs
    obtain ⟨ei, fi⟩ := hu i mi.1 mi.2.ge
    obtain ⟨ej, fj⟩ := hu j mj.1 mj.2.ge
    obtain ⟨ek, fk⟩ := hu k mk.1 mk.2.ge
    obtain ⟨f', hr', fi', fj', fk', fe', ho⟩ := sort_three (N := n + 1) hs (by omega) (by omega)
      (by omega) (by omega) hij hik hjk ei ej ek fi fj fk fe
    refine ⟨f', k, hr.trans hr', by omega, fk', fun x hx hxT => ?_, fun x hx hxk hxT => ?_⟩
    · have hne : x ≠ i ∧ x ≠ j ∧ x ≠ k :=
        ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
      obtain ⟨hxe, hfx⟩ := hu x hx (by omega)
      exact ⟨hne.2.2, (ho x hne.1 hne.2.1 hne.2.2 hxe).trans hfx⟩
    · by_cases hxi : x = i
      · exact ⟨0, hxi ▸ fi'⟩
      by_cases hxj : x = j
      · exact ⟨0, hxj ▸ fj'⟩
      by_cases hxe : x = e
      · exact ⟨1, hxe ▸ fe'⟩
      rw [ho x hxi hxj hxk hxe]
      refine hd x hx hxe fun hxn => ?_
      have h₁ := hxT hxn
      have h₂ : g x ≠ T := fun h => by
        have := (hmem x).2 ⟨hxn, h⟩
        simp [hxi, hxj, hxk] at this
      omega

/-! ### Grouping the items of a sorted puzzle -/

-- At most one of the colors `0` and `1` occurs.
private def Mono (b : List ℕ) : Prop := 0 ∉ b ∨ 1 ∉ b

-- The items in `O` fall into groups of total size `h`, and one more group of smaller size.
private def Packed (h : ℕ) (s : ℕ → ℕ) (O : Finset ℕ) : Prop :=
  ∃ (g : ℕ → ℕ) (q : ℕ), (∀ i ∈ O, g i ≤ q) ∧ (∀ t < q, ∑ i ∈ O with g i = t, s i = h) ∧
    ∑ i ∈ O with g i = q, s i < h

private theorem sum_groups {h q : ℕ} {s g : ℕ → ℕ} {O : Finset ℕ} (hg : ∀ i ∈ O, g i ≤ q)
    (hq : ∀ t < q, ∑ i ∈ O with g i = t, s i = h) :
    ∑ i ∈ O, s i = q * h + ∑ i ∈ O with g i = q, s i := by
  rw [← sum_fiberwise_of_maps_to (t := range (q + 1)) (g := g)
    (fun i hi => mem_range.2 (Nat.lt_succ_of_le (hg i hi))) s, sum_range_succ,
    sum_congr rfl (fun t ht => hq t (mem_range.1 ht)), sum_const, card_range, smul_eq_mul]

private theorem packed_insert {h p a : ℕ} {s : ℕ → ℕ} {O : Finset ℕ} (hP : Packed h s O)
    (ha : a ∉ O) (hs : 0 < s a) (h₁ : p * h ≤ ∑ i ∈ O, s i)
    (h₂ : ∑ i ∈ O, s i + s a ≤ (p + 1) * h) : Packed h s (insert a O) := by
  obtain ⟨g, q, hg, hq, hl⟩ := hP
  have hsum := sum_groups hg hq
  -- The last group has number `p`.
  obtain rfl : p = q := by
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have := Nat.mul_le_mul_right h (show p + 1 ≤ q from hlt)
      omega
    · exact heq
    · have := Nat.mul_le_mul_right h (show q + 1 ≤ p from hgt)
      rw [Nat.succ_mul] at this
      omega
  rw [Nat.succ_mul] at h₂
  have hstep : ∀ t, ∑ i ∈ insert a O with Function.update g a p i = t, s i =
      (if p = t then s a else 0) + ∑ i ∈ O with g i = t, s i := fun t => by
    rw [sum_filter, sum_insert ha, Function.update_self, sum_filter]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
  have hle : ∀ i ∈ insert a O, Function.update g a p i ≤ p := fun i hi => by
    rcases mem_insert.1 hi with rfl | hi
    · rw [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      exact hg i hi
  have hlt : ∀ t < p, ∑ i ∈ insert a O with Function.update g a p i = t, s i = h :=
    fun t ht => by rw [hstep, ite_eq_right ht.ne', zero_add, hq t ht]
  have hlast := hstep p
  rw [ite_eq_left rfl] at hlast
  by_cases hfull : s a + ∑ i ∈ O with g i = p, s i < h
  · exact ⟨_, p, hle, hlt, hlast.trans_lt hfull⟩
  · refine ⟨_, p + 1, fun i hi => (hle i hi).trans p.le_succ, fun t ht => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · exact hlt t ht
      · omega
    · rw [filter_eq_empty_iff.2 fun i hi h => by have := hle i hi; omega, sum_empty]
      omega

private theorem Move.count {N h : ℕ} {f f' : ℕ → List ℕ} (hm : Move N h f f') (c : ℕ) :
    ∑ x ∈ range N, (f' x).count c = ∑ x ∈ range N, (f x).count c := by
  obtain ⟨a, ha, b, hb, hab, d, r, hfa, -, -, rfl⟩ := hm
  have split : ∀ φ : ℕ → ℕ, ∑ x ∈ range N, φ x =
      φ a + (φ b + ∑ x ∈ ((range N).erase a).erase b, φ x) := fun φ => by
    rw [add_sum_erase _ _ (mem_erase.2 ⟨hab.symm, mem_range.2 hb⟩),
      add_sum_erase _ _ (mem_range.2 ha)]
  have hrest : ∑ x ∈ ((range N).erase a).erase b,
      (Function.update (Function.update f a r) b (f b ++ [d]) x).count c =
        ∑ x ∈ ((range N).erase a).erase b, (f x).count c := sum_congr rfl fun x hx => by
    rw [mem_erase, mem_erase] at hx
    rw [Function.update_of_ne hx.1, Function.update_of_ne hx.2.1]
  rw [split, split fun x => (f x).count c, hrest, Function.update_self,
    Function.update_of_ne hab, Function.update_self, hfa, List.count_append, List.count_append]
  omega

-- The configurations reached from `start n h s`: the balls of each color stay the same in number,
-- the bins of the opened items `O` and the bin `n` hold at most one of the two colors, and every
-- other bin still has all its balls of color `0`, under a ball of color `1`.
private structure Inv (n h : ℕ) (s : ℕ → ℕ) (f : ℕ → List ℕ) : Prop where
  length_le : ∀ x ≤ n, (f x).length ≤ h
  zeros : ∑ x ∈ range (n + 1), (f x).count 0 = ∑ i ∈ range n, (h - s i)
  ones : ∑ x ∈ range (n + 1), (f x).count 1 = ∑ i ∈ range n, s i
  opened : ∃ O ⊆ range n, Packed h s O ∧ (∀ x ∈ insert n O, Mono (f x)) ∧
    ∀ i ∈ range n \ O, ∃ y, f i = List.replicate (h - s i) 0 ++ List.replicate (y + 1) 1

-- When the last ball of color `1` leaves the bin of the item `a`, the opened items and `a` fill
-- the groups of size `h` with no item across two groups.
private theorem exists_group {n h a : ℕ} {s : ℕ → ℕ} {f : ℕ → List ℕ} {O : Finset ℕ}
    (hs : ∀ i < n, 1 ≤ s i ∧ s i ≤ h) (hlen : ∀ x ≤ n, (f x).length ≤ h)
    (h0 : ∑ x ∈ range (n + 1), (f x).count 0 = ∑ i ∈ range n, (h - s i))
    (h1 : ∑ x ∈ range (n + 1), (f x).count 1 = ∑ i ∈ range n, s i) (hO : O ⊆ range n)
    (hmono : ∀ x ∈ insert n O, Mono (f x))
    (hU : ∀ i ∈ range n \ O, ∃ y, f i = List.replicate (h - s i) 0 ++ List.replicate y 1)
    (ha : a ∈ range n \ O) (hfa : f a = List.replicate (h - s a) 0) :
    ∃ p, p * h ≤ ∑ i ∈ O, s i ∧ ∑ i ∈ O, s i + s a ≤ (p + 1) * h := by
  have hn : n ∉ O := fun hn => absurd (mem_range.1 (hO hn)) (lt_irrefl n)
  have hOn : ∀ x ∈ insert n O, x ≤ n := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · exact (mem_range.1 (hO hx)).le
  have split : ∀ φ : ℕ → ℕ, ∑ x ∈ range (n + 1), φ x =
      ∑ x ∈ range n \ O, φ x + ∑ x ∈ insert n O, φ x := fun φ => by
    have := sum_sdiff (f := φ) hO
    rw [sum_range_succ, sum_insert hn]
    omega
  rw [split, ← sum_sdiff hO] at h0 h1
  -- `r` of the `|O| + 1` bins that hold at most one color hold a ball of color `1`.
  obtain ⟨r, hr⟩ : ∃ r, r = #{x ∈ insert n O | 1 ∈ f x} := ⟨_, rfl⟩
  have ones_le : ∑ x ∈ insert n O, (f x).count 1 ≤ r * h := by
    rw [hr, ← smul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun x hx => ?_
    split_ifs with hx1
    · exact List.count_le_length.trans (hlen x (hOn x hx))
    · exact (List.count_eq_zero.2 hx1).le
  have zeros_le : ∑ x ∈ insert n O, (f x).count 0 + r * h ≤ (#O + 1) * h := by
    rw [hr, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib,
      ← card_insert_of_notMem hn, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    split_ifs with hx1
    · rw [List.count_eq_zero.2 ((hmono x hx).resolve_right (not_not_intro hx1)), zero_add]
    · exact List.count_le_length.trans (hlen x (hOn x hx))
  have zeros_eq : ∑ i ∈ range n \ O, (f i).count 0 = ∑ i ∈ range n \ O, (h - s i) :=
    sum_congr rfl fun i hi => by
      obtain ⟨y, hy⟩ := hU i hi
      simp [hy, List.count_replicate]
  have ones_add : ∑ i ∈ range n \ O, (f i).count 1 + s a ≤ ∑ i ∈ range n \ O, s i := by
    rw [← add_sum_erase _ _ ha, ← add_sum_erase _ s ha, hfa]
    have : ∑ i ∈ (range n \ O).erase a, (f i).count 1 ≤ ∑ i ∈ (range n \ O).erase a, s i :=
      sum_le_sum fun i hi => by
        have hi' := (mem_erase.1 hi).2
        have hin := mem_range.1 (mem_sdiff.1 hi').1
        obtain ⟨y, hy⟩ := hU i hi'
        have h₁ := hlen i hin.le
        have h₂ := hs i hin
        rw [hy, List.length_append, List.length_replicate, List.length_replicate] at h₁
        simp only [hy, List.count_append, List.count_replicate_self, List.count_replicate]
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        omega
    simp only [List.count_replicate, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    omega
  have hcard : ∑ i ∈ O, (h - s i) + ∑ i ∈ O, s i = #O * h := by
    rw [← sum_add_distrib, sum_congr rfl fun i hi =>
      Nat.sub_add_cancel (hs i (mem_range.1 (hO hi))).2, sum_const, smul_eq_mul]
  have hsa := (hs a (mem_range.1 (mem_sdiff.1 ha).1)).1
  rw [Nat.succ_mul] at zeros_le
  cases r with
  | zero => omega
  | succ p =>
    refine ⟨p, ?_, by omega⟩
    rw [Nat.succ_mul] at zeros_le
    omega

private theorem split_top (p y : ℕ) : List.replicate p 0 ++ List.replicate (y + 1) 1 =
    (List.replicate p 0 ++ List.replicate y 1) ++ [1] := by
  rw [List.replicate_succ', List.append_assoc]

private theorem Inv.move {n h : ℕ} {s : ℕ → ℕ} (hs : ∀ i < n, 1 ≤ s i ∧ s i ≤ h)
    {f f' : ℕ → List ℕ} (hf : Inv n h s f) (hm : Move (n + 1) h f f') : Inv n h s f' := by
  have h0 := (hm.count 0).trans hf.zeros
  have h1 := (hm.count 1).trans hf.ones
  obtain ⟨O, hO, hP, hmono, hU⟩ := hf.opened
  obtain ⟨a, ha, b, hb, hab, c, r, fa, fb, hl, hf'⟩ := hm
  have f'a : f' a = r := by rw [hf', Function.update_of_ne hab, Function.update_self]
  have f'b : f' b = f b ++ [c] := by rw [hf', Function.update_self]
  have f'o : ∀ x, x ≠ a → x ≠ b → f' x = f x := fun x hxa hxb => by
    rw [hf', Function.update_of_ne hxb, Function.update_of_ne hxa]
  have hlen : ∀ x ≤ n, (f' x).length ≤ h := fun x hx => by
    have hfx := hf.length_le x hx
    by_cases hxb : x = b
    · rw [hxb, f'b, List.length_append, List.length_singleton]
      exact hl
    by_cases hxa : x = a
    · rw [hxa, fa, List.length_append] at hfx
      rw [hxa, f'a]
      omega
    · rwa [f'o x hxa hxb]
  have hmono' : ∀ x, Mono (f x) → Mono (f' x) := fun x hx => by
    by_cases hxb : x = b
    · subst hxb
      rw [f'b]
      rcases fb with h' | h'
      · by_cases hc : c = 0
        · exact .inr (by simp [h', hc])
        · exact .inl (by simp [h', Ne.symm hc])
      · have hc := List.mem_of_getLast? h'
        have hsub : ∀ z, z ∈ f x ++ [c] → z ∈ f x := fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact hz
          · rwa [List.mem_singleton.1 hz]
        exact hx.imp (fun h₀ hz => h₀ (hsub 0 hz)) fun h₀ hz => h₀ (hsub 1 hz)
    by_cases hxa : x = a
    · subst hxa
      rw [f'a]
      rw [fa] at hx
      exact hx.imp (fun h₀ hz => h₀ (List.mem_append_left _ hz))
        fun h₀ hz => h₀ (List.mem_append_left _ hz)
    · rwa [f'o x hxa hxb]
  have hU' : ∀ i ∈ range n \ O, i ≠ a →
      ∃ y, f' i = List.replicate (h - s i) 0 ++ List.replicate (y + 1) 1 := fun i hi hia => by
    obtain ⟨y, hy⟩ := hU i hi
    by_cases hib : i = b
    · subst hib
      have hc : c = 1 := by
        rw [hy, split_top] at fb
        rcases fb with h' | h'
        · simp at h'
        · rw [List.getLast?_concat] at h'
          exact (Option.some.inj h').symm
      exact ⟨y + 1, by rw [f'b, hy, hc, ← split_top]⟩
    · exact ⟨y, (f'o i hia hib).trans hy⟩
  by_cases ha' : a ∈ range n \ O
  · obtain ⟨y, hy⟩ := hU a ha'
    rw [split_top, fa] at hy
    obtain ⟨hr, -⟩ := List.append_inj' hy rfl
    rw [hr] at f'a
    cases y with
    | zero =>
      -- The bin of `a` has lost its last ball of color `1`.
      rw [List.replicate_zero, List.append_nil] at f'a
      obtain ⟨p, hp₁, hp₂⟩ := exists_group hs hlen h0 h1 hO (fun x hx => hmono' x (hmono x hx))
        (fun i hi => by
          by_cases hia : i = a
          · exact ⟨0, by rw [hia, f'a, List.replicate_zero, List.append_nil]⟩
          · obtain ⟨y, hy⟩ := hU' i hi hia
            exact ⟨y + 1, hy⟩) ha' f'a
      have ha'' := mem_sdiff.1 ha'
      refine ⟨hlen, h0, h1, insert a O, insert_subset ha''.1 hO,
        packed_insert hP ha''.2 (hs a (mem_range.1 ha''.1)).1 hp₁ hp₂,
        fun x hx => ?_, fun i hi => ?_⟩
      · rw [Finset.insert_comm] at hx
        rcases mem_insert.1 hx with rfl | hx
        · rw [f'a]
          exact .inr (by simp [List.mem_replicate])
        · exact hmono' x (hmono x hx)
      · rw [mem_sdiff, mem_insert, not_or] at hi
        exact hU' i (mem_sdiff.2 ⟨hi.1, hi.2.2⟩) hi.2.1
    | succ y =>
      refine ⟨hlen, h0, h1, O, hO, hP, fun x hx => hmono' x (hmono x hx), fun i hi => ?_⟩
      by_cases hia : i = a
      · exact ⟨y, by rw [hia, f'a]⟩
      · exact hU' i hi hia
  · exact ⟨hlen, h0, h1, O, hO, hP, fun x hx => hmono' x (hmono x hx),
      fun i hi => hU' i hi fun h => ha' (h ▸ hi)⟩

private theorem inv_start {n h : ℕ} {s : ℕ → ℕ} (hh : 0 < h) (hs : ∀ i < n, 1 ≤ s i ∧ s i ≤ h) :
    Inv n h s (start n h s) := by
  have hi : ∀ i ∈ range n, start n h s i = itemBin h (s i) := fun i hi =>
    ite_eq_left (mem_range.1 hi)
  have hn : start n h s n = [] := ite_eq_right (lt_irrefl n)
  refine ⟨fun x hx => ?_, ?_, ?_, ∅, empty_subset _,
    ⟨fun _ => 0, 0, by simp, by simp, by simpa using hh⟩, ?_, fun i hi' => ?_⟩
  · unfold start itemBin
    split_ifs with hxn
    · have := hs x hxn
      simp only [List.length_append, List.length_replicate]
      omega
    · simp
  · rw [sum_range_succ, hn, List.count_nil, add_zero]
    exact sum_congr rfl fun i hi' => by simp [hi i hi', itemBin, List.count_replicate]
  · rw [sum_range_succ, hn, List.count_nil, add_zero]
    exact sum_congr rfl fun i hi' => by simp [hi i hi', itemBin, List.count_replicate]
  · simp [hn, Mono]
  · have hi'' := (mem_sdiff.1 hi').1
    have := hs i (mem_range.1 hi'')
    exact ⟨s i - 1, by rw [hi i hi'', itemBin, Nat.sub_add_cancel this.1]⟩

private theorem groups_of_sorted {n h : ℕ} {s : ℕ → ℕ} (hs : ∀ i < n, 1 ≤ s i ∧ s i < h)
    {f : ℕ → List ℕ} (hf : Inv n h s f)
    (hsort : ∀ x < n + 1, f x = [] ∨ ∃ c, f x = List.replicate h c) :
    ∃ (g : ℕ → ℕ) (q : ℕ), (∀ i < n, g i < q) ∧
      ∀ t < q, ∑ i ∈ range n with g i = t, s i = h := by
  obtain ⟨O, hO, ⟨g, q, hg, hq, hl⟩, -, hU⟩ := hf.opened
  -- Every item has been opened.
  obtain rfl : O = range n := by
    refine hO.antisymm fun i hi => by_contra fun hiO => ?_
    obtain ⟨y, hy⟩ := hU i (mem_sdiff.2 ⟨hi, hiO⟩)
    have hin := mem_range.1 hi
    have := hs i hin
    have h0 : 0 ∈ f i := by
      rw [hy]; exact List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
    have h1 : 1 ∈ f i := by
      rw [hy]; exact List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
    rcases hsort i (by omega) with h' | ⟨c, h'⟩
    · simp [h'] at h0
    · rw [h', List.mem_replicate] at h0 h1
      omega
  have hdvd : h ∣ ∑ i ∈ range n, s i := by
    rw [← hf.ones]
    refine dvd_sum fun x hx => ?_
    rcases hsort x (mem_range.1 hx) with h' | ⟨c, h'⟩
    · simp [h']
    · rw [h', List.count_replicate]
      split_ifs
      · exact dvd_rfl
      · exact dvd_zero _
  rw [sum_groups hg hq, Nat.dvd_add_right (Dvd.intro_left q rfl)] at hdvd
  have hz := Nat.eq_zero_of_dvd_of_lt hdvd hl
  refine ⟨g, q, fun i hi => lt_of_le_of_ne (hg i (mem_range.2 hi)) fun hiq => ?_, hq⟩
  have h₁ := sum_eq_zero_iff.1 hz i (mem_filter.2 ⟨mem_range.2 hi, hiq⟩)
  have h₂ := (hs i hi).1
  omega

/-! ### The puzzle of a 3-PARTITION instance -/

private theorem threePartitionFeasible_iff (l : List ℕ) (B : ℕ) :
    ThreePartition.ThreePartitionFeasible (l, B) ↔
      ∃ g : ℕ → ℕ, (∀ i < l.length, g i < l.length / 3) ∧ ∀ t < l.length / 3,
        #{i ∈ range l.length | g i = t} = 3 ∧
          ∑ i ∈ range l.length with g i = t, l.getD i 0 = B := by
  have hcard : ∀ (g : ℕ → ℕ) (t : ℕ), ((List.range l.length).filter fun i => g i == t).length =
      #{i ∈ range l.length | g i = t} := fun g t => rfl
  constructor
  · rintro ⟨as, -, hlt, h3⟩
    refine ⟨fun i => as.getD i 0, hlt, fun t ht => ?_⟩
    rw [sum_filter]
    exact ⟨(hcard (fun i => as.getD i 0) t).symm.trans (h3 t ht).1, (h3 t ht).2⟩
  · rintro ⟨g, hlt, h3⟩
    have hget : ∀ i < l.length, ((List.range l.length).map g).getD i 0 = g i := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    refine ⟨(List.range l.length).map g, by simp,
      fun i hi => (hget i hi).symm ▸ hlt i hi, fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := h3 t ht
    rw [sum_filter] at h₂
    refine ⟨?_, ?_⟩
    · refine (hcard (fun i => ((List.range l.length).map g).getD i 0) t).trans (Eq.trans ?_ h₁)
      exact congrArg card (filter_congr fun i hi => by rw [hget i (mem_range.1 hi)])
    · exact (sum_congr rfl fun i hi => by rw [hget i (mem_range.1 hi)]).trans h₂

-- A group of total size `B + 3 L`, with items of size `A i + L`, has three items.
private theorem card_group {L B : ℕ} {A : ℕ → ℕ} {S : Finset ℕ} (hB : B < L)
    (hA : ∀ i ∈ S, 2 * A i < L) (hS : ∑ i ∈ S, (A i + L) = B + 3 * L) :
    #S = 3 ∧ ∑ i ∈ S, A i = B := by
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hS
  have h₁ : ∑ i ∈ S, (2 * A i + 1) ≤ #S * L := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => hA i hi
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at h₁
  have h₀ : #S ≠ 0 := fun h => by
    rw [h, zero_mul] at hS h₁
    omega
  have h₂ : #S = 3 := by
    rcases lt_trichotomy #S 3 with h | h | h
    · have := Nat.mul_le_mul_right L (show #S ≤ 2 by omega)
      omega
    · exact h
    · have := Nat.mul_le_mul_right L (show 4 ≤ #S from h)
      omega
  rw [h₂] at hS
  exact ⟨h₂, by omega⟩

-- One full bin per item, one empty bin, and the capacity `B + 3 L`.
private def puzzle (L : ℕ) (i : ThreePartition.ThreePartitionInstance) :
    BallSortPuzzleInstance :=
  (i.2 + 3 * L, 1, i.1.map fun a => itemBin (i.2 + 3 * L) (a + L))

private theorem puzzle_iff {L B : ℕ} {l : List ℕ} (hB : B < L) (hl : ∀ a ∈ l, 2 * a < L) :
    ThreePartition.WellFormed (l, B) ∧ ThreePartition.ThreePartitionFeasible (l, B) ↔
      WellFormed (puzzle L (l, B)) ∧ BallSortPuzzleFeasible (puzzle L (l, B)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, A = fun i => l.getD i 0 := ⟨_, rfl⟩
  have hAL : ∀ i < l.length, 2 * A i < L := fun i hi => by
    rw [hA]
    simp only
    rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  have hinit : initial (puzzle L (l, B)) =
      board (l.length + 1) (start l.length (B + 3 * L) fun i => A i + L) := by
    simp only [initial, puzzle, board, List.range_succ, List.map_append, List.map_singleton,
      List.replicate_one]
    congr 1
    · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      have hi : i < l.length := by simpa using h₁
      simp [start, hi, hA]
    · simp [start]
  have hwf : WellFormed (puzzle L (l, B)) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    have := hl a ha
    simp only [puzzle, itemBin, List.length_append, List.length_replicate]
    omega
  have hsize : ∀ i < l.length, 1 ≤ A i + L ∧ A i + L < B + 3 * L := fun i hi => by
    have := hAL i hi
    omega
  rw [and_iff_right hwf, feasible_board hinit, threePartitionFeasible_iff]
  simp only [← hA, ThreePartition.WellFormed]
  constructor
  · rintro ⟨-, g, hlt, h3⟩
    obtain ⟨f, e, hr, -, fe, -, hd⟩ := sort_groups (h := B + 3 * L) (s := fun i => A i + L)
      (fun t ht => ⟨(h3 t ht).1, by
        rw [sum_add_distrib, sum_const, (h3 t ht).1, smul_eq_mul]
        have := (h3 t ht).2
        simp only [hA] at this ⊢
        omega⟩) (l.length / 3) le_rfl
    refine ⟨f, hr, fun x hx => ?_⟩
    by_cases hxe : x = e
    · exact .inl (hxe ▸ fe)
    · exact .inr (hd x (Nat.le_of_lt_succ hx) hxe fun hxn => hlt x hxn)
  · rintro ⟨f, hr, hsort⟩
    have hinv : Inv l.length (B + 3 * L) (fun i => A i + L) f := by
      have hs' := fun i hi => And.imp_right Nat.le_of_lt (hsize i hi)
      clear hsort
      induction hr with
      | refl => exact inv_start (by omega) hs'
      | tail _ hm ih => exact ih.move hs' hm
    obtain ⟨g, q, hg, hq⟩ := groups_of_sorted hsize hinv hsort
    have h3 : ∀ t < q, #{i ∈ range l.length | g i = t} = 3 ∧
        ∑ i ∈ range l.length with g i = t, A i = B := fun t ht =>
      card_group hB (fun i hi => hAL i (mem_range.1 (mem_filter.1 hi).1)) (hq t ht)
    have hn : l.length = 3 * q := by
      have := card_eq_sum_card_fiberwise (s := range l.length) (t := range q) (f := g)
        fun i hi => by simpa using hg i (by simpa using hi)
      rw [card_range, sum_congr rfl fun t ht => (h3 t (mem_range.1 ht)).1, sum_const,
        card_range, smul_eq_mul] at this
      omega
    have hq' : l.length / 3 = q := by omega
    refine ⟨by omega, g, fun i hi => hq'.symm ▸ hg i hi, fun t ht => ?_⟩
    have := h3 t (hq' ▸ ht)
    simpa only [hA] using this

/-! ### Polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem rawReplicate {k : α → ℕ} (hk : PolyRaw k) (r : Polynomial ℕ)
    (hr : ∀ a, k a ≤ r.eval (bitEncode a).length) (c : ℕ) :
    PolyRaw fun a => List.replicate (k a) c :=
  (PolyRaw.listMap (f := fun _ _ => c) (PolyRaw.range hk r hr) (PolyRaw.const c)).congr
    fun a => by simp

private theorem rawMin {k m : α → ℕ} (hk : PolyRaw k) (hm : PolyRaw m) :
    PolyRaw fun a => min (k a) (m a) :=
  (PolyRaw.natSub hk (PolyRaw.natSub hk hm)).congr fun _ => Nat.sub_sub_eq_min _ _

end Poly

-- A unary bound on the numbers, and a 3-PARTITION instance.
private abbrev Bounded := List Bool × ThreePartition.ThreePartitionInstance

-- The puzzle, with the numbers of the instance cut at the bound.
private def build (c : Bounded) : BallSortPuzzleInstance :=
  puzzle c.1.length (c.2.1.map (min · c.1.length), min c.2.2 c.1.length)

private theorem build_eq {u : List Bool} {l : List ℕ} {B : ℕ} (hB : B ≤ u.length)
    (hl : ∀ a ∈ l, a ≤ u.length) : build (u, (l, B)) = puzzle u.length (l, B) := by
  have : l.map (min · u.length) = l :=
    (List.map_congr_left fun a ha => min_eq_left (hl a ha)).trans (List.map_id' l)
  simp only [build, this, min_eq_left hB]

private theorem polyRaw_build : PolyRaw build := by
  have hL : PolyRaw fun c : Bounded => c.1.length :=
    PolyRaw.comp (f := fun c : Bounded => c.1) PolyRaw.fst PolyRaw.length
  have hh : PolyRaw fun c : Bounded => min c.2.2 c.1.length + 3 * c.1.length :=
    PolyRaw.natAdd (rawMin PolyRaw.snd_snd hL) (PolyRaw.natMul (PolyRaw.const 3) hL)
  have hL' : PolyRaw fun p : Bounded × ℕ => p.1.1.length :=
    PolyRaw.comp (f := fun p : Bounded × ℕ => p.1) PolyRaw.fst hL
  have hh' : PolyRaw fun p : Bounded × ℕ => min p.1.2.2 p.1.1.length + 3 * p.1.1.length :=
    PolyRaw.comp (f := fun p : Bounded × ℕ => p.1) PolyRaw.fst hh
  have hs : PolyRaw fun p : Bounded × ℕ => min p.2 p.1.1.length + p.1.1.length :=
    PolyRaw.natAdd (rawMin PolyRaw.snd hL') hL'
  have hlen : ∀ p : Bounded × ℕ, p.1.1.length ≤ (bitEncode p).length := fun p => by
    have := PolyRaw.length_le_encode_list p.1.1
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod]
    simp only [List.length_append, length_delimit]
    omega
  have hbin : PolyRaw fun p : Bounded × ℕ =>
      itemBin (min p.1.2.2 p.1.1.length + 3 * p.1.1.length)
        (min p.2 p.1.1.length + p.1.1.length) :=
    PolyRaw.append
      (rawReplicate (PolyRaw.natSub hh' hs) (Polynomial.C 4 * Polynomial.X) (fun p => by
        have := hlen p
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega) 0)
      (rawReplicate hs (Polynomial.C 2 * Polynomial.X) (fun p => by
        have := hlen p
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega) 1)
  exact (PolyRaw.pair hh (PolyRaw.pair (PolyRaw.const 1) (PolyRaw.listMap
    (h := fun c : Bounded => c.2.1)
    (f := fun c a => itemBin (min c.2.2 c.1.length + 3 * c.1.length)
      (min a c.1.length + c.1.length)) PolyRaw.snd_fst hbin))).congr fun c => by
    simp [build, puzzle, Function.comp_def]

/-! ### The reduction -/

/-- **SAT reduces to BALL SORT PUZZLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Ito et al. (2023), Theorem 9. -/
public theorem satDec_polyManyOneRed_ballSortPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec ballSortPuzzleDec := by
  obtain ⟨f, hf, hsat, p, hp⟩ :=
    ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  obtain ⟨C, hC, hCe⟩ : PolyCanonical ThreePartition.ThreePartitionInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  have hdec : PolyDecodable ThreePartition.ThreePartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  obtain ⟨G, hG, hGe⟩ := polyRaw_build
  -- The offset `2 p(|x|) + 1`, in unary.
  let u : List Bool → List Bool := fun x =>
    List.replicate ((Polynomial.C 2 * p + 1).eval x.length) true
  have hu : IsPolyTime u := polyReplicate _
  -- A bit string that does not decode goes to a puzzle with a bin that is not full.
  let bad : BallSortPuzzleInstance := (1, 0, [[]])
  have hball : ∀ i, ballSortPuzzleDec (bitEncode i) = true ↔
      WellFormed i ∧ BallSortPuzzleFeasible i := fun i => by simp [ballSortPuzzleDec]
  refine ⟨fun x => if (bitDecode (α := ThreePartition.ThreePartitionInstance) (f x)).isSome then
      G (delimit (bitEncode (u x)) ++ C (f x)) else bitEncode bad,
    polyIte (hdec _ hf) ((polyPack (hu.comp polyEncode) (hf.comp hC)).comp hG) (polyConst _),
    fun x => ?_⟩
  rw [hsat x, Bool.eq_iff_iff]
  simp only [ThreePartition.threePartitionDec]
  cases hi : bitDecode (α := ThreePartition.ThreePartitionInstance) (f x) with
  | none =>
    simpa [hball] using fun h : WellFormed bad => absurd (h [] (by simp [bad])) (by simp [bad])
  | some i =>
    obtain ⟨l, B⟩ := i
    obtain ⟨hl, hB⟩ := hp x (l, B) hi
    have hux : (u x).length = 2 * p.eval x.length + 1 := by simp [u]
    dsimp only at hl hB
    simp only [Option.isSome_some, ↓reduceIte, decide_eq_true_eq]
    rw [hCe _ _ hi, ← PolyRaw.encode_pair, hGe, hball,
      build_eq (by omega) fun a ha => (hl a ha).trans (by omega)]
    exact puzzle_iff (by omega) fun a ha => by have := hl a ha; omega

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
