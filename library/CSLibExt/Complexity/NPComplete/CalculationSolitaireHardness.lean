/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CalculationSolitaireDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.NumberTheory.Bertrand

/-!
# From SAT to GENERALIZED CALCULATION SOLITAIRE

Start with the 3-coloring instances of `GraphColoring.Hardness`. The stock is empty, so the only
moves take the top card of a tableau pile to a foundation. A foundation with step `d` that misses
`n` cards needs, in this order, the ranks `k - d (n - 1), …, k - 2 d, k - d, k`, as long as
`d (n - 1) < k`. Record a card of rank `k - v` by its value `v`: a foundation that misses few cards
counts down the multiples of its step to `0`. All foundations not named below are complete.

* List the two ends of every edge. The end at position `p` of this list, with `e = 31 p + 1`, gets
  one foundation for each color. They have the steps `6 e`, `10 e` and `15 e` and miss the
  multiples of their steps up to `30 e`, so they share only the values `30 e` and `0`. Two cards of
  value `30 e` are free from the start and the third one is buried, so one of the three foundations
  cannot start until it is uncovered. That foundation names the color of the vertex.
* An edge and a color give a pair of these foundations, one at each end, where a vertex is
  represented by its first position in the list. The pair with number `q`, with `f = 31 q + 1`, gets
  two foundations that miss `2 f, f, 0` and `2 f, 0`. One card of value `2 f` lies under the own
  cards (those of a value other than `30 e` and `0`) of each foundation of the pair, so `2 f` can be
  played only after one of the two foundations has started.
* The cards of value `f` of all pairs lie on one pile above the buried cards of value `30 e`, so
  they have to be played first. This is possible exactly when the graph has a proper coloring, and
  then the game can be finished.

The residue modulo `31` tells these values apart. The number `k` of ranks is a prime above the
number of foundations, found by trial division. The construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire

open Relation

/-! ### The game with an empty stock -/

-- A state gives the number of cards that every foundation still misses and the values on every
-- tableau pile, top card first. Foundation `i` is the one with step `i + 1`.
private abbrev State := (ℕ → ℕ) × (ℕ → List ℕ)

-- A foundation that misses `n + 1` cards takes the value `(i + 1) * n` from the top of a pile.
private def Move (s : ℕ) (σ τ : State) : Prop :=
  ∃ i < s, ∃ j < s, ∃ n r, σ.1 i = n + 1 ∧ σ.2 j = (i + 1) * n :: r ∧
    τ = (Function.update σ.1 i n, Function.update σ.2 j r)

-- The position described by a state.
private def pos (k s : ℕ) (σ : State) : Position :=
  ((List.range s).map fun i => k - σ.1 i, (List.range s).map fun j => (σ.2 j).map (k - ·), [])

-- All values are below the number of ranks, so that no foundation wraps around.
private def Small (k s : ℕ) (σ : State) : Prop :=
  (∀ i < s, σ.1 i < k ∧ ∀ n < σ.1 i, (i + 1) * n < k) ∧ ∀ j < s, ∀ v ∈ σ.2 j, v < k

private theorem card_sub {k i n : ℕ} (h : (i + 1) * n < k) :
    card k (i + 1) (k - n) = k - (i + 1) * n := by
  have h₁ : n ≤ (i + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos i)
  have h₂ : (i + 1) * (k - n) - 1 = k - (i + 1) * n - 1 + k * i := by
    have h₃ : (i + 1) * (k - n) + (i + 1) * n = (i + 1) * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h₄ : (i + 1) * k = k * i + k := by ring
    omega
  rw [card, h₂, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem map_range_set {α : Type} (f g : ℕ → α) (s j : ℕ) (y : α)
    (h : ∀ i, g i = if i = j then y else f i) :
    ((List.range s).map f).set j y = (List.range s).map g := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  by_cases hi : i < s <;> by_cases hj : j = i <;> simp [h, hi, hj, eq_comm]

private theorem getElem?_map_range {α : Type} {f : ℕ → α} {s j : ℕ} {y : α} :
    ((List.range s).map f)[j]? = some y ↔ j < s ∧ f j = y := by
  by_cases h : j < s <;> simp [h]

private theorem small_move {k s : ℕ} {σ τ : State} (h : Small k s σ) (hm : Move s σ τ) :
    Small k s τ := by
  obtain ⟨i, hi, j, hj, n, r, hn, hr, rfl⟩ := hm
  refine ⟨fun i' hi' => ?_, fun j' hj' v hv => ?_⟩
  · have := h.1 i' hi'
    simp only [Function.update_apply]
    split_ifs with e
    · subst e
      exact ⟨by omega, fun m hm => this.2 m (by omega)⟩
    · exact this
  · simp only [Function.update_apply] at hv
    split_ifs at hv with e
    · subst e
      exact h.2 j' hj' v (by rw [hr]; exact List.mem_cons_of_mem _ hv)
    · exact h.2 j' hj' v hv

private theorem step_pos {k s : ℕ} {σ : State} (h : Small k s σ) (c : Position) :
    Step k (pos k s σ) c ↔ ∃ τ, Move s σ τ ∧ c = pos k s τ := by
  constructor
  · rintro (⟨x, rest, idx, m, hx, -⟩ | ⟨x, rest, j, p, hx, -⟩ |
      ⟨x, p, j, i, m, hx, hm, hk, hc, rfl⟩)
    · simp [pos] at hx
    · simp [pos] at hx
    · obtain ⟨hj, hx⟩ := getElem?_map_range.mp hx
      obtain ⟨hi, hm⟩ := getElem?_map_range.mp hm
      obtain ⟨v, r, hv, rfl, rfl⟩ := List.map_eq_cons_iff.mp hx
      obtain ⟨n, hn⟩ : ∃ n, σ.1 i = n + 1 := ⟨σ.1 i - 1, by omega⟩
      have h₁ := (h.1 i hi).1
      have h₂ := (h.1 i hi).2 n (by omega)
      have h₃ := h.2 j hj v (by rw [hv]; exact List.mem_cons_self)
      rw [show m + 1 = k - n by omega, card_sub h₂] at hc
      refine ⟨_, ⟨i, hi, j, hj, n, r, hn, by rw [hv]; congr 1; omega, rfl⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · refine map_range_set _ _ _ _ _ fun i' => ?_
        simp only [Function.update_apply]
        split_ifs <;> omega
      · refine map_range_set _ _ _ _ _ fun j' => ?_
        simp only [Function.update_apply]
        split_ifs <;> rfl
  · rintro ⟨τ, ⟨i, hi, j, hj, n, r, hn, hr, rfl⟩, rfl⟩
    have h₁ := (h.1 i hi).1
    have h₂ := (h.1 i hi).2 n (by omega)
    refine .inr (.inr ⟨k - (i + 1) * n, r.map (k - ·), j, i, k - σ.1 i,
      getElem?_map_range.mpr ⟨hj, by rw [hr]; rfl⟩, getElem?_map_range.mpr ⟨hi, rfl⟩, by omega,
      by rw [show k - σ.1 i + 1 = k - n by omega, card_sub h₂], ?_⟩)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · refine (map_range_set _ _ _ _ _ fun i' => ?_).symm
      simp only [Function.update_apply]
      split_ifs <;> omega
    · refine (map_range_set _ _ _ _ _ fun j' => ?_).symm
      simp only [Function.update_apply]
      split_ifs <;> rfl

-- The game can be won exactly when moves between states empty all piles.
private theorem feasible_iff {k s : ℕ} {σ : State} (h : Small k s σ) :
    CalculationSolitaireFeasible (k, pos k s σ) ↔
      ∃ τ, ReflTransGen (Move s) σ τ ∧ ∀ j < s, τ.2 j = [] := by
  constructor
  · rintro ⟨f, hf⟩
    have key : ∀ c, ReflTransGen (Step k) (pos k s σ) c →
        ∃ τ, ReflTransGen (Move s) σ τ ∧ Small k s τ ∧ c = pos k s τ := by
      intro c hc
      induction hc with
      | refl => exact ⟨σ, .refl, h, rfl⟩
      | tail _ hs ih =>
        obtain ⟨τ, hτ, hS, rfl⟩ := ih
        obtain ⟨τ', hm, rfl⟩ := (step_pos hS _).mp hs
        exact ⟨τ', hτ.tail hm, small_move hS hm, rfl⟩
    obtain ⟨τ, hτ, -, he⟩ := key _ hf
    refine ⟨τ, hτ, fun j hj => ?_⟩
    have h₁ : ((pos k s τ).2.1)[j]? = some [] := by
      rw [← he]
      simp [pos, hj]
    exact List.map_eq_nil_iff.mp (getElem?_map_range.mp h₁).2
  · rintro ⟨τ, hτ, he⟩
    have key : ReflTransGen (Step k) (pos k s σ) (pos k s τ) ∧ Small k s τ := by
      clear he
      induction hτ with
      | refl => exact ⟨.refl, h⟩
      | tail _ hm ih =>
        exact ⟨ih.1.tail ((step_pos ih.2 _).mpr ⟨_, hm, rfl⟩), small_move ih.2 hm⟩
    refine ⟨(pos k s τ).1, ?_⟩
    convert key.1 using 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    apply List.ext_getElem?
    intro j
    by_cases hj : j < s
    · simp [pos, hj, he j hj]
    · simp [pos, hj]

/-! ### Conservation of cards -/

-- The values that foundation `i` needs when it misses `n` cards.
private def todo (i n : ℕ) : List ℕ := (List.range n).map ((i + 1) * ·)

private theorem mem_todo {i n v : ℕ} : v ∈ todo i n ↔ ∃ u < n, (i + 1) * u = v := by
  simp [todo]

private theorem nodup_todo (i n : ℕ) : (todo i n).Nodup :=
  List.nodup_range.map fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h

-- The piles hold exactly the missing cards.
private def Balanced (s : ℕ) (σ : State) : Prop :=
  ∑ i ∈ Finset.range s, (todo i (σ.1 i) : Multiset ℕ) = ∑ j ∈ Finset.range s, (σ.2 j : Multiset ℕ)

private theorem balanced_move {s : ℕ} {σ τ : State} (h : Balanced s σ) (hm : Move s σ τ) :
    Balanced s τ := by
  obtain ⟨i, hi, j, hj, n, r, hn, hr, rfl⟩ := hm
  have hi' := Finset.mem_range.mpr hi
  have hj' := Finset.mem_range.mpr hj
  have h₁ : (todo i (n + 1) : Multiset ℕ) = {(i + 1) * n} + (todo i n : Multiset ℕ) := by
    rw [todo, List.range_succ, List.map_append, ← Multiset.coe_add, add_comm]
    rfl
  have h₂ : (((i + 1) * n :: r : List ℕ) : Multiset ℕ) = {(i + 1) * n} + (r : Multiset ℕ) := rfl
  unfold Balanced at h ⊢
  rw [← Finset.add_sum_erase _ _ hi', ← Finset.add_sum_erase _ _ hj', hn, hr, h₁, h₂, add_assoc,
    add_assoc, add_right_inj] at h
  rw [← Finset.add_sum_erase _ _ hi', ← Finset.add_sum_erase _ _ hj']
  dsimp only
  rw [Function.update_self, Function.update_self]
  convert h using 2
  · exact Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  · exact Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

private theorem Balanced.count {s : ℕ} {σ : State} (h : Balanced s σ) (v : ℕ) :
    ∑ i ∈ Finset.range s, (todo i (σ.1 i)).count v = ∑ j ∈ Finset.range s, (σ.2 j).count v := by
  have := congrArg (Multiset.count v) h
  simpa only [Multiset.count_sum', Multiset.coe_count] using this

-- A card on a tableau pile is missing on some foundation.
private theorem Balanced.demand {s j v : ℕ} {σ : State} (h : Balanced s σ) (hj : j < s)
    (hv : v ∈ σ.2 j) : ∃ i < s, ∃ u < σ.1 i, (i + 1) * u = v := by
  have h₁ : v ∈ ∑ i ∈ Finset.range s, (todo i (σ.1 i) : Multiset ℕ) := by
    rw [h, Multiset.mem_sum]
    exact ⟨j, Finset.mem_range.mpr hj, hv⟩
  obtain ⟨i, hi, hv⟩ := Multiset.mem_sum.mp h₁
  exact ⟨i, Finset.mem_range.mp hi, mem_todo.mp hv⟩

-- A card missing on a foundation is on some tableau pile.
private theorem Balanced.supply {s i u : ℕ} {σ : State} (h : Balanced s σ) (hi : i < s)
    (hu : u < σ.1 i) : ∃ j < s, (i + 1) * u ∈ σ.2 j := by
  have h₁ : (i + 1) * u ∈ ∑ j ∈ Finset.range s, (σ.2 j : Multiset ℕ) := by
    rw [← h, Multiset.mem_sum]
    exact ⟨i, Finset.mem_range.mpr hi, mem_todo.mpr ⟨u, hu, rfl⟩⟩
  obtain ⟨j, hj, hv⟩ := Multiset.mem_sum.mp h₁
  exact ⟨j, Finset.mem_range.mp hj, hv⟩

-- A sum of counts with two positive terms is at least two.
private theorem two_le_sum {s a b : ℕ} {f : ℕ → ℕ} (ha : a < s) (hb : b < s) (hab : a ≠ b)
    (h₁ : 1 ≤ f a) (h₂ : 1 ≤ f b) : 2 ≤ ∑ i ∈ Finset.range s, f i := by
  have h := Finset.sum_le_sum_of_subset (f := f) (s := {a, b}) (t := Finset.range s) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa)
  rw [Finset.sum_pair hab] at h
  omega

-- A sum of counts with only one nonzero term, which is at most one, is at most one.
private theorem sum_le_one {s a : ℕ} {f : ℕ → ℕ} (h : ∀ i < s, i ≠ a → f i = 0) (h₁ : f a ≤ 1) :
    ∑ i ∈ Finset.range s, f i ≤ 1 := by
  by_cases ha : a < s
  · rw [Finset.sum_eq_single a (fun i hi hne => h i (Finset.mem_range.mp hi) hne)
      (fun hn => absurd (Finset.mem_range.mpr ha) hn)]
    exact h₁
  · rw [Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi) fun e =>
      ha (e ▸ Finset.mem_range.mp hi)]
    exact Nat.zero_le 1

-- What a state `τ` reached from the state `σ` keeps.
private structure Reached (s : ℕ) (σ τ : State) : Prop where
  bal : Balanced s τ
  le : ∀ i, τ.1 i ≤ σ.1 i
  suf : ∀ j, τ.2 j <:+ σ.2 j

private theorem Reached.move {s : ℕ} {σ τ ρ : State} (h : Reached s σ τ) (hm : Move s τ ρ) :
    Reached s σ ρ := by
  refine ⟨balanced_move h.bal hm, fun i' => ?_, fun j' => ?_⟩ <;>
    obtain ⟨i, hi, j, hj, n, r, hn, hr, rfl⟩ := hm
  · simp only [Function.update_apply]
    split_ifs with e
    · subst e
      have := h.le i'
      omega
    · exact h.le i'
  · simp only [Function.update_apply]
    split_ifs with e
    · subst e
      exact (List.suffix_cons _ _).trans (hr ▸ h.suf j')
    · exact h.suf j'

private theorem Reached.path {s : ℕ} {σ τ ρ : State} (h : Reached s σ τ)
    (hp : ReflTransGen (Move s) τ ρ) : Reached s σ ρ := by
  induction hp with
  | refl => exact h
  | tail _ hm ih => exact ih.move hm

-- On the way to an empty pile, every suffix of the pile is met.
private theorem exists_cut {s j : ℕ} {σ τ : State} (hp : ReflTransGen (Move s) σ τ)
    (he : τ.2 j = []) : ∀ a b, σ.2 j = a ++ b → ∃ ρ, ReflTransGen (Move s) σ ρ ∧ ρ.2 j = b := by
  induction hp using ReflTransGen.head_induction_on with
  | refl =>
    intro a b h
    rw [he] at h
    exact ⟨τ, .refl, by rw [he, (List.append_eq_nil_iff.mp h.symm).2]⟩
  | head hm _ ih =>
    rename_i σ σ' _
    intro a b h
    cases a with
    | nil => exact ⟨σ, .refl, h⟩
    | cons x a =>
      have h' : ∃ a', σ'.2 j = a' ++ b := by
        obtain ⟨i, hi, j', hj, n, r, hn, hr, rfl⟩ := hm
        simp only [Function.update_apply]
        split_ifs with e
        · subst e
          rw [h] at hr
          exact ⟨a, (List.cons.inj hr).2.symm⟩
        · exact ⟨_, h⟩
      obtain ⟨a', ha⟩ := h'
      obtain ⟨ρ, hρ, hb⟩ := ih a' b ha
      exact ⟨ρ, .head hm hρ, hb⟩

/-! ### The gadgets -/

-- The number behind a position or a pair. For `c < 31`, the residue of `c * base p` modulo `31` is
-- `c`, so this value determines both `c` and, if `c ≠ 0`, `p`.
private def base (p : ℕ) : ℕ := 31 * p + 1

-- The three colors at position `p` have the numbers `3 * p`, `3 * p + 1` and `3 * p + 2`. The
-- foundation of such a number `a` has step `stepOf a` and misses `missOf a` cards. The first of
-- them has value `30 * base p`.
private def coef (a : ℕ) : ℕ := if a % 3 = 0 then 6 else if a % 3 = 1 then 10 else 15

private def stepOf (a : ℕ) : ℕ := coef a * base (a / 3)

private def missOf (a : ℕ) : ℕ := 30 / coef a + 1

-- The number of cards missing on the foundation with step `d`, for `P` positions and `m` pairs.
private def missing (P m d : ℕ) : ℕ :=
  if d % 31 = 1 ∧ d / 31 < m then 3
  else if d % 62 = 2 ∧ d / 62 < m then 2
  else if d % 186 = 6 ∧ d / 186 < P then 6
  else if d % 310 = 10 ∧ d / 310 < P then 4
  else if d % 465 = 15 ∧ d / 465 < P then 3
  else 0

-- The own cards of `a`: all missing cards of its foundation but the first one and the last one.
private def own (a : ℕ) : List ℕ :=
  (List.range (missOf a - 2)).map fun u => stepOf a * (missOf a - 2 - u)

-- One card of value `2 * base q` for every pair `q` that contains `a`.
private def tokens (Q : List (ℕ × ℕ)) (a : ℕ) : List ℕ :=
  (Q.zipIdx.filter fun x => x.1.1 = a ∨ x.1.2 = a).map fun x => 2 * base x.2

-- The piles: the free first cards of all positions, the checks `base q` of all pairs above the
-- buried first cards, the cards of value `0`, and the own cards of every `a` above its tokens.
private def pile (P : ℕ) (Q : List (ℕ × ℕ)) (j : ℕ) : List ℕ :=
  if j = 0 then (List.range P).flatMap fun p => [30 * base p, 30 * base p]
  else if j = 1 then (List.range Q.length).map base ++ (List.range P).map fun p => 30 * base p
  else if j = 2 then List.replicate (3 * P + 2 * Q.length) 0
  else if j < 3 * P + 3 then own (j - 3) ++ tokens Q (j - 3)
  else []

private def start (P : ℕ) (Q : List (ℕ × ℕ)) : State :=
  (fun i => missing P Q.length (i + 1), pile P Q)

private theorem base_mul_inj {c d p q : ℕ} (hc : c < 31) (hd : d < 31)
    (h : c * base p = d * base q) : c = d ∧ (0 < c → p = q) := by
  have e (a b : ℕ) : a * base b = 31 * (a * b) + a := by unfold base; ring
  rw [e, e] at h
  obtain rfl : c = d := by omega
  exact ⟨rfl, fun h₀ => Nat.eq_of_mul_eq_mul_left h₀ (by omega)⟩

private theorem coef_cases (a : ℕ) : (a % 3 = 0 ∧ coef a = 6 ∧ missOf a = 6) ∨
    (a % 3 = 1 ∧ coef a = 10 ∧ missOf a = 4) ∨ (a % 3 = 2 ∧ coef a = 15 ∧ missOf a = 3) := by
  unfold missOf coef
  split_ifs <;> omega

private theorem coef_mul_lt {a w : ℕ} (hw : w < missOf a) : coef a * w < 31 := by
  rcases coef_cases a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h] <;> omega

private theorem stepOf_mul (a w : ℕ) : stepOf a * w = coef a * w * base (a / 3) := by
  unfold stepOf
  ring

private theorem stepOf_mul_first (a : ℕ) : stepOf a * (missOf a - 1) = 30 * base (a / 3) := by
  rw [stepOf_mul]
  rcases coef_cases a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h']

private theorem stepOf_inj {a b : ℕ} (h : stepOf a = stepOf b) : a = b := by
  have ha := coef_cases a
  have hb := coef_cases b
  have h' := base_mul_inj (by omega) (by omega) h
  omega

private theorem base_ne_stepOf (a q : ℕ) : base q ≠ stepOf a ∧ 2 * base q ≠ stepOf a := by
  have ha := coef_cases a
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := base_mul_inj (by omega) (by omega) ((Nat.one_mul _).trans h)
    omega
  · have := base_mul_inj (by omega) (by omega) h
    omega

private theorem stepOf_pos (a : ℕ) : 0 < stepOf a :=
  Nat.mul_pos (by have := coef_cases a; omega) (Nat.succ_pos _)

private theorem three_le_missOf (a : ℕ) : 3 ≤ missOf a := by
  have := coef_cases a
  omega

private theorem missing_base {P m q : ℕ} (h : q < m) : missing P m (base q) = 3 := by
  unfold missing base
  rw [ite_eq_left (by omega)]

private theorem missing_two {P m q : ℕ} (h : q < m) : missing P m (2 * base q) = 2 := by
  unfold missing base
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem missing_stepOf {P m a : ℕ} (h : a < 3 * P) : missing P m (stepOf a) = missOf a := by
  unfold missing stepOf base
  rcases coef_cases a with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ <;> rw [h₁, h₂]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem missing_cases {P m d : ℕ} (h : 0 < missing P m d) :
    (∃ q < m, d = base q ∧ missing P m d = 3) ∨ (∃ q < m, d = 2 * base q ∧ missing P m d = 2) ∨
      ∃ a < 3 * P, d = stepOf a ∧ missing P m d = missOf a := by
  have e {a : ℕ} (ha : a < 3 * P) (hd : d = stepOf a) :
      ∃ a < 3 * P, d = stepOf a ∧ missing P m d = missOf a :=
    ⟨a, ha, hd, hd ▸ missing_stepOf ha⟩
  have hc := h
  unfold missing at hc
  split_ifs at hc with h₁ h₂ h₃ h₄ h₅
  · have hd : d = base (d / 31) := by unfold base; omega
    exact .inl ⟨d / 31, h₁.2, hd, by rw [hd]; exact missing_base h₁.2⟩
  · have hd : d = 2 * base (d / 62) := by unfold base; omega
    exact .inr (.inl ⟨d / 62, h₂.2, hd, by rw [hd]; exact missing_two h₂.2⟩)
  · refine .inr (.inr (e (a := 3 * (d / 186)) (by omega) ?_))
    have := coef_cases (3 * (d / 186))
    rw [stepOf, show coef (3 * (d / 186)) = 6 by omega, base]
    omega
  · refine .inr (.inr (e (a := 3 * (d / 310) + 1) (by omega) ?_))
    have := coef_cases (3 * (d / 310) + 1)
    rw [stepOf, show coef (3 * (d / 310) + 1) = 10 by omega, base]
    omega
  · refine .inr (.inr (e (a := 3 * (d / 465) + 2) (by omega) ?_))
    have := coef_cases (3 * (d / 465) + 2)
    rw [stepOf, show coef (3 * (d / 465) + 2) = 15 by omega, base]
    omega
  · omega

/-! ### Which foundation takes a value -/

section Who

variable {P m i u : ℕ} (hu : u < missing P m (i + 1))

include hu

-- A foundation that needs the value `c * base p` belongs to the pair or to the position `p`.
private theorem who {c p : ℕ} (h₀ : 0 < c) (hc : c < 31) (h : (i + 1) * u = c * base p) :
    (i + 1 = base p ∧ u = c ∧ u < 3) ∨ (i + 1 = 2 * base p ∧ 2 * u = c ∧ u < 2) ∨
      ∃ a < 3 * P, a / 3 = p ∧ i + 1 = stepOf a ∧ coef a * u = c ∧ u < missOf a := by
  rcases missing_cases (Nat.zero_lt_of_lt hu) with
    ⟨q, -, hd, hn⟩ | ⟨q, -, hd, hn⟩ | ⟨a, ha, hd, hn⟩ <;> rw [hn] at hu <;> rw [hd] at h ⊢
  · obtain ⟨rfl, hp⟩ := base_mul_inj (by omega) hc ((Nat.mul_comm _ _).trans h)
    exact .inl ⟨congrArg base (hp h₀), rfl, hu⟩
  · obtain ⟨rfl, hp⟩ := base_mul_inj (c := 2 * u) (by omega) hc (by rw [← h]; ring)
    exact .inr (.inl ⟨congrArg (2 * base ·) (hp h₀), rfl, hu⟩)
  · rw [stepOf_mul] at h
    obtain ⟨rfl, hp⟩ := base_mul_inj (coef_mul_lt hu) hc h
    exact .inr (.inr ⟨a, ha, hp h₀, rfl, rfl, hu⟩)

private theorem who_first {p : ℕ} (h : (i + 1) * u = 30 * base p) :
    ∃ a < 3 * P, a / 3 = p ∧ i + 1 = stepOf a ∧ u + 1 = missOf a := by
  rcases who hu (by omega) (by omega) h with h | h | ⟨a, ha, hp, hi, hc, -⟩
  · omega
  · omega
  · refine ⟨a, ha, hp, hi, ?_⟩
    rcases coef_cases a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h] at hc <;> omega

private theorem who_check {q : ℕ} (h : (i + 1) * u = base q) : i + 1 = base q ∧ u = 1 := by
  rcases who hu one_pos (by omega) (h.trans (Nat.one_mul _).symm) with h | h | ⟨a, -, -, -, hc, -⟩
  · exact ⟨h.1, h.2.1⟩
  · omega
  · rcases coef_cases a with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] at hc <;> omega

private theorem who_token {q : ℕ} (h : (i + 1) * u = 2 * base q) :
    (i + 1 = base q ∧ u = 2) ∨ (i + 1 = 2 * base q ∧ u = 1) := by
  rcases who hu two_pos (by omega) h with h | h | ⟨a, -, -, -, hc, -⟩
  · exact .inl ⟨h.1, h.2.1⟩
  · exact .inr ⟨h.1, by omega⟩
  · rcases coef_cases a with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] at hc <;> omega

private theorem who_own {a w : ℕ} (h₀ : 0 < w) (hw : w + 1 < missOf a)
    (h : (i + 1) * u = stepOf a * w) : i + 1 = stepOf a ∧ u = w := by
  have ha := coef_cases a
  have hp : w ≤ coef a * w := Nat.le_mul_of_pos_left w (by omega)
  have h₆ : 6 * w ≤ coef a * w := Nat.mul_le_mul_right w (by omega)
  rcases who hu (by omega) (coef_mul_lt (by omega)) (h.trans (stepOf_mul a w)) with
    h | h | ⟨b, -, hb, hi, hc, hu⟩
  · omega
  · omega
  · suffices hab : b = a ∧ u = w by rw [← hab.1]; exact ⟨hi, hab.2⟩
    rcases ha with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rcases coef_cases b with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ <;>
      rw [h₂, h₅] at hc <;> omega

end Who

/-! ### Where the values lie -/

private theorem mem_own {a v : ℕ} :
    v ∈ own a ↔ ∃ w, 0 < w ∧ w + 1 < missOf a ∧ v = stepOf a * w := by
  simp only [own, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨missOf a - 2 - u, by omega, by omega, rfl⟩
  · rintro ⟨w, h₀, hw, rfl⟩
    exact ⟨missOf a - 2 - w, by omega, by congr 1; omega⟩

private theorem mem_tokens {Q : List (ℕ × ℕ)} {a v : ℕ} :
    v ∈ tokens Q a ↔ ∃ q x, Q[q]? = some x ∧ (x.1 = a ∨ x.2 = a) ∧ v = 2 * base q := by
  simp only [tokens, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨x, y, q, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨q, x, y, h₁, h₂, rfl⟩
  · rintro ⟨q, x, y, h₁, h₂, rfl⟩
    exact ⟨x, y, q, ⟨h₁, h₂⟩, rfl⟩

private theorem mem_pile {P j v : ℕ} {Q : List (ℕ × ℕ)} (h : v ∈ pile P Q j) :
    (j = 0 ∧ ∃ p < P, v = 30 * base p) ∨
      (j = 1 ∧ ((∃ q < Q.length, v = base q) ∨ ∃ p < P, v = 30 * base p)) ∨
        (j = 2 ∧ v = 0) ∨ ∃ a < 3 * P, j = a + 3 ∧ (v ∈ own a ∨ v ∈ tokens Q a) := by
  unfold pile at h
  split_ifs at h with h₀ h₁ h₂ h₃
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at h
    exact .inl ⟨h₀, h⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range] at h
    refine .inr (.inl ⟨h₁, h.imp ?_ ?_⟩) <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  · exact .inr (.inr (.inl ⟨h₂, List.eq_of_mem_replicate h⟩))
  · exact .inr (.inr (.inr ⟨j - 3, by omega, by omega, List.mem_append.mp h⟩))
  · simp at h

-- A card of value `c * base p` is a first card, a check, an own card or a token.
private theorem place {P j c p : ℕ} {Q : List (ℕ × ℕ)} (h₀ : 0 < c) (hc : c < 31)
    (h : c * base p ∈ pile P Q j) : (j = 0 ∧ c = 30) ∨ (j = 1 ∧ (c = 1 ∨ c = 30)) ∨
      ∃ a, j = a + 3 ∧ ((a / 3 = p ∧ ∃ w, 0 < w ∧ w + 1 < missOf a ∧ c = coef a * w) ∨
        (c = 2 ∧ ∃ x, Q[p]? = some x ∧ (x.1 = a ∨ x.2 = a))) := by
  rcases mem_pile h with ⟨hj, q, -, h⟩ | ⟨hj, ⟨q, -, h⟩ | ⟨q, -, h⟩⟩ | ⟨-, h⟩ | ⟨a, -, hj, h | h⟩
  · exact .inl ⟨hj, (base_mul_inj hc (by omega) h).1⟩
  · exact .inr (.inl ⟨hj, .inl (base_mul_inj hc (by omega) (h.trans (Nat.one_mul _).symm)).1⟩)
  · exact .inr (.inl ⟨hj, .inr (base_mul_inj hc (by omega) h).1⟩)
  · exact absurd h (Nat.mul_pos h₀ (Nat.succ_pos _)).ne'
  · obtain ⟨w, hw₀, hw, h⟩ := mem_own.mp h
    obtain ⟨hcw, h⟩ := base_mul_inj hc (coef_mul_lt (by omega)) (h.trans (stepOf_mul a w))
    exact .inr (.inr ⟨a, hj, .inl ⟨(h h₀).symm, w, hw₀, hw, hcw⟩⟩)
  · obtain ⟨q, x, hx, hxa, h⟩ := mem_tokens.mp h
    obtain ⟨hc₂, h⟩ := base_mul_inj hc (by omega) h
    exact .inr (.inr ⟨a, hj, .inr ⟨hc₂, x, h h₀ ▸ hx, hxa⟩⟩)

-- The own cards of `a` have none of the values `c * base p` with `c < 6` or `c = 30`.
private theorem inner_ne {a w c : ℕ} (h₀ : 0 < w) (hw : w + 1 < missOf a)
    (hc : c < 6 ∨ c = 30) : c ≠ coef a * w := by
  rcases coef_cases a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h] <;> omega

private theorem where_first {P j p : ℕ} {Q : List (ℕ × ℕ)} (h : 30 * base p ∈ pile P Q j) :
    j = 0 ∨ j = 1 := by
  rcases place (by omega) (by omega) h with h | h | ⟨a, -, ⟨-, w, h₀, hw, h⟩ | h⟩
  · exact .inl h.1
  · exact .inr h.1
  · exact absurd h (inner_ne h₀ hw (by omega))
  · omega

private theorem where_check {P j q : ℕ} {Q : List (ℕ × ℕ)} (h : base q ∈ pile P Q j) : j = 1 := by
  rcases place one_pos (by omega) ((Nat.one_mul (base q)).symm ▸ h) with
    h | h | ⟨a, -, ⟨-, w, h₀, hw, h⟩ | h⟩
  · omega
  · exact h.1
  · exact absurd h (inner_ne h₀ hw (by omega))
  · omega

private theorem where_token {P j q : ℕ} {Q : List (ℕ × ℕ)} (h : 2 * base q ∈ pile P Q j) :
    ∃ a x, j = a + 3 ∧ Q[q]? = some x ∧ (x.1 = a ∨ x.2 = a) := by
  rcases place two_pos (by omega) h with h | h | ⟨a, hj, ⟨-, w, h₀, hw, h⟩ | ⟨-, x, hx, hxa⟩⟩
  · omega
  · omega
  · exact absurd h (inner_ne h₀ hw (by omega))
  · exact ⟨a, x, hj, hx, hxa⟩

private theorem where_own {P j a w : ℕ} {Q : List (ℕ × ℕ)} (h₀ : 0 < w) (hw : w + 1 < missOf a)
    (h : stepOf a * w ∈ pile P Q j) : j = a + 3 := by
  have ha := coef_cases a
  rw [stepOf_mul] at h
  rcases place (Nat.mul_pos (by omega) h₀) (coef_mul_lt (by omega)) h with
    h | h | ⟨b, hj, ⟨hb, u, h₁, hu, h⟩ | h⟩
  · exact absurd h.2.symm (inner_ne h₀ hw (by omega))
  · rcases h.2 with h | h <;> exact absurd h.symm (inner_ne h₀ hw (by omega))
  · suffices hab : b = a by rw [hj, hab]
    rcases ha with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
      rcases coef_cases b with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩ <;>
      rw [h₂, h₅] at h <;> omega
  · exact absurd h.1.symm (inner_ne h₀ hw (by omega))

/-! ### The start is balanced -/

-- The foundations whose step has residue `r` modulo `c` are those with the steps `c * q + r`.
private theorem sum_residue {M : Type} [AddCommMonoid M] (g : ℕ → M) {s c r t : ℕ} (h₀ : 0 < r)
    (hr : r < c) (hs : c * t ≤ s) :
    ∑ i ∈ Finset.range s, (if (i + 1) % c = r ∧ (i + 1) / c < t then g i else 0) =
      ∑ q ∈ Finset.range t, g (c * q + r - 1) := by
  have hq (q : ℕ) : (c * q + r - 1 + 1) % c = r ∧ (c * q + r - 1 + 1) / c = q := by
    rw [Nat.sub_add_cancel (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  have hi (i : ℕ) (h : (i + 1) % c = r) : c * ((i + 1) / c) + r - 1 = i := by
    have := Nat.div_add_mod (i + 1) c
    omega
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun i => (i + 1) / c) (fun q => c * q + r - 1) ?_ ?_ ?_ ?_ ?_
  · intro i h
    simp only [Finset.mem_filter, Finset.mem_range] at h ⊢
    exact h.2.2
  · intro q h
    simp only [Finset.mem_filter, Finset.mem_range] at h ⊢
    rw [(hq q).1, (hq q).2]
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact ⟨by omega, rfl, h⟩
  · intro i h
    exact hi i (Finset.mem_filter.mp h).2.1
  · intro q _
    exact (hq q).2
  · intro i h
    rw [hi i (Finset.mem_filter.mp h).2.1]

private theorem coe_flatMap_range (g : ℕ → List ℕ) (n : ℕ) :
    (((List.range n).flatMap g : List ℕ) : Multiset ℕ) =
      ∑ p ∈ Finset.range n, (g p : Multiset ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← Multiset.coe_add, ih, Finset.sum_range_succ]
    simp

private theorem coe_map_range (g : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map g : List ℕ) : Multiset ℕ) = ∑ p ∈ Finset.range n, {g p} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← Multiset.coe_add, ih, Finset.sum_range_succ]
    rfl

private theorem sum_range_three {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ a ∈ Finset.range (3 * n), f a =
      ∑ p ∈ Finset.range n, (f (3 * p) + f (3 * p + 1) + f (3 * p + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [add_assoc]

-- Every token lies on the piles of both ends of its pair.
private theorem sum_tokens {N : ℕ} : ∀ (Q : List (ℕ × ℕ)) (n : ℕ),
    (∀ x ∈ Q, x.1 < N ∧ x.2 < N ∧ x.1 ≠ x.2) →
      ∑ a ∈ Finset.range N, ((((Q.zipIdx n).filter fun x => x.1.1 = a ∨ x.1.2 = a).map
        fun x => 2 * base x.2 : List ℕ) : Multiset ℕ) =
          ∑ q ∈ Finset.range Q.length, ({2 * base (n + q)} + {2 * base (n + q)})
  | [], _, _ => by simp
  | x :: Q, n, h => by
    obtain ⟨h₁, h₂, h₃⟩ := h x List.mem_cons_self
    have ih := sum_tokens Q (n + 1) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hs (a : ℕ) : ((((((x :: Q).zipIdx n).filter fun x => x.1.1 = a ∨ x.1.2 = a).map
        fun x => 2 * base x.2 : List ℕ)) : Multiset ℕ) =
          (if x.1 = a then {2 * base n} else 0) + (if x.2 = a then {2 * base n} else 0) +
            ((((Q.zipIdx (n + 1)).filter fun x => x.1.1 = a ∨ x.1.2 = a).map
              fun x => 2 * base x.2 : List ℕ) : Multiset ℕ) := by
      rw [List.zipIdx_cons, List.filter_cons]
      by_cases ha : x.1 = a
      · have hb : ¬x.2 = a := fun hb => h₃ (ha.trans hb.symm)
        simp only [ha, hb, or_false, decide_true, ↓reduceIte, List.map_cons, add_zero]
        rfl
      · by_cases hb : x.2 = a
        · simp only [ha, hb, or_true, decide_true, ↓reduceIte, List.map_cons, zero_add]
          rfl
        · simp only [ha, hb, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun a _ => hs a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr h₁),
      ite_eq_left (Finset.mem_range.mpr h₂), ih, List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) rfl
    rw [show n + (q + 1) = n + 1 + q by omega]

private theorem coe_missing (P m i : ℕ) : (todo i (missing P m (i + 1)) : Multiset ℕ) =
    (if (i + 1) % 31 = 1 ∧ (i + 1) / 31 < m then (todo i 3 : Multiset ℕ) else 0) +
      (if (i + 1) % 62 = 2 ∧ (i + 1) / 62 < m then (todo i 2 : Multiset ℕ) else 0) +
        (if (i + 1) % 186 = 6 ∧ (i + 1) / 186 < P then (todo i 6 : Multiset ℕ) else 0) +
          (if (i + 1) % 310 = 10 ∧ (i + 1) / 310 < P then (todo i 4 : Multiset ℕ) else 0) +
            (if (i + 1) % 465 = 15 ∧ (i + 1) / 465 < P then (todo i 3 : Multiset ℕ) else 0) := by
  unfold missing
  split_ifs <;> first | omega | simp [todo]

private theorem own_zero (p : ℕ) :
    own (3 * p) = [24 * base p, 18 * base p, 12 * base p, 6 * base p] := by
  have := coef_cases (3 * p)
  rw [own, stepOf, show missOf (3 * p) = 6 by omega, show coef (3 * p) = 6 by omega,
    show 3 * p / 3 = p by omega]
  change [6 * base p * 4, 6 * base p * 3, 6 * base p * 2, 6 * base p * 1] = _
  simp only [List.cons.injEq, and_true]
  omega

private theorem own_one (p : ℕ) : own (3 * p + 1) = [20 * base p, 10 * base p] := by
  have := coef_cases (3 * p + 1)
  rw [own, stepOf, show missOf (3 * p + 1) = 4 by omega, show coef (3 * p + 1) = 10 by omega,
    show (3 * p + 1) / 3 = p by omega]
  change [10 * base p * 2, 10 * base p * 1] = _
  simp only [List.cons.injEq, and_true]
  omega

private theorem own_two (p : ℕ) : own (3 * p + 2) = [15 * base p] := by
  have := coef_cases (3 * p + 2)
  rw [own, stepOf, show missOf (3 * p + 2) = 3 by omega, show coef (3 * p + 2) = 15 by omega,
    show (3 * p + 2) / 3 = p by omega]
  change [15 * base p * 1] = _
  rw [Nat.mul_one]

-- The missing cards of the foundation with step `c * base q`, for `r = 31 * c`.
private theorem coe_todo {r c : ℕ} (q n : ℕ) (hc : 0 < c) (hr : r = 31 * c) :
    (todo (r * q + c - 1) n : Multiset ℕ) = ∑ u ∈ Finset.range n, {c * u * base q} := by
  rw [← coe_map_range]
  refine congrArg _ (List.map_congr_left fun u _ => ?_)
  rw [Nat.sub_add_cancel (by omega), hr, base]
  ring

private theorem balanced_start {P s : ℕ} {Q : List (ℕ × ℕ)} (hs : 930 * P + 62 * Q.length + 7 ≤ s)
    (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2) : Balanced s (start P Q) := by
  unfold Balanced start
  dsimp only
  -- The cards of the piles.
  have p₀ : (pile P Q 0 : Multiset ℕ) =
      ∑ p ∈ Finset.range P, ({30 * base p} + {30 * base p}) := by
    rw [pile, ite_eq_left rfl, coe_flatMap_range]
    rfl
  have p₁ : (pile P Q 1 : Multiset ℕ) = ∑ q ∈ Finset.range Q.length, {base q} +
      ∑ p ∈ Finset.range P, {30 * base p} := by
    rw [pile, ite_eq_right (by omega), ite_eq_left rfl, ← Multiset.coe_add, coe_map_range,
      coe_map_range]
  have p₂ : (pile P Q 2 : Multiset ℕ) = ∑ p ∈ Finset.range P, ({0} + {0} + {0}) +
      ∑ q ∈ Finset.range Q.length, ({0} + {0}) := by
    rw [pile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      Multiset.coe_replicate, ← Multiset.nsmul_singleton, Finset.sum_const, Finset.sum_const,
      Finset.card_range, Finset.card_range]
    simp only [nsmul_add, ← add_nsmul]
    congr 1
    omega
  have p₃ : ∑ a ∈ Finset.range (3 * P), (pile P Q (a + 1 + 1 + 1) : Multiset ℕ) =
      ∑ p ∈ Finset.range P, ({24 * base p} + {18 * base p} + {12 * base p} + {6 * base p} +
        ({20 * base p} + {10 * base p}) + {15 * base p}) +
          ∑ q ∈ Finset.range Q.length, ({2 * base q} + {2 * base q}) := by
    have h₁ : ∀ a ∈ Finset.range (3 * P), (pile P Q (a + 1 + 1 + 1) : Multiset ℕ) =
        (own a : Multiset ℕ) + (tokens Q a : Multiset ℕ) := by
      intro a ha
      have := Finset.mem_range.mp ha
      rw [pile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), ← Multiset.coe_add]
      rfl
    have h₂ := sum_tokens (N := 3 * P) Q 0 hQ
    simp only [Nat.zero_add] at h₂
    rw [Finset.sum_congr rfl h₁, Finset.sum_add_distrib, sum_range_three]
    unfold tokens
    rw [h₂]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [own_zero, own_one, own_two]
    rfl
  have p₄ : ∑ j ∈ Finset.range s, (pile P Q j : Multiset ℕ) =
      ∑ j ∈ Finset.range (3 * P + 1 + 1 + 1), (pile P Q j : Multiset ℕ) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    rw [pile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl
  rw [p₄, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', p₃,
    show 0 + 1 + 1 = 2 from rfl, show 0 + 1 = 1 from rfl, p₀, p₁, p₂]
  simp only [coe_missing, Finset.sum_add_distrib]
  iterate 5 rw [sum_residue _ (by omega) (by omega) (by omega)]
  simp only [coe_todo (r := 31) (c := 1) _ _ (by decide) rfl,
    coe_todo (r := 62) (c := 2) _ _ (by decide) rfl,
    coe_todo (r := 186) (c := 6) _ _ (by decide) rfl,
    coe_todo (r := 310) (c := 10) _ _ (by decide) rfl,
    coe_todo (r := 465) (c := 15) _ _ (by decide) rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, Finset.sum_add_distrib, Nat.reduceMul, Nat.zero_mul, Nat.one_mul,
    zero_add]
  abel

/-! ### A finished game gives a choice -/

-- A suffix of a concatenation that reaches into the first list contains all of the second.
private theorem suffix_cases {α : Type} {S a b : List α} (h : S <:+ a ++ b) :
    S <:+ b ∨ ∃ c, c ≠ [] ∧ c <:+ a ∧ S = c ++ b := by
  induction a with
  | nil => exact .inl h
  | cons x a ih =>
    rcases List.suffix_cons_iff.mp h with rfl | h
    · exact .inr ⟨x :: a, List.cons_ne_nil _ _, List.suffix_rfl, rfl⟩
    · rcases ih h with h' | ⟨c, hc, h', rfl⟩
      · exact .inl h'
      · exact .inr ⟨c, hc, h'.trans (List.suffix_cons _ _), rfl⟩

-- The values below a card that is still on its pile are all there.
private theorem subset_of_mem {α : Type} {S a b : List α} {x y : α} (h : S <:+ a ++ b)
    (hx : x ∈ S) (hb : x ∉ b) (hy : y ∈ b) : y ∈ S := by
  rcases suffix_cases h with h | ⟨c, -, -, rfl⟩
  · exact absurd (h.subset hx) hb
  · exact List.mem_append_right _ hy

private theorem pile_zero (P : ℕ) (Q : List (ℕ × ℕ)) :
    pile P Q 0 = (List.range P).flatMap fun p => [30 * base p, 30 * base p] := rfl

private theorem pile_one (P : ℕ) (Q : List (ℕ × ℕ)) :
    pile P Q 1 = (List.range Q.length).map base ++ (List.range P).map fun p => 30 * base p := rfl

private theorem pile_add {P a : ℕ} (Q : List (ℕ × ℕ)) (ha : a < 3 * P) :
    pile P Q (a + 3) = own a ++ tokens Q a := by
  rw [pile, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  rfl

private theorem stepOf_le {P a : ℕ} (ha : a < 3 * P) : stepOf a ≤ 465 * P := by
  have := coef_cases a
  have h : stepOf a ≤ 15 * base (a / 3) := Nat.mul_le_mul_right _ (by omega)
  unfold base at h
  omega

section Reachable

variable {P s : ℕ} {Q : List (ℕ × ℕ)} {τ : State} (hs : 930 * P + 62 * Q.length + 7 ≤ s)
  (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2) (h : Reached s (start P Q) τ)

include h

private theorem mem_start {j v : ℕ} (hv : v ∈ τ.2 j) : v ∈ pile P Q j := (h.suf j).subset hv

private theorem le_missing (i : ℕ) : τ.1 i ≤ missing P Q.length (i + 1) := h.le i

private theorem lt_missing {i u : ℕ} (hu : u < τ.1 i) : u < missing P Q.length (i + 1) :=
  hu.trans_le (h.le i)

-- If both tokens of a pair are on the piles, then its foundation with the check has not started.
private theorem check_missing {q : ℕ}
    (h₂ : 2 ≤ ∑ j ∈ Finset.range s, (τ.2 j).count (2 * base q)) : 3 ≤ τ.1 (base q - 1) := by
  by_contra hn
  have h₁ : ∑ i ∈ Finset.range s, (todo i (τ.1 i)).count (2 * base q) ≤ 1 := by
    refine sum_le_one (a := 2 * base q - 1) (fun i hi hne => ?_)
      (List.nodup_iff_count_le_one.mp (nodup_todo _ _) _)
    refine List.count_eq_zero_of_not_mem fun hv => ?_
    obtain ⟨u, hu, he⟩ := mem_todo.mp hv
    rcases who_token (lt_missing h hu) he with ⟨hi', rfl⟩ | ⟨hi', -⟩
    · rw [show base q - 1 = i by omega] at hn
      omega
    · omega
  rw [h.bal.count] at h₁
  omega

include hs

-- As long as the foundation of `a` has not started, all tokens of `a` are on the pile.
private theorem token_mem {a q : ℕ} {x : ℕ × ℕ} (ha : a < 3 * P)
    (hg : missOf a ≤ τ.1 (stepOf a - 1)) (hx : Q[q]? = some x)
    (hxa : x.1 = a ∨ x.2 = a) : 2 * base q ∈ τ.2 (a + 3) := by
  have hc := three_le_missOf a
  have hp := stepOf_pos a
  have hi : stepOf a - 1 < s := by have := stepOf_le ha; omega
  obtain ⟨j, -, hv⟩ := h.bal.supply hi (show 1 < τ.1 (stepOf a - 1) by omega)
  rw [Nat.sub_add_cancel hp] at hv
  obtain rfl := where_own one_pos (by omega) (mem_start h hv)
  have hS : τ.2 (a + 3) <:+ own a ++ tokens Q a := by
    rw [← pile_add Q ha]
    exact h.suf (a + 3)
  refine subset_of_mem hS hv (fun ht => ?_) (mem_tokens.mpr ⟨q, x, hx, hxa, rfl⟩)
  obtain ⟨q', -, -, -, he⟩ := mem_tokens.mp ht
  exact (base_ne_stepOf a q').2 (he.symm.trans (Nat.mul_one _))

end Reachable

-- Stop when all checks are played and no buried card is. At every position one foundation has not
-- started, and no pair consists of two of these colors.
private theorem exists_choice {P s : ℕ} {Q : List (ℕ × ℕ)} {τ : State}
    (hs : 930 * P + 62 * Q.length + 7 ≤ s) (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2)
    (hp : ReflTransGen (Move s) (start P Q) τ) (he : ∀ j < s, τ.2 j = []) :
    ∃ col : ℕ → Fin 3, ∀ x ∈ Q, ¬(x.1 % 3 = col (x.1 / 3) ∧ x.2 % 3 = col (x.2 / 3)) := by
  obtain ⟨ρ, hρ, hZ⟩ := exists_cut hp (he 1 (by omega)) _ _ (pile_one P Q)
  have h : Reached s (start P Q) ρ :=
    Reached.path ⟨balanced_start hs hQ, fun _ => le_rfl, fun _ => List.suffix_rfl⟩ hρ
  have hc (p : ℕ) : ∃ c : Fin 3, p < P → missOf (3 * p + c) ≤ ρ.1 (stepOf (3 * p + c) - 1) := by
    by_cases hP : p < P
    · obtain ⟨i, -, u, hu, hv⟩ := h.bal.demand (j := 1) (v := 30 * base p) (by omega) (by
        rw [hZ]
        exact List.mem_map.mpr ⟨p, List.mem_range.mpr hP, rfl⟩)
      obtain ⟨a, -, ha, hi, hn⟩ := who_first (lt_missing h hu) hv
      refine ⟨⟨a % 3, Nat.mod_lt _ (by omega)⟩, fun _ => ?_⟩
      dsimp only
      rw [show 3 * p + a % 3 = a by omega, ← hi, Nat.add_sub_cancel]
      omega
    · exact ⟨0, fun h => absurd h hP⟩
  choose col hcol using hc
  refine ⟨col, fun x hx ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨hx₁, hx₂, hne⟩ := hQ x hx
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hx
  have hqm : q < Q.length := (List.getElem?_eq_some_iff.mp hq).1
  have g₁ := hcol (x.1 / 3) (by omega)
  have g₂ := hcol (x.2 / 3) (by omega)
  rw [← h₁, show 3 * (x.1 / 3) + x.1 % 3 = x.1 by omega] at g₁
  rw [← h₂, show 3 * (x.2 / 3) + x.2 % 3 = x.2 by omega] at g₂
  have t₁ := token_mem hs h hx₁ g₁ hq (.inl rfl)
  have t₂ := token_mem hs h hx₂ g₂ hq (.inr rfl)
  have h₃ := check_missing h (two_le_sum (a := x.1 + 3) (b := x.2 + 3) (by omega)
    (by omega) (by omega) (List.count_pos_iff.mpr t₁) (List.count_pos_iff.mpr t₂))
  have hl : 0 < base q := Nat.succ_pos _
  have hl' : base q - 1 < s := by unfold base; omega
  obtain ⟨j, -, hv⟩ := h.bal.supply hl' (show 1 < ρ.1 (base q - 1) by omega)
  rw [Nat.sub_add_cancel hl, Nat.mul_one] at hv
  obtain rfl := where_check (mem_start h hv)
  rw [hZ] at hv
  obtain ⟨p, -, hv⟩ := List.mem_map.mp hv
  unfold base at hv
  omega

/-! ### A choice finishes the game -/

private theorem nodup_tokens (Q : List (ℕ × ℕ)) (a : ℕ) : (tokens Q a).Nodup := by
  have h₁ : ((Q.zipIdx.filter fun x => x.1.1 = a ∨ x.1.2 = a).map Prod.snd).Nodup := by
    refine List.Nodup.sublist (List.filter_sublist.map Prod.snd) ?_
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have h₂ : tokens Q a = ((Q.zipIdx.filter fun x => x.1.1 = a ∨ x.1.2 = a).map Prod.snd).map
      fun q => 2 * base q := by
    rw [tokens, List.map_map]
    rfl
  rw [h₂]
  exact h₁.map fun _ _ h => by simp only [base] at h; omega

private theorem nodup_pile_one (P : ℕ) (Q : List (ℕ × ℕ)) : (pile P Q 1).Nodup := by
  rw [pile_one, List.nodup_append]
  refine ⟨List.nodup_range.map fun _ _ h => by simp only [base] at h; omega,
    List.nodup_range.map fun _ _ h => by simp only [base] at h; omega, ?_⟩
  intro x hx y hy he
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  unfold base at he
  omega

private theorem pairwise_own (a : ℕ) : (own a).Pairwise (· > ·) := by
  refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun h₁ h₂ h => ?_)
  have := List.mem_range.mp h₂
  exact Nat.mul_lt_mul_of_pos_left (by omega) (stepOf_pos a)

private theorem token_not_mem_own (a q : ℕ) : 2 * base q ∉ own a := by
  intro h
  obtain ⟨w, h₀, hw, h⟩ := mem_own.mp h
  rw [stepOf_mul] at h
  exact inner_ne h₀ hw (by omega) (base_mul_inj (by omega) (coef_mul_lt (by omega)) h).1

-- The plan of the player: the foundation of the chosen color waits until no check is left, and the
-- first token of a pair goes to the foundation that takes the check.
private structure Plan (P : ℕ) (Q : List (ℕ × ℕ)) (col : ℕ → Fin 3) (τ : State) : Prop where
  wait : ∀ p < P, ∀ q, base q ∈ τ.2 1 → missOf (3 * p + col p) ≤ τ.1 (stepOf (3 * p + col p) - 1)
  first : ∀ q < Q.length, τ.1 (base q - 1) = 3 → 2 ≤ τ.1 (2 * base q - 1)

section Progress

variable {P s : ℕ} {Q : List (ℕ × ℕ)} {τ : State} {col : ℕ → Fin 3}
  (hs : 930 * P + 62 * Q.length + 7 ≤ s)
  (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2) (h : Reached s (start P Q) τ)
  (hp : Plan P Q col τ)

include h hp

-- A move that keeps to the plan.
private theorem planned {i j n v : ℕ} {r : List ℕ} (hi : i < s) (hj : j < s) (hn : τ.1 i = n + 1)
    (hr : τ.2 j = v :: r) (hv : (i + 1) * n = v)
    (h₁ : ∀ p < P, i + 1 = stepOf (3 * p + col p) → ∀ q, base q ∉ τ.2 1)
    (h₂ : ∀ q < Q.length, i + 1 = 2 * base q → n = 1 → τ.1 (base q - 1) ≠ 3) :
    ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
  refine ⟨_, ⟨i, hi, j, hj, n, r, hn, by rw [hr, hv], rfl⟩, ?_, ?_⟩
  · intro p hP q hq
    have hq' : base q ∈ τ.2 1 := by
      simp only [Function.update_apply] at hq
      split_ifs at hq with e
      · rw [e, hr]
        exact List.mem_cons_of_mem _ hq
      · exact hq
    have hne : stepOf (3 * p + col p) - 1 ≠ i := fun e =>
      h₁ p hP (by have := stepOf_pos (3 * p + col p); omega) q hq'
    dsimp only
    rw [Function.update_of_ne hne]
    exact hp.wait p hP q hq'
  · intro q hq h₃
    have hl : 0 < base q := Nat.succ_pos _
    have hle := le_missing h i
    simp only [Function.update_apply] at h₃ ⊢
    split_ifs at h₃ with e
    · rw [show i + 1 = base q by omega, missing_base hq] at hle
      omega
    · have := hp.first q hq h₃
      split_ifs with e'
      · rw [e'] at this
        have := h₂ q hq (by omega)
        by_contra hn'
        exact this (by omega) h₃
      · exact this

include hs

-- The pile of a foundation that has started can be cleared.
private theorem move_released {a : ℕ} (ha : a < 3 * P) (hne : τ.2 (a + 3) ≠ [])
    (hg : τ.1 (stepOf a - 1) < missOf a) : ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
  obtain ⟨y, r, hT⟩ := List.exists_cons_of_ne_nil hne
  have hS : y :: r <:+ own a ++ tokens Q a := by
    rw [← pile_add Q ha, ← hT]
    exact h.suf (a + 3)
  have hy : y ∈ τ.2 (a + 3) := by rw [hT]; exact List.mem_cons_self
  obtain ⟨i, hi, u, hu, hv⟩ := h.bal.demand (j := a + 3) (by omega) hy
  rcases List.mem_append.mp (hS.subset List.mem_cons_self) with ho | ht
  · obtain ⟨w, h₀, hw, rfl⟩ := mem_own.mp ho
    obtain ⟨hi', rfl⟩ := who_own (lt_missing h hu) h₀ hw hv
    rw [← hi', Nat.add_sub_cancel] at hg
    have hn : τ.1 i = u + 1 := by
      by_contra hn
      obtain ⟨j, -, hz⟩ := h.bal.supply hi (show u + 1 < τ.1 i by omega)
      rw [hi'] at hz
      obtain rfl := where_own (by omega) (by omega) (mem_start h hz)
      rw [hT] at hz
      have hlt : stepOf a * u < stepOf a * (u + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (stepOf_pos a)
      have hnt : ∀ w, 0 < w → w + 1 < missOf a → stepOf a * w ∉ tokens Q a := by
        intro w h₀ hw ht
        obtain ⟨q, x, -, -, he⟩ := mem_tokens.mp ht
        exact token_not_mem_own a q (he ▸ mem_own.mpr ⟨w, h₀, hw, rfl⟩)
      rcases suffix_cases hS with hS' | ⟨c, hc, hS', he⟩
      · exact hnt u h₀ hw (hS'.subset List.mem_cons_self)
      · obtain ⟨z, c, rfl⟩ := List.exists_cons_of_ne_nil hc
        rw [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases List.mem_cons.mp hz with hz | hz
        · omega
        · rcases List.mem_append.mp hz with hz | hz
          · have := List.rel_of_pairwise_cons ((pairwise_own a).sublist hS'.sublist) hz
            omega
          · exact hnt (u + 1) (by omega) (by omega) hz
    refine planned h hp hi (show a + 3 < s by omega) hn hT hv (fun p hP e q hq => ?_)
      (fun q _ e => absurd (e.symm.trans hi') (base_ne_stepOf a q).2)
    have := hp.wait p hP q hq
    rw [← e, ← stepOf_inj (hi'.symm.trans e), Nat.add_sub_cancel] at this
    omega
  · obtain ⟨q, x, hx, -, rfl⟩ := mem_tokens.mp ht
    have hq : q < Q.length := (List.getElem?_eq_some_iff.mp hx).1
    have hl : 0 < base q := Nat.succ_pos _
    by_cases h₃ : τ.1 (base q - 1) = 3
    · refine planned h hp (i := base q - 1) (n := 2) (by unfold base; omega)
        (show a + 3 < s by omega) h₃ hT (by omega) (fun p _ e => ?_) (fun q' _ e => ?_)
      · exact absurd (by omega) (base_ne_stepOf (3 * p + col p) q).1
      · unfold base at e
        omega
    · have hm := lt_missing h hu
      rcases who_token hm hv with ⟨hi', rfl⟩ | ⟨hi', rfl⟩
      · rw [hi', missing_base hq] at hm
        have := le_missing h i
        rw [hi', missing_base hq] at this
        exact absurd (show τ.1 (base q - 1) = 3 by rw [← hi', Nat.add_sub_cancel]; omega) h₃
      · have := le_missing h i
        rw [hi', missing_two hq] at this
        refine planned h hp (n := 1) hi (show a + 3 < s by omega) (by omega) hT hv
          (fun p _ e => absurd (hi'.symm.trans e) (base_ne_stepOf _ q).2) (fun q' _ e _ => ?_)
        obtain rfl : q = q' := by unfold base at e hi'; omega
        exact h₃

-- The free first cards go to the foundations that need not wait.
private theorem move_first (hne : τ.2 0 ≠ []) : ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
  obtain ⟨y, r, hT⟩ := List.exists_cons_of_ne_nil hne
  have hy : y ∈ τ.2 0 := by rw [hT]; exact List.mem_cons_self
  obtain ⟨p, hP, rfl⟩ : ∃ p < P, y = 30 * base p := by
    have := mem_start h hy
    rw [pile_zero] at this
    simpa using this
  have hle {a : ℕ} (ha : a < 3 * P) : τ.1 (stepOf a - 1) ≤ missOf a := by
    have := le_missing h (stepOf a - 1)
    rwa [Nat.sub_add_cancel (stepOf_pos a), missing_stepOf ha] at this
  by_cases hb : ∃ a, a / 3 = p ∧ a % 3 ≠ col p ∧ missOf a ≤ τ.1 (stepOf a - 1)
  · obtain ⟨a, rfl, hc, hg⟩ := hb
    have ha : a < 3 * P := by omega
    have := stepOf_le ha
    have h₀ := stepOf_pos a
    have h₃ := three_le_missOf a
    refine planned h hp (i := stepOf a - 1) (n := missOf a - 1) (by omega) (by omega)
      (by have := hle ha; omega) hT (by rw [Nat.sub_add_cancel h₀, stepOf_mul_first])
      (fun p' _ e => ?_) (fun q _ e => absurd (by omega) (base_ne_stepOf a q).2)
    obtain rfl := stepOf_inj ((Nat.sub_add_cancel h₀).symm.trans e)
    have hlt := (col p').isLt
    rw [show (3 * p' + (col p' : ℕ)) / 3 = p' by omega] at hc
    omega
  · obtain ⟨i, hi, u, hu, hv⟩ := h.bal.demand (by omega) hy
    obtain ⟨a, ha, rfl, hi', hn⟩ := who_first (lt_missing h hu) hv
    have hia : stepOf a - 1 = i := by omega
    have := hle ha
    rw [hia] at this
    refine planned h hp hi (show 0 < s by omega) (n := u) (by omega) hT hv (fun p' _ _ q hq => ?_)
      (fun q _ e => absurd (e.symm.trans hi') (base_ne_stepOf a q).2)
    have hS : τ.2 1 <:+
        (List.range Q.length).map base ++ (List.range P).map fun p => 30 * base p := h.suf 1
    have hz : 30 * base (a / 3) ∈ τ.2 1 := by
      refine subset_of_mem hS hq (fun ht => ?_)
        (List.mem_map.mpr ⟨a / 3, List.mem_range.mpr hP, rfl⟩)
      obtain ⟨p, -, he⟩ := List.mem_map.mp ht
      unfold base at he
      omega
    have h₂ := two_le_sum (f := fun j => (τ.2 j).count (30 * base (a / 3))) (a := 0) (b := 1)
      (s := s) (by omega) (by omega) (by omega) (List.count_pos_iff.mpr hy)
      (List.count_pos_iff.mpr hz)
    have h₁ : ∑ i ∈ Finset.range s, (todo i (τ.1 i)).count (30 * base (a / 3)) ≤ 1 := by
      refine sum_le_one (a := i) (fun i' _ hne => ?_)
        (List.nodup_iff_count_le_one.mp (nodup_todo _ _) _)
      refine List.count_eq_zero_of_not_mem fun hv' => hne ?_
      obtain ⟨u', hu', hv'⟩ := mem_todo.mp hv'
      obtain ⟨a', -, ha', hi'', hn'⟩ := who_first (lt_missing h hu') hv'
      have e₁ : a' % 3 = col (a / 3) := by
        by_contra hc
        exact hb ⟨a', ha', hc, by rw [← hi'', Nat.add_sub_cancel]; omega⟩
      have e₂ : a % 3 = col (a / 3) := by
        by_contra hc
        exact hb ⟨a, rfl, hc, by rw [hia]; omega⟩
      obtain rfl : a' = a := by omega
      omega
    rw [h.bal.count] at h₁
    omega

-- Once the free first cards are gone and while a check is left, only foundations of chosen colors
-- have not started.
private theorem chosen_of_waiting (h₀ : τ.2 0 = []) {a q : ℕ} (ha : a < 3 * P)
    (hq : base q ∈ τ.2 1) (hg : missOf a ≤ τ.1 (stepOf a - 1)) : a % 3 = col (a / 3) := by
  by_contra hne
  have hlt := (col (a / 3)).isLt
  have hb : 3 * (a / 3) + (col (a / 3) : ℕ) < 3 * P := by omega
  have hg' := hp.wait (a / 3) (by omega) q hq
  have hmem {b : ℕ} (hg : missOf b ≤ τ.1 (stepOf b - 1)) :
      1 ≤ (todo (stepOf b - 1) (τ.1 (stepOf b - 1))).count (30 * base (b / 3)) := by
    refine List.count_pos_iff.mpr (mem_todo.mpr ⟨missOf b - 1, ?_, ?_⟩)
    · have := three_le_missOf b
      omega
    · rw [Nat.sub_add_cancel (stepOf_pos b), stepOf_mul_first]
  have h₁ := hmem hg
  have h₂ := hmem hg'
  rw [show (3 * (a / 3) + (col (a / 3) : ℕ)) / 3 = a / 3 by omega] at h₂
  have k₁ := stepOf_le ha
  have k₂ := stepOf_le hb
  have k₃ := stepOf_pos a
  have k₄ := stepOf_pos (3 * (a / 3) + (col (a / 3) : ℕ))
  have h₃ := two_le_sum (f := fun i => (todo i (τ.1 i)).count (30 * base (a / 3))) (s := s)
    (by omega) (by omega) (fun e => hne (by
      have := stepOf_inj (show stepOf a = stepOf (3 * (a / 3) + (col (a / 3) : ℕ)) by omega)
      omega)) h₁ h₂
  have h₄ : ∑ j ∈ Finset.range s, (τ.2 j).count (30 * base (a / 3)) ≤ 1 := by
    refine sum_le_one (a := 1) (fun j _ hj => List.count_eq_zero_of_not_mem fun hv => ?_) ?_
    · rcases where_first (mem_start h hv) with rfl | rfl
      · rw [h₀] at hv
        exact List.not_mem_nil hv
      · exact hj rfl
    · exact ((h.suf 1).sublist.count_le _).trans
        (List.nodup_iff_count_le_one.mp (nodup_pile_one P Q) _)
  rw [← h.bal.count] at h₄
  omega

include hQ

-- If no started foundation has cards left on its pile, then the next check can be played, and after
-- the checks the next buried first card.
private theorem move_check (hc : ∀ x ∈ Q, ¬(x.1 % 3 = col (x.1 / 3) ∧ x.2 % 3 = col (x.2 / 3)))
    (h₀ : τ.2 0 = []) (hA : ∀ a < 3 * P, τ.2 (a + 3) ≠ [] → missOf a ≤ τ.1 (stepOf a - 1))
    (hne : τ.2 1 ≠ []) : ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
  obtain ⟨y, r, hT⟩ := List.exists_cons_of_ne_nil hne
  have hy : y ∈ τ.2 1 := by rw [hT]; exact List.mem_cons_self
  have hS : τ.2 1 <:+
      (List.range Q.length).map base ++ (List.range P).map fun p => 30 * base p := h.suf 1
  obtain ⟨i, hi, u, hu, hv⟩ := h.bal.demand (by omega) hy
  rcases List.mem_append.mp (hS.subset hy) with hy' | hy'
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy'
    have hq := List.mem_range.mp hq
    obtain ⟨hi', rfl⟩ := who_check (lt_missing h hu) hv
    have hle : τ.1 i ≤ 3 := by
      have := le_missing h i
      rwa [hi', missing_base hq] at this
    have hl : base q - 1 = i := by omega
    refine planned h hp hi (show 1 < s by omega) (n := 1) ?_ hT hv
      (fun p _ e => absurd (hi'.symm.trans e) (base_ne_stepOf _ q).1)
      (fun q' _ e => by unfold base at e hi'; omega)
    by_contra h₃
    have h₃ : τ.1 (base q - 1) = 3 := by rw [hl]; omega
    have h₄ := hp.first q hq h₃
    have h₅ : 2 ≤ ∑ j ∈ Finset.range s, (τ.2 j).count (2 * base q) := by
      rw [← h.bal.count]
      refine two_le_sum (a := base q - 1) (b := 2 * base q - 1) (by omega) (by unfold base; omega)
        (by unfold base; omega) ?_ ?_
      · exact List.count_pos_iff.mpr (mem_todo.mpr ⟨2, by omega, by omega⟩)
      · exact List.count_pos_iff.mpr (mem_todo.mpr ⟨1, by omega, by unfold base; omega⟩)
    obtain ⟨x, hx⟩ : ∃ x, Q[q]? = some x := ⟨_, List.getElem?_eq_getElem hq⟩
    have hxQ := List.mem_iff_getElem?.mpr ⟨q, hx⟩
    obtain ⟨hx₁, hx₂, -⟩ := hQ x hxQ
    have key {a b : ℕ} (hab : (x.1 = a ∧ x.2 = b) ∨ (x.1 = b ∧ x.2 = a)) (hb : b < 3 * P) :
        τ.2 (a + 3) ≠ [] := by
      intro he
      have h₆ : ∑ j ∈ Finset.range s, (τ.2 j).count (2 * base q) ≤ 1 := by
        refine sum_le_one (a := b + 3) (fun j _ hj =>
          List.count_eq_zero_of_not_mem fun hv => ?_) ?_
        · obtain ⟨c, x', rfl, hx', hc⟩ := where_token (mem_start h hv)
          rw [hx, Option.some.injEq] at hx'
          subst hx'
          have : c = a := by omega
          rw [this, he] at hv
          exact List.not_mem_nil hv
        · refine ((h.suf (b + 3)).sublist.count_le _).trans ?_
          change (pile P Q (b + 3)).count _ ≤ 1
          rw [pile_add Q hb, List.count_append,
            List.count_eq_zero_of_not_mem (token_not_mem_own b q), Nat.zero_add]
          exact List.nodup_iff_count_le_one.mp (nodup_tokens Q b) _
      omega
    exact hc x hxQ ⟨
      chosen_of_waiting hs h hp h₀ hx₁ hy (hA _ hx₁ (key (.inl ⟨rfl, rfl⟩) hx₂)),
      chosen_of_waiting hs h hp h₀ hx₂ hy (hA _ hx₂ (key (.inr ⟨rfl, rfl⟩) hx₁))⟩
  · obtain ⟨p, hP, rfl⟩ := List.mem_map.mp hy'
    obtain ⟨a, ha, -, hi', hn⟩ := who_first (lt_missing h hu) hv
    have hle : τ.1 i ≤ missOf a := by
      have := le_missing h i
      rwa [hi', missing_stepOf ha] at this
    refine planned h hp hi (show 1 < s by omega) (n := u) (by omega) hT hv
      (fun _ _ _ q hq => ?_) (fun q _ e => absurd (e.symm.trans hi') (base_ne_stepOf a q).2)
    rcases suffix_cases hS with hS' | ⟨c, hc, hS', he⟩
    · obtain ⟨p', -, he⟩ := List.mem_map.mp (hS'.subset hq)
      unfold base at he
      omega
    · obtain ⟨z, c, rfl⟩ := List.exists_cons_of_ne_nil hc
      rw [hT, List.cons_append, List.cons.injEq] at he
      obtain ⟨q', -, he'⟩ := List.mem_map.mp (hS'.subset (List.mem_cons_self (a := z)))
      rw [← he.1] at he'
      unfold base at he'
      omega

omit hQ

-- In the end only cards of value `0` are left.
private theorem move_last (h₀ : τ.2 0 = []) (h₁ : τ.2 1 = [])
    (hA : ∀ a < 3 * P, τ.2 (a + 3) ≠ [] → missOf a ≤ τ.1 (stepOf a - 1))
    (hne : ∃ j < s, τ.2 j ≠ []) : ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
  have hA' : ∀ a < 3 * P, τ.2 (a + 3) = [] := by
    intro a ha
    by_contra hT
    have hg := hA a ha hT
    have h₂ := stepOf_le ha
    have h₃ := stepOf_pos a
    have h₄ := three_le_missOf a
    obtain ⟨j, -, hv⟩ := h.bal.supply (show stepOf a - 1 < s by omega)
      (show missOf a - 1 < τ.1 (stepOf a - 1) by omega)
    rw [Nat.sub_add_cancel h₃, stepOf_mul_first] at hv
    rcases where_first (mem_start h hv) with rfl | rfl
    · rw [h₀] at hv
      exact List.not_mem_nil hv
    · rw [h₁] at hv
      exact List.not_mem_nil hv
  have hz {j v : ℕ} (hv : v ∈ τ.2 j) : j = 2 ∧ v = 0 := by
    rcases mem_pile (mem_start h hv) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h | ⟨a, ha, rfl, -⟩
    · rw [h₀] at hv
      exact absurd hv List.not_mem_nil
    · rw [h₁] at hv
      exact absurd hv List.not_mem_nil
    · exact h
    · rw [hA' a ha] at hv
      exact absurd hv List.not_mem_nil
  obtain ⟨j, hj, hT⟩ := hne
  obtain ⟨y, r, hT⟩ := List.exists_cons_of_ne_nil hT
  have hy : y ∈ τ.2 j := by rw [hT]; exact List.mem_cons_self
  obtain ⟨rfl, rfl⟩ := hz hy
  obtain ⟨i, hi, u, hu, -⟩ := h.bal.demand hj hy
  refine planned h hp hi hj (n := 0) ?_ hT (Nat.mul_zero _)
    (fun _ _ _ q hq => by rw [h₁] at hq; exact List.not_mem_nil hq) (fun _ _ _ h => by omega)
  by_contra hn
  obtain ⟨j, -, hv⟩ := h.bal.supply hi (show 1 < τ.1 i by omega)
  have := (hz hv).2
  omega

end Progress

-- A player who follows the plan always has a move.
private theorem finish {P s : ℕ} {Q : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hs : 930 * P + 62 * Q.length + 7 ≤ s)
    (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2)
    (hc : ∀ x ∈ Q, ¬(x.1 % 3 = col (x.1 / 3) ∧ x.2 % 3 = col (x.2 / 3))) :
    ∀ (N : ℕ) (τ : State), Reached s (start P Q) τ → Plan P Q col τ →
      ∑ j ∈ Finset.range s, (τ.2 j).length = N →
        ∃ ρ, ReflTransGen (Move s) τ ρ ∧ ∀ j < s, ρ.2 j = [] := by
  intro N
  induction N with
  | zero =>
    intro τ _ _ hN
    refine ⟨τ, .refl, fun j hj => List.eq_nil_of_length_eq_zero ?_⟩
    exact Finset.sum_eq_zero_iff.mp hN j (Finset.mem_range.mpr hj)
  | succ N ih =>
    intro τ h hp hN
    have hne : ∃ j < s, τ.2 j ≠ [] := by
      by_contra hne
      push Not at hne
      rw [Finset.sum_eq_zero fun j hj => by rw [hne j (Finset.mem_range.mp hj)]; rfl] at hN
      omega
    have hm : ∃ ρ, Move s τ ρ ∧ Plan P Q col ρ := by
      by_cases hA : ∃ a < 3 * P, τ.2 (a + 3) ≠ [] ∧ τ.1 (stepOf a - 1) < missOf a
      · obtain ⟨a, ha, h₁, h₂⟩ := hA
        exact move_released hs h hp ha h₁ h₂
      · push Not at hA
        by_cases h₀ : τ.2 0 = []
        · by_cases h₁ : τ.2 1 = []
          · exact move_last hs h hp h₀ h₁ hA hne
          · exact move_check hs hQ h hp hc h₀ hA h₁
        · exact move_first hs h hp h₀
    obtain ⟨ρ, hm, hp'⟩ := hm
    have hN' : ∑ j ∈ Finset.range s, (ρ.2 j).length = N := by
      obtain ⟨i, hi, j, hj, n, r, hn, hr, rfl⟩ := hm
      have hj' := Finset.mem_range.mpr hj
      rw [← Finset.add_sum_erase _ _ hj', hr, List.length_cons] at hN
      rw [← Finset.add_sum_erase _ _ hj']
      dsimp only
      rw [Function.update_self, Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
      omega
    obtain ⟨ρ', hr, he⟩ := ih ρ (h.move hm) hp' hN'
    exact ⟨ρ', .head hm hr, he⟩

-- The game can be won exactly when every position can choose a color such that no pair consists of
-- two chosen colors.
private theorem winnable_iff {P s : ℕ} {Q : List (ℕ × ℕ)} (hs : 930 * P + 62 * Q.length + 7 ≤ s)
    (hQ : ∀ x ∈ Q, x.1 < 3 * P ∧ x.2 < 3 * P ∧ x.1 ≠ x.2) :
    (∃ τ, ReflTransGen (Move s) (start P Q) τ ∧ ∀ j < s, τ.2 j = []) ↔
      ∃ col : ℕ → Fin 3, ∀ x ∈ Q, ¬(x.1 % 3 = col (x.1 / 3) ∧ x.2 % 3 = col (x.2 / 3)) := by
  constructor
  · rintro ⟨τ, hp, he⟩
    exact exists_choice hs hQ hp he
  · rintro ⟨col, hc⟩
    refine finish hs hQ hc _ (start P Q)
      ⟨balanced_start hs hQ, fun _ => le_rfl, fun _ => List.suffix_rfl⟩ ⟨?_, ?_⟩ rfl
    · intro p hP q _
      have hlt := (col p).isLt
      change _ ≤ missing P Q.length (stepOf (3 * p + col p) - 1 + 1)
      rw [Nat.sub_add_cancel (stepOf_pos _), missing_stepOf (by omega)]
    · intro q hq _
      change 2 ≤ missing P Q.length (2 * base q - 1 + 1)
      rw [Nat.sub_add_cancel (by unfold base; omega), missing_two hq]

/-! ### The start is well formed -/

private theorem card_inj {k d t t' : ℕ} (hk : k.Prime) (hd : 0 < d) (hdk : d < k) (ht : 0 < t)
    (ht' : t' ≤ k) (hle : t ≤ t') (h : card k d t = card k d t') : t = t' := by
  have h₁ : (d * t - 1) ≡ (d * t' - 1) [MOD k] := Nat.succ_injective h
  have h₂ : 0 < d * t := Nat.mul_pos hd ht
  have h₃ : d * t ≤ d * t' := Nat.mul_le_mul_left d hle
  have h₄ : k ∣ d * (t' - t) := by
    have := (Nat.modEq_iff_dvd' (by omega)).mp h₁
    rwa [show d * t' - 1 - (d * t - 1) = d * (t' - t) by rw [Nat.mul_sub]; omega] at this
  have h₅ := (Nat.Prime.dvd_mul hk).mp h₄
  have h₆ : k ∣ t' - t := h₅.resolve_left fun h => by have := Nat.le_of_dvd hd h; omega
  have := Nat.eq_zero_of_dvd_of_lt h₆ (by omega)
  omega

private theorem exists_card {k d r : ℕ} (hk : k.Prime) (hd : 0 < d) (hdk : d < k) (hr : 0 < r)
    (hrk : r ≤ k) : ∃ t, 0 < t ∧ t ≤ k ∧ card k d t = r := by
  have h := Finset.surjOn_of_injOn_of_card_le (s := Finset.Icc 1 k) (t := Finset.Icc 1 k)
    (card k d) (fun t _ => by
      simp only [Finset.coe_Icc, Set.mem_Icc, card]
      have := Nat.mod_lt (d * t - 1) hk.pos
      omega) (fun t ht t' ht' he => by
      simp only [Finset.coe_Icc, Set.mem_Icc] at ht ht'
      rcases le_total t t' with hle | hle
      · exact card_inj hk hd hdk (by omega) ht'.2 hle he
      · exact (card_inj hk hd hdk (by omega) ht.2 hle he.symm).symm) le_rfl
  obtain ⟨t, ht, he⟩ := h (show r ∈ (Finset.Icc 1 k : Finset ℕ) from
    Finset.mem_Icc.mpr ⟨hr, hrk⟩)
  exact ⟨t, (Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2, he⟩

-- A foundation holds a rank exactly when it does not miss it.
private theorem holds_iff {k i n r : ℕ} (hk : k.Prime) (hi : i + 1 < k) (hn : n < k)
    (hs : ∀ u < n, (i + 1) * u < k) (hr : 0 < r) (hrk : r ≤ k) :
    ((List.range' 1 (k - n)).any fun t => card k (i + 1) t == r) = !decide (k - r ∈ todo i n) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range'_1, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_todo, not_exists, not_and]
  constructor
  · rintro ⟨t, ht, he⟩ u hu hv
    have h₁ := hs u hu
    have h₂ := card_sub h₁
    have := card_inj hk (Nat.succ_pos i) hi (by omega) (Nat.sub_le k u) (by omega)
      (show card k (i + 1) t = card k (i + 1) (k - u) by omega)
    omega
  · intro h
    obtain ⟨t, h₀, ht, he⟩ := exists_card (d := i + 1) hk (Nat.succ_pos i) hi hr hrk
    refine ⟨t, ⟨h₀, ?_⟩, he⟩
    by_contra hlt
    have h₁ := hs (k - t) (by omega)
    have h₂ := card_sub h₁
    rw [Nat.sub_sub_self ht] at h₂
    exact h (k - t) (by omega) (by omega)

private theorem length_filter_range (p : ℕ → Bool) (s : ℕ) :
    ((List.range s).filter p).length = ∑ i ∈ Finset.range s, if p i then 1 else 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : p s <;> simp [h]

private theorem count_flatten_range (g : ℕ → List ℕ) (r s : ℕ) :
    (((List.range s).map g).flatten).count r = ∑ j ∈ Finset.range s, (g j).count r := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.count_append, ih,
      Finset.sum_range_succ]
    simp

private theorem count_map_sub {k r : ℕ} (hr : r ≤ k) : ∀ l : List ℕ, (∀ v ∈ l, v < k) →
    (l.map (k - ·)).count r = l.count (k - r)
  | [], _ => rfl
  | v :: l, h => by
    have hv := h v List.mem_cons_self
    rw [List.map_cons, List.count_cons, List.count_cons,
      count_map_sub hr l fun w hw => h w (List.mem_cons_of_mem _ hw)]
    congr 1
    by_cases e : k - v = r
    · rw [ite_eq_left (by simpa using e), ite_eq_left (by simp only [beq_iff_eq]; omega)]
    · rw [ite_eq_right (by simpa using e), ite_eq_right (by simp only [beq_iff_eq]; omega)]

private theorem wellFormed_pos {k s : ℕ} {σ : State} (hk : k.Prime) (h₀ : 0 < s) (hsk : s < k)
    (h : Small k s σ) (hb : Balanced s σ) : WellFormed (k, pos k s σ) := by
  refine ⟨hk, by simpa [pos] using h₀, by simpa [pos] using hsk, ?_, by simp [pos], ?_, ?_⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have := (h.1 i (List.mem_range.mp hi)).1
    dsimp only
    omega
  · intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp (List.append_nil _ ▸ hx)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have := h.2 j (List.mem_range.mp hj) v hv
    dsimp only
    omega
  · intro r hr hrk
    have h₁ : onFoundations (k, pos k s σ) r =
        ∑ i ∈ Finset.range s, if k - r ∈ todo i (σ.1 i) then 0 else 1 := by
      have hl : (pos k s σ).1.length = s := by simp [pos]
      have hf : ∀ i ∈ List.range s, ((List.range' 1 ((pos k s σ).1.getD i 0)).any fun t =>
          card k (i + 1) t == r) = !decide (k - r ∈ todo i (σ.1 i)) := by
        intro i hi
        have hi := List.mem_range.mp hi
        have hg : (pos k s σ).1.getD i 0 = k - σ.1 i := by
          rw [List.getD_eq_getElem?_getD, pos, getElem?_map_range.mpr ⟨hi, rfl⟩, Option.getD_some]
        rw [hg]
        exact holds_iff hk (by omega) (h.1 i hi).1 (h.1 i hi).2 hr hrk
      change ((List.range (pos k s σ).1.length).filter _).length = _
      rw [hl, List.filter_congr hf, length_filter_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hm : k - r ∈ todo i (σ.1 i) <;> simp [hm]
    have h₂ : ((pos k s σ).2.1.flatten ++ (pos k s σ).2.2).count r =
        ∑ i ∈ Finset.range s, if k - r ∈ todo i (σ.1 i) then 1 else 0 := by
      simp only [pos, List.append_nil]
      rw [count_flatten_range, Finset.sum_congr rfl fun j hj =>
        count_map_sub hrk (σ.2 j) (h.2 j (Finset.mem_range.mp hj)), ← hb.count]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hm : k - r ∈ todo i (σ.1 i)
      · rw [ite_eq_left hm]
        exact (nodup_todo _ _).count_of_mem hm
      · rw [ite_eq_right hm]
        exact List.count_eq_zero_of_not_mem hm
    change onFoundations (k, pos k s σ) r + ((pos k s σ).2.1.flatten ++ (pos k s σ).2.2).count r =
      ((List.range s).map _).length
    rw [h₁, h₂, ← Finset.sum_add_distrib, List.length_map, List.length_range,
      Finset.sum_congr rfl fun i _ => show
        ((if k - r ∈ todo i (σ.1 i) then 0 else 1) + if k - r ∈ todo i (σ.1 i) then 1 else 0) = 1 by
          split_ifs <;> rfl]
    simp

private theorem small_start {P k s : ℕ} {Q : List (ℕ × ℕ)}
    (hk : 930 * P + 62 * Q.length + 7 < k) : Small k s (start P Q) := by
  have hv {a : ℕ} (ha : a < 3 * P) {w : ℕ} (hw : w + 1 ≤ missOf a) : stepOf a * w < k := by
    have h₁ : stepOf a * w ≤ stepOf a * (missOf a - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [stepOf_mul_first] at h₁
    unfold base at h₁
    omega
  refine ⟨fun i _ => ?_, fun j _ v h => ?_⟩
  · change missing P Q.length (i + 1) < k ∧ ∀ n < missing P Q.length (i + 1), (i + 1) * n < k
    rcases Nat.eq_zero_or_pos (missing P Q.length (i + 1)) with h₀ | h₀
    · rw [h₀]
      exact ⟨by omega, fun n hn => by omega⟩
    · rcases missing_cases h₀ with ⟨q, hq, hd, hn⟩ | ⟨q, hq, hd, hn⟩ | ⟨a, ha, hd, hn⟩
      · rw [hn, hd]
        refine ⟨by omega, fun n hn => ?_⟩
        unfold base
        interval_cases n <;> omega
      · rw [hn, hd]
        refine ⟨by omega, fun n hn => ?_⟩
        unfold base
        interval_cases n <;> omega
      · rw [hn, hd]
        refine ⟨?_, fun n hn => hv ha hn⟩
        have := coef_cases a
        omega
  · rcases mem_pile h with ⟨-, p, hp, rfl⟩ | ⟨-, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩ | ⟨-, rfl⟩ |
      ⟨a, ha, -, h | h⟩
    · unfold base
      omega
    · unfold base
      omega
    · unfold base
      omega
    · omega
    · obtain ⟨w, -, hw, rfl⟩ := mem_own.mp h
      exact hv ha (by omega)
    · obtain ⟨q, x, hx, -, rfl⟩ := mem_tokens.mp h
      have := (List.getElem?_eq_some_iff.mp hx).1
      unfold base
      omega

/-! ### The cards of a graph -/

-- The vertices at the ends of the edges.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

-- The first position of a vertex in this list.
private def rep (es : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((ends es).zipIdx.flatMap fun x => if x.1 = v then [x.2] else []).headD 0

-- For every edge and color, the color at the two ends of the edge.
private def pairs (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.flatMap fun e => (List.range 3).map fun c => (3 * rep es e.1 + c, 3 * rep es e.2 + c)

private theorem getElem?_rep {es : List (ℕ × ℕ)} {v : ℕ} (hv : v ∈ ends es) :
    (ends es)[rep es v]? = some v := by
  have hmem (i : ℕ) : (i ∈ (ends es).zipIdx.flatMap fun x => if x.1 = v then [x.2] else []) ↔
      (ends es)[i]? = some v := by
    simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, Prod.exists,
      List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨v, i, h, rfl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨j, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((hmem i).mpr hi))
  rw [rep, hl, List.headD_cons, ← hmem, hl]
  exact List.mem_cons_self

private theorem mem_ends {es : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es) :
    e.1 ∈ ends es ∧ e.2 ∈ ends es :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

private theorem mem_pairs {es : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ pairs es ↔ ∃ e ∈ es, ∃ c < 3, x = (3 * rep es e.1 + c, 3 * rep es e.2 + c) := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

private theorem pairs_good {es : List (ℕ × ℕ)} (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    ∀ x ∈ pairs es, x.1 < 3 * (ends es).length ∧ x.2 < 3 * (ends es).length ∧ x.1 ≠ x.2 := by
  intro x hx
  obtain ⟨e, he, c, hc, rfl⟩ := mem_pairs.mp hx
  have h₁ := getElem?_rep (mem_ends he).1
  have h₂ := getElem?_rep (mem_ends he).2
  have k₁ := (List.getElem?_eq_some_iff.mp h₁).1
  have k₂ := (List.getElem?_eq_some_iff.mp h₂).1
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun h => hne e he ?_⟩
  dsimp only at h
  rw [show rep es e.1 = rep es e.2 by omega, h₂] at h₁
  exact (Option.some.inj h₁).symm

private theorem choice_iff_colProper {es : List (ℕ × ℕ)} :
    (∃ col : ℕ → Fin 3, ∀ x ∈ pairs es,
      ¬(x.1 % 3 = col (x.1 / 3) ∧ x.2 % 3 = col (x.2 / 3))) ↔
        ∃ c, Cslib.Complexity.Karp.ColProper c es := by
  constructor
  · rintro ⟨col, h⟩
    refine ⟨fun v => col (rep es v), fun e he heq => ?_⟩
    dsimp only at heq
    have hc := (col (rep es e.1)).isLt
    refine h _ (mem_pairs.mpr ⟨e, he, col (rep es e.1), hc, rfl⟩) ⟨?_, ?_⟩
    · dsimp only
      rw [show (3 * rep es e.1 + (col (rep es e.1) : ℕ)) / 3 = rep es e.1 by omega]
      omega
    · dsimp only
      rw [show (3 * rep es e.2 + (col (rep es e.1) : ℕ)) / 3 = rep es e.2 by omega, ← heq]
      omega
  · rintro ⟨c, h⟩
    refine ⟨fun p => c ((ends es).getD p 0), fun x hx => ?_⟩
    obtain ⟨e, he, a, ha, rfl⟩ := mem_pairs.mp hx
    rintro ⟨h₁, h₂⟩
    dsimp only at h₁ h₂
    rw [show (3 * rep es e.1 + a) / 3 = rep es e.1 by omega, List.getD_eq_getElem?_getD,
      getElem?_rep (mem_ends he).1, Option.getD_some] at h₁
    rw [show (3 * rep es e.2 + a) / 3 = rep es e.2 by omega, List.getD_eq_getElem?_getD,
      getElem?_rep (mem_ends he).2, Option.getD_some] at h₂
    exact h e he (Fin.ext (by omega))

/-! ### A prime number of ranks -/

-- The divisors `d` of `v` with `2 ≤ d < v`, if `v ≤ |w|`.
private def divisors (w : List Bool) (v : ℕ) : List ℕ :=
  (List.range w.length).flatMap fun d => if 2 ≤ d ∧ d < v ∧ v % d = 0 then [d] else []

-- The least prime above `|u|`, which is at most `2 * |u|`.
private def ranks (u : List Bool) : ℕ :=
  ((List.range (u ++ u ++ [true]).length).flatMap fun v =>
    if u.length < v ∧ (divisors (u ++ u ++ [true]) v).length = 0 then [v] else []).headD 0

private theorem ranks_spec {u : List Bool} (hu : 2 ≤ u.length) :
    (ranks u).Prime ∧ u.length < ranks u := by
  have hlen : (u ++ u ++ [true]).length = 2 * u.length + 1 := by simp; omega
  have hd {v : ℕ} (hv : v < 2 * u.length + 1) (h₂ : 2 ≤ v) :
      (divisors (u ++ u ++ [true]) v).length = 0 ↔ v.Prime := by
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, Nat.prime_def_lt']
    simp only [divisors, List.mem_flatMap, List.mem_range, hlen, List.mem_ite_nil_right,
      List.mem_singleton, not_exists, not_and]
    constructor
    · intro h
      exact ⟨h₂, fun d hd hdv hdvd =>
        h d d (by omega) ⟨hd, hdv, Nat.mod_eq_zero_of_dvd hdvd⟩ rfl⟩
    · rintro ⟨-, h⟩ - d - ⟨hd, hdv, hm⟩ -
      exact h d hd hdv (Nat.dvd_of_mod_eq_zero hm)
  have hmem (v : ℕ) : (v ∈ (List.range (u ++ u ++ [true]).length).flatMap fun v =>
      if u.length < v ∧ (divisors (u ++ u ++ [true]) v).length = 0 then [v] else []) ↔
        v < 2 * u.length + 1 ∧ u.length < v ∧ v.Prime := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton, hlen]
    constructor
    · rintro ⟨_, h₁, ⟨h₂, h₃⟩, rfl⟩
      exact ⟨h₁, h₂, (hd h₁ (by omega)).mp h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨v, h₁, ⟨h₂, (hd h₁ (by omega)).mpr h₃⟩, rfl⟩
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul u.length (by omega)
  obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem ((hmem p).mpr ⟨by omega, h₁, hp⟩))
  have hv := (hmem v).mp (by rw [hl]; exact List.mem_cons_self)
  rw [ranks, hl, List.headD_cons]
  exact ⟨hv.2.2, hv.2.1⟩

private theorem flatMap_replicate {α β : Type} (n : ℕ) (b : β) (l : List α) :
    (l.flatMap fun _ => List.replicate n b) = List.replicate (n * l.length) b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, ← List.replicate_add, List.length_cons]
    congr 1
    ring

-- The number of foundations in unary.
private def pad (V : List ℕ) (Q : List (ℕ × ℕ)) : List Bool :=
  (V.flatMap fun _ => List.replicate 930 true) ++ (Q.flatMap fun _ => List.replicate 62 true) ++
    List.replicate 7 true

private theorem length_pad (V : List ℕ) (Q : List (ℕ × ℕ)) :
    (pad V Q).length = 930 * V.length + 62 * Q.length + 7 := by
  rw [pad, flatMap_replicate, flatMap_replicate]
  simp

-- The instance for a list `V` of positions and a list `Q` of pairs.
private def deal (V : List ℕ) (Q : List (ℕ × ℕ)) : CalculationSolitaireInstance :=
  (ranks (pad V Q), pos (ranks (pad V Q)) (pad V Q).length (start V.length Q))

private theorem deal_correct {es : List (ℕ × ℕ)} (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    WellFormed (deal (ends es) (pairs es)) ∧
      (CalculationSolitaireFeasible (deal (ends es) (pairs es)) ↔
        ∃ c, Cslib.Complexity.Karp.ColProper c es) := by
  have hl := length_pad (ends es) (pairs es)
  obtain ⟨hp, hk⟩ := ranks_spec (u := pad (ends es) (pairs es)) (by omega)
  have hS := small_start (s := (pad (ends es) (pairs es)).length) (hl ▸ hk)
  have hg := pairs_good hne
  exact ⟨wellFormed_pos hp (by omega) hk hS (balanced_start hl.ge hg),
    (feasible_iff hS).trans ((winnable_iff hl.ge hg).trans choice_iff_colProper)⟩

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (pair fst snd natAdd natMul natDiv natSub const singleton append listMap listFlatMap)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyIf {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : PolyRaw fun a => decide (p a)) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by simp

private theorem polyAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∧ q a) :=
  (PolyRaw.boolOp and hp hq).congr fun a => by simp

private theorem polyOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∨ q a) :=
  (PolyRaw.boolOp or hp hq).congr fun a => by simp

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (pair hf hg).comp PolyRaw.natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (pair hf hg).comp PolyRaw.natLt

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (pair hf hg).comp BinaryNatArith.natMod_raw

private theorem polyHeadD {f : α → List β} (hf : PolyRaw f) (d : β) :
    PolyRaw fun a => (f a).headD d := by
  refine hf.comp (g := fun l : List β => l.headD d) ⟨fun s => if s.isEmpty then bitEncode d else
    firstFrame s, polyIte polyIsEmpty
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _) polyFirstFrame, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x l =>
    have hne : (delimit (bitEncode x) ++ bitEncode l).isEmpty = false := by
      cases bitEncode x <;> rfl
    simp only [PolyRaw.encode_cons, hne, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit,
      List.headD_cons]

private theorem polyBase {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => base (f a) :=
  natAdd (natMul (const 31) hf) (const 1)

private theorem polyMissing {P m d : α → ℕ} (hP : PolyRaw P) (hm : PolyRaw m) (hd : PolyRaw d) :
    PolyRaw fun a => missing (P a) (m a) (d a) := by
  have h (c r : ℕ) {t : α → ℕ} (ht : PolyRaw t) :
      PolyRaw fun a => decide (d a % c = r ∧ d a / c < t a) :=
    polyAnd (p := fun a => d a % c = r) (q := fun a => d a / c < t a)
      (polyEq (polyMod hd (const c)) (const r)) (polyLt (natDiv hd (const c)) ht)
  exact polyIf (h 31 1 hm) (const 3) (polyIf (h 62 2 hm) (const 2) (polyIf (h 186 6 hP) (const 6)
    (polyIf (h 310 10 hP) (const 4) (polyIf (h 465 15 hP) (const 3) (const 0)))))

private theorem polyOwn : PolyRaw own := by
  have hr (r : ℕ) : PolyRaw fun a : ℕ => decide (a % 3 = r) :=
    polyEq (polyMod PolyRaw.id (const 3)) (const r)
  have hf : PolyRaw coef := polyIf (hr 0) (const 6) (polyIf (hr 1) (const 10) (const 15))
  have hs : PolyRaw stepOf := natMul hf (polyBase (natDiv PolyRaw.id (const 3)))
  have hc : PolyRaw missOf := natAdd (natDiv (const 30) hf) (const 1)
  refine listMap (h := fun a => List.range (missOf a - 2))
    (f := fun a u => stepOf a * (missOf a - 2 - u)) ?_ ?_
  · refine PolyRaw.range (natSub hc (const 2)) (Polynomial.C 4) fun a => ?_
    rw [Polynomial.eval_C]
    have := coef_cases a
    omega
  · exact natMul (fst.comp hs) (natSub (natSub (fst.comp hc) (const 2)) snd)

private theorem polyTokens : PolyRaw fun z : List (ℕ × ℕ) × ℕ => tokens z.1 z.2 := by
  have h₁ : PolyRaw fun y : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => y.1.2 := fst.comp snd
  have h₂ : PolyRaw fun y : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => y.2.1.1 :=
    (snd.comp fst).comp fst
  have h₃ : PolyRaw fun y : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => y.2.1.2 :=
    (snd.comp fst).comp snd
  have h₄ : PolyRaw fun y : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => y.2.2 := snd.comp snd
  refine (listFlatMap (h := fun z : List (ℕ × ℕ) × ℕ => z.1.zipIdx)
    (f := fun z x => if x.1.1 = z.2 ∨ x.1.2 = z.2 then [2 * base x.2] else [])
    (fst.comp PolyRaw.zipIdx) (polyIf
      (p := fun y : (List (ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => y.2.1.1 = y.1.2 ∨ y.2.1.2 = y.1.2)
      (polyOr (polyEq h₂ h₁) (polyEq h₃ h₁)) (singleton (natMul (const 2) (polyBase h₄)))
      PolyRaw.nil)).congr fun z => ?_
  rw [tokens]
  induction z.1.zipIdx with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : x.1.1 = z.2 ∨ x.1.2 = z.2 <;> simp [h]

private theorem polyPile :
    PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ => pile z.1.1.length z.1.2 z.2 := by
  have hV : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ => z.1.1 := fst.comp fst
  have hQ : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ => z.1.2 := fst.comp snd
  have hj : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ => z.2 := snd
  have hf {γ : Type} [BitstringEncoding γ] : PolyRaw fun y : γ × ℕ => 30 * base y.2 :=
    natMul (const 30) (polyBase snd)
  have h₀ : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range z.1.1.length).flatMap fun p => [30 * base p, 30 * base p] :=
    listFlatMap (f := fun _ p => [30 * base p, 30 * base p]) (hV.comp PolyRaw.rangeLength)
      (PolyRaw.cons hf (singleton hf))
  have h₁ : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range z.1.2.length).map base ++ (List.range z.1.1.length).map fun p => 30 * base p :=
    append (listMap (f := fun _ p => base p) (hQ.comp PolyRaw.rangeLength) (polyBase snd))
      (listMap (f := fun _ p => 30 * base p) (hV.comp PolyRaw.rangeLength) hf)
  have h₂ : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ =>
      List.replicate (3 * z.1.1.length + 2 * z.1.2.length) 0 :=
    (append (listFlatMap (f := fun _ _ => List.replicate 3 0) hV (const _))
      (listFlatMap (f := fun _ _ => List.replicate 2 0) hQ (const _))).congr fun z => by
        rw [flatMap_replicate, flatMap_replicate, ← List.replicate_add]
  have h₃ : PolyRaw fun z : (List ℕ × List (ℕ × ℕ)) × ℕ =>
      own (z.2 - 3) ++ tokens z.1.2 (z.2 - 3) :=
    append ((natSub hj (const 3)).comp polyOwn) ((pair hQ (natSub hj (const 3))).comp polyTokens)
  exact polyIf (polyEq hj (const 0)) h₀ (polyIf (polyEq hj (const 1)) h₁
    (polyIf (polyEq hj (const 2)) h₂ (polyIf (polyLt hj
      (natAdd (natMul (const 3) (hV.comp PolyRaw.length)) (const 3))) h₃ PolyRaw.nil)))

private theorem polyRanks : PolyRaw ranks := by
  have hw : PolyRaw fun u : List Bool => u ++ u ++ [true] :=
    append (append PolyRaw.id PolyRaw.id) (const _)
  have hd : PolyRaw fun z : List Bool × ℕ => divisors z.1 z.2 := by
    have h₁ : PolyRaw fun y : (List Bool × ℕ) × ℕ => y.2 := snd
    have h₂ : PolyRaw fun y : (List Bool × ℕ) × ℕ => y.1.2 := fst.comp snd
    refine listFlatMap (h := fun z : List Bool × ℕ => List.range z.1.length)
      (f := fun z d => if 2 ≤ d ∧ d < z.2 ∧ z.2 % d = 0 then [d] else [])
      (fst.comp PolyRaw.rangeLength) (polyIf
        (p := fun y : (List Bool × ℕ) × ℕ => 2 ≤ y.2 ∧ y.2 < y.1.2 ∧ y.1.2 % y.2 = 0)
        (polyAnd (p := fun y : (List Bool × ℕ) × ℕ => 2 ≤ y.2) ((polyLt (const 1) h₁).congr
          fun y => rfl) (polyAnd (polyLt h₁ h₂) (polyEq (polyMod h₂ h₁) (const 0))))
        (singleton h₁) PolyRaw.nil)
  have h₁ : PolyRaw fun y : List Bool × ℕ => y.2 := snd
  have h₂ : PolyRaw fun y : List Bool × ℕ => y.1.length := fst.comp PolyRaw.length
  have h₃ : PolyRaw fun y : List Bool × ℕ => (divisors (y.1 ++ y.1 ++ [true]) y.2).length :=
    ((pair (fst.comp hw) snd).comp hd).comp PolyRaw.length
  exact polyHeadD (listFlatMap (h := fun u : List Bool => List.range (u ++ u ++ [true]).length)
    (f := fun u v => if u.length < v ∧ (divisors (u ++ u ++ [true]) v).length = 0 then [v] else [])
    (hw.comp PolyRaw.rangeLength) (polyIf
      (p := fun y : List Bool × ℕ =>
        y.1.length < y.2 ∧ (divisors (y.1 ++ y.1 ++ [true]) y.2).length = 0)
      (polyAnd (polyLt h₂ h₁) (polyEq h₃ (const 0))) (singleton h₁) PolyRaw.nil)) 0

private theorem polyDeal : PolyRaw fun x : List ℕ × List (ℕ × ℕ) => deal x.1 x.2 := by
  have hu : PolyRaw fun x : List ℕ × List (ℕ × ℕ) => pad x.1 x.2 :=
    append (append (listFlatMap (f := fun _ _ => List.replicate 930 true) fst (const _))
      (listFlatMap (f := fun _ _ => List.replicate 62 true) snd (const _))) (const _)
  let D := (List ℕ × List (ℕ × ℕ)) × List Bool × ℕ
  have hF : PolyRaw fun y : D => (List.range y.2.1.length).map fun i =>
      y.2.2 - missing y.1.1.length y.1.2.length (i + 1) := by
    refine listMap (h := fun y : D => List.range y.2.1.length)
      (f := fun y i => y.2.2 - missing y.1.1.length y.1.2.length (i + 1))
      ((snd.comp fst).comp PolyRaw.rangeLength) ?_
    have h : PolyRaw fun p : D × ℕ => p.1.1 := fst.comp fst
    exact natSub (fst.comp (snd.comp snd)) (polyMissing ((h.comp fst).comp PolyRaw.length)
      ((h.comp snd).comp PolyRaw.length) (natAdd snd (const 1)))
  have hT : PolyRaw fun y : D => (List.range y.2.1.length).map fun j =>
      (pile y.1.1.length y.1.2 j).map (y.2.2 - ·) := by
    refine listMap (h := fun y : D => List.range y.2.1.length)
      (f := fun y j => (pile y.1.1.length y.1.2 j).map (y.2.2 - ·))
      ((snd.comp fst).comp PolyRaw.rangeLength) ?_
    refine listMap (h := fun p : D × ℕ => pile p.1.1.1.length p.1.1.2 p.2)
      (f := fun p v => p.1.2.2 - v) ((pair (fst.comp fst) snd).comp polyPile) ?_
    exact natSub (fst.comp (fst.comp (snd.comp snd))) snd
  have hy : PolyRaw fun x : List ℕ × List (ℕ × ℕ) => ((x, pad x.1 x.2, ranks (pad x.1 x.2)) : D) :=
    pair PolyRaw.id (pair hu (hu.comp polyRanks))
  exact pair (hu.comp polyRanks) (pair (hy.comp hF) (pair (hy.comp hT) PolyRaw.nil))

private theorem polyEnds : PolyRaw ends :=
  listFlatMap (h := fun es : List (ℕ × ℕ) => es) (f := fun _ e => [e.1, e.2]) PolyRaw.id
    (PolyRaw.cons (snd.comp fst) (singleton (snd.comp snd)))

private theorem polyRep : PolyRaw fun z : List (ℕ × ℕ) × ℕ => rep z.1 z.2 :=
  polyHeadD (listFlatMap (h := fun z : List (ℕ × ℕ) × ℕ => (ends z.1).zipIdx)
    (f := fun z x => if x.1 = z.2 then [x.2] else []) ((fst.comp polyEnds).comp PolyRaw.zipIdx)
    (polyIf (p := fun y : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => y.2.1 = y.1.2)
      (polyEq (snd.comp fst) (fst.comp snd)) (singleton (snd.comp snd)) PolyRaw.nil)) 0

private theorem polyPairs : PolyRaw pairs := by
  refine listFlatMap (h := fun es : List (ℕ × ℕ) => es) (f := fun es e => (List.range 3).map
    fun c => (3 * rep es e.1 + c, 3 * rep es e.2 + c)) PolyRaw.id ?_
  refine listMap (h := fun _ : List (ℕ × ℕ) × (ℕ × ℕ) => List.range 3)
    (f := fun p c => (3 * rep p.1 p.2.1 + c, 3 * rep p.1 p.2.2 + c)) (const _) ?_
  have h {f : ℕ × ℕ → ℕ} (hf : PolyRaw f) :
      PolyRaw fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × ℕ => 3 * rep q.1.1 (f q.1.2) + q.2 :=
    natAdd (natMul (const 3) ((pair (fst.comp fst) (fst.comp (snd.comp hf))).comp polyRep)) snd
  exact pair (h fst) (h snd)

end Poly

/-! ### The reduction -/

open Cslib.Complexity.PolynomialEncoding GraphColoring GraphColoring.Hardness
open GraphColoring.Transducer Cslib.Complexity.Karp

private def fromGraph (g : GraphColoringInstance) : CalculationSolitaireInstance :=
  deal (ends g.2.1) (pairs g.2.1)

private theorem polyFromGraph : PolyRaw fromGraph := by
  have h : PolyRaw fun g : GraphColoringInstance => g.2.1 := PolyRaw.snd.comp PolyRaw.fst
  exact (PolyRaw.pair (h.comp polyEnds) (h.comp polyPairs)).comp polyDeal

private theorem fromGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    calculationSolitaireDec (BitstringEncoding.bitEncode (fromGraph (n, es, 3))) =
      graphColoringDec (BitstringEncoding.bitEncode ((n, es, 3) : GraphColoringInstance)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  obtain ⟨h₁, h₂⟩ := deal_correct fun e he => (hb e he).2.2
  rw [Bool.eq_iff_iff]
  simp only [calculationSolitaireDec, graphColoringDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  change _ ↔ (edgeGraph n es).Colorable 3
  rw [colorable_iff_exists_colProper hb, ← h₂]
  exact ⟨fun h => h.2, fun h => ⟨h₁, h⟩⟩

/-- **SAT reduces to GENERALIZED CALCULATION SOLITAIRE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Iwamoto and Ide (2023), Theorem 1. -/
public theorem satDec_polyManyOneRed_calculationSolitaire :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec calculationSolitaireDec := by
  obtain ⟨F, hF, henc⟩ := polyFromGraph
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, ← graphColoringDec_target hb]
  exact (fromGraph_correct hw).symm

end MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire
