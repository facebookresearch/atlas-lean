/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Stopping at seams on a layered ray

The port at bond `z` consists of the sites `z - 1` and `z` that belong to the ray. Relative
coordinates are signed, but sites are natural numbers, so the left side of port zero cannot
occur. At tile width `L` the adjacent ports are first met at offsets `-L` and `L - 1`.
We stop **on arrival**, not after applying the next letter. Thus a record is independent of
both of the seams at which it could stop.
-/

@[expose] public section

namespace FragmentedRay
open Finset

/-- A site of the ray with one of five layers. -/
abbrev Point := ℕ × Fin 5

/-- The signed offset from a bond and the unchanged layer. -/
def relative (z : ℤ) (p : Point) : ℤ × Fin 5 := (p.1 - z, p.2)

/-- The first `t ≥ i` with `t ≥ n` or a site outside `(a,b)` relative to `z`. At the
stopping time the next letter is not read. -/
noncomputable def stop (p : ℕ → Point) (z a b : ℤ) (i n : ℕ) : ℕ :=
  Nat.find (show ∃ t, i ≤ t ∧ (n ≤ t ∨ (p t).1 - z ≤ a ∨ b ≤ (p t).1 - z) from
    ⟨max i n, le_max_left .., Or.inl (le_max_right ..)⟩)

variable {p q : ℕ → Point} {z w a b : ℤ} {i n : ℕ}

/-- Starting by time `n`, the stopping time lies between the start and `n`. It reaches `n`
or exits the open interval, and every earlier site from the start is strictly inside. -/
theorem stop_spec (p : ℕ → Point) (z a b : ℤ) (hi : i ≤ n) :
    let t := stop p z a b i n
    i ≤ t ∧ t ≤ n ∧ (t = n ∨ (p t).1 - z ≤ a ∨ b ≤ (p t).1 - z) ∧
      ∀ u, i ≤ u → u < t → a < (p u).1 - z ∧ (p u).1 - z < b := by
  unfold stop
  generalize_proofs h
  have h₁ := Nat.find_spec h
  have h₂ : Nat.find h ≤ n := Nat.find_min' h ⟨hi, Or.inl le_rfl⟩
  refine ⟨h₁.1, h₂, h₁.2.imp_left (le_antisymm h₂), ?_⟩
  intro u hu hut
  have hn := Nat.find_min h hut
  exact ⟨lt_of_not_ge fun e => hn ⟨hu, .inr (.inl e)⟩,
    lt_of_not_ge fun e => hn ⟨hu, .inr (.inr e)⟩⟩

/-- Two paths starting at the same relative state at `i ≤ n` have the same stopping time
and final relative state if equal relative states have equal successors inside the open
window from time `i` up to but not including `n`. -/
theorem stop_congr (hi : i ≤ n) (start : relative z (p i) = relative w (q i))
    (step : ∀ t, i ≤ t → t < n → a < (p t).1 - z → (p t).1 - z < b →
      relative z (p t) = relative w (q t) →
      relative z (p (t + 1)) = relative w (q (t + 1))) :
    let s := stop p z a b i n
    let t := stop q w a b i n
    s = t ∧ relative z (p s) = relative w (q t) := by
  let s := stop p z a b i n
  let t := stop q w a b i n
  obtain ⟨hsi, hsn, hs, before⟩ := stop_spec p z a b hi
  obtain ⟨hti, htn, ht, prior⟩ := stop_spec q w a b hi
  have same (u : ℕ) (h : i ≤ u) (hu : u ≤ s) : relative z (p u) = relative w (q u) := by
    induction u, h using Nat.le_induction with
    | base => exact start
    | succ u h ih =>
      have h' : u < stop p z a b i n := hu
      obtain ⟨l, r⟩ := before u h h'
      exact step u h (lt_of_lt_of_le h' hsn) l r (ih (Nat.le_of_succ_le hu))
  have eq : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · have := prior s hsi h
      have he : (p s).1 - z = (q s).1 - w := congrArg Prod.fst (same s hsi le_rfl)
      change s = n ∨ (p s).1 - z ≤ a ∨ b ≤ (p s).1 - z at hs
      change t ≤ n at htn
      omega
    · exact h
    · have := before t hti h
      have he : (p t).1 - z = (q t).1 - w := congrArg Prod.fst (same t hti h.le)
      change t = n ∨ (q t).1 - w ≤ a ∨ b ≤ (q t).1 - w at ht
      change s ≤ n at hsn
      omega
  change s = t ∧ relative z (p s) = relative w (q t)
  exact ⟨eq, eq ▸ same s hsi le_rfl⟩

/-- For a path starting inside the closed window at `i ≤ n` and moving at most one site
per step, the stopped site is in the closed window. It is an endpoint unless the stop is at `n`. -/
theorem stop_bounds (hi : i ≤ n) (start : a ≤ (p i).1 - z ∧ (p i).1 - z ≤ b)
    (speed : ∀ t, (p (t + 1)).1 ≤ (p t).1 + 1 ∧ (p t).1 ≤ (p (t + 1)).1 + 1) :
    let t := stop p z a b i n
    a ≤ (p t).1 - z ∧ (p t).1 - z ≤ b ∧
      ((p t).1 - z = a ∨ (p t).1 - z = b ∨ t = n) := by
  obtain ⟨hi', _, hstop, before⟩ := stop_spec p z a b hi
  generalize stop p z a b i n = t at *
  have h : a ≤ (p t).1 - z ∧ (p t).1 - z ≤ b := by
    rcases hi'.eq_or_lt with h | h
    · rwa [← h]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have := before u (by omega) (by omega)
    have := speed u
    rw [← Nat.add_one]
    omega
  exact ⟨h.1, h.2, by omega⟩

/-- A strict directed traversal has `s < t`, `x s = a`, `x t = b`, and every intermediate
position strictly between `a` and `b`. -/
def Crosses (x : ℕ → ℤ) (a b : ℤ) (s t : ℕ) : Prop :=
  s < t ∧ x s = a ∧ x t = b ∧ ∀ u, s < u → u < t → a < x u ∧ x u < b

/-- A path advancing by at most one per step from at most `a` to at least `b > a`
contains a strict traversal of `[a,b]`. -/
theorem cut {x : ℕ → ℤ} (hin : i ≤ n) (hab : a < b) (left : x i ≤ a) (right : b ≤ x n)
    (step : ∀ t, i ≤ t → t < n → x (t + 1) ≤ x t + 1) :
    ∃ s t, i ≤ s ∧ t ≤ n ∧ Crosses x a b s t := by
  let A := (Icc i n).filter (fun t => b ≤ x t)
  have hA : A.Nonempty := ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hin, le_rfl⟩, right⟩⟩
  let t := A.min' hA
  obtain ⟨ht, hx⟩ := mem_filter.mp (show t ∈ A from A.min'_mem hA)
  obtain ⟨hi, hn⟩ := mem_Icc.mp ht
  have lt : i < t := hi.lt_of_ne fun e => by rw [e] at left; omega
  have before (u) (a₁ : i ≤ u) (a₂ : u < t) : x u < b := by
    by_contra! hp
    exact a₂.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨a₁, by omega⟩, hp⟩))
  have xt : x t = b := by
    have hp := step (t - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hp
    have := before (t - 1) (by omega) (by omega)
    omega
  let B := (Icc i t).filter (fun u => x u ≤ a)
  have hB : B.Nonempty := ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hi⟩, left⟩⟩
  let s := B.max' hB
  obtain ⟨hs, xs⟩ := mem_filter.mp (show s ∈ B from B.max'_mem hB)
  obtain ⟨ls, us⟩ := mem_Icc.mp hs
  have lt' : s < t := us.lt_of_ne fun e => by rw [e] at xs; omega
  have after (u) (a₁ : s < u) (a₂ : u ≤ t) : a < x u := by
    by_contra! hp
    exact a₁.not_ge (le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, a₂⟩, hp⟩))
  have xe := step s ls (by omega)
  have := after (s + 1) (by omega) (by omega)
  exact ⟨s, t, ls, hn, lt', by omega, xt, fun u l r => ⟨after u l r.le, before u (by omega) r⟩⟩

/-- Distance into the tile when leaving the port at `z`, measured from its left side
when going left, and from its right side otherwise. -/
def along (left : Bool) (z : ℤ) (x : ℕ) : ℤ :=
  if left then z - 1 - x else x - z

/-- Let `L > 1`. Start on either existing side of port `z` at `i ≤ n`, moving at most one
site per step. If the path stops at distance `L - 1` in the specified direction, a strict
traversal in that direction ends there, including when the stop is at `n`. -/
theorem stop_crosses {L : ℤ} (hL : 1 < L) (hi : i ≤ n)
    (start : (p i).1 - z = 0 ∨ (p i).1 - z = -1)
    (speed : ∀ t, (p (t + 1)).1 ≤ (p t).1 + 1 ∧ (p t).1 ≤ (p (t + 1)).1 + 1)
    (left : Bool) (hit : along left z (p (stop p z (-L) (L - 1) i n)).1 = L - 1) :
    ∃ s, i ≤ s ∧ Crosses (fun u => along left z (p u).1) 0 (L - 1) s
      (stop p z (-L) (L - 1) i n) := by
  obtain ⟨hi', _, _, before⟩ := stop_spec p z (-L) (L - 1) hi
  have init : along left z (p i).1 ≤ 0 := by unfold along; split <;> omega
  have step (t : ℕ) : along left z (p (t + 1)).1 ≤ along left z (p t).1 + 1 := by
    have := speed t
    unfold along
    split <;> omega
  obtain ⟨s, t, hs, ht, h⟩ := cut (x := fun u => along left z (p u).1) hi'
    (by omega : 0 < L - 1) init hit.ge (fun u _ _ => step u)
  rcases ht.eq_or_lt with e | e
  · exact ⟨s, hs, e ▸ h⟩
  have := before t (hs.trans h.1.le) e
  have he : along left z (p t).1 = L - 1 := h.2.2.1
  unfold along at he
  split at he <;> omega

/-- Two consecutive-visit intervals for the same boundary predicate and with a common
strictly interior time have identical endpoints. -/
theorem visits_unique {bound : ℕ → Prop} {s t x y k : ℕ}
    (a : s < k) (b : k < t) (c : x < k) (d : k < y)
    (hs : bound s) (ht : bound t) (hx : bound x) (hy : bound y)
    (u : ∀ i, s < i → i < t → ¬bound i) (v : ∀ i, x < i → i < y → ¬bound i) :
    s = x ∧ t = y := by
  constructor
  · rcases lt_trichotomy s x with h | h | h
    · exact (u x h (by omega) hx).elim
    · exact h
    · exact (v s h (by omega) hs).elim
  · rcases lt_trichotomy t y with h | h | h
    · exact (v t (by omega) h ht).elim
    · exact h
    · exact (u y (by omega) h hy).elim

/-- Three side bits with third equal to the xor of the first two retain this relation
on toggling by `u`, `v` and `u ^^ v`, respectively. -/
theorem xor_step {x y z : Bool} (h : (x ^^ y) = z) (u v : Bool) :
    ((x ^^ u) ^^ (y ^^ v)) = (z ^^ (u ^^ v)) := by
  subst z
  rw [Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc u, Bool.xor_comm u y,
    Bool.xor_assoc]

/-- If each of three sets of successful starts contains at least `n` starts in a common
finite set, and no start succeeds in all three, then three times `n` is at most twice the
size of the common set. -/
theorem three_seams {α : Type*} {base b c d : Finset α} (hb : b ⊆ base) (hc : c ⊆ base)
    (hd : d ⊆ base) (h : ∀ i ∈ b, i ∈ c → i ∉ d)
    (h₁ : n ≤ b.card) (h₂ : n ≤ c.card) (h₃ : n ≤ d.card) : 3 * n ≤ 2 * base.card := by
  classical
  have one (t : Finset α) (he : t ⊆ base) : (∑ i ∈ base, if i ∈ t then 1 else 0) = t.card := by
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr he]
  have key : (∑ i ∈ base, ((if i ∈ b then (1 : ℕ) else 0) + (if i ∈ c then 1 else 0) +
      (if i ∈ d then 1 else 0))) ≤ ∑ _i ∈ base, (2 : ℕ) := by
    apply sum_le_sum
    intro i _
    specialize h i
    split_ifs <;> first | decide | solve_by_elim
  rw [sum_add_distrib, sum_add_distrib, one b hb, one c hc, one d hd, sum_const,
    nsmul_eq_mul, Nat.cast_id] at key
  omega

end FragmentedRay
