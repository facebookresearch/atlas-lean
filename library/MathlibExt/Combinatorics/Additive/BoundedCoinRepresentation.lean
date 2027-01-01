/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.PiLex
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Representations by coins with few large multiplicities

Let `a 0, …, a n` be positive integers. If `t = ∑ a i * x i` for some natural `x`, then `t` also has
such a representation `y` with `∏_{i ≥ 1} (y i + 1) ≤ a 0`. Among the representations, the vectors
`(y 1, …, y n)` in a box of size `> a 0` contain two with equal sum modulo `a 0`, and the difference
can be moved to the `a 0` coin.

## Main results

* `Nat.exists_sum_mul_eq_prod_succ_le`
-/

@[expose] public section

open Finset

namespace Nat

/-- If `0 < a i` for all `i` and `∑ i, a i * x i = t`, there is `y` with `∑ i, a i * y i = t` and
`∏ i : Fin n, (y i.succ + 1) ≤ a 0`. -/
theorem exists_sum_mul_eq_prod_succ_le {n : ℕ} (a : Fin (n + 1) → ℕ) (t : ℕ)
    (ha0 : 0 < a 0)
    (hpos : ∀ i, 0 < a i)
    (x : Fin (n + 1) → ℕ)
    (hx : ∑ i, a i * x i = t) :
    ∃ y : Fin (n + 1) → ℕ,
      (∑ i, a i * y i = t) ∧
      (∏ i : Fin n, (y (Fin.succ i) + 1) ≤ a 0) := by
  classical
  have bound_of_sol : ∀ y : Fin (n+1) → ℕ, (∑ i, a i * y i = t) → ∀ i, y i ≤ t := by
    intro y hy i
    have h2 : a i * y i ≤ ∑ j, a j * y j :=
      single_le_sum (f := fun j => a j * y j) (fun j _ => Nat.zero_le _) (mem_univ i)
    have h3 : y i ≤ a i * y i := Nat.le_mul_of_pos_left _ (hpos i)
    omega
  let sols := (Fintype.piFinset (fun _ : Fin (n+1) => range (t + 1))).filter
    (fun y => ∑ i, a i * y i = t)
  have mem_sols_iff : ∀ y, y ∈ sols ↔ (∑ i, a i * y i = t) := by
    intro y; simp only [sols, mem_filter, Fintype.mem_piFinset, mem_range]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => Nat.lt_succ_of_le (bound_of_sol y h i), h⟩⟩
  have hx_in : x ∈ sols := (mem_sols_iff x).mpr hx
  obtain ⟨y, hy_in, hy_max⟩ := exists_max_image sols
    (fun g => (toLex g : Lex (Fin (n+1) → ℕ))) ⟨x, hx_in⟩
  have hy_eq : ∑ i, a i * y i = t := (mem_sols_iff y).mp hy_in
  refine ⟨y, hy_eq, ?_⟩
  by_contra hprod
  push Not at hprod
  have hcard : (range (a 0)).card <
      (Fintype.piFinset (fun i : Fin n => range (y (Fin.succ i) + 1))).card := by
    simp only [card_range, Fintype.card_piFinset]; exact hprod
  let weight (z : Fin n → ℕ) := ∑ i, a i.succ * z i
  obtain ⟨p, hp, q, hq, hpq, hmod⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun z _ => mem_range.mpr (Nat.mod_lt (weight z) ha0))
  simp only [Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] at hp hq
  -- Replacing r by s buys more copies of coin zero, or improves the tail in a tie.
  have improve (r s : Fin n → ℕ) (hr : ∀ i, r i ≤ y i.succ)
      (hres : weight s ≡ weight r [MOD a 0]) (hle : weight s ≤ weight r)
      (htie : weight s = weight r → toLex r < toLex s) : False := by
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hres
    let w : Fin (n + 1) → ℕ := Fin.cons (y 0 + m) (fun i => y i.succ - r i + s i)
    have hw : ∑ i, a i * w i = t := by
      have hsum : weight (fun i => y i.succ - r i + s i) + weight r =
          weight (fun i => y i.succ) + weight s := by
        unfold weight
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_right_comm, Nat.sub_add_cancel (hr i)]
      rw [Fin.sum_univ_succ] at hy_eq ⊢
      simp only [w, Fin.cons_zero, Fin.cons_succ]
      rw [Nat.mul_add]
      dsimp only [weight] at hsum hm
      omega
    apply not_lt_of_ge (hy_max w ((mem_sols_iff w).mpr hw))
    change Pi.Lex (· < ·) (· < ·) y w
    rcases m.eq_zero_or_pos with rfl | hmpos
    · obtain ⟨j, hprev, hj⟩ : Pi.Lex (· < ·) (· < ·) r s := htie (by simpa using hm.symm)
      refine ⟨j.succ, ?_, ?_⟩
      · intro i hi
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          have hi' := hprev i (Fin.succ_lt_succ_iff.mp hi)
          simp only [w, Fin.cons_succ, ← hi', Nat.sub_add_cancel (hr i)]
      · simpa only [w, Fin.cons_succ, Nat.sub_add_cancel (hr j)] using
          Nat.add_lt_add_left hj (y j.succ - r j)
    · exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), Nat.lt_add_of_pos_right hmpos⟩
  rcases lt_trichotomy (weight p) (weight q) with h | h | h
  · exact improve q p hq hmod h.le (fun he => (h.ne he).elim)
  · rcases lt_or_gt_of_ne (toLex.injective.ne hpq) with hlex | hlex
    · exact improve p q hp hmod.symm h.ge (fun _ => hlex)
    · exact improve q p hq hmod h.le (fun _ => hlex)
  · exact improve p q hp hmod.symm h.le (fun he => (h.ne he).elim)

end Nat
