/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith

/-!
# Lists fixed by a nontrivial rotation

A nonempty list is fixed by a rotation by `d` with `0 < d < l.length` if and only if it is a
concatenation of `k ≥ 2` copies of a nonempty block. For the forward direction, `l` is fixed by
rotation by `g = gcd d l.length`, so `l` is `g`-periodic and equals `l.length / g` copies of
`l.take g`.

## Main results

* `List.exists_rotate_eq_self_iff_eq_flatten_replicate`: the characterisation.
-/

@[expose] public section

namespace List

private lemma getElem_flatten_replicate {α : Type*} (x : List α) (k : Nat)
    (hx : 0 < x.length) (i : Nat) (hi : i < (List.replicate k x).flatten.length) :
    (List.replicate k x).flatten[i] = x[i % x.length]'(Nat.mod_lt i hx) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ n ih =>
    simp only [replicate_succ, flatten_cons, length_append, length_flatten, map_replicate,
      sum_replicate, smul_eq_mul] at hi ⊢
    by_cases hix : i < x.length
    · rw [List.getElem_append_left hix]
      congr 1; exact (Nat.mod_eq_of_lt hix).symm
    · have hix' : x.length ≤ i := by omega
      rw [List.getElem_append_right (by omega)]
      have hlen : (List.replicate n x).flatten.length = n * x.length := by
        simp [List.length_flatten, List.map_replicate]
      have hi' : i - x.length < (List.replicate n x).flatten.length := by
        rw [hlen]; omega
      rw [ih (i - x.length) hi']
      congr 1
      have := Nat.mod_eq_sub_mod hix'
      omega

/-- A nonempty list is fixed by a rotation by some `d` with `0 < d < l.length` if and only if it is
the concatenation of `k ≥ 2` copies of a nonempty list `x`. -/
theorem exists_rotate_eq_self_iff_eq_flatten_replicate {α : Type*} (l : List α)
    (hl : 0 < l.length) :
    (∃ d : ℕ, 0 < d ∧ d < l.length ∧ l.rotate d = l) ↔
      ∃ (x : List α) (k : ℕ), 0 < x.length ∧ 2 ≤ k ∧ l = (List.replicate k x).flatten := by
  constructor
  · rintro ⟨d, hd_pos, hd_lt, hrot⟩
    set g := Nat.gcd d l.length with hg_def
    have hiter (n : ℕ) : (fun z : List α ↦ z.rotate 1)^[n] l = l.rotate n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, List.rotate_rotate]
    have hper : Function.IsPeriodicPt (fun z : List α ↦ z.rotate 1) g l :=
      .gcd ((hiter d).trans hrot) ((hiter _).trans (List.rotate_length l))
    have hg_pos : 0 < g :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (by omega))
    have hg_dvd : g ∣ l.length := Nat.gcd_dvd_right d l.length
    have hg_le : g ≤ l.length := Nat.le_of_dvd hl hg_dvd
    have hg_lt : g < l.length := by
      calc g ≤ d := Nat.gcd_le_left l.length (by omega)
        _ < l.length := hd_lt
    set k := l.length / g
    set x := l.take g
    have hx_len : x.length = g := by
      simp [x, List.length_take, Nat.min_eq_left hg_le]
    have hk_ge : 2 ≤ k := by
      have hkg : k * g = l.length := Nat.div_mul_cancel hg_dvd
      nlinarith
    refine ⟨x, k, by rw [hx_len]; exact hg_pos, hk_ge, ?_⟩
    apply List.ext_getElem
    · simp only [k, x, List.length_flatten, List.map_replicate, List.length_take,
        Nat.min_eq_left hg_le, List.sum_replicate]
      rw [smul_eq_mul, Nat.div_mul_cancel hg_dvd]
    · intro i hi1 hi2
      have hflen : (List.replicate k x).flatten.length = l.length := by
        simp only [k, x, List.length_flatten, List.map_replicate, List.length_take,
          Nat.min_eq_left hg_le, List.sum_replicate]
        rw [smul_eq_mul, Nat.div_mul_cancel hg_dvd]
      have hi2' : i < (List.replicate k x).flatten.length := by omega
      rw [getElem_flatten_replicate x k (by rw [hx_len]; exact hg_pos) i hi2']
      have him : i % g < l.length := (Nat.mod_lt i hg_pos).trans_le hg_le
      have hmod := congrArg List.head? (hper.iterate_mod_apply i)
      rw [hiter, hiter, List.head?_rotate him, List.head?_rotate hi1, List.getElem?_eq_getElem him,
        List.getElem?_eq_getElem hi1, Option.some_inj] at hmod
      simp only [x, hx_len, List.getElem_take]
      exact hmod.symm
  · rintro ⟨x, k, hx, hk, heq⟩
    refine ⟨x.length, hx, ?_, ?_⟩
    · subst heq
      simp only [length_flatten, map_replicate, sum_replicate, smul_eq_mul]
      nlinarith
    · subst heq
      have hk1 : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk1, List.replicate_add, List.flatten_append, List.replicate_one,
          List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp only [drop_left', take_left']
      conv_rhs => rw [show k = (k - 1) + 1 from by omega, List.replicate_add, List.flatten_append,
          List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]

end List
