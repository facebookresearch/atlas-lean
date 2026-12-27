/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing lengths in an odd-period orbit

The vertex anomalies advance by two applications of a strictly increasing half-step.
After one turn the lift has advanced by `2π`. Commutation with the half-turn then
determines the displacement after half as many steps. In odd period this swaps the
two types of segment. A potential for a single half-step determines the perimeter.
-/

@[expose] public section

open Function Real Finset

namespace MathlibExt.Dynamics.EllipticBilliard

variable {F T : ℝ → ℝ} {x : ℕ → ℝ} {N : ℕ}

private lemma vertices_iterate (hx : ∀ i, x (i + 1) = F (F (x i))) (i n : ℕ) :
    x (i + n) = F^[2 * n] (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, hx, ih, Nat.mul_succ, iterate_succ_apply', iterate_succ_apply']

private lemma half_period (hmono : StrictMono F) (hπ : ∀ t, F (t + π) = F t + π)
    (hx : ∀ i, x (i + 1) = F (F (x i))) (hper : ∀ i, x (i + N) = x i + 2 * π)
    (i : ℕ) : F^[N] (x i) = x i + π := by
  have hturn : F^[N] (F^[N] (x i)) = x i + 2 * π := by
    rw [← iterate_add_apply, ← two_mul, ← vertices_iterate hx, hper]
  have hshift (k : ℕ) : F^[k] (x i + π) = F^[k] (x i) + π := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hπ]
  rcases lt_trichotomy (F^[N] (x i)) (x i + π) with h | h | h
  · have bad := hmono.iterate N h
    rw [hturn, hshift] at bad
    linarith
  · exact h
  · have bad := hmono.iterate N h
    rw [hturn, hshift] at bad
    linarith

private lemma shift_sum (f : ℕ → ℝ) (h : ∀ i, f (i + N) = f i) (k : ℕ) :
    ∑ i ∈ range N, f (i + k) = ∑ i ∈ range N, f i := by
  have h₁ := sum_range_add f k N
  have h₂ := sum_range_add f N k
  simp_rw [Nat.add_comm N, h] at h₂
  simp_rw [Nat.add_comm k] at h₁
  rw [Nat.add_comm N k] at h₁
  linarith

/-- Suppose a strictly increasing map commutes with translation by π. If N pairs
of steps advance the anomalies by a full turn and N is odd, the sums of any π-periodic
function over the even and odd half-steps agree. -/
lemma odd_sums_eq (hmono : StrictMono F) (hπ : ∀ t, F (t + π) = F t + π)
    (hx : ∀ i, x (i + 1) = F (F (x i))) (hper : ∀ i, x (i + N) = x i + 2 * π)
    (hT : ∀ t, T (t + π) = T t) (hodd : Odd N) :
    ∑ i ∈ range N, T (x i) = ∑ i ∈ range N, T (F (x i)) := by
  obtain ⟨k, hk⟩ := hodd
  have hp (i : ℕ) : T (x (i + N)) = T (x i) := by
    rw [hper, two_mul, ← add_assoc, hT, hT]
  rw [← shift_sum (fun i => T (x i)) hp (k + 1)]
  refine sum_congr rfl fun i _ => ?_
  have hk' : 2 * (k + 1) = N + 1 := by omega
  change T (x (i + (k + 1))) = T (F (x i))
  rw [vertices_iterate hx, hk', iterate_succ_apply', half_period hmono hπ hx hper, hπ, hT]

/-- If each half-step costs C plus the change of a potential with drift D over 2π,
then N pairs of steps making one full turn have total cost 2NC + D. -/
lemma turn_sum {C D : ℝ} {V : ℝ → ℝ}
    (hx : ∀ i, x (i + 1) = F (F (x i))) (hper : ∀ i, x (i + N) = x i + 2 * π)
    (hT : ∀ t, T t = C + V (F t) - V t) (hV : ∀ t, V (t + 2 * π) = V t + D) :
    (∑ i ∈ range N, T (x i)) + (∑ i ∈ range N, T (F (x i))) = N * (2 * C) + D := by
  calc
    _ = ∑ i ∈ range N, (2 * C + (V (x (i + 1)) - V (x i))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hT, hT, hx]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_range_sub (fun i => V (x i)) N]
      have hxN : x N = x 0 + 2 * π := by simpa using hper 0
      rw [hxN, hV]
      ring

end MathlibExt.Dynamics.EllipticBilliard
