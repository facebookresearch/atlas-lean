/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic.Linarith

/-!
# Growth of the Davenport–Schinzel inverse Ackermann hierarchy

Every fixed level tends to infinity. Repeated contraction across levels bounds the inverse
Ackermann function by an arbitrarily small multiple of any fixed level, up to a constant.
Consequently the inverse Ackermann function is little-o of every fixed level.

The growth comparisons are the exercises at the end of the definition in *Computational
Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

public section

open Filter
open scoped Asymptotics

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

private theorem level_le_half (k n : ℕ) : inverseAckermannLevel k n ≤ (n + 1) / 2 := by
  induction k generalizing n with
  | zero => simp
  | succ k hk =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hn]
        exact Nat.zero_le _
      have hb := hk n
      rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
      by_cases hm : inverseAckermannLevel k n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hm]
        omega
      have := ih (inverseAckermannLevel k n) (by omega)
      omega

private theorem level_succ_contract (k n : ℕ) :
    2 * inverseAckermannLevel (k + 1) n ≤ inverseAckermannLevel k n + 3 := by
  by_cases hn : n ≤ 1
  · rw [inverseAckermannLevel_succ_of_le_one k hn]
    omega
  rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
  have := level_le_half (k + 1) (inverseAckermannLevel k n)
  omega

private theorem level_add_contract (k p n : ℕ) :
    2 ^ p * inverseAckermannLevel (k + p) n ≤ inverseAckermannLevel k n + 3 * 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_left (2 ^ p) (level_succ_contract (k + p) n)
    rw [pow_succ]
    simp only [Nat.add_assoc] at h
    nlinarith

private theorem inverse_le_level (k n : ℕ) :
    inverseAckermann n ≤ k + inverseAckermannLevel k n + 1 := by
  generalize hx : inverseAckermannLevel k n = x
  induction x using Nat.strong_induction_on generalizing k with
  | ind x ih =>
    by_cases hxsmall : x ≤ 3
    · have h := (inverseAckermann_isLeast n).2 (by
        change 1 ≤ k + 1 ∧ inverseAckermannLevel (k + 1 - 1) n ≤ 3
        simpa only [Nat.add_sub_cancel] using And.intro (by omega : 1 ≤ k + 1)
          (hx ▸ hxsmall))
      omega
    have hc := level_succ_contract k n
    have hlt : inverseAckermannLevel (k + 1) n < x := by omega
    have h := ih (inverseAckermannLevel (k + 1) n) hlt (k + 1) rfl
    omega

private theorem level_tendsto (k : ℕ) : Tendsto (inverseAckermannLevel k) atTop atTop := by
  induction k with
  | zero =>
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨2 * b, ?_⟩
    intro n hn
    rw [inverseAckermannLevel_zero]
    omega
  | succ k ih =>
    refine tendsto_atTop.2 fun b => ?_
    have ht := (ih.iterate b).eventually (eventually_gt_atTop 1)
    refine ht.mono fun n hn => ?_
    by_contra h
    have hle : inverseAckermannLevel k ≤ id := fun t => by
      have := level_le_half k t
      dsimp
      omega
    have hd : ((inverseAckermannLevel k)^[b]) n ≤
        ((inverseAckermannLevel k)^[inverseAckermannLevel (k + 1) n]) n :=
      Function.antitone_iterate_of_le_id hle
        (by omega : inverseAckermannLevel (k + 1) n ≤ b) n
    have hr := (inverseAckermannLevel_succ_isLeast k n).1
    change ((inverseAckermannLevel k)^[inverseAckermannLevel (k + 1) n]) n ≤ 1 at hr
    exact (not_lt_of_ge (hd.trans hr)) hn

/-- The inverse Ackermann function is little-o of each fixed positive source row as the natural
input `t` tends to infinity. Both values are regarded as real numbers. -/
public theorem inverseAckermann_isLittleO_level (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermann t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) := by
  refine Asymptotics.isLittleO_iff_nat_mul_le.2 fun m => ?_
  have hp : 2 * m ≤ 2 ^ (2 * m) := Nat.lt_two_pow_self.le
  have ht := (level_tendsto k).eventually_ge_atTop
    (2 * m * (k + 2 * m + 1) + 3 * 2 ^ (2 * m))
  refine ht.mono fun n hn => ?_
  have hi := Nat.mul_le_mul_left (2 * m) (inverse_le_level (k + 2 * m) n)
  have hc := level_add_contract k (2 * m) n
  have hd := Nat.mul_le_mul_right (inverseAckermannLevel (k + 2 * m) n) hp
  have h : m * inverseAckermann n ≤ inverseAckermannLevel k n := by nlinarith
  simpa only [Real.norm_natCast, ← Nat.cast_mul, Nat.cast_le] using h

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
