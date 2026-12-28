/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Moving indices in a two-element section

Odd translations on either side of conjugation by an element of order dividing four do not
introduce odd cycles outside its centralizer.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem pow_of_shift {G : Type*} [Group G] (a b x : G) (n : ℕ) :
    let T := (Equiv.mulLeft a).trans (Equiv.mulRight b)
    (T ^ n) x = a ^ n * x * b ^ n := by
  intro T
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, Equiv.Perm.mul_apply, ih]
    change a * (a ^ n * x * b ^ n) * b = _
    rw [pow_succ' a, pow_succ b]
    simp only [mul_assoc]

private theorem odd_square_power {G : Type*} [Group G] (w : G) (hw : w ^ 4 = 1) {m : ℕ}
    (hm : Odd m) : (w ^ m) ^ m = w := by
  obtain ⟨j, rfl⟩ := hm
  rw [← pow_mul, show (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 by ring,
    pow_succ, pow_mul, hw, one_pow, one_mul]

/-- **Odd return times on a two-element section.** Suppose $w^4=1$ and $p,q$ are odd-order
members of $C_G(w)$. The permutation $T:x\mapsto (wp)x(w^{-1}q)$ preserves $C_G(w)$ in both
directions. Any return time at a point outside $C_G(w)$ is even. The ambient group need not be
finite, and $p$ and $q$ need not commute with each other.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, section comparison of Theorem 13.11)][dade1971simple]. -/
public theorem section_shift_periods {G : Type*} [Group G] (w p q : G) (hw : w ^ 4 = 1)
    (hp : Commute w p) (hq : Commute w q) (hp' : Odd (orderOf p)) (hq' : Odd (orderOf q)) :
    let T := (Equiv.mulLeft (w * p)).trans (Equiv.mulRight (w⁻¹ * q))
    let H := Subgroup.centralizer ({w} : Set G)
    (∀ x : G, T x ∈ H ↔ x ∈ H) ∧ ∀ x : G, x ∉ H → ∀ n : ℕ, (T ^ n) x = x → Even n := by
  intro T H
  have hmem : w ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr (.refl _)
  have ha : w * p ∈ H := H.mul_mem hmem (Subgroup.mem_centralizer_singleton_iff.mpr hp.symm)
  have hb : w⁻¹ * q ∈ H := H.mul_mem (H.inv_mem hmem)
    (Subgroup.mem_centralizer_singleton_iff.mpr hq.symm)
  refine ⟨fun x ↦ ?_, fun x hx n hn ↦ ?_⟩
  · change (w * p * x * (w⁻¹ * q) ∈ H) ↔ _
    rw [H.mul_mem_cancel_right hb, H.mul_mem_cancel_left ha]
  · by_contra hne
    let d := orderOf p * orderOf q
    let m := n * d
    have he : (T ^ m) x = x := by
      rw [show m = n * d from rfl, pow_mul]
      exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hn d
    have hp1 : p ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((dvd_mul_right (orderOf p) (orderOf q)).trans (dvd_mul_left d n))
    have hq1 : q ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((dvd_mul_left (orderOf q) (orderOf p)).trans (dvd_mul_left d n))
    rw [pow_of_shift, hp.mul_pow, hq.inv_left.mul_pow, hp1, hq1, mul_one, mul_one,
      inv_pow, mul_inv_eq_iff_eq_mul] at he
    have hpow := (show Commute (w ^ m) x from he).pow_left m
    have hm : Odd m := (Nat.not_even_iff_odd.mp hne).mul (hp'.mul hq')
    rw [odd_square_power w hw hm] at hpow
    exact hx (Subgroup.mem_centralizer_singleton_iff.mpr hpow.symm)

/-- **Even returns for elements of orders two and four.** Suppose $t^2=1$ and $p$ has order
four. Every return time of the permutation $x\mapsto txp$ is even: the square of this
permutation translates by $p^2$. The group itself need not be finite.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, section orthogonality of Theorem 12.13)][dade1971simple]. -/
public theorem even_returns_two_four {G : Type*} [Group G] (t p : G) (ht : t ^ 2 = 1)
    (hp : orderOf p = 4) :
    let T := (Equiv.mulLeft t).trans (Equiv.mulRight p)
    ∀ x : G, ∀ n : ℕ, (T ^ n) x = x → Even n := by
  intro T x n hn
  have he : (T ^ (2 * n)) x = x := by
    rw [Nat.mul_comm, pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hn 2
  rw [pow_of_shift, pow_mul t, ht, one_pow, one_mul, mul_eq_left] at he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [hp] at hd
  exact even_iff_two_dvd.mpr (by omega)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
