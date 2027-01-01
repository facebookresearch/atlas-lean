/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.QuadraticActions
import Mathlib.Tactic

/-!
# A bound on the square of a commutator difference

Consider conjugation on a finite normal abelian subgroup of a group
satisfying `PairPowers`. Write `d` for the difference between the
action of `⁅x⁻¹, y⁻¹⁆` and the identity. The square of `x` acts by
a scalar on the image of `d`. Comparing this square with its conjugate
shows that the squares of `x`, `y`, and `y * x` fix the image of
`d * d` pointwise. It follows that two annihilates `d * d`.
-/

open scoped commutatorElement IsMulCommutative

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G R : Type*} [Group G] [Ring R] {ρ : G →* R}

private theorem swap_diff (q : Quadratic ρ) {x c : G}
    (hn : ∃ n : ℕ, x * c * x⁻¹ = c ^ n) :
    ∃ m : ℤ, ρ x * (ρ c - 1) = m • ((ρ c - 1) * ρ x) := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨m, hm⟩ := q.pow_sub c n
  refine ⟨m, ?_⟩
  rw [← smul_mul_assoc, ← hm, ← map_pow, ← hn, mul_sub, sub_mul, mul_one, one_mul,
    ← map_mul, ← map_mul, inv_mul_cancel_right]

private theorem second_power (h : PairPowers G) (x y : G) :
    ∃ n : ℕ, y * ⁅x⁻¹, y⁻¹⁆ * y⁻¹ = ⁅x⁻¹, y⁻¹⁆ ^ n := by
  obtain ⟨n, hn⟩ := h y⁻¹ x⁻¹ y (.inr (inv_inv _).symm)
  refine ⟨n, ?_⟩
  simpa only [mul_inv_rev, inv_inv, ← inv_pow, commutatorElement_inv, mul_assoc]
    using congrArg Inv.inv hn

private theorem commute_on_image (q : Quadratic ρ) {x c : G}
    (hn : ∃ n : ℕ, x * c * x⁻¹ = c ^ n) :
    ρ c * (ρ x * (ρ c - 1)) = ρ x * (ρ c * (ρ c - 1)) := by
  obtain ⟨m, hm⟩ := swap_diff q hn
  obtain ⟨s, hs⟩ := q c
  rw [hs, mul_smul_comm, hm, mul_smul_comm, ← mul_assoc, hs, smul_mul_assoc, smul_comm]

private theorem square_conj (q : Quadratic ρ) {x y c : G}
    (hc : y⁻¹ * x * y = x * c) (hn : ∃ n : ℕ, y * c * y⁻¹ = c ^ n)
    (hs : ∃ k : ℤ, ρ x * ρ x * (ρ c - 1) = k • (ρ c - 1)) :
    ρ (x * c) * ρ (x * c) * (ρ c - 1) = ρ x * ρ x * (ρ c - 1) := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨m, hm⟩ := swap_diff q hn
  have he : ρ (x * c) * ρ (x * c) = ρ y⁻¹ * (ρ x * ρ x) * ρ y := by
    simp only [← map_mul, ← hc]
    congr 1
    group
  rw [he, mul_assoc _ (ρ y), hm, mul_smul_comm, mul_assoc, ← mul_assoc (ρ x * ρ x),
    hk, smul_mul_assoc, mul_smul_comm, smul_comm, ← mul_smul_comm, ← hm, ← mul_assoc,
    ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem fixes_square (q : Quadratic ρ) {x y c : G}
    (hc : y⁻¹ * x * y = x * c) (hn : ∃ n : ℕ, y * c * y⁻¹ = c ^ n)
    (hs : ∃ k : ℤ, ρ x * ρ x * (ρ c - 1) = k • (ρ c - 1)) :
    ρ x * ρ x * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1) := by
  have he := square_conj q hc hn hs
  obtain ⟨r, hr⟩ := q x
  have ha : ρ x * ρ x - 1 = (1 + r) • (ρ x - 1) := by
    rw [add_smul, one_smul, ← hr, mul_sub, mul_one]
    abel
  have hb : ρ (x * c) * ρ (x * c) - 1 = (1 + r) • (ρ (x * c) - 1) := by
    have hv := congrArg (fun z ↦ ρ y⁻¹ * z * ρ y) ha
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← map_mul,
      inv_mul_cancel, map_one] at hv
    rw [← hc, ← map_mul, show y⁻¹ * x * y * (y⁻¹ * x * y) = y⁻¹ * (x * x) * y by group]
    exact hv
  have hv : (1 + r) • ((ρ c - 1) * (ρ c - 1)) = 0 := by
    have hx : (1 + r) • (ρ x * (ρ c - 1)) = ρ (x * c) * ρ (x * c) - ρ x * ρ x := by
      rw [mul_sub, mul_one, ← map_mul, ← sub_sub_sub_cancel_right (ρ (x * c)) (ρ x) 1,
        smul_sub, ← ha, ← hb]
      abel
    have ht := congrArg (fun z ↦ ρ x⁻¹ * (z * (ρ c - 1))) hx
    rw [sub_mul, he, sub_self, mul_zero, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at ht
    exact ht
  apply sub_eq_zero.mp
  rw [← sub_one_mul, ha, smul_mul_assoc, ← mul_smul_comm, hv, mul_zero]

private theorem fixes_diff (q : Quadratic ρ) {x y c : G}
    (hc : y⁻¹ * x * y = x * c) (hm : ∃ n : ℕ, x * c * x⁻¹ = c ^ n)
    (hn : ∃ n : ℕ, y * c * y⁻¹ = c ^ n)
    (hs : ∃ k : ℤ, ρ x * ρ x * (ρ c - 1) = k • (ρ c - 1)) :
    ρ c * (ρ c * (ρ c - 1)) = ρ c - 1 := by
  have he := square_conj q hc hn hs
  have hd := commute_on_image q hm
  obtain ⟨s, hs⟩ := q c
  rw [map_mul, mul_assoc, mul_assoc, mul_assoc, hs, mul_smul_comm, mul_smul_comm, hd,
    mul_assoc] at he
  apply ((Group.isUnit x).map ρ).mul_right_inj.mp
  apply ((Group.isUnit x).map ρ).mul_right_inj.mp
  rw [hs, mul_smul_comm, mul_smul_comm, mul_smul_comm]
  simpa only [mul_smul_comm] using he

private theorem fixes_inverse {a : R} (ρ : G →* R) (c : G)
    (h : a * ((ρ c⁻¹ - 1) * (ρ c⁻¹ - 1)) = (ρ c⁻¹ - 1) * (ρ c⁻¹ - 1)) :
    a * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1) := by
  have he : (ρ c⁻¹ - 1) * (ρ c⁻¹ - 1) * (ρ c * ρ c) = (ρ c - 1) * (ρ c - 1) := by
    have hv : (ρ c⁻¹ - 1) * ρ c = -(ρ c - 1) := by
      rw [sub_mul, ← map_mul, inv_mul_cancel, map_one, one_mul, neg_sub]
    have hw : ρ c * (ρ c⁻¹ - 1) = (ρ c⁻¹ - 1) * ρ c := by
      rw [hv, mul_sub, ← map_mul, mul_inv_cancel, map_one, mul_one, neg_sub]
    rw [← mul_assoc, mul_assoc (_ - 1), ← hw, ← mul_assoc, hv, mul_assoc,
      hv, neg_mul_neg]
  rw [← he, ← mul_assoc, h]

private theorem triple_fixed (q : Quadratic ρ) {x y c : G}
    (hc : y⁻¹ * x * y = x * c) (hm : ∃ n : ℕ, x * c * x⁻¹ = c ^ n)
    (hx : ρ x * ρ x * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1))
    (hy : ρ y * ρ y * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1))
    (hz : ρ (y * x) * ρ (y * x) * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1)) :
    ρ c * ((ρ c - 1) * (ρ c - 1)) = (ρ c - 1) * (ρ c - 1) := by
  have he : ρ (y * x) * ρ (y * x) = ρ y * ρ y * ρ x * ρ c * ρ x := by
    simp only [← map_mul]
    congr 1
    have h : c = x⁻¹ * (y⁻¹ * x * y) := by rw [hc, inv_mul_cancel_left]
    rw [h]
    group
  have hd := commute_on_image q hm
  obtain ⟨s, hs⟩ := q c
  rw [he] at hz
  simp only [mul_assoc] at hx hy hz
  rw [← mul_assoc (ρ x) (ρ c - 1), ← mul_assoc (ρ c), hd, hs,
    mul_smul_comm, smul_mul_assoc] at hz
  rw [← mul_assoc, hs, smul_mul_assoc]
  simpa only [mul_smul_comm, mul_assoc, hx, hy] using hz

variable (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Finite H]

private theorem pair_square (h : PairPowers G) (x y : G) :
    let d := action H ⁅x⁻¹, y⁻¹⁆ - 1
    action H x * action H x * (d * d) = d * d :=
  fixes_square (action_scalar h H) (by rw [commutatorElement_def]; group)
    (second_power h x y) (commutator_square h H x y)

/-- On a finite normal abelian subgroup of a group satisfying `PairPowers`,
twice the square of the difference between conjugation by a commutator
and the identity vanishes. -/
public theorem twice_square (h : PairPowers G) (a b : G) :
    let d := action H ⁅a, b⁆ - 1
    (2 : ℤ) • (d * d) = 0 := by
  let x := a⁻¹
  let y := b⁻¹
  let c := ⁅x⁻¹, y⁻¹⁆
  have he : ⁅a, b⁆ = c := by simp [c, x, y]
  rw [he]
  have hc : y⁻¹ * x * y = x * c := by unfold c; rw [commutatorElement_def]; group
  have hm : ∃ n : ℕ, x * c * x⁻¹ = c ^ n := h x⁻¹ y⁻¹ x (.inr (inv_inv _).symm)
  have q : Quadratic (action H) := action_scalar h H
  have h₁ := fixes_diff q hc hm (second_power h x y) (commutator_square h H x y)
  have h₂ := triple_fixed q hc hm (pair_square H h x y)
    (fixes_inverse (action H) c (by
      unfold c
      rw [commutatorElement_inv]
      exact pair_square H h y x))
    (by
      have hz : ⁅(y * x)⁻¹, y⁻¹⁆ = c := by
        unfold c
        rw [commutatorElement_def, commutatorElement_def]
        group
      have hh := pair_square H h (y * x) y
      rw [hz] at hh
      exact hh)
  let d := action H c - 1
  change (2 : ℤ) • (d * d) = 0
  change action H c * (action H c * d) = d at h₁
  change action H c * (d * d) = d * d at h₂
  have hd : d * d = action H c * d - d := sub_one_mul _ _
  nth_rw 1 [hd] at h₂
  rw [mul_sub, h₁, hd] at h₂
  refine (two_smul ℤ (d * d)).trans ?_
  rw [hd]
  linear_combination (norm := abel) -h₂

end MathlibExt.GroupTheory.CyclicPairDerived
