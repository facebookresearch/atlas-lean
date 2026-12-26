/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyOdd
public import MathlibExt.Dynamics.Periodic.SharkovskyEven

/-!
# Period doubling and the blocks of the Sharkovsky order

For a period greater than one of the square, the same point either has
double that period under the original map or already has the corresponding
odd period. In the second case the odd orbit forces every even period.
Removing common powers of two now reduces the order to the odd and even
forcing lemmas. The final block of pure powers is handled by the fixed
point and two-cycle lemmas.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} [I.OrdConnected] {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

omit [I.OrdConnected] in
/-- Squaring a map halves the least period of an even orbit. -/
public lemma halve_period (hp : HasPeriod f (2 * m)) : HasPeriod (f^[2]) m := by
  obtain ⟨x, hx⟩ := hp
  refine ⟨x, ?_⟩
  rw [minimalPeriod_iterate_eq_div_gcd two_ne_zero, hx,
    Nat.gcd_eq_right (dvd_mul_right 2 m), Nat.mul_div_cancel_left _ zero_lt_two]

/-- Every nontrivial period of the square gives a doubled period of the original map. -/
public lemma lift_period (hf : Continuous f) (hp : HasPeriod (f^[2]) m) (hm : 1 < m) :
    HasPeriod f (2 * m) := by
  obtain ⟨x, hx⟩ := hp
  rw [minimalPeriod_iterate_eq_div_gcd two_ne_zero, Nat.gcd_comm, Nat.gcd_rec 2] at hx
  by_cases he : minimalPeriod f x % 2 = 0
  · rw [he, Nat.gcd_zero_left] at hx
    exact ⟨x, by omega⟩
  have ho : minimalPeriod f x % 2 = 1 := by omega
  rw [ho, Nat.gcd_one_left, Nat.div_one] at hx
  rw [hx] at ho
  exact all_even hf (show HasPeriod f m from ⟨x, hx⟩) hm ho (by omega)

/-- Express forcing in the coordinates given by the exponent of two and the odd part. -/
public lemma force_blocks (hf : Continuous f) {a b u v : ℕ}
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hp : HasPeriod f (2 ^ a * u))
    (h : (1 < u ∧ 1 < v ∧ (a < b ∨ (a = b ∧ u < v))) ∨
      (1 < u ∧ v = 1) ∨ (u = 1 ∧ v = 1 ∧ b < a)) :
    HasPeriod f (2 ^ b * v) := by
  induction a generalizing f b with
  | zero =>
    have hu' : 1 < u := by omega
    rw [Nat.pow_zero, Nat.one_mul] at hp
    cases b with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul]
      by_cases hv' : v = 1
      · rw [hv']
        exact fixed_period hf hp (by omega)
      exact larger_odd hf hp hu' hu (by omega) hv
    | succ b =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      exact all_even hf hp hu' hu (Nat.mul_pos (Nat.two_pow_pos b) (by omega))
  | succ a ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hp
    have hu' : 0 < 2 ^ a * u := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
    cases b with
    | zero =>
      have hv' : v = 1 := by omega
      rw [Nat.pow_zero, Nat.one_mul, hv']
      exact fixed_period hf hp (by omega)
    | succ b =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      have hv' : 0 < 2 ^ b * v := Nat.mul_pos (Nat.two_pow_pos b) (by omega)
      by_cases h₁ : 2 ^ b * v = 1
      · rw [h₁, Nat.mul_one]
        exact period_two hf hp (by omega)
      exact lift_period hf (ih (hf.iterate 2) (halve_period hp) (by omega)) (by omega)

end MathlibExt.Dynamics.Sharkovsky
