/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.SquareClasses
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib

/-! # Odd Euler factors of an elliptic curve after multiquadratic base change -/

namespace MetaMathlibExt

open Finset Polynomial WeierstrassCurve

private def rad : Fin 8 → ℤ :=
  ![1, -1, 41, -41, 73, -73, 2993, -2993]

private theorem unitSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (h : (a : ZMod p) ≠ 0) : IsSquare (a : ℚ_[p]) ↔ IsSquare (a : ZMod p) := by
  have hu : IsUnit (a : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_intCast];
    exact h
  simpa only [zpow_zero, one_mul, hu.unit_spec, PadicInt.coe_intCast, map_intCast,
    show Even (0 : ℤ) by decide, true_and] using
    Padic.isSquare_zpow_mul_iff_of_ne_two hp 0 hu.unit

private theorem ramSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) (h : (a : ZMod p) ≠ 0) :
    ¬IsSquare ((p : ℚ_[p]) * a) := by
  have hu : IsUnit (a : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_intCast];
    exact h
  simpa only [zpow_one, hu.unit_spec, PadicInt.coe_intCast, show ¬Even (1 : ℤ) by decide,
    false_and, iff_false] using Padic.isSquare_zpow_mul_iff_of_ne_two hp 1 hu.unit

open Classical in
private noncomputable def places (p : ℕ) [Fact p.Prime] :=
  (univ.filter fun i : Fin 8 ↦ IsSquare (rad i : ℚ_[p])).card

private theorem branch (a b : ℕ) [Fact a.Prime] (ha : a ≠ 2) (sb : IsSquare (b : ZMod a))
    (sm : IsSquare (-1 : ZMod a)) (nb : (b : ZMod a) ≠ 0) :
    IsSquare (-1 : ℚ_[a]) ∧
      IsSquare (b : ℚ_[a]) ∧
        IsSquare (-(b : ℚ_[a])) ∧
          ¬IsSquare (a : ℚ_[a]) ∧
            ¬IsSquare (-(a : ℚ_[a])) ∧
              ¬IsSquare ((a : ℚ_[a]) * b) ∧ ¬IsSquare (-((a : ℚ_[a]) * b)) := by
  have m := unitSquare ha (-1) (by simp); push_cast at m
  have s := unitSquare ha (b : ℤ) (by exact_mod_cast nb); push_cast at s
  have A := ramSquare ha 1 (by simp); have B := ramSquare ha (-1) (by simp)
  have C := ramSquare ha (b : ℤ) (by exact_mod_cast nb)
  have D := ramSquare ha (-(b : ℤ)) (by push_cast; exact neg_ne_zero.mpr nb)
  refine
    ⟨m.mpr sm, s.mpr sb, by simpa using (m.mpr sm).mul (s.mpr sb), by simpa using A, by
      simpa using B, by simpa using C, by simpa using D⟩

private local instance eulerPrime41 : Fact (Nat.Prime 41) :=
  ⟨by decide⟩

private local instance eulerPrime73 : Fact (Nat.Prime 73) :=
  ⟨by decide⟩

private theorem ram41 : places 41 = 4 := by
  classical
  obtain ⟨m, s, t, u, v, w, z⟩ :=
    branch 41 73 (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  norm_num only [Nat.cast_ofNat, show (41 : ℚ_[41]) * 73 = 2993 by norm_num] at m s t u v w z
  have hh (i : Fin 8) : IsSquare (rad i : ℚ_[41]) ↔ i.val ∈ ({0, 1, 4, 5} : Finset ℕ) := by
    fin_cases i <;> dsimp [rad] <;> push_cast
    · change IsSquare (1 : ℚ_[41]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ IsSquare.one⟩
    · change IsSquare (-1 : ℚ_[41]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ m⟩
    · change IsSquare (41 : ℚ_[41]) ↔ _
      exact iff_of_false u (by decide)
    · change IsSquare (-41 : ℚ_[41]) ↔ _
      exact iff_of_false v (by decide)
    · change IsSquare (73 : ℚ_[41]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ s⟩
    · change IsSquare (-73 : ℚ_[41]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ t⟩
    · change IsSquare (2993 : ℚ_[41]) ↔ _
      exact iff_of_false w (by decide)
    · change IsSquare (-2993 : ℚ_[41]) ↔ _
      exact iff_of_false z (by decide)
  unfold places; simp only [hh]; decide +kernel

private theorem ram73 : places 73 = 4 := by
  classical
  obtain ⟨m, s, t, u, v, w, z⟩ :=
    branch 73 41 (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  norm_num only [Nat.cast_ofNat, show (73 : ℚ_[73]) * 41 = 2993 by norm_num] at m s t u v w z
  have hh (i : Fin 8) : IsSquare (rad i : ℚ_[73]) ↔ i.val ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    fin_cases i <;> dsimp [rad] <;> push_cast
    · change IsSquare (1 : ℚ_[73]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ IsSquare.one⟩
    · change IsSquare (-1 : ℚ_[73]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ m⟩
    · change IsSquare (41 : ℚ_[73]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ s⟩
    · change IsSquare (-41 : ℚ_[73]) ↔ _
      exact ⟨fun _ ↦ by decide, fun _ ↦ t⟩
    · change IsSquare (73 : ℚ_[73]) ↔ _
      exact iff_of_false u (by decide)
    · change IsSquare (-73 : ℚ_[73]) ↔ _
      exact iff_of_false v (by decide)
    · change IsSquare (2993 : ℚ_[73]) ↔ _
      exact iff_of_false w (by decide)
    · change IsSquare (-2993 : ℚ_[73]) ↔ _
      exact iff_of_false z (by decide)
  unfold places; simp only [hh]; decide +kernel

private theorem finiteCount (a b c : ℤ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) :
    (univ.filter fun i : Fin 8 ↦
          (![1, a, b, a * b, c, a * c, b * c, a * b * c] i : ℤ) = 1).card =
      if a = 1 ∧ b = 1 ∧ c = 1 then 8 else 4 := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;> rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
    decide +kernel

open Classical in
private theorem other (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h41 : p ≠ 41) (h73 : p ≠ 73) :
    places p =
      if IsSquare (-1 : ZMod p) ∧ IsSquare (41 : ZMod p) ∧ IsSquare (73 : ZMod p) then 8
      else 4 := by
  classical
  let χ := quadraticChar (ZMod p)
  have n41 : (41 : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 41 p).not.mpr
      ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).not.mpr h41)
  have n73 : (73 : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 73 p).not.mpr
      ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).not.mpr h73)
  have nm : (2993 : ZMod p) ≠ 0 := by
    rw [show (2993 : ZMod p) = 41 * 73 by norm_num]
    exact mul_ne_zero n41 n73
  let a := χ (-1); let b := χ 41; let c := χ 73
  have eq :
    ∀ i,
      IsSquare (rad i : ℚ_[p]) ↔ (![1, a, b, a * b, c, a * c, b * c, a * b * c] i : ℤ) = 1 := by
    intro i
    have n : (rad i : ZMod p) ≠ 0 := by fin_cases i <;> norm_num [rad, n41, n73, nm]
    rw [unitSquare hp _ n, ← quadraticChar_one_iff_isSquare n]
    fin_cases i <;> dsimp [rad] <;> push_cast
    · change χ 1 = 1 ↔ _; simp
    · rfl
    · rfl
    · change χ (-41) = 1 ↔ a * b = 1; rw [show (-41 : ZMod p) = (-1) * 41 by ring, map_mul]
    · rfl
    · change χ (-73) = 1 ↔ a * c = 1; rw [show (-73 : ZMod p) = (-1) * 73 by ring, map_mul]
    · change χ 2993 = 1 ↔ b * c = 1; rw [show (2993 : ZMod p) = 41 * 73 by norm_num, map_mul]
    · change χ (-2993) = 1 ↔ a * b * c = 1
      rw [show (-2993 : ZMod p) = ((-1) * 41) * 73 by norm_num, map_mul, map_mul]
  unfold places; simp only [eq];
  rw [finiteCount a b c (quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero))
      (quadraticChar_sq_one n41) (quadraticChar_sq_one n73)]
  simp only [a, b, c, χ,
    quadraticChar_one_iff_isSquare (F := ZMod p) (neg_ne_zero.mpr one_ne_zero),
    quadraticChar_one_iff_isSquare n41, quadraticChar_one_iff_isSquare n73]

private def tr (p : ℕ) [NeZero p] : ℤ :=
  (p : ℤ) + 1 -
    ((1 + (univ.filter fun P : ZMod p × ZMod p ↦ P.2 ^ 2 = P.1 * (P.1 + 2) * (P.1 - 3)).card :
        ℕ) :
      ℤ)

private theorem nodes :
    (∀ x y : ZMod 3,
        (y ^ 2 = x * (x + 2) * (x - 3) ∧ 2 * y = 0 ∧ 3 * x ^ 2 - 2 * x - 6 = 0) ↔
          x = 0 ∧ y = 0) ∧
      (∀ x y : ZMod 5,
          (y ^ 2 = x * (x + 2) * (x - 3) ∧ 2 * y = 0 ∧ 3 * x ^ 2 - 2 * x - 6 = 0) ↔
            x = 3 ∧ y = 0) ∧
        (¬∃ t : ZMod 3, t ^ 2 = -1) ∧ (¬∃ t : ZMod 5, t ^ 2 = 8) :=
  by decide +kernel

private theorem nonsquare3 : ¬IsSquare (-1 : ZMod 3) := by decide +kernel

private theorem nonsquare5 : ¬IsSquare (73 : ZMod 5) := by decide +kernel

open Classical in
/-- **Odd Euler factors of the conductor-480 curve over a triquadratic field**

For the curve with cubic x(x+2)(x−3), take the compositum obtained by adjoining square roots
of minus one, 41 and 73. The local multiquadratic comparison counts places by the square
radicands and gives residue degree equal to the local degree divided by the ramification index.
At odd primes only 41 and 73 ramify, each with index two. Use the usual point-count polynomial
at good reduction and the split or nonsplit linear factor at multiplicative reduction.
The resulting odd-prime blocks are eighth powers when an unramified prime splits completely
and fourth powers otherwise. At three and five the block is the fourth power of one minus the
square of the variable. No statement about zeros of a global analytic function is needed.

Source: Tim Dokchitser, [Notes on the parity conjecture](https://arxiv.org/pdf/1009.5389#page=40),
§8.5, Theorem 8.18 and Remark 8.19, pp. 40–41, with §3.1 for the local polynomials. The full
odd-prime classification and the arithmetic checks are derived for the curve in the remark. -/
public theorem fourth_power_euler_blocks_of_the_conductor_four_eighty_curve (p : ℕ)
    [Fact p.Prime] (ho : p ≠ 2) :
    let g :=
      (Finset.univ.filter fun i : Fin 8 ↦
          IsSquare ((![1, -1, 41, -41, 73, -73, 2993, -2993] i : ℤ) : ℚ_[p])).card
    let r := p = 41 ∨ p = 73
    let e := if r then 2 else 1
    let f := 8 / (e * g)
    let split := IsSquare (-1 : ZMod p) ∧ IsSquare (41 : ZMod p) ∧ IsSquare (73 : ZMod p)
    let a :=
      (p : ℤ) + 1 -
        ((1 +
              (Finset.univ.filter fun P : ZMod p × ZMod p ↦
                  P.2 ^ 2 = P.1 * (P.1 + 2) * (P.1 - 3)).card :
            ℕ) :
          ℤ)
    let T := (Polynomial.X : Polynomial ℤ)
    let bad := p = 3 ∨ p = 5
    let block :=
      (if bad then 1 - Polynomial.C ((-1 : ℤ) ^ f) * T ^ f
        else
          1 - Polynomial.C (if f = 1 then a else a ^ 2 - 2 * p) * T ^ f +
            Polynomial.C ((p : ℤ) ^ f) * T ^ (2 * f)) ^
        g
    (g, f) = (if r then (4, 1) else if split then (8, 1) else (4, 2)) ∧
      block =
          (if bad then (1 - T ^ 2) ^ 4
          else
            if r then (1 - Polynomial.C a * T + Polynomial.C (p : ℤ) * T ^ 2) ^ 4
            else
              if split then (1 - Polynomial.C a * T + Polynomial.C (p : ℤ) * T ^ 2) ^ 8
              else
                (1 - Polynomial.C (a ^ 2 - 2 * p) * T ^ 2 +
                    Polynomial.C ((p : ℤ) ^ 2) * T ^ 4) ^
                  4) ∧
        (let W : WeierstrassCurve ℤ := ⟨0, -1, 0, -6, 0⟩;
          W.Δ = 14400 ∧ W.c₄ = 304) ∧
          (∀ x y : ZMod 3,
              (y ^ 2 = x * (x + 2) * (x - 3) ∧ 2 * y = 0 ∧ 3 * x ^ 2 - 2 * x - 6 = 0) ↔
                x = 0 ∧ y = 0) ∧
            (∀ x y : ZMod 5,
                (y ^ 2 = x * (x + 2) * (x - 3) ∧ 2 * y = 0 ∧ 3 * x ^ 2 - 2 * x - 6 = 0) ↔
                  x = 3 ∧ y = 0) ∧
              (¬∃ t : ZMod 3, t ^ 2 = -1) ∧
                (¬∃ t : ZMod 5, t ^ 2 = 8) ∧
                  ∀ (α β : ℂ),
                    α + β = (a : ℂ) →
                      α * β = (p : ℂ) → α ^ 2 + β ^ 2 = ((a ^ 2 - 2 * p : ℤ) : ℂ) := by
  classical
  intro g r e f split a T bad block
  have hgr : r → g = 4 := by rintro (rfl | rfl); exacts [ram41, ram73]
  have hgo : ¬r → g = (if split then 8 else 4) := by
    intro h; have H := other p ho (fun e ↦ h (Or.inl e)) (fun e ↦ h (Or.inr e))
    by_cases z : split
    · rw [ite_eq_left z]; exact H.trans (ite_eq_left z)
    · rw [ite_eq_right z]; exact H.trans (ite_eq_right z)
  have badns (hb : bad) : ¬split := by
    rcases hb with e | e
    · subst p; rintro ⟨m, _, _⟩; exact nonsquare3 m
    · subst p; rintro ⟨_, _, m⟩; exact nonsquare5 m
  have pair : (g, f) = (if r then (4, 1) else if split then (8, 1) else (4, 2)) := by
    by_cases h : r
    · simp [f, e, h, hgr h]
    · by_cases z : split <;> simp [f, e, h, hgo h, z]
  refine ⟨pair, ?_, by decide +kernel, nodes.1, nodes.2.1, nodes.2.2.1, nodes.2.2.2, ?_⟩
  · dsimp only [block]; by_cases hb : bad
    · have hr : ¬r := by intro hr; rcases hb with h | h <;> rcases hr with u | u <;> omega
      have P : (g, f) = (4, 2) := by simpa [hr, badns hb] using pair
      simp [hb, (Prod.mk.inj P).1, (Prod.mk.inj P).2]
    · by_cases h : r
      · have P : (g, f) = (4, 1) := by simpa [h] using pair
        simp [hb, h, (Prod.mk.inj P).1, (Prod.mk.inj P).2]
      · by_cases z : split
        · have P : (g, f) = (8, 1) := by simpa [h, z] using pair
          simp [hb, h, z, (Prod.mk.inj P).1, (Prod.mk.inj P).2]
        · have P : (g, f) = (4, 2) := by simpa [h, z] using pair
          simp [hb, h, z, (Prod.mk.inj P).1, (Prod.mk.inj P).2]
  · intro α β h u; push_cast; rw [← h, ← u]; ring

end MetaMathlibExt
