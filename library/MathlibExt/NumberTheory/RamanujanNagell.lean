/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# The Ramanujan–Nagell equation

## References

* C. Bright, [*Solving Ramanujan's Square Equation Computationally*](https://cs.uwaterloo.ca/~cbright/reports/ramanujans-square-equation.pdf),
  equation (1), p. 1, and the classification on p. 3.
-/

namespace Int.RamanujanNagell

private abbrev R := QuadraticAlgebra ℤ (-2) 1
private abbrev θ : R := ⟨0, 1⟩
private abbrev G : R := ⟨179, 41⟩

-- The conjugate prime cannot divide an element with odd coordinate sum.
private theorem descend (m : ℕ) (a b : ℤ) (h : a ^ 2 + a * b + 2 * b ^ 2 = 2 ^ m)
    (hodd : (a + b) % 2 = 1) :
    (⟨a, b⟩ : R) = θ ^ m ∨ (⟨a, b⟩ : R) = -(θ ^ m) := by
  induction m generalizing a b with
  | zero =>
    norm_num at h
    have hb : b = 0 := by
      by_contra H
      have h₁ : 1 ≤ b ^ 2 := by rcases lt_or_gt_of_ne H with H | H <;> nlinarith
      nlinarith [sq_nonneg (2 * a + b)]
    subst b
    have H : a = 1 ∨ a = -1 := by simpa using h
    rcases H with rfl | rfl <;> decide +kernel
  | succ m ih =>
    rw [pow_succ (2 : ℤ) m] at h
    have hpar : a % 2 = 0 := by
      have hp : a * (a + b) = 2 * (2 ^ m - b ^ 2) := by linear_combination h
      have hp' : 2 ∣ a * (a + b) := ⟨_, hp⟩
      rcases (Int.prime_two.dvd_mul.mp hp') with he | he <;> omega
    let k := a / 2
    have hk : 2 * k = a := by dsimp [k]; omega
    have hm : (b + k) ^ 2 + (b + k) * (-k) + 2 * (-k) ^ 2 = 2 ^ m := by
      rw [← hk] at h; nlinarith only [h]
    have fac : (⟨a, b⟩ : R) = (⟨b + k, -k⟩ : R) * θ := by
      ext <;> simp
      omega
    rcases ih (b + k) (-k) hm (by omega) with H | H <;> rw [fac, H, pow_succ] <;> simp

private theorem reduction {x m : ℕ} (h : (x : ℤ) ^ 2 + 7 = 2 ^ (m + 2)) :
    (θ ^ m).im = 1 ∨ (θ ^ m).im = -1 := by
  have odd : (x : ℤ) % 2 = 1 := by
    have H := congrArg (fun t : ℤ ↦ t % 2) h
    rw [pow_add] at H
    have H' : (x : ℤ) ^ 2 % 2 = 1 := by omega
    by_contra! hn
    have e : (x : ℤ) = 2 * (x / 2 : ℤ) := by omega
    rw [e, mul_pow] at H'; omega
  let a : ℤ := (x - 1 : ℤ) / 2
  have e : (x : ℤ) = 2 * a + 1 := by dsimp [a]; omega
  rw [e, pow_add] at h
  have H : ∃ z : ℤ, (z + 1) % 2 = 1 ∧ z ^ 2 + z + 2 = 2 ^ m := by
    by_cases ha : a % 2 = 0
    · exact ⟨a, by omega, by nlinarith only [h]⟩
    · exact ⟨-a - 1, by omega, by nlinarith only [h]⟩
  obtain ⟨z, hz, H⟩ := H
  rcases descend m z 1 (by simpa using H) hz with he | he
  · exact Or.inl (congrArg QuadraticAlgebra.im he).symm
  · right; have E := congrArg QuadraticAlgebra.im he
    change (1 : ℤ) = -(θ ^ m).im at E; omega

private theorem step21 : θ ^ 21 = 1 + 7 * G := by decide +kernel

-- Raising a first-order lift to the seventh power adds one factor of seven,
-- without changing its leading coefficient modulo seven.
private theorem lift_seven (v : ℕ) : ∃ w : R,
    θ ^ (21 * 7 ^ v) = 1 + 7 ^ (v + 1) * (G + 7 * w) := by
  induction v with
  | zero => exact ⟨0, by simpa using step21⟩
  | succ v ih =>
    obtain ⟨w, hw⟩ := ih
    let u : R := 7 ^ v
    let g := G + 7 * w
    refine ⟨w + 3 * u * g ^ 2 + 35 * u ^ 2 * g ^ 3 + 245 * u ^ 3 * g ^ 4 + 1029 * u ^ 4 * g ^ 5 +
      2401 * u ^ 5 * g ^ 6 + 2401 * u ^ 6 * g ^ 7, ?_⟩
    rw [pow_succ (7 : ℕ) v, ← Nat.mul_assoc, pow_mul, hw,
      pow_succ (7 : R) (v + 1), pow_succ (7 : R) v]
    change (1 + u * 7 * g) ^ 7 = 1 + u * 7 * 7 * (G + 7 * _)
    dsimp only [g]; ring

private theorem lift_multiple (v k : ℕ) : ∃ w : R,
    θ ^ (21 * 7 ^ v * k) = 1 + 7 ^ (v + 1) * ((k : R) * G + 7 * w) := by
  obtain ⟨w₀, hw₀⟩ := lift_seven v
  rw [pow_mul, hw₀]
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + w₀ + 7 ^ v * ((k : R) * G + 7 * w) * (G + 7 * w₀), ?_⟩
    rw [pow_succ, hw, Nat.cast_succ, pow_succ (7 : R) v]; ring

private theorem im_shift (r v k : ℕ) : ∃ t : ℤ,
    (θ ^ (r + 21 * 7 ^ v * k)).im =
      (θ ^ r).im + 7 ^ (v + 1) * ((k : ℤ) * (θ ^ r * G).im + 7 * t) := by
  obtain ⟨w, hw⟩ := lift_multiple v k
  refine ⟨(θ ^ r * w).im, ?_⟩
  rw [pow_add, hw]; have H (A B : R) (d : ℕ) :
      (A * (1 + (7 : R) ^ d * ((k : R) * G + 7 * B))).im =
      A.im + (7 : ℤ) ^ d * ((k : ℤ) * (A * G).im + 7 * (A * B).im) := by
    have he : A * (1 + (7 : R) ^ d * ((k : R) * G + 7 * B)) =
        A + ((7 ^ d : ℕ) : R) * ((k : R) * (A * G) + 7 * (A * B)) := by
      push_cast; ring
    have scalar (q : ℕ) (Z : R) : ((q : R) * Z).im = (q : ℤ) * Z.im := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
      ring
    rw [he, QuadraticAlgebra.im_add, scalar, QuadraticAlgebra.im_add, scalar,
      show (7 : R) * (A * B) = ((7 : ℕ):R) * (A * B) by rfl, scalar, Nat.cast_pow]; norm_num
  exact H _ _ _

private theorem residue {m : ℕ} (hm : (θ ^ m).im = -1) : m % 21 = 3 ∨ m % 21 = 5 ∨ m % 21 = 13 := by
  let r := m % 21
  obtain ⟨t, ht⟩ := im_shift r 0 (m / 21)
  have he : r + 21 * 7 ^ 0 * (m / 21) = m := by dsimp [r]; omega
  rw [he, hm] at ht
  have Hr : (θ ^ r).im % 7 = 6 := by norm_num at ht; omega
  have H : ∀ i : Fin 21, (θ ^ i.val).im % 7 = 6 → i.val = 3 ∨ i.val = 5 ∨ i.val = 13 := by
    decide +kernel
  exact H ⟨r, Nat.mod_lt _ (by decide)⟩ Hr

-- Write m − r as 21 times 7^v times a unit k. If the two imaginary parts
-- were equal, k · im(θ^r G) would vanish mod 7; neither factor does.
private theorem unique_residue {r m : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 13) (hres : m % 21 = r)
    (hm : (θ ^ m).im = -1) : m = r := by
  by_contra hne
  have hk' : m / 21 ≠ 0 := by omega
  obtain ⟨v, k, hk, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk' 7 (by decide)
  have hM : m = r + 21 * 7 ^ v * k := by rw [mul_assoc, ← he]; omega
  obtain ⟨t, ht⟩ := im_shift r v k
  rw [← hM, hm] at ht
  have hr' : (θ ^ r).im = -1 := by rcases hr with rfl | rfl | rfl <;> decide +kernel
  rw [hr'] at ht
  have hk₀ : (k : ℤ) * (θ ^ r * G).im + 7 * t = 0 := by
    have H : (7 : ℤ) ^ (v + 1) * ((k : ℤ) * (θ ^ r * G).im + 7 * t) = 0 := by omega
    exact (mul_eq_zero.mp H).resolve_left (by positivity)
  have hd : (7 : ℤ) ∣ (k : ℤ) * (θ ^ r * G).im := ⟨-t, by linarith⟩
  have hco : ¬(7 : ℤ) ∣ (θ ^ r * G).im := by rcases hr with rfl | rfl | rfl <;> decide +kernel
  have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  exact hk (Int.natCast_dvd_natCast.mp ((hp.dvd_mul.mp hd).resolve_right hco))

private theorem odd_sign (k : ℕ) : (θ ^ (2 * k + 3)).re % 4 = 2 ∧ (θ ^ (2 * k + 3)).im % 4 = 3 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add,
      show θ ^ 2 = (⟨-2, 1⟩ : R) by decide +kernel]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    constructor <;> omega

private theorem even_case {x k : ℕ} (h : x ^ 2 + 7 = 2 ^ (2 * k)) : x = 3 ∧ k = 2 := by
  rw [Nat.mul_comm 2 k, pow_mul] at h
  set y := 2 ^ k with hy
  have hxy : x < y := by nlinarith
  have he : y - x + x = y := Nat.sub_add_cancel hxy.le
  have hp : (y - x) * (y + x) = 7 := by nlinarith [congrArg (fun t : ℕ ↦ t * (y + x)) he]
  have hd : y - x ∣ 7 := ⟨_, hp.symm⟩
  rcases (show Nat.Prime 7 by decide).eq_one_or_self_of_dvd _ hd with H | H
  · rw [H, one_mul] at hp
    have yy : 2 ^ k = 2 ^ 2 := by change y = 4; omega
    exact ⟨by omega, Nat.pow_right_injective (by decide : 2 ≤ 2) yy⟩
  · rw [H] at hp; omega

private theorem exponents {x n : ℕ} (h : x ^ 2 + 7 = 2 ^ n) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 15 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have H := even_case (k := k) (by simpa [two_mul] using h)
    omega
  · by_cases hsmall : k ≤ 1
    · interval_cases k <;> norm_num at *
    let j := k - 2
    let m := 2 * j + 3
    have he : 2 * k + 1 = m + 2 := by dsimp [m, j]; omega
    have H := reduction (x := x) (m := m) (by exact_mod_cast he ▸ h)
    have hm : (θ ^ m).im = -1 := by
      rcases H with H | H
      · have e : (θ ^ m).im % 4 = 3 := (odd_sign j).2
        omega
      · exact H
    have hr := residue hm
    have eq := unique_residue hr rfl hm
    omega

/-- **Ramanujan–Nagell equation.** For an integer $x$ and a natural number $n$, the equality
$x^2+7=2^n$ holds exactly for $(|x|,n)=(1,3),(3,4),(5,5),(11,7),(181,15)$.

Source: C. Bright, [*Solving Ramanujan's Square Equation Computationally*](https://cs.uwaterloo.ca/~cbright/reports/ramanujans-square-equation.pdf#page=1),
equation (1), p. 1, and the conclusion on p. 3. The cited statement uses positive roots;
the integer version includes both signs. -/
public theorem _root_.Int.ramanujan_nagell_iff (x : ℤ) (n : ℕ) :
    x ^ 2 + 7 = 2 ^ n ↔
      (x.natAbs, n) ∈ ({(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)} : Finset (ℕ × ℕ)) := by
  have he : x ^ 2 + 7 = 2 ^ n ↔ x.natAbs ^ 2 + 7 = 2 ^ n := by
    have hx : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast (show x ^ 2 + 7 = (2 : ℤ) ^ n ↔ ((x.natAbs : ℕ) : ℤ) ^ 2 + 7 = 2 ^ n by rw [hx])
  rw [he]; generalize x.natAbs = t
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro h; rcases exponents h with rfl | rfl | rfl | rfl | rfl <;> norm_num at h ⊢ <;> nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end Int.RamanujanNagell
