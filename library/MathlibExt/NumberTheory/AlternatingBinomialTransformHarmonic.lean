/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Work

private lemma gamma_ne_zero_of_hs (s : ℂ) (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (t : ℕ) :
    Complex.Gamma (s + ((t : ℂ) + 1)) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro m h
  apply hs (m + t)
  have hcast : ((m + t + 1 : ℕ) : ℂ) = (m : ℂ) + (t : ℂ) + 1 := by push_cast; ring
  have hsm : s = -((m : ℂ) + (t : ℂ) + 1) := by linear_combination h
  rw [hsm, hcast]

private lemma gamma_N_ne_zero (s : ℂ) (n : ℕ) (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hn : 0 < n) :
    Complex.Gamma ((n : ℂ) + s) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [add_comm, Nat.cast_succ]
  exact gamma_ne_zero_of_hs s hs k

private lemma add_ne_zero_of_hs (s : ℂ) (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hn : 0 < n) : (s + (n : ℂ)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact fun h => hs k (eq_neg_of_add_eq_zero_left h)

/-- Shift the upper and lower indices together using the Gamma recurrence. -/
private lemma gamma_binomial_succ (z : ℂ) (m : ℕ) (hz : z ≠ 0) :
    Complex.Gamma (z + 1) /
        (Complex.Gamma (((m + 1 : ℕ) : ℂ) + 1) * Complex.Gamma (z - ((m + 1 : ℕ) : ℂ) + 1)) =
      z * (Complex.Gamma z / (Complex.Gamma (m + 1) * Complex.Gamma (z - m)) / (m + 1)) := by
  rw [Nat.cast_add_one, sub_add_eq_sub_sub, sub_add_cancel, Complex.Gamma_add_one _ hz,
    Complex.Gamma_add_one _ (Nat.cast_add_one_ne_zero m)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Ratio identity: C(N-1,t)/((t:ℂ)+1) = C(N,t+1)/N where N = n+s. -/
private lemma ratio_lemma (s : ℂ) (n t u : ℕ) (hn : n = t + 1 + u)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) :
    Complex.Gamma ((n : ℂ) + s) /
        (Complex.Gamma ((t : ℂ) + 1) * Complex.Gamma (((n : ℂ) + s) - (t : ℂ))) /
        ((t : ℂ) + 1)
      = Complex.Gamma ((((n : ℂ) + s)) + 1) /
        (Complex.Gamma ((((t + 1 : ℕ)) : ℂ) + 1) *
          Complex.Gamma (((((n : ℂ) + s)) - ((((t + 1 : ℕ)) : ℂ))) + 1)) /
        (((n : ℂ) + s)) := by
  have hz : (n : ℂ) + s ≠ 0 := by
    rw [add_comm]
    exact add_ne_zero_of_hs s n hs (by omega)
  rw [gamma_binomial_succ _ t hz, mul_div_cancel_left₀ _ hz]

/-- Pascal identity: C1(m+1) = C2(m+1) + C2(m). -/
private lemma pascal_lemma (s : ℂ) (m w : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hs0 : s ≠ 0) :
    Complex.Gamma (((((m + 1 + w : ℕ)) : ℂ) + s) + 1) /
        (Complex.Gamma ((((m + 1 : ℕ)) : ℂ) + 1) *
          Complex.Gamma (((((m + 1 + w : ℕ)) : ℂ) + s) - ((((m + 1 : ℕ)) : ℂ)) + 1))
      = Complex.Gamma ((((m + 1 + w : ℕ)) : ℂ) + s) /
          (Complex.Gamma ((((m + 1 : ℕ)) : ℂ) + 1) *
            Complex.Gamma (((((m + 1 + w : ℕ)) : ℂ) + s) - ((((m + 1 : ℕ)) : ℂ)))) +
        Complex.Gamma ((((m + 1 + w : ℕ)) : ℂ) + s) /
          (Complex.Gamma (((m : ℂ)) + 1) *
            Complex.Gamma (((((m + 1 + w : ℕ)) : ℂ) + s) - (((m : ℂ))))) := by
  let z := ((m + 1 + w : ℕ) : ℂ) + s
  have hz : z ≠ 0 := by
    rw [show z = s + ((m + 1 + w : ℕ) : ℂ) from add_comm _ _]
    exact add_ne_zero_of_hs s _ hs (by omega)
  have hd : z - (m + 1 : ℂ) ≠ 0 := by
    rw [show z - (m + 1 : ℂ) = s + w by unfold z; push_cast; ring]
    cases w with
    | zero => simpa using hs0
    | succ w => exact add_ne_zero_of_hs s _ hs (Nat.succ_pos w)
  have hm := Nat.cast_add_one_ne_zero (R := ℂ) m
  rw [gamma_binomial_succ z m hz, Nat.cast_add_one, Complex.Gamma_add_one _ hm,
    show z - m = z - (m + 1 : ℂ) + 1 by ring, Complex.Gamma_add_one _ hd]
  field_simp
  ring

end Work

namespace Work2

open Work

/-- The `k = 0` binomial term equals 1. -/
private lemma hB0lemma (s : ℂ) (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) :
    Complex.Gamma ((((n : ℂ) + s)) + 1) /
        (Complex.Gamma ((((0 : ℕ)) : ℂ) + 1) *
          Complex.Gamma (((((n : ℂ) + s)) - ((((0 : ℕ)) : ℂ))) + 1)) = 1 := by
  rw [Nat.cast_zero, zero_add, sub_zero, Complex.Gamma_one, one_mul]
  apply div_self
  rw [add_comm (n : ℂ), add_assoc]
  exact gamma_ne_zero_of_hs s hs n

/-- Partial alternating sums: `∑_{k=0}^m (-1)^k C1(k) = (-1)^m C2(m)`. -/
private lemma partial_sum (s : ℂ) (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hs0 : s ≠ 0) (hn : 0 < n) :
    ∀ m, m ≤ n →
    ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ k *
        (Complex.Gamma ((((n : ℂ) + s)) + 1) /
          (Complex.Gamma ((((k : ℕ)) : ℂ) + 1) *
            Complex.Gamma (((((n : ℂ) + s)) - ((((k : ℕ)) : ℂ))) + 1))))
      = (-1 : ℂ) ^ m *
        (Complex.Gamma (((n : ℂ) + s)) /
          (Complex.Gamma ((((m : ℕ)) : ℂ) + 1) *
            Complex.Gamma ((((n : ℂ) + s)) - ((((m : ℕ)) : ℂ))))) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Finset.sum_range_one, pow_zero, one_mul, hB0lemma s n hs, one_mul]
    rw [Nat.cast_zero, zero_add, sub_zero, Complex.Gamma_one, one_mul,
      div_self (gamma_N_ne_zero s n hs hn)]
  | succ k ih =>
    intro hk1
    have hkn : k ≤ n := by omega
    have ihk := ih hkn
    obtain ⟨w, rfl⟩ : ∃ w, n = k + 1 + w := ⟨n - (k + 1), by omega⟩
    rw [Finset.sum_range_succ, ihk]
    have pascal := pascal_lemma s k w hs hs0
    rw [pascal]
    rw [pow_succ]
    ring

end Work2

namespace Work3

/-- Triangular interchange of finite sums. -/
private lemma interchange (F : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, F k j)
    = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, F k j := by
  apply Finset.sum_comm'
  intro k j
  simp only [Finset.mem_Icc]
  omega

/-- Harmonic numbers as complex sums. -/
private lemma hHlemma (k : ℕ) :
    ((((harmonic k : ℚ))) : ℂ) = ∑ j ∈ Finset.Icc 1 k, (((((j : ℕ))) : ℂ))⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Summation by parts against harmonic numbers: if for every `j` with `1 ≤ j ≤ n` the tail sum
`∑_{k=j}^{n} a k` equals `T + b j` and `b j / j = c * a j`, then
`∑_{k=1}^{n} a k H_k = T H_n + c ∑_{k=1}^{n} a k`. -/
private lemma sum_mul_harmonic_of_tail {a b : ℕ → ℂ} {T c : ℂ} {n : ℕ}
    (htail : ∀ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc j n, a k = T + b j)
    (hratio : ∀ j ∈ Finset.Icc 1 n, b j * ((j : ℕ) : ℂ)⁻¹ = c * a j) :
    ∑ k ∈ Finset.Icc 1 n, a k * ((harmonic k : ℚ) : ℂ)
      = T * ((harmonic n : ℚ) : ℂ) + c * ∑ k ∈ Finset.Icc 1 n, a k := by
  calc ∑ k ∈ Finset.Icc 1 n, a k * ((harmonic k : ℚ) : ℂ)
      = ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, a k * ((j : ℕ) : ℂ)⁻¹ :=
        Finset.sum_congr rfl (fun k _ => by rw [hHlemma k, Finset.mul_sum])
    _ = ∑ j ∈ Finset.Icc 1 n, (∑ k ∈ Finset.Icc j n, a k) * ((j : ℕ) : ℂ)⁻¹ := by
        rw [interchange]
        exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ j ∈ Finset.Icc 1 n, (T * ((j : ℕ) : ℂ)⁻¹ + c * a j) :=
        Finset.sum_congr rfl (fun j hj => by rw [htail j hj, add_mul, hratio j hj])
    _ = T * ((harmonic n : ℚ) : ℂ) + c * ∑ k ∈ Finset.Icc 1 n, a k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hHlemma n]

/-- Convert alternating partial sums and the adjacent-row ratio into a harmonic sum. -/
private lemma alternating_harmonic_of_partial_sums {a b : ℕ → ℂ} {n : ℕ} {d : ℂ}
    (hpartial : ∀ m, m ≤ n → ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * a k =
      (-1 : ℂ) ^ m * b m)
    (hratio : ∀ u, u + 1 ≤ n → b u / (u + 1 : ℂ) = a (u + 1) / d) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * a k * (harmonic k : ℂ) =
      (-1 : ℂ) ^ n * b n * (harmonic n : ℂ) + d⁻¹ * ((-1 : ℂ) ^ n * b n - a 0) := by
  have tail (j : ℕ) (hj : j ≤ n + 1) :
      ∑ k ∈ Finset.Icc j n, (-1 : ℂ) ^ k * a k =
        (-1 : ℂ) ^ n * b n - ∑ k ∈ Finset.range j, (-1 : ℂ) ^ k * a k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ hj, hpartial n le_rfl]
  have step (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
      (∑ k ∈ Finset.Icc j n, (-1 : ℂ) ^ k * a k =
        (-1 : ℂ) ^ n * b n + (-1 : ℂ) ^ j * b (j - 1)) ∧
      (-1 : ℂ) ^ j * b (j - 1) * (j : ℂ)⁻¹ = d⁻¹ * ((-1 : ℂ) ^ j * a j) := by
    obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.mp hj
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
    rw [Nat.succ_sub_one]
    constructor
    · rw [tail _ (by omega), hpartial u (by omega), pow_succ]
      ring
    · rw [Nat.cast_succ, mul_assoc, ← div_eq_mul_inv, hratio u hjn]
      ring
  rw [sum_mul_harmonic_of_tail (fun j hj => (step j hj).1) (fun j hj => (step j hj).2),
    tail 1 (by omega), Finset.sum_range_one, pow_zero, one_mul]

end Work3

namespace Work5

open Work Work2 Work3

/-- Main theorem for `s ≠ 0` (statement matches the wanted theorem exactly). -/
private lemma main_ne (s : ℂ) (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hs0 : s ≠ 0) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
      ((-1 : ℂ) ^ k *
        (Complex.Gamma (((n : ℂ) + s) + 1) /
          (Complex.Gamma ((k : ℂ) + 1) * Complex.Gamma (((n : ℂ) + s) - (k : ℂ) + 1))) *
        ((harmonic k : ℚ) : ℂ)) =
      (-1 : ℂ) ^ n *
          (Complex.Gamma ((s + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((s + (n : ℂ) - 1) - (n : ℂ) + 1))) *
          ((harmonic n : ℚ) : ℂ) +
        ((-1 : ℂ) ^ n / (s + (n : ℂ))) *
          (Complex.Gamma ((s + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((s + (n : ℂ) - 1) - (n : ℂ) + 1))) -
        1 / (s + (n : ℂ)) := by
  have hD1 : (((s + (n : ℂ) - 1)) + 1) = (((n : ℂ) + s)) := by ring
  have hD3 : (((s + (n : ℂ) - 1)) - ((n : ℂ)) + 1) = ((((n : ℂ) + s)) - (((n : ℂ)))) := by
    ring
  have hNsn : (s + (n : ℂ)) = (((n : ℂ) + s)) := by ring
  rw [hD1, hD3, hNsn]
  have hratio (u : ℕ) (hu : u + 1 ≤ n) :=
    ratio_lemma s n u (n - (u + 1)) (Nat.add_sub_of_le hu).symm hs
  rw [alternating_harmonic_of_partial_sums (partial_sum s n hs hs0 hn) hratio, hB0lemma s n hs]
  ring

end Work5

namespace Work6

open Work3

/-- At `s = 0`, the Gamma quotient is an ordinary binomial coefficient. -/
private lemma chooseB_eq (n k : ℕ) (hkn : k ≤ n) :
    Complex.Gamma ((((n : ℂ) + (0 : ℂ))) + 1) /
      (Complex.Gamma ((((k : ℕ)) : ℂ) + 1) *
        Complex.Gamma (((((n : ℂ) + (0 : ℂ))) - ((((k : ℕ)) : ℂ))) + 1))
    = ((n.choose k : ℕ) : ℂ) := by
  rw [add_zero, ← Nat.cast_sub hkn, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ hkn]

/-- At `s = 0`, the `D` quotient vanishes. -/
private lemma chooseD_zero (n : ℕ) :
    Complex.Gamma ((((0 : ℂ) + (n : ℂ) - 1)) + 1) /
      (Complex.Gamma ((((n : ℕ)) : ℂ) + 1) *
        Complex.Gamma (((((0 : ℂ) + (n : ℂ) - 1)) - ((((n : ℕ)) : ℂ))) + 1)) = 0 := by
  have e0 : (((((0 : ℂ) + (n : ℂ) - 1)) - ((((n : ℕ)) : ℂ))) + 1) = 0 := by ring
  rw [e0, Complex.Gamma_zero, mul_zero, div_zero]

/-- Ratio identity for ordinary binomial coefficients. -/
private lemma ratio_zero (N u : ℕ) :
    ((N.choose u : ℕ) : ℂ) / ((((u : ℕ)) : ℂ) + 1)
    = ((((N + 1).choose (u + 1) : ℕ)) : ℂ) / ((((N : ℕ)) : ℂ) + 1) := by
  rw [div_eq_div_iff (Nat.cast_add_one_ne_zero u) (Nat.cast_add_one_ne_zero N), mul_comm]
  exact_mod_cast Nat.add_one_mul_choose_eq N u

end Work6

namespace Work7

open Work3 Work6

/-- Main theorem for `s = 0` (statement is the wanted theorem with `s := 0`). -/
private lemma main_zero (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
      ((-1 : ℂ) ^ k *
        (Complex.Gamma (((n : ℂ) + 0) + 1) /
          (Complex.Gamma ((k : ℂ) + 1) * Complex.Gamma (((n : ℂ) + 0) - (k : ℂ) + 1))) *
        ((harmonic k : ℚ) : ℂ)) =
      (-1 : ℂ) ^ n *
          (Complex.Gamma ((0 + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((0 + (n : ℂ) - 1) - (n : ℂ) + 1))) *
          ((harmonic n : ℚ) : ℂ) +
        ((-1 : ℂ) ^ n / (0 + (n : ℂ))) *
          (Complex.Gamma ((0 + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((0 + (n : ℂ) - 1) - (n : ℂ) + 1))) -
        1 / (0 + (n : ℂ)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have eB : ∀ k ∈ Finset.Icc 1 (N + 1),
      ((-1 : ℂ) ^ k *
        (Complex.Gamma ((((N + 1 : ℕ) : ℂ) + (0 : ℂ)) + 1) /
          (Complex.Gamma ((((k : ℕ)) : ℂ) + 1) *
            Complex.Gamma (((((N + 1 : ℕ) : ℂ) + (0 : ℂ))) - ((((k : ℕ)) : ℂ)) + 1))) *
        ((((harmonic k : ℚ))) : ℂ))
      = (((-1 : ℂ) ^ k * ((((N + 1).choose k : ℕ)) : ℂ)) * ((((harmonic k : ℚ))) : ℂ)) := by
    intro k hk
    have hkn : k ≤ N + 1 := (Finset.mem_Icc.mp hk).2
    rw [chooseB_eq (N + 1) k hkn]
  rw [Finset.sum_congr rfl (fun k hk => eB k hk)]
  have hpartial (m : ℕ) (_hm : m ≤ N + 1) :
      ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * ((N + 1).choose k : ℂ) =
        (-1 : ℂ) ^ m * (N.choose m : ℂ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := N) (m := m))
  rw [alternating_harmonic_of_partial_sums hpartial (fun u _ => ratio_zero N u),
    chooseD_zero, Nat.choose_succ_self, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one,
    zero_add, Nat.cast_add_one]
  ring

end Work7

@[expose] public section

namespace MetaMathlibExt

/-- **Alternating binomial transform of the harmonic numbers.** Let $s$ be a complex number that
is not a negative integer, let $n$ be a positive integer, and let $H_k = \sum_{j=1}^{k} 1/j$
be the $k$-th harmonic number. For complex $z$ and natural $k$ write
$\binom{z}{k} = \Gamma(z + 1) / (\Gamma(k + 1)\,\Gamma(z - k + 1))$, with $1/\Gamma$ taken to
be $0$ at the poles of $\Gamma$. Then

$$
\sum_{k=1}^{n} (-1)^k \binom{n+s}{k} H_k = (-1)^n \binom{s+n-1}{n} H_n +
\frac{(-1)^n}{s+n} \binom{s+n-1}{n} - \frac{1}{s+n}.
$$

The generalized binomial coefficients are written as Gamma-function quotients, and the
assumption that $s$ is not a negative integer is the source condition
$s \in \mathbb{C} \setminus \mathbb{Z}^-$.

Source: Necdet Batır, "Finite Binomial Sum Identities with Harmonic
Numbers," Journal of Integer Sequences 24 (2021), Article 21.4.3,
Corollary 3 (label Corollary3), lines 220–226,
https://cs.uwaterloo.ca/journals/JIS/VOL24/Batir2/batir13.tex
-/
theorem alternating_binomial_transform_harmonic_numbers (s : ℂ) (n : ℕ)
    (hs : ∀ m : ℕ, s ≠ -((m + 1 : ℕ) : ℂ)) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
      ((-1 : ℂ) ^ k *
        (Complex.Gamma (((n : ℂ) + s) + 1) /
          (Complex.Gamma ((k : ℂ) + 1) * Complex.Gamma (((n : ℂ) + s) - (k : ℂ) + 1))) *
        ((harmonic k : ℚ) : ℂ)) =
      (-1 : ℂ) ^ n *
          (Complex.Gamma ((s + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((s + (n : ℂ) - 1) - (n : ℂ) + 1))) *
          ((harmonic n : ℚ) : ℂ) +
        ((-1 : ℂ) ^ n / (s + (n : ℂ))) *
          (Complex.Gamma ((s + (n : ℂ) - 1) + 1) /
            (Complex.Gamma ((n : ℂ) + 1) *
              Complex.Gamma ((s + (n : ℂ) - 1) - (n : ℂ) + 1))) -
        1 / (s + (n : ℂ)) := by
  by_cases hs0 : s = 0
  · subst hs0
    exact Work7.main_zero n hn
  · exact Work5.main_ne s n hs hs0 hn

end MetaMathlibExt
