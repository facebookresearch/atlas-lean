/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Denominators of idempotents along an almost injective map

Let `p` be a prime, `H : T → B` a ring homomorphism, `π n` a compatible system of `p`-power roots in
`T` with `H (π 0)` a non-zero-divisor, and assume that divisibility of `H t` by `H (π 0)` implies
divisibility of `π k * t` by `π 0` for every `k`. An element `t` with `t ^ 2 = π 0 ^ M * t` up to
torsion then satisfies `π 0 ^ M ∣ π 0 * t` as soon as `H (π 1)` divides every element of `B` with
`p`-th power divisible by `H (π 0)`.
-/

public section

namespace MathlibExt.RingTheory.Perfectoid.AlmostIdempotent.Internal

variable {T B : Type*} [CommRing T] [CommRing B] {p : ℕ} (hp : p.Prime) (H : T →+* B) (π : ℕ → T)
  (hπ : ∀ n, π (n + 1) ^ p = π n) (hreg : ∀ b, H (π 0) * b = 0 → b = 0)

include hp hπ hreg in
/-- Let `p` be a prime and let `π n` be a compatible system of `p`-power roots with `H (π 0)` a
non-zero-divisor. If divisibility of `H t` by `H (π 0)` implies divisibility of `π k * t` by `π 0`
for every `k`, then the same holds for every power of `π 0`. -/
private theorem pow_dvd_root_mul (hinj : ∀ t, H (π 0) ∣ H t → ∀ k, π 0 ∣ π k * t) (N : ℕ) :
    ∀ t, H (π 0) ^ N ∣ H t → ∀ k, π 0 ^ N ∣ π k * t := by
  induction N with
  | zero => intro t _ k; rw [pow_zero]; exact one_dvd _
  | succ N ih =>
    intro t ht k
    obtain ⟨t₁, ht₁⟩ := ih t ((pow_dvd_pow _ N.le_succ).trans ht) (k + 1)
    obtain ⟨b, hb⟩ := ht
    have h1 : H (π 0) ∣ H t₁ := by
      refine ⟨H (π (k + 1)) * b, sub_eq_zero.mp ?_⟩
      have h2 : H (π 0) ^ N * (H t₁ - H (π 0) * (H (π (k + 1)) * b)) = 0 := by
        have h3 := congrArg H ht₁
        rw [map_mul, map_mul, map_pow, hb] at h3
        linear_combination -h3
      have hpow : ∀ n (x : B), H (π 0) ^ n * x = 0 → x = 0 := by
        intro n
        induction n with
        | zero => intro x hx; simpa using hx
        | succ n ihn => intro x hx; exact ihn x (hreg _ (by rw [← hx]; ring))
      exact hpow N _ h2
    obtain ⟨t₂, ht₂⟩ := hinj t₁ h1 (k + 1)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp.two_le
    refine ⟨π (k + 1) ^ j * t₂, ?_⟩
    calc π k * t = π (k + 1) ^ j * (π (k + 1) * (π (k + 1) * t)) := by rw [← hπ k, hj]; ring
      _ = π (k + 1) ^ j * (π 0 ^ N * (π (k + 1) * t₁)) := by rw [ht₁]; ring
      _ = π 0 ^ (N + 1) * (π (k + 1) ^ j * t₂) := by rw [ht₂]; ring

/-- Let `p` be a prime and let `r ^ p` be a non-zero-divisor. Assume that `r` divides every element
with `p`-th power divisible by `r ^ p`. If `E ^ 2 = (r ^ p) ^ M * E`, then `(r ^ p) ^ M` divides
`r * E`. -/
private theorem pow_dvd_mul_of_sq_eq (hp : p.Prime) {r E : B} (hr : ∀ b, r ^ p * b = 0 → b = 0)
    (hdvd : ∀ b, r ^ p ∣ b ^ p → r ∣ b) {M : ℕ} (hE : E ^ 2 = (r ^ p) ^ M * E) :
    (r ^ p) ^ M ∣ r * E := by
  have hr1 : ∀ b, r * b = 0 → b = 0 := by
    intro b hb
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    refine hr b ?_
    rw [hj, Nat.succ_eq_add_one, pow_succ, mul_assoc, hb, mul_zero]
  have hrpow : ∀ n (x : B), r ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ihn => intro x hx; exact ihn x (hr1 _ (by rw [← hx]; ring))
  -- powers of `E`
  have hpowE : ∀ n, E ^ (n + 1) = ((r ^ p) ^ M) ^ n * E := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc E ^ (n + 1 + 1) = E ^ (n + 1) * E := pow_succ _ _
        _ = ((r ^ p) ^ M) ^ n * E ^ 2 := by rw [ih]; ring
        _ = ((r ^ p) ^ M) ^ (n + 1) * E := by rw [hE]; ring
  have hstep : ∀ j, 2 ≤ j → (r ^ p) ^ M ∣ r ^ j * E → (r ^ p) ^ M ∣ r ^ (j - 1) * E := by
    rintro j hj ⟨b, hb⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp.two_le
    -- the `p`-th power of `b` is divisible by `r ^ p`
    have h1 : b ^ p = r ^ ((2 + i) * (q + 1)) * b := by
      refine sub_eq_zero.mp (hrpow (p * M * p) _ ?_)
      have h2 : r ^ (p * M * p) * b ^ p = r ^ ((2 + i) * p) * E ^ p := by
        calc r ^ (p * M * p) * b ^ p = ((r ^ p) ^ M * b) ^ p := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
          _ = _ := by rw [← hb, mul_pow, ← pow_mul]
      have h3 : E ^ p = ((r ^ p) ^ M) ^ (q + 1) * E := by
        rw [← hpowE]
        congr 1
        omega
      have h4 : r ^ (p * M * p) * (r ^ ((2 + i) * (q + 1)) * b) =
          r ^ ((2 + i) * (q + 1)) * (r ^ p) ^ (M * (q + 1)) * ((r ^ p) ^ M * b) := by
        have : p * M * p = p * (M * (q + 1)) + p * M := by
          have : p * M * p = p * M * (q + 1 + 1) := by congr 1; omega
          rw [this]; ring
        rw [this, pow_add, pow_mul, pow_mul]
        ring
      rw [mul_sub, h2, h3, h4, ← hb]
      have h5 : (2 + i) * p = (2 + i) * (q + 1) + (2 + i) := by
        have : (2 + i) * p = (2 + i) * (q + 1 + 1) := by congr 1; omega
        rw [this]; ring
      rw [h5, pow_add, ← pow_mul (r ^ p)]
      ring
    have h6 : r ^ p ∣ b ^ p := by
      rw [h1]
      refine (pow_dvd_pow r ?_).mul_right _
      calc p ≤ 2 * (q + 1) := by omega
        _ ≤ (2 + i) * (q + 1) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨b', rfl⟩ := hdvd b h6
    refine ⟨b', sub_eq_zero.mp (hr1 _ ?_)⟩
    have h7 : 2 + i - 1 = i + 1 := by omega
    rw [h7]
    linear_combination hb
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [pow_zero]; exact one_dvd _
  have hdesc : ∀ j, (r ^ p) ^ M ∣ r ^ (j + 1) * E → (r ^ p) ^ M ∣ r * E := by
    intro j
    induction j with
    | zero => intro h; simpa using h
    | succ j ih => intro h; exact ih (hstep (j + 1 + 1) (by omega) h)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp.pos hM).ne'
  refine hdesc j ?_
  rw [← Nat.succ_eq_add_one, ← hj, pow_mul]
  exact dvd_mul_right _ _

include hp hπ hreg in
/-- Under these hypotheses, `t ^ 2 = π 0 ^ M * t` up to torsion implies `π 0 ^ M ∣ π 0 * t`. -/
theorem exists_eq_of_idempotent (hinj : ∀ t, H (π 0) ∣ H t → ∀ k, π 0 ∣ π k * t)
    (hdvd : ∀ b, H (π 0) ∣ b ^ p → H (π 1) ∣ b) {t : T} {M N : ℕ}
    (ht : π 0 ^ N * (t ^ 2 - π 0 ^ M * t) = 0) : ∃ t', π 0 * t = π 0 ^ M * t' := by
  have hroot : H (π 1) ^ p = H (π 0) := by rw [← map_pow, hπ 0]
  have hE : H t ^ 2 = (H (π 1) ^ p) ^ M * H t := by
    rw [hroot]
    have h1 := congrArg H ht
    rw [map_mul, map_pow, map_sub, map_pow, map_mul, map_pow, map_zero] at h1
    have hpow : ∀ n (x : B), H (π 0) ^ n * x = 0 → x = 0 := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ihn => intro x hx; exact ihn x (hreg _ (by rw [← hx]; ring))
    exact sub_eq_zero.mp (hpow N _ h1)
  have h2 := pow_dvd_mul_of_sq_eq hp (r := H (π 1)) (E := H t) (by rw [hroot]; exact hreg)
    (by rw [hroot]; exact hdvd) hE
  rw [hroot, ← map_mul] at h2
  obtain ⟨t', ht'⟩ := pow_dvd_root_mul hp H π hπ hreg hinj M _ h2 1
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp.two_le
  refine ⟨π 1 ^ j * t', ?_⟩
  calc π 0 * t = π 1 ^ j * (π 1 * (π 1 * t)) := by rw [← hπ 0, hj]; ring
    _ = _ := by rw [ht']; ring

end MathlibExt.RingTheory.Perfectoid.AlmostIdempotent.Internal
