/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Refinement of separated integer grids

At a positive denominator `m` use `m²` integer pairs. Differences of distinct
pairs have squared lengths nonzero modulo `m²`. For each prime attach two digits
to each pair. If minus one has a square root at the required prime power, use
the two linear factors of the squared length. Each factor receives one low digit
and a copy of the opposite digit in its highest place.
-/

namespace MathlibExt.Geometry.Steinhaus

/-- Squared Euclidean length of an integer pair. -/
@[expose] public def sqLen (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

/-- A finite set of `m²` integer pairs in which only equal pairs have difference
of squared length divisible by `m²`. -/
@[expose] public def Net (m : ℕ) (A : Finset (ℤ × ℤ)) : Prop :=
  A.card = m ^ 2 ∧ ∀ x ∈ A, ∀ y ∈ A, (m : ℤ) ^ 2 ∣ sqLen (x - y) → x = y

variable {p x y u v c t : ℤ} {N : ℕ}

-- A coordinate prime to the modulus gives a root at the full precision in one step.
private lemma root_of_norm (hp : Prime p) (hx : ¬ p ∣ x)
    (h : p ^ N ∣ x ^ 2 + y ^ 2) : ∃ t : ℤ, p ^ N ∣ t ^ 2 + 1 := by
  obtain ⟨a, b, he⟩ := (hp.irreducible.coprime_iff_not_dvd.mpr hx).pow_left (m := N)
  refine ⟨b * y, ?_⟩
  have hh : p ^ N ∣ 1 - b * x := ⟨a, by linear_combination -he⟩
  have hd := dvd_add (h.mul_left (b ^ 2)) (hh.mul_right (1 + b * x))
  convert hd using 1
  ring

private lemma root_odd (hp : Prime p) (ht : p ^ (N + 2) ∣ t ^ 2 + 1) : ¬ p ∣ 2 := by
  intro h2
  have h : (4 : ℤ) ∣ t ^ 2 + 1 := by
    have h' := pow_dvd_pow_of_dvd (hp.irreducible.dvd_symm Int.prime_two.irreducible h2) 2
    exact (show (4 : ℤ) ∣ p ^ 2 by simpa using h').trans
      ((pow_dvd_pow p (by omega : 2 ≤ N + 2)).trans ht)
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 + 1 = 4 * k ^ 2 + 1 by ring] at h
    omega
  · rw [show (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 by ring] at h
    omega

private lemma low_digit (hp : Prime p) (hc : ¬ p ∣ c) (hu : ¬ p ∣ u) (x v : ℤ) (N : ℕ) :
    ¬ p ∣ p * x + c * (u + p ^ (N + 1) * v) := by
  rw [dvd_add_right (dvd_mul_right _ _)]
  intro h
  have h' := (hp.dvd_or_dvd h).resolve_left hc
  exact hu ((dvd_add_left ((dvd_pow_self p (Nat.succ_ne_zero N)).mul_right v)).mp h')

private lemma swapped (hp : Prime p) (hc : ¬ p ∣ c) (hu : ¬ p ∣ u)
    (hv : v = 0 ∨ ¬ p ∣ v)
    (h : p ^ (N + 2) ∣ (p * x + c * (u + p ^ (N + 1) * v)) *
      (p * y + c * (v + p ^ (N + 1) * u))) :
    p ^ N ∣ y ∧ y ≠ 0 := by
  have hy := hp.pow_dvd_of_dvd_mul_left _ (low_digit hp hc hu x v N) h
  rcases hv with rfl | hv
  · rw [zero_add, pow_succ' p (N + 1), pow_succ' p N, mul_assoc, mul_left_comm c p,
      ← mul_add, mul_dvd_mul_iff_left hp.ne_zero] at hy
    rw [← pow_succ'] at hy
    have h' := (pow_dvd_pow p (by omega : N ≤ N + 1)).trans hy
    refine ⟨(dvd_add_left ((dvd_mul_right (p ^ N) u).mul_left c)).mp h', ?_⟩
    intro he
    rw [he, zero_add, mul_left_comm, pow_succ, mul_dvd_mul_iff_left
      (pow_ne_zero _ hp.ne_zero)] at hy
    exact (hp.dvd_or_dvd hy).elim hc hu
  · exact (low_digit hp hc hv y u N ((dvd_pow_self p (by omega : N + 2 ≠ 0)).trans hy)).elim

private lemma factor_mod (ht : p ^ N ∣ t ^ 2 + 1) (x y : ℤ) :
    p ^ N ∣ (x + t * y) * (x - t * y) ↔ p ^ N ∣ x ^ 2 + y ^ 2 := by
  rw [show x ^ 2 + y ^ 2 = (x + t * y) * (x - t * y) + (t ^ 2 + 1) * y ^ 2 by ring,
    dvd_add_left (ht.mul_right _)]

private def splitDigits (t w : ℤ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun z := ((z.1 + z.2) * (1 + w), t * (z.2 - z.1) * (1 - w))
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp <;> ring

private lemma split_factors (ht : p ^ (N + 2) ∣ t ^ 2 + 1) (x y u v h : ℤ) :
    let d := splitDigits t (p ^ (N + 1)) (u, v)
    p ^ (N + 2) ∣ (p * x + h * d.1) ^ 2 + (p * y + h * d.2) ^ 2 →
    p ^ (N + 2) ∣ (p * (x + t * y) + 2 * h * (u + p ^ (N + 1) * v)) *
      (p * (x - t * y) + 2 * h * (v + p ^ (N + 1) * u)) := by
  intro d hd
  have he : p * x + h * d.1 + t * (p * y + h * d.2) ≡
      p * (x + t * y) + 2 * h * (u + p ^ (N + 1) * v) [ZMOD p ^ (N + 2)] := by
    apply Int.modEq_iff_dvd.mpr
    convert ht.mul_right (h * (u - v) * (1 - p ^ (N + 1))) using 1
    simp [d, splitDigits]
    ring
  have he' : p * x + h * d.1 - t * (p * y + h * d.2) ≡
      p * (x - t * y) + 2 * h * (v + p ^ (N + 1) * u) [ZMOD p ^ (N + 2)] := by
    apply Int.modEq_iff_dvd.mpr
    convert ht.mul_right (h * (v - u) * (1 - p ^ (N + 1))) using 1
    simp [d, splitDigits]
    ring
  exact (he.mul he').dvd_iff.mp ((factor_mod ht _ _).mpr hd)

private lemma exists_digits (hp : Prime p) {h : ℤ} (hh : ¬ p ∣ h) (N : ℕ) :
    ∃ f : ℤ × ℤ →+ ℤ × ℤ, ∀ x y u v : ℤ, (u = 0 ∨ ¬ p ∣ u) → (v = 0 ∨ ¬ p ∣ v) →
      p ^ (N + 2) ∣ (p * x + h * (f (u, v)).1) ^ 2 + (p * y + h * (f (u, v)).2) ^ 2 →
        (u = 0 ∧ v = 0) ∨ (p ^ N ∣ x ^ 2 + y ^ 2 ∧ ¬ (x = 0 ∧ y = 0)) := by
  by_cases hroot : ∃ t : ℤ, p ^ (N + 2) ∣ t ^ 2 + 1
  · obtain ⟨t, ht⟩ := hroot
    refine ⟨splitDigits t (p ^ (N + 1)), fun x y u v hu hv hd => ?_⟩
    have hc : ¬ p ∣ 2 * h := fun h' => (hp.dvd_or_dvd h').elim (root_odd hp ht) hh
    have hprod := split_factors ht x y u v h hd
    have ht' := (pow_dvd_pow p (by omega : N ≤ N + 2)).trans ht
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [mul_comm] at hprod
        obtain ⟨hx, hn⟩ := swapped hp hc hv (Or.inl rfl) hprod
        refine Or.inr ⟨(factor_mod ht' _ _).mp (hx.mul_right _), ?_⟩
        rintro ⟨rfl, rfl⟩
        simp at hn
    · obtain ⟨hy, hn⟩ := swapped hp hc hu hv hprod
      refine Or.inr ⟨(factor_mod ht' _ _).mp (hy.mul_left _), ?_⟩
      rintro ⟨rfl, rfl⟩
      simp at hn
  · refine ⟨AddMonoidHom.id _, fun x y u v hu hv hd => Or.inl ⟨?_, ?_⟩⟩
    · refine hu.resolve_right fun hu' => hroot (root_of_norm hp ?_ hd)
      change ¬ p ∣ p * x + h * u
      rw [dvd_add_right (dvd_mul_right _ _)]
      exact fun h' => (hp.dvd_or_dvd h').elim hh hu'
    · rw [add_comm (_ ^ 2) (_ ^ 2)] at hd
      refine hv.resolve_right fun hv' => hroot (root_of_norm hp ?_ hd)
      change ¬ p ∣ p * y + h * v
      rw [dvd_add_right (dvd_mul_right _ _)]
      exact fun h' => (hp.dvd_or_dvd h').elim hh hv'

/-- Squared length is homogeneous of degree two under integer scaling. -/
public lemma sqLen_smul (a : ℤ) (x : ℤ × ℤ) : sqLen (a • x) = a ^ 2 * sqLen x := by
  simp [sqLen, mul_pow, mul_add]

/-- Translating an integer pair by a multiple of the modulus preserves the
squared length modulo that integer. -/
public lemma sqLen_mod (m : ℤ) (x y : ℤ × ℤ) :
    sqLen (x + m • y) ≡ sqLen x [ZMOD m] := by
  have e (a b : ℤ) : a + m * b ≡ a [ZMOD m] := Int.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  exact ((e x.1 y.1).pow 2).add ((e x.2 y.2).pow 2)

-- Multiply the digits by the square of the prime-to-p part to preserve the other moduli.
private lemma digit_map {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    ∃ f : ℤ × ℤ →+ ℤ × ℤ, ∀ (z : ℤ × ℤ) (u v : ℤ),
      (u = 0 ∨ ¬ (p : ℤ) ∣ u) → (v = 0 ∨ ¬ (p : ℤ) ∣ v) →
      ((m * p : ℕ) : ℤ) ^ 2 ∣ sqLen ((p : ℤ) • z + f (u, v)) →
        (m : ℤ) ^ 2 ∣ sqLen z ∧ (z = 0 → u = 0 ∧ v = 0) := by
  obtain ⟨a, h, hc, hm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hc' : ¬ (p : ℤ) ∣ (h : ℤ) ^ 2 :=
    fun he => hc (Int.natCast_dvd_natCast.mp (hp'.dvd_of_dvd_pow he))
  have hcop := hp'.irreducible.coprime_iff_not_dvd.mpr hc'
  obtain ⟨f, hf⟩ := exists_digits hp' hc' (a * 2)
  refine ⟨(h : ℤ) ^ 2 • f, fun z u v hu hv hd => ?_⟩
  change _ ∣ sqLen ((p : ℤ) • z + (h : ℤ) ^ 2 • f (u, v)) at hd
  rw [Nat.cast_mul, mul_pow] at hd
  have hm2 : (m : ℤ) ^ 2 = (p : ℤ) ^ (a * 2) * (h : ℤ) ^ 2 := by
    rw [hm', Nat.cast_mul, Nat.cast_pow, mul_pow, pow_mul]
  have hb := hd
  rw [hm2, mul_right_comm, ← pow_add] at hb
  have h1 := (dvd_mul_right _ _).trans hb
  have h2 := (sqLen_mod _ _ _).dvd_iff.mp ((dvd_mul_left _ _).trans hb)
  rw [sqLen_smul] at h2
  rcases hf z.1 z.2 u v hu hv h1 with ⟨rfl, rfl⟩ | ⟨h0, hne⟩
  · rw [show ((0, 0) : ℤ × ℤ) = 0 by rfl, map_zero, smul_zero, add_zero, sqLen_smul,
      mul_comm ((m : ℤ) ^ 2), mul_dvd_mul_iff_left (pow_ne_zero _ hp'.ne_zero)] at hd
    exact ⟨hd, fun _ => ⟨rfl, rfl⟩⟩
  · rw [hm2]
    refine ⟨hcop.pow_left.mul_dvd h0 (hcop.symm.pow_right.dvd_of_dvd_mul_left h2), ?_⟩
    exact fun he => (hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩).elim

private lemma digit_diff {p : ℕ} (a b : Fin p) :
    (a.val : ℤ) - b.val = 0 ∨ ¬ (p : ℤ) ∣ (a.val : ℤ) - b.val := by
  apply or_iff_not_imp_right.mpr
  intro h
  have he := (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (not_not.mp h))).eq_of_lt_of_lt
    b.isLt a.isLt
  rw [he, sub_self]

/-- Multiplying a positive denominator by any prime refines a separated grid
to one at the new denominator, retaining every old pair scaled by the prime. -/
public theorem Net.refine_prime {m p : ℕ} {A : Finset (ℤ × ℤ)} (hA : Net m A)
    (hm : 0 < m) (hp : p.Prime) :
    ∃ B, Net (m * p) B ∧ ∀ x ∈ A, (p : ℤ) • x ∈ B := by
  obtain ⟨f, hf⟩ := digit_map hm hp
  let I := A ×ˢ (Finset.univ : Finset (Fin p × Fin p))
  let g (i : (ℤ × ℤ) × Fin p × Fin p) :=
    (p : ℤ) • i.1 + f (i.2.1.val, i.2.2.val)
  have he : ∀ i ∈ I, ∀ j ∈ I, ((m * p : ℕ) : ℤ) ^ 2 ∣ sqLen (g i - g j) → i = j := by
    rintro ⟨x, a, b⟩ hi ⟨y, c, d⟩ hj hd
    dsimp only [g] at hd
    rw [add_sub_add_comm, ← smul_sub, ← map_sub, Prod.mk_sub_mk] at hd
    obtain ⟨hxy, hu⟩ := hf _ _ _ (digit_diff a c) (digit_diff b d) hd
    have eq := hA.2 x (Finset.mem_product.mp hi).1 y (Finset.mem_product.mp hj).1 hxy
    obtain ⟨ha, hb⟩ := hu (sub_eq_zero.mpr eq)
    exact Prod.ext eq (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  refine ⟨I.image g, ⟨?_, ?_⟩, ?_⟩
  · have hcard : (I.image g).card = I.card := Finset.card_image_iff.mpr fun i hi j hj hij =>
      he i hi j hj (by simp [hij, sqLen])
    rw [hcard]
    simp [I, Finset.card_product, hA.1, sq, mul_mul_mul_comm]
  · intro x hx y hy hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (he _ hi _ hj hd)
  · intro x hx
    let z : Fin p := ⟨0, hp.pos⟩
    refine Finset.mem_image.mpr ⟨(x, z, z), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
    simp only [g, z, Nat.cast_zero]
    rw [show ((0, 0) : ℤ × ℤ) = 0 by rfl, map_zero, add_zero]

end MathlibExt.Geometry.Steinhaus
