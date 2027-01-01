/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.RepdigitRothBounds

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Exceptional positions at or above half the length

After scaling the root by nine, each long string of repeated low digits
gives a congruence to a fixed integer C. Within one residue class the
geometric cofactor has bounded valuations at both two and five.
-/

open Finset Real

namespace MathlibExt.NumberTheory.NearRepdigit

variable {a n m l : ℕ} {C : ℤ}

private lemma cancel_prime {p : ℕ} (hp : Nat.Prime p) (hp10 : p ∣ 10)
    {L D K : ℤ} (hK : K ≠ 0) (hsmall : K.natAbs < p ^ a)
    (hL : L ^ l ≡ K [ZMOD (10 : ℤ) ^ a]) (hl : 0 < l)
    (hprod : (10 : ℤ) ^ n ∣ L * D) : p ^ (n - a) ∣ D.natAbs := by
  have hd (k : ℕ) : (p : ℤ) ^ k ∣ (10 : ℤ) ^ k :=
    pow_dvd_pow_of_dvd (by exact_mod_cast hp10) k
  have hn : ¬ p ^ a ∣ L.natAbs := by
    intro h
    have h' : (p : ℤ) ^ a ∣ L := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact h
    have hk := (hL.of_dvd (hd a)).dvd_iff.mp (h'.trans (dvd_pow_self _ hl.ne'))
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hk
    exact hsmall.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hK) hk)
  have h0 : L.natAbs ≠ 0 := fun h ↦ hn (h.symm ▸ dvd_zero _)
  by_cases hd0 : D.natAbs = 0
  · rw [hd0]
    exact dvd_zero _
  have h := (hd n).trans hprod
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero h0 hd0), Nat.factorization_mul h0 hd0,
    Finsupp.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization h0] at hn
  rw [hp.pow_dvd_iff_le_factorization hd0]
  omega

private lemma root_difference {z Y : ℤ} (hl : 0 < l) (hC : C ≠ 0)
    (ha : ((l : ℤ) ^ l * C ^ (l - 1)).natAbs < 2 ^ a) (han : a ≤ n)
    (hY : Y ^ l ≡ C [ZMOD (10 : ℤ) ^ n]) (hz : z ^ l ≡ C [ZMOD (10 : ℤ) ^ n])
    (hres : Y ≡ z [ZMOD (10 : ℤ) ^ a]) :
    (10 : ℤ) ^ (n - a) ∣ Y - z := by
  let L := ∑ i ∈ range l, Y ^ i * z ^ (l - 1 - i)
  have hprod : (10 : ℤ) ^ n ∣ L * (Y - z) := by
    rw [show L * (Y - z) = _ from geom_sum₂_mul Y z l]
    exact Int.modEq_iff_dvd.mp (hz.trans hY.symm)
  have hsum : L ≡ (l : ℤ) * z ^ (l - 1) [ZMOD (10 : ℤ) ^ a] := by
    calc
      L ≡ ∑ _i ∈ range l, z ^ (l - 1) [ZMOD (10 : ℤ) ^ a] := by
        refine Int.ModEq.sum fun i hi ↦ ?_
        have hi' := mem_range.mp hi
        rw [show z ^ (l - 1) = z ^ i * z ^ (l - 1 - i) by
          rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ l - 1)]]
        exact (hres.pow i).mul (Int.ModEq.refl _)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hL : L ^ l ≡ (l : ℤ) ^ l * C ^ (l - 1) [ZMOD (10 : ℤ) ^ a] := by
    apply (hsum.pow l).trans
    rw [mul_pow, ← pow_mul, mul_comm (l - 1), pow_mul]
    exact (Int.ModEq.refl _).mul ((hz.of_dvd (pow_dvd_pow _ han)).pow _)
  have hk : (l : ℤ) ^ l * C ^ (l - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by positivity)) (pow_ne_zero _ hC)
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, show (10 : ℤ).natAbs = 2 * 5 from rfl,
    mul_pow]
  apply (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)).mul_dvd_of_dvd_of_dvd
  · exact cancel_prime Nat.prime_two (by decide) hk ha hL hl hprod
  · exact cancel_prime (by decide : Nat.Prime 5) (by decide) hk
      (ha.trans_le (Nat.pow_le_pow_left (by decide) _)) hL hl hprod

private lemma log_precision {x : ℕ} (hx : 0 < x) (hl : 3 ≤ l) (hg : m ≤ n + n)
    (hm : 60 * (a + 1) < m) (hb : x ^ l < 10 ^ m) :
    7 / 5 * log ((9 * x : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) * log 10 := by
  have h9 : (9 * x) ^ 3 < 10 ^ (m + 3) := by
    rw [mul_pow, add_comm m, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) ((Nat.pow_le_pow_right hx hl).trans hb.le)
      (by positivity)
  have ht := log_lt_log (by positivity : (0 : ℝ) < ((9 * x : ℕ) : ℝ) ^ 3)
    (show ((9 * x : ℕ) : ℝ) ^ 3 < (10 : ℝ) ^ (m + 3) by exact_mod_cast h9)
  rw [log_pow, log_pow] at ht
  have hi : 7 * (m + 3 : ℝ) ≤ 15 * ((n - a : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 7 * (m + 3) ≤ 15 * (n - a))
  push_cast at ht
  push_cast
  linarith [mul_le_mul_of_nonneg_right hi (log_pos (by norm_num : (1 : ℝ) < 10)).le]

private lemma finite_class (hl : 3 ≤ l) (hC : C ≠ 0)
    (ha : ((l : ℤ) ^ l * C ^ (l - 1)).natAbs < 2 ^ a) (j : Fin (10 ^ a)) :
    Set.Finite {x : ℕ | 0 < x ∧ (9 * x) % 10 ^ a = j.val ∧
      ∃ m n : ℕ, m ≤ n + n ∧ 60 * (a + 1) < m ∧ x ^ l < 10 ^ m ∧
        ((9 * x : ℕ) : ℤ) ^ l ≡ C [ZMOD (10 : ℤ) ^ n]} := by
  let S := {x : ℕ | 0 < x ∧ (9 * x) % 10 ^ a = j.val ∧
    ∃ m n : ℕ, m ≤ n + n ∧ 60 * (a + 1) < m ∧ x ^ l < 10 ^ m ∧
      ((9 * x : ℕ) : ℤ) ^ l ≡ C [ZMOD (10 : ℤ) ^ n]}
  change S.Finite
  by_contra hinf
  have hinf' : S.Infinite := hinf
  let P (z u : ℕ) := ∃ x : ℕ, x ∈ S ∧ z = 9 * x ∧
    (z : ℤ) ^ l ≡ C [ZMOD (10 : ℤ) ^ (u + a)] ∧
    7 / 5 * log z ≤ (u : ℝ) * log 10
  have hs : ∀ z u, P z u → 7 / 5 * log z ≤ (u : ℝ) * log 10 := by
    rintro _ _ ⟨_, _, _, _, h⟩
    exact h
  have hl' : 0 < l := by omega
  have hroot : ∀ t B : ℕ, ∃ Y : ℤ, Y ^ l ≡ C [ZMOD (10 : ℤ) ^ B] ∧
      ∀ z u : ℕ, P z u → u ≤ t → (10 : ℤ) ^ u ∣ Y - z := by
    intro t B
    let k := t + a + B
    obtain ⟨y, ⟨_, hy, m, n, hg, _, hb, hr⟩, hbig⟩ := hinf'.exists_gt (10 ^ (k + k))
    have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
      ((hbig.trans_le (Nat.le_self_pow hl'.ne' y)).trans hb)
    unfold k at hk
    refine ⟨(9 * y : ℕ), hr.of_dvd (pow_dvd_pow _ (by omega)), ?_⟩
    rintro z u ⟨x, hx, rfl, hz, _⟩ hut
    have hr' := hr.of_dvd (pow_dvd_pow _ (by omega : u + a ≤ n))
    have hres : ((9 * y : ℕ) : ℤ) ≡ ((9 * x : ℕ) : ℤ) [ZMOD (10 : ℤ) ^ a] := by
      have hmod : 9 * y ≡ 9 * x [MOD 10 ^ a] := hy.trans hx.2.1.symm
      exact_mod_cast Int.natCast_modEq_iff.mpr hmod
    simpa only [Nat.add_sub_cancel] using
      root_difference hl' hC ha (by omega) hr' hz hres
  obtain ⟨N, hN⟩ := bounded_reciprocal_approximations hl' hC P hs hroot
  obtain ⟨x, hx, hbig⟩ := hinf'.exists_gt N
  obtain ⟨m, n, hg, hm, hb, hr⟩ := hx.2.2
  have hp : P (9 * x) (n - a) := by
    refine ⟨x, hx, rfl, ?_, log_precision hx.1 hl hg hm hb⟩
    rwa [Nat.sub_add_cancel (by omega : a ≤ n)]
  have := hN _ _ hp
  omega

/-- For l ≥ 3 and a nonzero natural c, only finitely many natural roots x
satisfy 10^n ∣ 9x^l + c with x^l < 10^m and m ≤ 2n for some m and n. -/
public theorem finite_large_positions (hl : 3 ≤ l) {c : ℕ} (hc : 0 < c) :
    Set.Finite {x : ℕ | ∃ m n : ℕ, m ≤ n + n ∧ x ^ l < 10 ^ m ∧
      (10 : ℤ) ^ n ∣ 9 * (x : ℤ) ^ l + c} := by
  let C : ℤ := -(c : ℤ) * 9 ^ (l - 1)
  have hC : C ≠ 0 := by unfold C; exact mul_ne_zero (by simp [hc.ne']) (by positivity)
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ((l : ℤ) ^ l * C ^ (l - 1)).natAbs
    (by decide : 1 < 2)
  have hf := Set.finite_iUnion (finite_class hl hC ha)
  apply ((Set.finite_Iio (10 ^ (60 * (a + 1)))).union hf).subset
  rintro x ⟨m, n, hg, hb, hd⟩
  rcases lt_or_ge x (10 ^ (60 * (a + 1))) with hx | hx
  · exact Or.inl hx
  have hm := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    ((hx.trans (Nat.le_self_pow (by omega : l ≠ 0) x)).trans_lt hb)
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨_, Nat.mod_lt (9 * x) (by positivity)⟩,
    lt_of_lt_of_le (by positivity) hx, rfl, m, n, hg, hm, hb, ?_⟩)
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  have he : (9 : ℤ) ^ l = 9 * 9 ^ (l - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
  push_cast
  rw [mul_pow, he, show 9 * 9 ^ (l - 1) * (x : ℤ) ^ l - C =
    (9 * (x : ℤ) ^ l + c) * 9 ^ (l - 1) by unfold C; ring]
  exact dvd_mul_of_dvd_left hd _

end MathlibExt.NumberTheory.NearRepdigit
