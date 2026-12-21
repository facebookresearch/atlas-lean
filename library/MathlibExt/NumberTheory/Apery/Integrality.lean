/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following development:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Integrality.lean
-/
module

public import MathlibExt.NumberTheory.Apery.Sequences
public import Mathlib.NumberTheory.Chebyshev
import all MathlibExt.NumberTheory.Apery.Sequences

/-!
# Denominator bounds for the Apéry sequences

Multiplying either sequence by twice the cube of the interval lcm clears its denominators.
-/

public section

namespace Apery

open Internal

local notation "ℓ" => Nat.lcmUpto

private theorem choose_trinomial (n m k : ℕ) (hmk : m ≤ k) :
    (n + m).choose m * (n + k).choose (k - m) =
      k.choose m * (n + k).choose k := by
  have h' := Nat.choose_mul (n := n + k) (k := k) (s := k - m) (by omega)
  rw [show n + k - (k - m) = n + m by omega,
    show k - (k - m) = m by omega, Nat.choose_symm hmk] at h'
  simpa only [mul_comm] using h'.symm

/-- Key divisibility for the re-organization. -/
private theorem mul_choose_dvd_lcm_mul_binomials (n m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n) :
    m * (n+m).choose m
      ∣ ℓ n * (n.choose k) * ((n+k).choose k) := by
  have hdvd : m * k.choose m ∣ ℓ n :=
    dvd_trans (Chebyshev.mul_choose_dvd_lcmUpto (ne_of_gt hm) hmk) (Nat.lcmUpto_dvd_lcmUpto hkn)
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t * (n.choose k) * ((n+k).choose (k-m)), ?_⟩
  have key := choose_trinomial n m k hmk
  have e : m * k.choose m * t * (n.choose k) * ((n+k).choose k)
      = m * t * (n.choose k) * (k.choose m * (n+k).choose k) := by ring
  have e2 : m * (n+m).choose m * (t * (n.choose k) * ((n+k).choose (k-m)))
      = m * t * (n.choose k)
        * ((n+m).choose m * (n+k).choose (k-m)) := by ring
  rw [ht, e, e2, key]

/-- Per-summand divisibility. -/
private theorem summand_dvd (n m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n) :
    m^3 * (n.choose m) * ((n+m).choose m)
      ∣ (ℓ n)^3 * (n.choose k)^2 * (((n+k).choose k)^2) := by
  have hmn := hmk.trans hkn
  have d1 : m * (n.choose m) ∣ ℓ n * (n.choose k) :=
    dvd_mul_of_dvd_left (Chebyshev.mul_choose_dvd_lcmUpto (ne_of_gt hm) hmn) _
  have d2 : m * ((n+m).choose m)
      ∣ ℓ n * (n.choose k) * ((n+k).choose k) :=
    mul_choose_dvd_lcm_mul_binomials n m k hm hmk hkn
  have hm0 : m ∣ ℓ n := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hm, hmn⟩)
  have d3 : m ∣ ℓ n * ((n+k).choose k) :=
    dvd_mul_of_dvd_left hm0 _
  have h := mul_dvd_mul (mul_dvd_mul d1 d2) d3
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  linear_combination hq

/-- `2ℓₙ³aₙ` is a natural number. -/
theorem a_integral (n : ℕ) :
    ∃ A : ℕ, 2 * (Nat.lcmUpto n : ℝ) ^ 3 * a n = (A : ℝ) := by
  let A := Nat.aperyNumber n
  have hA : a n = (A : ℝ) := a_eq_natCast n
  refine ⟨2 * (ℓ n)^3 * A, ?_⟩
  rw [hA]
  norm_cast

/-- Per-summand integrality of the double sum. -/
private theorem double_term_integral (n k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hkn : k ≤ n) :
    ∃ Z : ℤ, 2 * ((ℓ n : ℕ):ℝ)^3 * companionSummand n k m = (Z:ℝ) := by
  obtain ⟨q, hq⟩ := summand_dvd n m k hm hmk hkn
  have hDpos : 0 < m^3 * (n.choose m) * ((n+m).choose m) := by
    have h1 : (0:ℕ) < m^3 := pow_pos (by omega) 3
    have h2 : (0:ℕ) < n.choose m := Nat.choose_pos (by omega)
    have h3 : (0:ℕ) < (n+m).choose m := Nat.choose_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hD0 : ((m^3 * (n.choose m) * ((n+m).choose m) : ℕ):ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt hDpos
  have eN : (((ℓ n)^3 * (n.choose k)^2 * (((n+k).choose k)^2) : ℕ) : ℝ)
      = ((ℓ n : ℕ):ℝ)^3 * binomialSummand n k := by
    unfold binomialSummand
    push_cast
    ring
  have eD : ((m^3 * (n.choose m) * ((n+m).choose m) : ℕ) : ℝ)
      = (m:ℝ)^3 * ((n.choose m : ℕ):ℝ) * (((n+m).choose m : ℕ) : ℝ) := by
    push_cast
    ring
  have hq' : ((ℓ n : ℕ):ℝ)^3 * binomialSummand n k
      = ((m:ℝ)^3 * ((n.choose m : ℕ):ℝ) * (((n+m).choose m : ℕ) : ℝ))
        * (q:ℝ) := by
    rw [← eN, ← eD]
    exact_mod_cast hq
  have hm3 : (m:ℝ)^3 * ((n.choose m : ℕ):ℝ)
      * (((n+m).choose m : ℕ) : ℝ) ≠ 0 := by
    rw [← eD]
    exact hD0
  have hval : ((ℓ n : ℕ):ℝ)^3 * binomialSummand n k
      / ((m:ℝ)^3 * ((n.choose m : ℕ):ℝ) * (((n+m).choose m : ℕ) : ℝ))
      = ((q:ℕ):ℝ) := by
    rw [hq', div_eq_iff hm3]
    ring
  have h2D0 : (2:ℝ) * (m:ℝ)^3 * ((n.choose m : ℕ):ℝ)
      * (((n+m).choose m : ℕ) : ℝ) ≠ 0 := by
    have e : (2:ℝ) * (m:ℝ)^3 * ((n.choose m : ℕ):ℝ)
        * (((n+m).choose m : ℕ) : ℝ)
        = 2 * ((m:ℝ)^3 * ((n.choose m : ℕ):ℝ)
          * (((n+m).choose m : ℕ) : ℝ)) := by ring
    rw [e]
    exact mul_ne_zero (by norm_num) hm3
  refine ⟨(-1)^(m+1) * (q:ℤ), ?_⟩
  have hkey : (2:ℝ) * ((ℓ n : ℕ):ℝ)^3 * ((-1:ℝ)^(m+1) * binomialSummand n k)
      = (-1:ℝ)^(m+1) * (q:ℝ)
        * (2 * ((m:ℝ)^3 * ((n.choose m : ℕ):ℝ)
          * (((n+m).choose m : ℕ) : ℝ))) := by
    linear_combination 2 * (-1:ℝ)^(m+1) * hq'
  unfold companionSummand
  push_cast
  rw [← mul_div_assoc, div_eq_iff h2D0]
  linear_combination hkey

/-- `2ℓₙ³bₙ ∈ ℤ`. -/
theorem b_integral (n : ℕ) :
    ∃ Z : ℤ, 2 * (Nat.lcmUpto n : ℝ) ^ 3 * b n = (Z : ℝ) := by
  have haz : ∃ Z : ℤ,
      2 * ((ℓ n : ℕ):ℝ)^3 * (a n * cubicPartialSum n) = (Z:ℝ) := by
    let A := Nat.aperyNumber n
    have hA : a n = (A : ℝ) := a_eq_natCast n
    have hsum : 2 * ((ℓ n : ℕ):ℝ)^3 * (a n * cubicPartialSum n)
        = ∑ j ∈ Finset.Icc 1 n,
          2 * ((ℓ n : ℕ):ℝ)^3 * (A:ℝ) / ((j:ℝ))^3 := by
      have e : ∀ j ∈ Finset.Icc 1 n,
          (2 * ((ℓ n : ℕ):ℝ)^3 * (A:ℝ)) * ((1:ℝ) / ((j:ℝ))^3)
          = 2 * ((ℓ n : ℕ):ℝ)^3 * (A:ℝ) / ((j:ℝ))^3 := fun j _ => by ring
      rw [hA, show (2:ℝ) * ((ℓ n:ℕ):ℝ)^3 * ((A:ℝ) * cubicPartialSum n)
          = (2 * ((ℓ n:ℕ):ℝ)^3 * (A:ℝ)) * cubicPartialSum n from by ring]
      rw [cubicPartialSum_eq_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl e
    have hjterm : ∀ j ∈ Finset.Icc 1 n, ∃ N : ℕ,
        2 * ((ℓ n : ℕ):ℝ)^3 * (A:ℝ) / ((j:ℝ))^3 = ((N:ℕ):ℝ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨Q, hQ⟩ := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr hj)
      refine ⟨2 * A * Q^3, ?_⟩
      have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hQc : ((ℓ n : ℕ):ℝ) = (j:ℝ) * (Q:ℝ) := by exact_mod_cast hQ
      rw [hQc]
      push_cast
      field_simp
    have hjterm' : ∀ j, ∃ N : ℕ, j ∈ Finset.Icc 1 n →
        2 * ((ℓ n : ℕ):ℝ)^3 * (A:ℝ) / ((j:ℝ))^3 = ((N:ℕ):ℝ) := by
      intro j
      by_cases hj : j ∈ Finset.Icc 1 n
      · obtain ⟨N, hN⟩ := hjterm j hj
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose N hN using hjterm'
    refine ⟨((∑ j ∈ Finset.Icc 1 n, N j : ℕ):ℤ), ?_⟩
    rw [hsum]
    trans ∑ j ∈ Finset.Icc 1 n, (((N j : ℕ)):ℝ)
    · exact Finset.sum_congr rfl (fun j hj => hN j hj)
    · simp only [Int.cast_natCast, Nat.cast_sum, Int.cast_sum]
  have hdouble : ∃ Z : ℤ, 2 * ((ℓ n : ℕ):ℝ)^3
      * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, companionSummand n k m)
      = (Z:ℝ) := by
    have hper : ∀ k ∈ Finset.Icc 1 n, ∀ m ∈ Finset.Icc 1 k, ∃ Z : ℤ,
        2 * ((ℓ n : ℕ):ℝ)^3 * companionSummand n k m = (Z:ℝ) := by
      intro k hk m hm
      rw [Finset.mem_Icc] at hk hm
      exact double_term_integral n k m hm.1 hm.2 hk.2
    have hdist : 2 * ((ℓ n : ℕ):ℝ)^3
        * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, companionSummand n k m)
        = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
          2 * ((ℓ n : ℕ):ℝ)^3 * companionSummand n k m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
    have hper' : ∀ k m, ∃ Z : ℤ, k ∈ Finset.Icc 1 n → m ∈ Finset.Icc 1 k →
        2 * ((ℓ n : ℕ):ℝ)^3 * companionSummand n k m = (Z:ℝ) := by
      intro k m
      by_cases hk : k ∈ Finset.Icc 1 n
      · by_cases hm : m ∈ Finset.Icc 1 k
        · obtain ⟨Z, hZ⟩ := hper k hk m hm
          exact ⟨Z, fun _ _ => hZ⟩
        · exact ⟨0, fun _ h => absurd h hm⟩
      · exact ⟨0, fun h _ => absurd h hk⟩
    choose Z hZ using hper'
    refine ⟨∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, Z k m, ?_⟩
    rw [hdist]
    trans ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, ((Z k m : ℤ):ℝ)
    · apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro m hm
      exact hZ k m hk hm
    · have einner : ∀ k ∈ Finset.Icc 1 n,
          (∑ m ∈ Finset.Icc 1 k, ((Z k m : ℤ):ℝ))
            = ((∑ m ∈ Finset.Icc 1 k, Z k m : ℤ):ℝ) := by
        intro k _
        rw [Int.cast_sum]
      rw [Finset.sum_congr rfl einner, ← Int.cast_sum]
  obtain ⟨Z1, h1⟩ := haz
  obtain ⟨Z2, h2⟩ := hdouble
  refine ⟨Z1 + Z2, ?_⟩
  rw [b_def]
  rw [mul_add, h1, h2]
  norm_cast


end Apery
