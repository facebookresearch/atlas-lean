/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Int.Interval

/-!
# Rationality of decimal expansions with digits zero and one

The decimal tails multiplied by the denominator of a rational value are integers in a fixed
interval. Equal tails force equal subsequent digits. The resulting eventual period yields a
polynomial numerator after multiplication by `1 - X^h` over any field.
-/

open scoped RatFunc LaurentSeries PowerSeries Polynomial

namespace AutomaticDecimalTranscendence

private noncomputable def tail (u : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑' j, (u (m + j) : ℝ) * (10 : ℝ)⁻¹ ^ j

private theorem tails (u : ℕ → ℕ) (hu : ∀ i, u i ≤ 1) (m : ℕ) :
    0 ≤ tail u m ∧ tail u m ≤ 2 ∧ tail u (m + 1) = 10 * (tail u m - u m) := by
  let f (i : ℕ) := (u (m + i) : ℝ) * (10 : ℝ)⁻¹ ^ i
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have hb (i : ℕ) : f i ≤ (10 : ℝ)⁻¹ ^ i :=
    mul_le_of_le_one_left (by positivity) (by exact_mod_cast hu _)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 10⁻¹) (by norm_num)
  have hs := Summable.of_nonneg_of_le hf hb hg
  refine ⟨tsum_nonneg hf, (hs.tsum_le_tsum hb hg).trans ?_, ?_⟩
  · rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have h : tail u m = (u m : ℝ) + (10 : ℝ)⁻¹ * tail u (m + 1) := by
      change ∑' j, f j = _
      rw [hs.tsum_eq_zero_add, tail, ← tsum_mul_left]
      congr 1
      · simp [f]
      · apply tsum_congr
        intro j
        unfold f
        rw [show m + (j + 1) = m + 1 + j by omega, pow_succ]
        ring
    rw [h]
    ring

private theorem repeated_tail (u : ℕ → ℕ) (hu : ∀ i, u i ≤ 1) (q : ℚ) (h : tail u 0 = q) :
    ∃ m n, m < n ∧ tail u m = tail u n := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he (m : ℕ) : ∃ i : ℤ, (i : ℝ) = q.den * tail u m := by
    induction m with
    | zero =>
      refine ⟨q.num, ?_⟩
      rw [h, Rat.cast_def, mul_div_cancel₀ _ hd.ne']
    | succ m ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨10 * (i - q.den * (u m : ℤ)), ?_⟩
      rw [(tails u hu m).2.2]
      push_cast
      rw [hi]
      ring
  choose v hv using he
  have hmem : Set.MapsTo v Set.univ (Set.Icc (0 : ℤ) (2 * q.den)) := by
    intro m _
    have h0 := tails u hu m
    have h1 : (0 : ℝ) ≤ v m := (hv m).symm ▸ mul_nonneg hd.le h0.1
    have h2 : (v m : ℝ) ≤ 2 * q.den := by
      rw [hv, mul_comm]
      exact mul_le_mul_of_nonneg_right h0.2.1 hd.le
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨m, _, n, _, hmn, heq⟩ :=
    Set.infinite_univ.exists_lt_map_eq_of_mapsTo hmem (Set.finite_Icc _ _)
  refine ⟨m, n, hmn, mul_left_cancel₀ hd.ne' ?_⟩
  rw [← hv, ← hv, heq]

private theorem period (u : ℕ → ℕ) (hu : ∀ i, u i ≤ 1) (q : ℚ) (h : tail u 0 = q) :
    ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, u (n + d) = u n := by
  obtain ⟨m, n, hmn, he⟩ := repeated_tail u hu q h
  have digit (i j : ℕ) (hij : tail u i = tail u j) : u i = u j := by
    obtain ⟨_, _, hi⟩ := tails u hu i
    obtain ⟨_, _, hj⟩ := tails u hu j
    have h1 := tails u hu (i + 1)
    have h2 := tails u hu (j + 1)
    rcases lt_trichotomy (u i) (u j) with hlt | heq | hgt
    · have : (u i : ℝ) + 1 ≤ u j := by exact_mod_cast hlt
      linarith [h1.2.1, h2.1]
    · exact heq
    · have : (u j : ℝ) + 1 ≤ u i := by exact_mod_cast hgt
      linarith [h1.1, h2.2.1]
  have hs (k : ℕ) : tail u (m + k) = tail u (n + k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, (tails u hu _).2.2, (tails u hu (n + k)).2.2,
        digit _ _ ih, ih]
  refine ⟨m, n - m, by omega, ?_⟩
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show m + k + (n - m) = n + k by omega]
  exact (digit _ _ (hs k)).symm

private theorem rational_series {K : Type} [Field K] (F : K⟦X⟧) (N d : ℕ) (hd : 0 < d)
    (h : ∀ n ≥ N, PowerSeries.coeff (n + d) F = PowerSeries.coeff n F) :
    (F : K⸨X⸩) ∈ Set.range (algebraMap K⟮X⟯ K⸨X⸩) := by
  let Q : K[X] := 1 - Polynomial.X ^ d
  have hq : Q ≠ 0 := by
    intro he
    have hn := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow] at hn
    omega
  let G := (Q : K⟦X⟧) * F
  let P := PowerSeries.trunc (N + d) G
  have he : G = (P : K⟦X⟧) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · unfold G Q
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
        sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        sub_eq_zero]
      have hh := h (n - d) (by omega)
      rwa [Nat.sub_add_cancel (show d ≤ n by omega)] at hh
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ K) he
  unfold G at hm
  rw [map_mul, RatFunc.coe_coe, RatFunc.coe_coe] at hm
  refine ⟨(P : K⟮X⟯) / Q, ?_⟩
  have hn : algebraMap K⟮X⟯ K⸨X⸩ (Q : K⟮X⟯) ≠ 0 :=
    (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero hq)
  rw [map_div₀, ← hm, mul_div_cancel_left₀ _ hn]

/-- If the real sum of a sequence `u` of zeros and ones weighted by `10⁻ⁱ`, starting at zero,
is rational, then the series with those coefficients over any field `K` represents a rational
function in the Laurent series field. -/
public theorem rational_of_decimal (K : Type) [Field K] (u : ℕ → ℕ) (hu : ∀ i, u i ≤ 1)
    (q : ℚ) (h : (∑' i, (u i : ℝ) * (10 : ℝ)⁻¹ ^ i) = q) :
    (PowerSeries.mk (fun i => (u i : K)) : K⸨X⸩) ∈ Set.range (algebraMap K⟮X⟯ K⸨X⸩) := by
  have ht : tail u 0 = q := by simpa only [tail, Nat.zero_add] using h
  obtain ⟨N, d, hd, he⟩ := period u hu q ht
  exact rational_series _ N d hd (fun n hn => by simp only [PowerSeries.coeff_mk, he n hn])

end AutomaticDecimalTranscendence
