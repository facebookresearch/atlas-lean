/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counts of separated points and dyadic sums
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoPack

open MeasureTheory Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- In a finite-dimensional real inner product space with an additive Haar measure, an `m`-separated
finite set in the closed ball of radius `t` about zero has at most `(1 + 2t/m)^dim` points when
`m > 0` and `t ≥ 0`. -/
theorem card_le_of_separated (μ : Measure V) [μ.IsAddHaarMeasure] (P : Finset V) {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hP : ∀ p ∈ P, ‖p‖ ≤ t)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → m ≤ ‖p - q‖) :
    (P.card : ℝ) ≤ (1 + 2 * t / m) ^ Module.finrank ℝ V := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : P.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    have h1 : (1 : ℝ) ≤ (1 + 2 * t / m) ^ Module.finrank ℝ V :=
      one_le_pow₀ (by have : 0 ≤ 2 * t / m := by positivity
                      linarith)
    calc (P.card : ℝ) ≤ 1 := by exact_mod_cast this
      _ ≤ _ := h1
  set k := Module.finrank ℝ V
  have hdisj : (P : Set V).PairwiseDisjoint fun p => ball p (m / 2) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h1 := hsep p hp q hq hpq
    have : ‖p - q‖ < m := by
      calc ‖p - q‖ ≤ ‖p - z‖ + ‖z - q‖ := norm_sub_le_norm_sub_add_norm_sub p z q
        _ < m / 2 + m / 2 := by
            gcongr
            · rw [← dist_eq_norm, dist_comm]; exact hz
            · rw [← dist_eq_norm]; exact hz'
        _ = m := by ring
    linarith
  have hsub : (⋃ p ∈ P, ball p (m / 2)) ⊆ ball (0 : V) (t + m / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rw [mem_ball, dist_zero_right]
    calc ‖z‖ ≤ ‖z - p‖ + ‖p‖ := by
          have := norm_add_le (z - p) p; simpa using this
      _ < m / 2 + t := add_lt_add_of_lt_of_le (by rw [← dist_eq_norm]; exact hz) (hP p hp)
      _ = t + m / 2 := by ring
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun p _ => measurableSet_ball)] at hmeas
  simp only [Measure.addHaar_ball μ _ (by positivity : 0 ≤ m / 2),
    Measure.addHaar_ball μ _ (by positivity : 0 ≤ t + m / 2), Finset.sum_const,
    nsmul_eq_mul] at hmeas
  have hpos : 0 < μ (ball (0 : V) 1) := measure_ball_pos μ 0 one_pos
  have hfin : μ (ball (0 : V) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hne : ENNReal.ofReal ((t + m / 2) ^ k) * μ (ball (0 : V) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have h2 := ENNReal.toReal_mono hne hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
  have hc : 0 < (μ (ball (0 : V) 1)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have h3 : (P.card : ℝ) * (m / 2) ^ k ≤ (t + m / 2) ^ k := by
    have := le_of_mul_le_mul_right (by linarith [h2] : (P.card : ℝ) * (m / 2) ^ k *
      (μ (ball (0 : V) 1)).toReal ≤ (t + m / 2) ^ k * (μ (ball (0 : V) 1)).toReal) hc
    exact this
  have hmk : 0 < (m / 2) ^ k := by positivity
  have : (P.card : ℝ) ≤ (t + m / 2) ^ k / (m / 2) ^ k := by
    rw [le_div_iff₀ hmk]; exact h3
  calc (P.card : ℝ) ≤ (t + m / 2) ^ k / (m / 2) ^ k := this
    _ = (1 + 2 * t / m) ^ k := by
        rw [← div_pow]; congr 1; field_simp; ring

open Classical in
/-- For a finite set `S`, `0 < m ≤ t₀`, `C ≥ 0` and natural numbers `k ≥ s + 1`, if every value of
`r` on `S` lies in `[m, t₀]` and at most `C (t/m)^k` points have `r ≤ t` for every `t ≥ m`, then
`∑ 1/r^s ≤ 2^(s+1) C (t₀/m)^k / t₀^s`. -/
theorem dyadic_sum_pow {α : Type*} (S : Finset α) (r : α → ℝ) {m t₀ C : ℝ} (hm : 0 < m)
    (ht : m ≤ t₀) (hC : 0 ≤ C) {k s : ℕ} (hk : s + 1 ≤ k) (hr : ∀ x ∈ S, m ≤ r x ∧ r x ≤ t₀)
    (hN : ∀ t, m ≤ t → ((S.filter fun x => r x ≤ t).card : ℝ) ≤ C * (t / m) ^ k) :
    ∑ x ∈ S, 1 / r x ^ s ≤ 2 ^ (s + 1) * C * (t₀ / m) ^ k / t₀ ^ s := by
  have ht₀ : 0 < t₀ := hm.trans_le ht
  -- a level `J` below which no point lies
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, t₀ / 2 ^ (J + 1) < m := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (t₀ / m) (by norm_num : (1 : ℝ) < 2)
    refine ⟨J, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : t₀ < m * 2 ^ J := by rwa [div_lt_iff₀ hm, mul_comm] at hJ
    calc t₀ < m * 2 ^ J := this
      _ ≤ m * 2 ^ (J + 1) := by gcongr <;> norm_num
  have hex : ∀ x ∈ S, ∃ j : ℕ, t₀ / 2 ^ (j + 1) < r x := fun x hx =>
    ⟨J, hJ.trans_le (hr x hx).1⟩
  let lev : α → ℕ := fun x => if hx : x ∈ S then Nat.find (hex x hx) else 0
  have hlev_lt : ∀ x ∈ S, t₀ / 2 ^ (lev x + 1) < r x := fun x hx => by
    simp only [lev, dite_eq_left hx]; exact Nat.find_spec (hex x hx)
  have hlev_le : ∀ x ∈ S, r x ≤ t₀ / 2 ^ lev x := by
    intro x hx
    simp only [lev, dite_eq_left hx]
    rcases Nat.eq_zero_or_pos (Nat.find (hex x hx)) with h0 | hpos
    · rw [h0, pow_zero, div_one]; exact (hr x hx).2
    · have := Nat.find_min (hex x hx) (Nat.sub_lt hpos one_pos)
      push Not at this
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find (hex x hx) from hpos)] at this
  have hlevJ : ∀ x ∈ S, lev x ≤ J := by
    intro x hx
    simp only [lev, dite_eq_left hx]
    exact Nat.find_min' (hex x hx) (hJ.trans_le (hr x hx).1)
  have hterm : ∀ x ∈ S, 1 / r x ^ s ≤ (2 ^ s) ^ (lev x + 1) / t₀ ^ s := by
    intro x hx
    have hrp : 0 < r x := hm.trans_le (hr x hx).1
    have h1 := hlev_lt x hx
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc t₀ ^ s ≤ (r x * 2 ^ (lev x + 1)) ^ s := pow_le_pow_left₀ ht₀.le h1.le s
      _ = (2 ^ s) ^ (lev x + 1) * r x ^ s := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (lev x + 1) s]; ring
  calc ∑ x ∈ S, 1 / r x ^ s ≤ ∑ x ∈ S, (2 ^ s) ^ (lev x + 1) / t₀ ^ s := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (J + 1), ∑ x ∈ S.filter fun x => lev x = j,
          (2 ^ s) ^ (lev x + 1) / t₀ ^ s := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevJ x hx))
    _ ≤ ∑ j ∈ Finset.range (J + 1), C * (t₀ / m) ^ k * (2 ^ s / 2 ^ k) ^ j * (2 ^ s / t₀ ^ s) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]]
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : (S.filter fun x => lev x = j) ⊆ S.filter fun x => r x ≤ t₀ / 2 ^ j :=
          fun x hx => by
            obtain ⟨hxS, hj⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxS, hj ▸ hlev_le x hxS⟩
        have hcard := Finset.card_le_card hsub
        by_cases hmj : m ≤ t₀ / 2 ^ j
        · have h2 := hN _ hmj
          have e : C * (t₀ / 2 ^ j / m) ^ k * ((2 ^ s) ^ (j + 1) / t₀ ^ s) =
              C * (t₀ / m) ^ k * (2 ^ s / 2 ^ k) ^ j * (2 ^ s / t₀ ^ s) := by
            have h1 : ((2 : ℝ) ^ j) ^ k = ((2 : ℝ) ^ k) ^ j := by
              rw [← pow_mul, ← pow_mul, mul_comm]
            rw [div_pow, div_pow, div_pow, h1, pow_succ, div_pow (2 ^ s : ℝ)]
            field_simp
          rw [← e]
          calc ((S.filter fun x => lev x = j).card : ℝ) * ((2 ^ s) ^ (j + 1) / t₀ ^ s)
              ≤ ((S.filter fun x => r x ≤ t₀ / 2 ^ j).card : ℝ) * ((2 ^ s) ^ (j + 1) / t₀ ^ s) := by
                gcongr
            _ ≤ C * (t₀ / 2 ^ j / m) ^ k * ((2 ^ s) ^ (j + 1) / t₀ ^ s) := by gcongr
        · push Not at hmj
          have hempty : (S.filter fun x => r x ≤ t₀ / 2 ^ j) = ∅ :=
            Finset.filter_false_of_mem fun x hx h => by linarith [(hr x hx).1]
          rw [hempty] at hcard
          have : (S.filter fun x => lev x = j).card = 0 := by simpa using hcard
          rw [this, Nat.cast_zero, zero_mul]
          have : 0 ≤ (2 : ℝ) ^ s / 2 ^ k := by positivity
          positivity
    _ = C * (t₀ / m) ^ k * (2 ^ s / t₀ ^ s) *
        ∑ j ∈ Finset.range (J + 1), (2 ^ s / 2 ^ k : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * (t₀ / m) ^ k * (2 ^ s / t₀ ^ s) * 2 := by
        have hq : (2 : ℝ) ^ s / 2 ^ k ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ^ (s + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
          rw [pow_succ] at this; linarith
        have hq0 : (0 : ℝ) ≤ 2 ^ s / 2 ^ k := by positivity
        have hgeom : ∑ j ∈ Finset.range (J + 1), (2 ^ s / 2 ^ k : ℝ) ^ j ≤ 2 := by
          calc ∑ j ∈ Finset.range (J + 1), (2 ^ s / 2 ^ k : ℝ) ^ j
              ≤ ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hq0 hq j
            _ ≤ 2 := sum_geometric_two_le (J + 1)
        have : 0 ≤ C * (t₀ / m) ^ k * (2 ^ s / t₀ ^ s) := by
          have : 0 ≤ t₀ / m := by positivity
          positivity
        exact mul_le_mul_of_nonneg_left hgeom this
    _ = 2 ^ (s + 1) * C * (t₀ / m) ^ k / t₀ ^ s := by rw [pow_succ]; ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoPack
