/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.DigitWindow

/-!
# Threshold bands and a telescoping weight

Partition by the threshold itself. It is increasing in the weak sense
on positive indices, so each band is an interval. In a narrow band
compare the count to the sum of weights `X²/(p(p+1))`. For `p > X ≥ 0`
and `n = X²`, each weight differs from the corresponding arc length
`⌊n/p⌋/p` by at most `1/p`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset

variable {n p K R : ℕ} {X L : ℝ} {s : Finset ℕ}

/-- The weight `X² / (p * (p + 1))` with real division, hence zero for `p = 0`. -/
def weight (X : ℝ) (p : ℕ) := X ^ 2 / ((p : ℝ) * (p + 1))

/-- For positive `p` above `X ≥ 0` with `n = X²`, the arc length
differs from the weight by at most `1/p`. -/
theorem weight_approx (hX : 0 ≤ X) (hn : X ^ 2 = n) (hp : X < p) :
    |1 - threshold n p - weight X p| ≤ 1 / p := by
  have hp₀ := hX.trans_lt hp
  have hp' : 0 < p := by exact_mod_cast hp₀
  have h₁ : (p : ℝ) * (n / p : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
  have h₂ : (n : ℝ) < p * ((n / p : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show n < p * (n / p + 1) by
      nlinarith [Nat.mod_add_div n p, Nat.mod_lt n hp'])
  have h₃ : (n / p : ℕ) < (p : ℝ) := by
    apply lt_of_mul_lt_mul_left _ hp₀.le
    exact h₁.trans_lt (by rw [← hn, ← sq]; gcongr)
  unfold threshold weight
  rw [hn, sub_sub_cancel, abs_le]
  constructor <;> field_simp <;> linarith

/-- Natural floor of `K` times the threshold. For `K > 0` and a
threshold in `[0,1)` this indexes a subdivision of mesh `1/K`. -/
def band (n K p : ℕ) := ⌊threshold n p * K⌋₊

private lemma band_mono (n K : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    band n K p ≤ band n K q := by
  have hq : n / q ≤ n / p := Nat.div_le_div_left hpq hp
  unfold band threshold
  exact Nat.floor_mono (by gcongr)

private lemma strip_band (hX : 0 ≤ X) (n K i : ℕ) (hs : Strip X L s) :
    Strip X L (s.filter fun p => band n K p = i) := by
  refine ⟨⟨?_⟩, fun _ hp => hs.bounds _ (mem_filter.mp hp).1⟩
  intro p hp q hq t ht
  simp only [mem_coe, mem_filter] at hp hq ⊢
  have hp₀ : 0 < p := by exact_mod_cast hX.trans_lt (hs.bounds p hp.1).1
  refine ⟨hs.interval.out hp.1 hq.1 ht, le_antisymm ?_ ?_⟩
  · exact (band_mono n K (hp₀.trans_le ht.1) ht.2).trans_eq hq.2
  · exact hp.2.symm.trans_le (band_mono n K hp₀ ht.1)

private lemma count_band (a : Scale X L R) (hn : X ^ 2 = n) (hs : Strip X L s)
    {c b : ℝ} (hc : c ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hf : ∀ p ∈ s, c ≤ threshold n p ∧ threshold n p ≤ b) :
    |((hits n s).card : ℝ) - ∑ p ∈ s.filter Nat.Prime, weight X p| ≤
      (4 / L ^ 4 + (b - c) + 1 / X) * (s.filter Nat.Prime).card + X / L ^ 50 := by
  have hX : 0 < X := by linarith [a.low, a.le_width, a.width_le]
  let P := s.filter Nat.Prime
  let F (u : ℝ) := P.filter fun (p : ℕ) => u ≤ Int.fract (X ^ 2 / p)
  have hlo : F b ⊆ hits n s := by
    intro p hp
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    rw [hn] at ht
    exact mem_filter.mpr ⟨hp, (hf p (mem_filter.mp hp).1).2.trans ht⟩
  have hhi : hits n s ⊆ F c := by
    intro p hp
    obtain ⟨hp, ht⟩ := mem_filter.mp hp
    rw [← hn] at ht
    exact mem_filter.mpr ⟨hp, (hf p (mem_filter.mp hp).1).1.trans ht⟩
  have hl : ((F b).card : ℝ) ≤ (hits n s).card := Nat.cast_le.mpr (card_le_card hlo)
  have hu : ((hits n s).card : ℝ) ≤ (F c).card := Nat.cast_le.mpr (card_le_card hhi)
  have hw (p : ℕ) (hp : p ∈ P) :
      1 - b - 1 / X ≤ weight X p ∧ weight X p ≤ 1 - c + 1 / X := by
    have ht := (mem_filter.mp hp).1
    have h := (hs.bounds p ht).1
    have he := abs_le.mp (weight_approx hX.le hn h)
    have hd := one_div_le_one_div_of_le hX h.le
    constructor <;> linarith [(hf p ht).1, (hf p ht).2, he.1, he.2]
  have hlo' : P.card * (1 - b - 1 / X) ≤ ∑ p ∈ P, weight X p := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := P) (fun p hp => (hw p hp).1)
  have hhi' : ∑ p ∈ P, weight X p ≤ P.card * (1 - c + 1 / X) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := P) (fun p hp => (hw p hp).2)
  unfold F at hl hu
  unfold P at hl hu hlo' hhi'
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (a.arc hs hb)).1]
  · linarith [(abs_le.mp (a.arc hs hc)).2]


private lemma sum_bands (a : Scale X L R) (hn : X ^ 2 = n) (hk : 0 < (K : ℝ)) :
    |((hits n (window X L)).card : ℝ) -
      ∑ p ∈ (window X L).filter Nat.Prime, weight X p| ≤
      (4 / L ^ 4 + 1 / K + 1 / X) * ((window X L).filter Nat.Prime).card +
        K * (X / L ^ 50) := by
  let s := window X L
  let g := band n K
  let v (i : ℕ) := s.filter fun p => g p = i
  have hX : 0 < X := by linarith [a.low, a.le_width, a.width_le]
  have hm (p : ℕ) (hp : p ∈ s) : g p ∈ range K :=
    mem_range.mpr ((Nat.floor_lt (mul_nonneg (a.threshold_mem hn hp).1.le hk.le)).mpr
      (mul_lt_of_lt_one_left hk (a.threshold_mem hn hp).2))
  have ht (i : ℕ) (hi : i ∈ range K) :
      |((hits n (v i)).card : ℝ) - ∑ p ∈ (v i).filter Nat.Prime, weight X p| ≤
        (4 / L ^ 4 + 1 / K + 1 / X) * ((v i).filter Nat.Prime).card + X / L ^ 50 := by
    have hi' : (i : ℝ) + 1 ≤ K := by exact_mod_cast (mem_range.mp hi)
    rw [show 1 / (K : ℝ) = (i + 1 : ℝ) / K - i / K by ring]
    refine count_band a hn (strip_band hX.le n K i (window_strip hX.le L))
      ⟨by positivity, (div_le_one hk).mpr (by linarith)⟩
      ⟨by positivity, (div_le_one hk).mpr hi'⟩ ?_
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    rw [div_le_iff₀ hk, le_div_iff₀ hk, ← he]
    exact ⟨Nat.floor_le (mul_nonneg (a.threshold_mem hn hp).1.le hk.le),
      (Nat.lt_floor_add_one _).le⟩
  have hp (i : ℕ) : (v i).filter Nat.Prime = (s.filter Nat.Prime).filter (fun p => g p = i) :=
    filter_comm _ _ _
  have hc (i : ℕ) : hits n (v i) = (hits n s).filter (fun p => g p = i) := by
    unfold hits
    rw [hp, filter_comm]
  have hcard (t : Finset ℕ) (h : t ⊆ s) :
      ∑ i ∈ range K, ((t.filter fun p => g p = i).card : ℝ) = t.card := by
    simpa using sum_fiberwise_of_maps_to (s := t) (g := g) (t := range K)
      (fun p ht => hm p (h ht)) (fun _ => (1 : ℝ))
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  simp_rw [hc, hp] at hsum
  rw [sum_sub_distrib, hcard (hits n s) ((filter_subset _ _).trans (filter_subset _ _)),
    sum_fiberwise_of_maps_to (fun p h => hm p (mem_filter.mp h).1), sum_add_distrib, ← mul_sum,
    hcard (s.filter Nat.Prime) (filter_subset _ _), sum_const, nsmul_eq_mul, card_range] at hsum
  exact hsum

open ArithmeticFunction MetaMathlibExt

/-- With the scale assumptions and `n = X²`, the number of distinct
factors in the large part is within `8 X / L²` of the sum of the
telescoping weights on primes in the strip. This includes the far tail. -/
theorem Scale.compare (a : Scale X L R) (hn : X ^ 2 = n) :
    |(cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ) -
      ∑ p ∈ (window X L).filter Nat.Prime, weight X p| ≤ 8 * X / L ^ 2 := by
  have hl : 1 ≤ L := by linarith [a.low]
  have hl₀ : 0 < L := by linarith
  have hx : 0 < X := hl₀.trans_le (a.le_width.trans a.width_le)
  let K := ⌈L ^ 4⌉₊
  have hK : L ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hk : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) hK
  have hK' : (K : ℝ) ≤ L ^ 48 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    calc
      _ ≤ L ^ 4 * L := by nlinarith [a.low, one_le_pow₀ hl (n := 4)]
      _ = L ^ 5 := by ring
      _ ≤ L ^ 48 := pow_le_pow_right₀ hl (by decide)
  have hf : 4 / L ^ 4 + 1 / K + 1 / X ≤ 6 / L ^ 4 := by
    have h₁ := one_div_le_one_div_of_le (by positivity : 0 < L ^ 4) hK
    have h₂ := one_div_le_one_div_of_le (by positivity : 0 < L ^ 4)
      ((pow_le_pow_right₀ hl (by decide : 4 ≤ 200)).trans a.power_le)
    exact (add_le_add (add_le_add le_rfl h₁) h₂).trans_eq (by ring)
  have hM : (((window X L).filter Nat.Prime).card : ℝ) ≤ X * L ^ 2 := by
    have h := card_le_card ((filter_subset Nat.Prime _).trans (a.subset (window_strip hx.le L)))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  refine (abs_sub_le _ ((hits n (window X L)).card : ℝ) _).trans ?_
  refine (add_le_add (a.omitted hn) (sum_bands a hn hk)).trans ?_
  calc
    _ ≤ X / L ^ 2 + (6 / L ^ 4 * (X * L ^ 2) + L ^ 48 * (X / L ^ 50)) := by gcongr
    _ = _ := by field_simp; ring

end MathlibExt.NumberTheory.QuotientPrimeStrip
