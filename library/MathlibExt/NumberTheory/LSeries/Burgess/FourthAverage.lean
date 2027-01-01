/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.Burgess.StationaryFourth
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination

/-!
# The complete fourth moment of short character sums

Exclude the coincidences before estimating individual correlations. For
the remaining terms the five gcd factors split into two paths.
-/

open Finset
open scoped ComplexConjugate

namespace DirichletCharacter

private noncomputable def separated (v : ℕ → ℂ) (a b c d : ℕ) : ℂ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d then 0
  else v a * v b * conj (v c * v d)

private lemma sum_separated (s : Finset ℕ) (v : ℕ → ℂ) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    ∑ c ∈ s, ∑ d ∈ s, separated v a b c d =
      if a = b then 0 else v a * v b * conj (((∑ x ∈ s, v x) - (v a + v b)) ^ 2) := by
  by_cases h : a = b
  · simp [separated, h]
  let w (c) := if a = c ∨ b = c then 0 else v c
  have hw : ∑ c ∈ s, w c = (∑ x ∈ s, v x) - (v a + v b) := by
    have he (c) : w c = v c - ((if a = c then v c else 0) + (if b = c then v c else 0)) := by
      unfold w
      by_cases hac : a = c
      · subst c; simp [Ne.symm h]
      by_cases hbc : b = c <;> simp [hac, hbc]
    simp only [he, sum_sub_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left ha, ite_eq_left hb]
  rw [ite_eq_right h, ← hw, sq, Finset.sum_mul, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro d _
  unfold w separated
  split_ifs <;> simp_all only [zero_mul, mul_zero, map_zero] <;> tauto

private lemma separated_pair (s : Finset ℕ) (v : ℕ → ℂ) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (ha' : ‖v a‖ ≤ 1) (hb' : ‖v b‖ ≤ 1)
    (H : ℂ) (hh : H = ∑ x ∈ s, v x) :
    (v a * v b * conj (H ^ 2)).re ≤
      (∑ c ∈ s, ∑ d ∈ s, separated v a b c d).re +
      (2 * conj H * (v a * conj (v a) * v b + v b * conj (v b) * v a)).re +
      4 + (if a = b then 2 * ‖H‖ ^ 2 + 8 else 0) := by
  rw [sum_separated s v ha hb, ← hh]
  have htwo : ‖v a + v b‖ ≤ 2 := by linarith [norm_add_le (v a) (v b)]
  have hmul : ‖v a * v b‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul ha' hb' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hquad (z : ℂ) : ‖v a * v b * conj (z ^ 2)‖ ≤ ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, norm_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hmul
  have he : v a * v b * conj (H ^ 2) =
      v a * v b * conj ((H - (v a + v b)) ^ 2) +
      2 * conj H * (v a * conj (v a) * v b + v b * conj (v b) * v a) -
      v a * v b * conj ((v a + v b) ^ 2) := by
    simp only [map_pow, map_sub, map_add]
    ring
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hquad (v a + v b)))).1
  have hhigh := (Complex.re_le_norm _).trans (hquad (H - (v a + v b)))
  have h₁ : ‖H - (v a + v b)‖ ^ 2 ≤ 2 * ‖H‖ ^ 2 + 8 := by
    have := (norm_sub_le H (v a + v b)).trans (add_le_add_right htwo _)
    nlinarith [norm_nonneg (H - (v a + v b)), sq_nonneg (‖H‖ - 2)]
  rw [he, Complex.sub_re, Complex.add_re]
  have : ‖v a + v b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (v a + v b)]
  split
  · rw [Complex.zero_re]; linarith
  · linarith

private lemma fourth_separated (s : Finset ℕ) (v : ℕ → ℂ) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∑ i ∈ s, v i‖ ^ 4 ≤
      2 * (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, separated v a b c d).re +
        60 * (s.card : ℝ) ^ 2 := by
  let H := ∑ i ∈ s, v i
  let U := ∑ i ∈ s, v i * conj (v i)
  have h := sum_le_sum (s := s) fun a ha => sum_le_sum (s := s) fun b hb =>
    separated_pair s v ha hb (hv a ha) (hv b hb) H rfl
  have hm : (∑ a ∈ s, ∑ b ∈ s, v a * v b * conj (H ^ 2)).re = ‖H‖ ^ 4 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    change (H * H * conj (H ^ 2)).re = _
    rw [← sq, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_pow,
      ← pow_mul]
  have ht : (∑ a ∈ s, ∑ b ∈ s,
      2 * conj H * (v a * conj (v a) * v b + v b * conj (v b) * v a)).re ≤
      4 * (s.card : ℝ) * ‖H‖ ^ 2 := by
    have hu : ‖U‖ ≤ s.card := by
      apply (norm_sum_le _ _).trans
      suffices (∑ i ∈ s, ‖v i * conj (v i)‖) ≤ #s • (1 : ℝ) by simpa using this
      apply sum_le_card_nsmul
      intro i hi
      rw [norm_mul, Complex.norm_conj, ← sq]
      exact pow_le_one₀ (norm_nonneg _) (hv i hi)
    simp only [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change (2 * conj H * (U * H + U * H)).re ≤ _
    rw [show 2 * conj H * (U * H + U * H) = 4 * U * H * conj H by ring]
    apply (Complex.re_le_norm _).trans
    simp only [norm_mul, Complex.norm_conj]
    have hfour : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [hfour, mul_assoc, ← sq]
    gcongr
  have he : (∑ a ∈ s, ∑ b ∈ s, if a = b then 2 * ‖H‖ ^ 2 + 8 else 0) =
      (s.card : ℝ) * (2 * ‖H‖ ^ 2 + 8) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha => by simp [ha]
  simp only [sum_add_distrib, ← Complex.re_sum] at h
  rw [hm, he, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  change ‖H‖ ^ 4 ≤ _
  have hs : (s.card : ℝ) ≤ (s.card : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  linarith [sq_nonneg (‖H‖ ^ 2 - 6 * s.card)]

private def edge (q a b : ℕ) : ℕ :=
  if a = b then 0 else q.gcd ((a : ℤ) - b).natAbs

private lemma edge_comm (q a b : ℕ) : edge q a b = edge q b a := by
  unfold edge
  rw [← Int.natAbs_neg ((a : ℤ) - b), neg_sub]
  simp only [eq_comm (a := a) (b := b)]

private lemma card_edge {q d B a : ℕ} (hd : 0 < d) (ha : a ∈ range B) :
    #((range B).filter fun b => edge q a b = d) * d ≤ 2 * B := by
  let S := (range B).filter fun b => edge q a b = d
  have h (b : ℕ) (hb : b ∈ S) :
      0 < ((a : ℤ) - b).natAbs ∧ ((a : ℤ) - b).natAbs ≤ B ∧
      d * (((a : ℤ) - b).natAbs / d) = ((a : ℤ) - b).natAbs := by
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    have hne : a ≠ b := by rintro rfl; simp [edge] at he; omega
    rw [edge, ite_eq_right hne] at he
    rw [mem_range] at ha hb
    exact ⟨by omega, by omega, Nat.mul_div_cancel' (he ▸ Nat.gcd_dvd_right _ _)⟩
  have hc : #S ≤ #((univ : Finset Bool) ×ˢ Icc 1 (B / d)) := by
    apply card_le_card_of_injOn (fun b => (decide (a < b), ((a : ℤ) - b).natAbs / d))
    · intro b hb
      obtain ⟨hpos, hle, hm⟩ := h b hb
      apply mem_product.mpr
      refine ⟨mem_univ _, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hle⟩⟩
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero (by omega : ((a : ℤ) - b).natAbs / d ≤ 0), mul_zero] at hm
      omega
    intro b hb c hc he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have hh := (h b hb).2.2.symm.trans ((congrArg (d * ·) h₂).trans (h c hc).2.2)
    simp only [decide_eq_decide] at h₁
    omega
  simp only [card_product, card_univ, Fintype.card_bool, Nat.card_Icc, Nat.add_sub_cancel] at hc
  apply (Nat.mul_le_mul_right d hc).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

private lemma edge_row (q B a : ℕ) [NeZero q] (ha : a ∈ range B) :
    ∑ b ∈ range B, (edge q a b : ℝ) ≤ 2 * B * (q.divisors.card : ℝ) := by
  have h : ∑ b ∈ range B, edge q a b ≤ 2 * B * q.divisors.card := by
    let S := (range B).filter fun b => edge q a b ≠ 0
    have hm (b) (hb : b ∈ S) : edge q a b ∈ q.divisors := by
      rw [edge]
      split
      · exact ((mem_filter.mp hb).2 (by simp [edge, *])).elim
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne _⟩
    rw [← sum_filter_ne_zero (range B) (f := edge q a), ← sum_fiberwise_of_maps_to hm,
      mul_comm _ q.divisors.card, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro d hd
    rw [sum_const_nat (m := d) fun b hb => (mem_filter.mp hb).2]
    apply le_trans _ (card_edge (q := q) (Nat.pos_of_mem_divisors hd) ha)
    exact Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  exact_mod_cast h

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private lemma edge_gcd_le (q a b c d : ℕ) [NeZero q]
    (h : ¬ (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d)) :
    q.gcd (4 * ((a : ℤ) - c) * (a - d : ℤ) * (b - c : ℤ) *
      (b - d : ℤ) * (a - b : ℤ)).natAbs ≤
        4 * (edge q a c * edge q c b * edge q b d) * (edge q a b * edge q a d) := by
  push Not at h
  obtain ⟨hab, hac, had, hbc, hbd⟩ := h
  rw [edge_comm q c b]
  simp only [edge, ite_eq_right hab, ite_eq_right hac, ite_eq_right had, ite_eq_right hbc,
    ite_eq_right hbd, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 by rfl]
  have hg (m n : ℕ) : q.gcd (m * n) ≤ q.gcd m * q.gcd n :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))) (gcd_mul_dvd_mul_gcd q m n)
  calc
    _ ≤ q.gcd 4 * q.gcd ((a : ℤ) - c).natAbs * q.gcd ((a : ℤ) - d).natAbs *
        q.gcd ((b : ℤ) - c).natAbs * q.gcd ((b : ℤ) - d).natAbs *
          q.gcd ((a : ℤ) - b).natAbs := by
      iterate 4
        apply (hg _ _).trans
        apply Nat.mul_le_mul_right
      exact hg _ _
    _ ≤ 4 * q.gcd ((a : ℤ) - c).natAbs * q.gcd ((a : ℤ) - d).natAbs *
        q.gcd ((b : ℤ) - c).natAbs * q.gcd ((b : ℤ) - d).natAbs *
          q.gcd ((a : ℤ) - b).natAbs := by
      gcongr
      exact Nat.gcd_le_right _ (by decide)
    _ = _ := by ring

private lemma separated_sum_bound (hχ : χ.IsPrimitive) (a b c d : ℕ) :
    (∑ x : ZMod q, separated (fun i => χ (x + i)) a b c d).re ≤
      6 ^ q.primeFactors.card * Real.sqrt q *
        ((edge q a c : ℝ) * edge q c b * edge q b d + (edge q a b : ℝ) * edge q a d) := by
  by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d
  · simp only [separated, ite_eq_left h, sum_const_zero, Complex.zero_re]
    positivity
  simp only [separated, ite_eq_right h]
  have he := hχ.norm_fourShiftSum_gcd_le a b c d
  apply (Complex.re_le_norm _).trans
  simp only [fourShiftSum, Int.cast_natCast] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  apply le_trans (Nat.cast_le.mpr (edge_gcd_le q a b c d h))
  push_cast
  linarith [sq_nonneg ((edge q a c : ℝ) * edge q c b * edge q b d -
    (edge q a b : ℝ) * edge q a d)]

private lemma two_paths {s : Finset ℕ} (w : ℕ → ℕ → ℝ) {K : ℝ}
    (hw : ∀ a b, 0 ≤ w a b) (hk : (s.card : ℝ) ≤ K)
    (hrow : ∀ a ∈ s, ∑ b ∈ s, w a b ≤ K) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      (w a c * w c b * w b d + w a b * w a d)) ≤ 2 * s.card * K ^ 3 := by
  have h₀ := (Nat.cast_nonneg _).trans hk
  have h₁ (a) (ha : a ∈ s) :
      ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, w a c * w c b * w b d ≤ K ^ 3 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ c ∈ s, ∑ b ∈ s, w a c * w c b * K := by
        exact sum_le_sum fun c _ => sum_le_sum fun b hb => by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow b hb) (mul_nonneg (hw ..) (hw ..))
      _ ≤ ∑ c ∈ s, w a c * K * K := by
        exact sum_le_sum fun c hc => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrow c hc) (hw ..)) h₀
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, pow_succ, sq]
        gcongr
        exact hrow a ha
  have h₂ (a) (ha : a ∈ s) :
      ∑ b ∈ s, ∑ _c ∈ s, ∑ d ∈ s, w a b * w a d ≤ K ^ 3 := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_const, nsmul_eq_mul]
    rw [pow_succ', sq]
    have hpos := sum_nonneg (s := s) (fun b _ => hw a b)
    gcongr <;> apply hrow _ ha
  calc
    _ ≤ ∑ _a ∈ s, (K ^ 3 + K ^ 3) := by
      apply sum_le_sum
      intro a ha
      simp only [sum_add_distrib]
      exact add_le_add (h₁ a ha) (h₂ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- For a primitive character of positive level `q`, the complete fourth
moment of its sums on `B` consecutive shifts starting at zero is at most
`60 q B² + 32 · 6^ω(q) √q B⁴ τ(q)³`, where `τ` counts positive divisors
and `ω` counts distinct prime factors. -/
public theorem IsPrimitive.fourth_moment_le (hχ : χ.IsPrimitive) (B : ℕ) :
    ∑ x : ZMod q, ‖∑ i ∈ range B, χ (x + i)‖ ^ 4 ≤
      60 * q * (B : ℝ) ^ 2 + 32 * 6 ^ q.primeFactors.card * Real.sqrt q *
        (B : ℝ) ^ 4 * (q.divisors.card : ℝ) ^ 3 := by
  let s := range B
  let v (x : ZMod q) (i : ℕ) := χ (x + i)
  let w (a b) := (edge q a b : ℝ)
  let K := 2 * (B : ℝ) * q.divisors.card
  let A := 6 ^ q.primeFactors.card * Real.sqrt q
  have hk : (s.card : ℝ) ≤ K := by
    have h : 1 ≤ q.divisors.card := card_pos.mpr ⟨1, Nat.mem_divisors.mpr
      ⟨one_dvd _, NeZero.ne _⟩⟩
    rw [show s = range B from rfl, card_range]
    unfold K
    nlinarith [show (1 : ℝ) ≤ q.divisors.card by exact_mod_cast h]
  have hp := two_paths w (fun _ _ => Nat.cast_nonneg _) hk (fun a => edge_row q B a)
  have h (x) := fourth_separated s (v x) (fun i _ => χ.norm_le_one _)
  apply (sum_le_sum (s := univ) (fun x _ => h x)).trans
  rw [sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have hsum : (∑ x : ZMod q, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      separated (v x) a b c d).re ≤ A * (2 * s.card * K ^ 3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by unfold A; positivity))
    rw [sum_comm, Complex.re_sum, Finset.mul_sum]
    apply sum_le_sum
    intro a _
    rw [sum_comm, Complex.re_sum, Finset.mul_sum]
    apply sum_le_sum
    intro b _
    rw [sum_comm, Complex.re_sum, Finset.mul_sum]
    apply sum_le_sum
    intro c _
    rw [sum_comm, Complex.re_sum, Finset.mul_sum]
    exact sum_le_sum fun d _ => separated_sum_bound hχ a b c d
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)) _).trans
  unfold s A K
  rw [card_range]
  exact le_of_eq (by ring)

end DirichletCharacter
