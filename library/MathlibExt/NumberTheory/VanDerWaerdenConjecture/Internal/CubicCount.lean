/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.CubicPairs

/-!
# Cubics with a square discriminant: the count

The number of integer triples `(a, b, c)` with `|a|, |b|, |c| ≤ H` such that `x³ + a x² + b x + c`
has a nonzero square discriminant and the primes above `3` dividing both `a² - 3b` and
`2a³ - 9ab + 27c` multiply to at most `M ≤ 2 H ^ (1.01)` is `O(H²)`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Eis

/-- The Eisenstein integers of norm between `1` and `M`. -/
private def normBall (M : ℕ) : Finset Eis :=
  ((Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).image fun p ↦ (⟨p.1, p.2⟩ : Eis)).filter
    fun μ ↦ 1 ≤ μ.norm ∧ μ.norm ≤ M

/-- The sup-norm of the coordinates of an Eisenstein integer. -/
private def ringNum (μ : Eis) : ℕ := max μ.re.natAbs μ.im.natAbs

private lemma ringNum_sq_le (μ : Eis) : ((ringNum μ : ℝ)) ^ 2 ≤ 2 * μ.norm := by
  have h1 : ((μ.re.natAbs : ℕ) : ℝ) ^ 2 = (μ.re : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have h2 : ((μ.im.natAbs : ℕ) : ℝ) ^ 2 = (μ.im : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hn : (μ.norm : ℝ) = (μ.re : ℝ) ^ 2 - μ.re * μ.im + (μ.im : ℝ) ^ 2 := by
    rw [Eis.norm_eq]; push_cast; ring
  unfold ringNum
  rcases le_total μ.re.natAbs μ.im.natAbs with h | h
  · rw [max_eq_right h, h2, hn]
    nlinarith [sq_nonneg ((μ.re : ℝ) - μ.im)]
  · rw [max_eq_left h, h1, hn]
    nlinarith [sq_nonneg ((μ.re : ℝ) - μ.im)]

private lemma card_ring (S : Finset Eis) (r : ℕ) (hr : 1 ≤ r) :
    (S.filter fun μ ↦ ringNum μ = r).card ≤ 8 * r := by
  classical
  set A := (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
  set B := (Finset.Icc (-((r : ℤ) - 1)) (r - 1) ×ˢ Finset.Icc (-((r : ℤ) - 1)) (r - 1))
  have hsub : (S.filter fun μ ↦ ringNum μ = r) ⊆ (A \ B).image fun p ↦ (⟨p.1, p.2⟩ : Eis) := by
    intro μ hμ
    have hrn := (Finset.mem_filter.mp hμ).2
    unfold ringNum at hrn
    refine Finset.mem_image.mpr ⟨(μ.re, μ.im), ?_, rfl⟩
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, A, B]
    omega
  have hBA : B ⊆ A := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, A, B] at hp ⊢
    omega
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sdiff_of_subset hBA]
  simp only [A, B, Finset.card_product, Int.card_Icc]
  have e1 : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  have e2 : ((r : ℤ) - 1 + 1 - -((r : ℤ) - 1)).toNat = 2 * r - 1 := by omega
  rw [e1, e2]
  have : (2 * r - 1) * (2 * r - 1) + 8 * r = (2 * r + 1) * (2 * r + 1) := by
    rcases r with _ | t
    · omega
    · rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]; ring
  rw [← this, Nat.add_sub_cancel_left]

/-- Summing over rings. -/
private lemma sum_rings_le (S : Finset Eis) (R : ℕ) (hS : ∀ μ ∈ S, μ ≠ 0 ∧ ringNum μ ≤ R)
    (ψ : ℕ → ℝ) (hψ : ∀ r, 0 ≤ ψ r) (f : Eis → ℝ) (hf : ∀ μ ∈ S, f μ ≤ ψ (ringNum μ)) :
    ∑ μ ∈ S, f μ ≤ ∑ r ∈ Finset.Icc 1 R, 8 * r * ψ r := by
  classical
  have hmaps : ∀ μ ∈ S, ringNum μ ∈ Finset.Icc 1 R := by
    intro μ hμ
    obtain ⟨h0, hR⟩ := hS μ hμ
    refine Finset.mem_Icc.mpr ⟨?_, hR⟩
    by_contra h
    push Not at h
    have : ringNum μ = 0 := by omega
    unfold ringNum at this
    apply h0
    ext <;> simp <;> omega
  calc ∑ μ ∈ S, f μ ≤ ∑ μ ∈ S, ψ (ringNum μ) := Finset.sum_le_sum hf
    _ = ∑ r ∈ Finset.Icc 1 R, ∑ μ ∈ S.filter (fun μ ↦ ringNum μ = r), ψ (ringNum μ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ r ∈ Finset.Icc 1 R, (S.filter (fun μ ↦ ringNum μ = r)).card * ψ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_congr rfl (fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.Icc 1 R, 8 * r * ψ r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr1 := (Finset.mem_Icc.mp hr).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_ring S r hr1) (hψ r)

private lemma log_le_quarter {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have := Real.log_le_rpow_div (by linarith : 0 ≤ x) (by norm_num : (0 : ℝ) < 1 / 4)
  linarith [show x ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * x ^ ((1 : ℝ) / 4) by ring]

private lemma quarter_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 * y ^ 4) (hy : 0 ≤ y) :
    x ^ ((1 : ℝ) / 4) ≤ 4 / 3 * y := by
  have h1 : x ^ ((1 : ℝ) / 4) ≤ (3 * y ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hx h (by norm_num)
  refine h1.trans ?_
  have h2 : (3 * y ^ 4) ^ ((1 : ℝ) / 4) = 3 ^ ((1 : ℝ) / 4) * y := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hy]
    norm_num
  rw [h2]
  have h3 : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 / 3 := by
    have e : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (4 / 3) ^ 4 := by rw [e]; norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp this
  exact mul_le_mul_of_nonneg_right h3 hy

/-- The bound on one ring. -/
private noncomputable def ringBound (H : ℝ) (r : ℕ) : ℝ :=
  2 * H * (3 + Real.log (2 * H + 1)) / r +
    8 * H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / r ^ 2 + 8 * H ^ 2 / r ^ 3 +
    (if (r : ℝ) ^ 2 < 8 * H then 4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H else 0) + 1

private lemma ringBound_nonneg {H : ℝ} (hH : 1 ≤ H) (r : ℕ) : 0 ≤ ringBound H r := by
  have : 0 ≤ (if (r : ℝ) ^ 2 < 8 * H then 4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H else 0) := by
    split_ifs <;> positivity
  have hl : 0 ≤ 3 + Real.log (2 * H + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith); linarith
  unfold ringBound; positivity

private lemma bound1_le_ringBound {H : ℝ} (hH : 1 ≤ H) {μ : Eis} (hμ0 : μ ≠ 0) :
    bound1 H μ.norm ≤ ringBound H (ringNum μ) := by
  set L := Real.log (2 * H + 1)
  have hl : 0 ≤ 3 + L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith); linarith
  set n : ℝ := (μ.norm : ℝ)
  set r : ℝ := ((ringNum μ : ℕ) : ℝ)
  have hn1 : 1 ≤ n := one_le_norm hμ0
  have hr2 : r ^ 2 ≤ 2 * n := ringNum_sq_le μ
  have hr1 : 1 ≤ r := by
    have : 1 ≤ ringNum μ := by
      by_contra h
      push Not at h
      have : ringNum μ = 0 := by omega
      unfold ringNum at this
      apply hμ0; ext <;> simp <;> omega
    change (1 : ℝ) ≤ ((ringNum μ : ℕ) : ℝ)
    exact_mod_cast this
  have hsn : r / 2 ≤ Real.sqrt n := by
    rw [show r / 2 = Real.sqrt ((r / 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hssn : 1 ≤ Real.sqrt (Real.sqrt n) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn1)
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < n := by linarith
  have t1 : H * (3 + L) / Real.sqrt n ≤ 2 * H * (3 + L) / r := by
    rw [div_le_div_iff₀ (by linarith) hr0]
    have hc : 0 ≤ H * (3 + L) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsn hc]
  have t2 : H * Real.sqrt H * (3 + L) / (n * Real.sqrt (Real.sqrt n)) ≤
      8 * H * Real.sqrt H * (3 + L) / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 2 ≤ 8 * (n * Real.sqrt (Real.sqrt n)) := by nlinarith
    have hc : 0 ≤ H * Real.sqrt H * (3 + L) := by positivity
    nlinarith
  have t3 : H ^ 2 / (n * Real.sqrt n) ≤ 8 * H ^ 2 / r ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r ^ 3 ≤ 8 * (n * Real.sqrt n) := by nlinarith
    have hc : 0 ≤ H ^ 2 := by positivity
    nlinarith
  have t4 : (if n < 4 * H then H * Real.sqrt H / n + Real.sqrt H else 0) ≤
      (if r ^ 2 < 8 * H then 4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H else 0) := by
    split_ifs with h1 h2
    · have : H * Real.sqrt H / n ≤ 4 * H * Real.sqrt H / r ^ 2 := by
        rw [div_le_div_iff₀ hn0 (by positivity)]
        have hc : 0 ≤ H * Real.sqrt H := by positivity
        nlinarith
      linarith
    · exfalso; apply h2; linarith
    · positivity
    · exact le_rfl
  change bound1 H n ≤ _
  unfold bound1 ringBound
  linarith

private lemma ring_term {H : ℝ} (hH : 1 ≤ H) {R r : ℕ} (hr : r ∈ Finset.Icc 1 R) :
    8 * (r : ℝ) * ringBound H r ≤
      16 * H * (3 + Real.log (2 * H + 1)) +
        64 * H * Real.sqrt H * (3 + Real.log (2 * H + 1)) * (1 / r) + 64 * H ^ 2 * (1 / r ^ 2) +
        (32 * H * Real.sqrt H * (1 / r) + 24 * H) + 8 * R := by
  set L := Real.log (2 * H + 1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast (Finset.mem_Icc.mp hr).2
  have hr0 : (0 : ℝ) < r := by linarith
  set I : ℝ := if (r : ℝ) ^ 2 < 8 * H then 4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H else 0
  have hψr : ringBound H r = 2 * H * (3 + L) / r + 8 * H * Real.sqrt H * (3 + L) / r ^ 2 +
      8 * H ^ 2 / r ^ 3 + I + 1 := rfl
  have e1 : 8 * (r : ℝ) * (2 * H * (3 + L) / r) = 16 * H * (3 + L) := by field_simp; ring
  have e2 : 8 * (r : ℝ) * (8 * H * Real.sqrt H * (3 + L) / r ^ 2) =
      64 * H * Real.sqrt H * (3 + L) * (1 / r) := by field_simp; ring
  have e3 : 8 * (r : ℝ) * (8 * H ^ 2 / r ^ 3) = 64 * H ^ 2 * (1 / r ^ 2) := by
    field_simp; ring
  have e4 : 8 * (r : ℝ) * I ≤ 32 * H * Real.sqrt H * (1 / r) + 24 * H := by
    by_cases h : (r : ℝ) ^ 2 < 8 * H
    · have hI : I = 4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H := ite_eq_left h
      rw [hI]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ H by linarith)
      have hsq0 := Real.sqrt_nonneg H
      have hr3 : (r : ℝ) ≤ 3 * Real.sqrt H := by
        have : (r : ℝ) ^ 2 ≤ (3 * Real.sqrt H) ^ 2 := by rw [mul_pow, hsq]; linarith
        exact (pow_le_pow_iff_left₀ hr0.le (by positivity) two_ne_zero).mp this
      have e : 8 * (r : ℝ) * (4 * H * Real.sqrt H / r ^ 2 + Real.sqrt H) =
          32 * H * Real.sqrt H * (1 / r) + 8 * r * Real.sqrt H := by field_simp; ring
      rw [e]
      have h8 : 8 * (r : ℝ) * Real.sqrt H ≤ 8 * (3 * Real.sqrt H) * Real.sqrt H := by
        have := mul_le_mul_of_nonneg_right hr3 hsq0
        linarith
      have h9 : 8 * (3 * Real.sqrt H) * Real.sqrt H = 24 * H := by
        rw [show 8 * (3 * Real.sqrt H) * Real.sqrt H = 24 * (Real.sqrt H * Real.sqrt H) by ring,
          Real.mul_self_sqrt (by linarith)]
      linarith
    · have hI : I = 0 := ite_eq_right h
      rw [hI, mul_zero]; positivity
  calc 8 * (r : ℝ) * ringBound H r = 8 * (r : ℝ) * (2 * H * (3 + L) / r) +
        8 * (r : ℝ) * (8 * H * Real.sqrt H * (3 + L) / r ^ 2) +
        8 * (r : ℝ) * (8 * H ^ 2 / r ^ 3) + 8 * (r : ℝ) * I + 8 * (r : ℝ) * 1 := by
        rw [hψr]; ring
    _ ≤ _ := by rw [e1, e2, e3]; linarith

private theorem sum_bound1 : ∃ K : ℝ, ∀ (H M : ℕ), 1 ≤ H →
    (M : ℝ) ≤ 2 * (H : ℝ) ^ ((101 : ℝ) / 100) →
    ∑ μ ∈ normBall M, bound1 H μ.norm ≤ K * H ^ 2 := by
  refine ⟨20000, fun H M hH hM ↦ ?_⟩
  classical
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set q : ℝ := (H : ℝ) ^ ((1 : ℝ) / 4) with hqdef
  have hq1 : 1 ≤ q := Real.one_le_rpow hH1 (by norm_num)
  have hq4 : q ^ 4 = H := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hsqH : Real.sqrt H = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set R := Nat.sqrt (2 * M)
  have hRle : (R : ℝ) ≤ 2 * q ^ 3 := by
    have h1 : ((R : ℕ) : ℝ) ^ 2 ≤ 2 * M := by
      have := Nat.sqrt_le' (2 * M); exact_mod_cast this
    have h2 : (H : ℝ) ^ ((101 : ℝ) / 100) ≤ q ^ 6 := by
      rw [show q ^ 6 = (H : ℝ) ^ ((3 : ℝ) / 2) by
        rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    have : (R : ℝ) ^ 2 ≤ (2 * q ^ 3) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).mp this
  have hMle : (M : ℝ) ≤ 2 * H ^ 2 := by
    have : (H : ℝ) ^ ((101 : ℝ) / 100) ≤ (H : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    rw [Real.rpow_two] at this; linarith
  set L := Real.log (2 * H + 1)
  have hL : 3 + L ≤ 9 * q := by
    have h1 := log_le_quarter (show (1 : ℝ) ≤ 2 * H + 1 by linarith)
    have h2 := quarter_le (show (0 : ℝ) ≤ 2 * H + 1 by linarith)
      (show 2 * (H : ℝ) + 1 ≤ 3 * q ^ 4 by rw [hq4]; linarith) (by linarith)
    linarith
  have hlogR : 2 + Real.log ((R : ℝ) + 1) ≤ 8 * q := by
    have h1 := log_le_quarter (show (1 : ℝ) ≤ R + 1 by
      have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith)
    have h2 := quarter_le (show (0 : ℝ) ≤ R + 1 by positivity)
      (show (R : ℝ) + 1 ≤ 3 * q ^ 4 by nlinarith) (by linarith)
    linarith
  -- bound each term on rings
  have hS : ∀ μ ∈ normBall M, μ ≠ 0 ∧ ringNum μ ≤ R := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hμ).2
    refine ⟨fun h ↦ by rw [h, show (0 : Eis).norm = 0 from rfl] at h1; omega, ?_⟩
    have h3 := ringNum_sq_le μ
    have : ringNum μ * ringNum μ ≤ 2 * M := by
      have : ((ringNum μ : ℝ)) ^ 2 ≤ 2 * M := by
        have : (μ.norm : ℝ) ≤ M := by exact_mod_cast h2
        linarith
      have h' : ((ringNum μ * ringNum μ : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast h'
    exact Nat.le_sqrt.mpr this
  have hfψ : ∀ μ ∈ normBall M, bound1 H μ.norm ≤ ringBound H (ringNum μ) :=
    fun μ hμ ↦ bound1_le_ringBound hH1 (hS μ hμ).1
  have hl : 0 ≤ 3 + L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith); linarith
  have hsum := sum_rings_le (normBall M) R hS (ringBound H) (ringBound_nonneg hH1) _ hfψ
  refine hsum.trans ?_
  -- harmonic sums over `Icc 1 R`
  have hconv : ∀ g : ℝ → ℝ, (∀ x, 1 ≤ x → 0 ≤ g x) →
      ∑ r ∈ Finset.Icc 1 R, g (r : ℝ) ≤ ∑ T ∈ Finset.range (R + 1), g (max (T : ℝ) 1) := by
    intro g hg
    calc ∑ r ∈ Finset.Icc 1 R, g (r : ℝ) = ∑ r ∈ Finset.Icc 1 R, g (max (r : ℝ) 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          rw [max_eq_left this]
      _ ≤ ∑ T ∈ Finset.range (R + 1), g (max (T : ℝ) 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr; simp only [Finset.mem_range]; have := (Finset.mem_Icc.mp hr).2; omega
          · intro T _ _; exact hg _ (le_max_right _ _)
  have hS1 : ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ≤ 8 * q := by
    have := hconv (fun x ↦ 1 / x) (fun x hx ↦ by positivity)
    exact (this.trans (sum_inv_max_le R)).trans hlogR
  have hS2 : ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ^ 2 ≤ 3 := by
    have := hconv (fun x ↦ 1 / x ^ 2) (fun x hx ↦ by positivity)
    exact this.trans (sum_inv_sq_max_le R)
  have hR8 := fun r (hr : r ∈ Finset.Icc 1 R) ↦ ring_term hH1 hr
  refine (Finset.sum_le_sum hR8).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum]
  have hRc : ((R + 1 - 1 : ℕ) : ℝ) = R := by simp
  rw [hRc]
  have hsqH0 : 0 ≤ Real.sqrt (H : ℝ) := Real.sqrt_nonneg _
  have hHq : (H : ℝ) = q ^ 4 := hq4.symm
  rw [hsqH]
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hq0 : 0 ≤ q := by linarith
  have q78 : q ^ 7 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
  have q68 : q ^ 6 ≤ q ^ 8 := pow_le_pow_right₀ hq1 (by norm_num)
  set S1 := ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r
  set S2 := ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r ^ 2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun r _ ↦ by positivity
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun r _ ↦ by positivity
  have b1 : (R : ℝ) * (16 * H * (3 + L)) ≤ 288 * H ^ 2 := by
    have h1 : (R : ℝ) * (3 + L) ≤ 2 * q ^ 3 * (9 * q) := mul_le_mul hRle hL hl (by positivity)
    have h2 : (R : ℝ) * (16 * H * (3 + L)) = 16 * H * ((R : ℝ) * (3 + L)) := by ring
    rw [h2]
    calc 16 * (H : ℝ) * ((R : ℝ) * (3 + L)) ≤ 16 * H * (2 * q ^ 3 * (9 * q)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 288 * H ^ 2 := by rw [hHq]; ring
  have b2 : 64 * H * q ^ 2 * (3 + L) * S1 ≤ 4608 * H ^ 2 := by
    have h1 : (3 + L) * S1 ≤ 9 * q * (8 * q) := mul_le_mul hL hS1 hS10 (by positivity)
    calc 64 * (H : ℝ) * q ^ 2 * (3 + L) * S1 = 64 * H * q ^ 2 * ((3 + L) * S1) := by ring
      _ ≤ 64 * H * q ^ 2 * (9 * q * (8 * q)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4608 * H ^ 2 := by rw [hHq]; ring
  have b3 : 64 * (H : ℝ) ^ 2 * S2 ≤ 192 * H ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS2 (show (0 : ℝ) ≤ 64 * H ^ 2 by positivity)
    linarith
  have b4 : 32 * H * q ^ 2 * S1 ≤ 256 * H ^ 2 := by
    calc 32 * (H : ℝ) * q ^ 2 * S1 ≤ 32 * H * q ^ 2 * (8 * q) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = 256 * q ^ 7 := by rw [hHq]; ring
      _ ≤ 256 * q ^ 8 := by linarith
      _ = 256 * H ^ 2 := by rw [hHq]; ring
  have b5 : (R : ℝ) * (24 * H) ≤ 48 * H ^ 2 := by
    calc (R : ℝ) * (24 * H) ≤ 2 * q ^ 3 * (24 * H) :=
          mul_le_mul_of_nonneg_right hRle (by positivity)
      _ = 48 * q ^ 7 := by rw [hHq]; ring
      _ ≤ 48 * q ^ 8 := by linarith
      _ = 48 * H ^ 2 := by rw [hHq]; ring
  have b6 : (R : ℝ) * (8 * R) ≤ 32 * H ^ 2 := by
    have h1 : (R : ℝ) * R ≤ 2 * q ^ 3 * (2 * q ^ 3) := mul_le_mul hRle hRle hR0 (by positivity)
    calc (R : ℝ) * (8 * R) = 8 * ((R : ℝ) * R) := by ring
      _ ≤ 8 * (2 * q ^ 3 * (2 * q ^ 3)) := by linarith
      _ = 32 * q ^ 6 := by ring
      _ ≤ 32 * q ^ 8 := by linarith
      _ = 32 * H ^ 2 := by rw [hHq]; ring
  linarith [b1, b2, b3, b4, b5, b6]

/-- The units of `Eis`. -/
private def unitSet : Finset Eis :=
  ((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).image fun p ↦ (⟨p.1, p.2⟩ : Eis)).filter
    fun u ↦ u.norm = 1

/-- Recovering the triple from a unit, an element of `normBall` and a pair. -/
private def recover (x : Eis × Eis × (ℤ × Eis)) : ℤ × ℤ × ℤ :=
  let s : ℤ := x.2.1.norm
  let a := x.2.2.1
  let γ := x.1 * (s : Eis) * x.2.1 * x.2.2.2 ^ 3
  let b := (a ^ 2 - s * x.2.2.2.norm) / 3
  (a, b, (2 * γ.re - γ.im - 2 * a ^ 3 + 9 * a * b) / 27)

/-- `cubicSet H M` has at most as many elements as there are pairs attached to `u N(μ) μ`, summed
over the units `u` and the elements `μ` of `normBall M`. -/
private theorem cubicSet_card_le_pairs (H M : ℕ) :
    ((cubicSet H M).ncard : ℝ) ≤ ∑ u ∈ unitSet, ∑ μ ∈ normBall M,
      ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) := by
  classical
  set S : Set (Eis × Eis × (ℤ × Eis)) := ⋃ u ∈ unitSet, ⋃ μ ∈ normBall M,
      (fun q ↦ (u, μ, q)) '' pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs with hS
  have hfin : S.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun u _ ↦
      Set.Finite.biUnion (Finset.finite_toSet _) fun μ hμ ↦ (pairsFor_finite _ _ ?_).image _
    have := (Finset.mem_filter.mp hμ).2.1; omega
  have hsub : cubicSet H M ⊆ recover '' S := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, ⟨δ, hδ, hdisc⟩, hrad⟩
    set P := a ^ 2 - 3 * b
    set Q := 2 * a ^ 3 - 9 * a * b + 27 * c
    obtain ⟨u, μ, κ, hu, he, hμle⟩ := gammaOf_decomp hδ hdisc
    have hN := gammaOf_norm hdisc
    have hγ0 : gammaOf Q δ ≠ 0 := by
      intro h0; apply hδ; have := congrArg QuadraticAlgebra.im h0; simp [gammaOf] at this; omega
    have hμ0 : μ ≠ 0 := by rintro rfl; exact hγ0 (by simpa using he)
    have hκ0 : κ ≠ 0 := by rintro rfl; exact hγ0 (by simpa using he)
    have hun : u.norm = 1 := Eis.isUnit_iff_norm.mp hu
    have hμ1 := Eis.norm_pos hμ0
    have hκ1 := Eis.norm_pos hκ0
    have hPeq : P = μ.norm * κ.norm := by
      have h1 : P ^ 3 = (μ.norm * κ.norm) ^ 3 := by
        rw [← hN, he, Eis.norm_mul, Eis.norm_mul, Eis.norm_mul, hun, Eis.norm_intCast,
          Eis.norm_pow]; ring
      have hP0 : 0 ≤ P := by
        have : 0 ≤ P ^ 3 := by rw [h1]; positivity
        by_contra hneg; push Not at hneg
        have : P ^ 3 < 0 := Odd.pow_neg (by decide) hneg
        omega
      exact (pow_left_inj₀ hP0 (by positivity) (by norm_num)).mp h1
    have hQ : 2 * (gammaOf Q δ).re - (gammaOf Q δ).im = Q :=
      gammaOf_trace Q δ (two_dvd_of_disc hdisc)
    have hM1 : 1 ≤ M := by
      have : μ.norm ≤ (radPQ P Q : ℤ) := hμle
      have hr := (show (radPQ P Q : ℤ) ≤ M by exact_mod_cast hrad)
      omega
    have hu_mem : u ∈ unitSet := by
      obtain ⟨hx, hy⟩ := abs_le_of_norm_le (show u.norm ≤ 1 by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u.re, u.im), ?_, rfl⟩, hun⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
    have hμ_mem : μ ∈ normBall M := by
      have hμM : μ.norm ≤ M := hμle.trans (by exact_mod_cast hrad)
      obtain ⟨hx, hy⟩ := abs_le_of_norm_le hμM
      have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM1
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(μ.re, μ.im), ?_, rfl⟩, by omega, hμM⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (μ.re + M), sq_nonneg (μ.re - M),
        sq_nonneg (μ.im + M), sq_nonneg (μ.im - M)]
    have hs : ((μ.norm.natAbs : ℕ) : ℤ) = μ.norm := by
      rw [Int.natCast_natAbs, abs_of_nonneg hμ1.le]
    refine ⟨(u, μ, (a, κ)), Set.mem_biUnion hu_mem (Set.mem_biUnion hμ_mem ⟨(a, κ), ?_, rfl⟩), ?_⟩
    · refine ⟨ha, hκ0, ?_, ?_⟩
      · rw [hs, ← hPeq]; simp only [P]; rw [show a ^ 2 - (a ^ 2 - 3 * b) = 3 * b by ring, abs_mul]
        norm_num; exact_mod_cast hb
      · rw [hs, ← hPeq, show u * (μ.norm : Eis) * μ * κ ^ 3 = gammaOf Q δ from he.symm, hQ]
        rw [show Q + a ^ 3 - 3 * a * P = 27 * c by simp only [Q, P]; ring, abs_mul]
        norm_num; exact_mod_cast hc
    · simp only [recover]
      rw [← hPeq, show u * (μ.norm : Eis) * μ * κ ^ 3 = gammaOf Q δ from he.symm, hQ]
      have hb' : (a ^ 2 - P) / 3 = b := by simp only [P]; omega
      rw [hb']
      have hc' : (Q - 2 * a ^ 3 + 9 * a * b) / 27 = c := by simp only [Q]; omega
      rw [hc']
  calc ((cubicSet H M).ncard : ℝ) ≤ (S.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
    _ ≤ ∑ u ∈ unitSet, ∑ μ ∈ normBall M,
        ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) := by
        have h1 := Finset.set_ncard_biUnion_le unitSet fun u ↦ ⋃ μ ∈ normBall M,
          (fun q ↦ (u, μ, q)) '' pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs
        rw [← hS] at h1
        refine (Nat.cast_le.mpr h1).trans ?_
        push_cast
        refine Finset.sum_le_sum fun u _ ↦ ?_
        refine (Nat.cast_le.mpr (Finset.set_ncard_biUnion_le _ _)).trans ?_
        push_cast
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        rw [Set.ncard_image_of_injective _ (fun q q' h ↦ by simpa using h)]

private lemma bound1_nonneg {H s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) : 0 ≤ bound1 H s := by
  unfold bound1
  have hl : 0 ≤ 3 + Real.log (2 * H + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * H + 1 by linarith); linarith
  have h1 : 0 ≤ H * (3 + Real.log (2 * H + 1)) / Real.sqrt s := by positivity
  have h2 : 0 ≤ H * Real.sqrt H * (3 + Real.log (2 * H + 1)) / (s * Real.sqrt (Real.sqrt s)) := by
    positivity
  have h3 : 0 ≤ H ^ 2 / (s * Real.sqrt s) := by positivity
  have h4 : 0 ≤ (if s < 4 * H then H * Real.sqrt H / s + Real.sqrt H else 0) := by
    split_ifs <;> positivity
  linarith

private lemma unitSet_card : unitSet.card ≤ 9 := by
  unfold unitSet
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

private lemma norm_of_mem_unitSet {u : Eis} (hu : u ∈ unitSet) : u.norm = 1 :=
  (Finset.mem_filter.mp hu).2

private lemma norm_of_mem_normBall {μ : Eis} {M : ℕ} (hμ : μ ∈ normBall M) :
    1 ≤ μ.norm ∧ μ.norm ≤ M :=
  (Finset.mem_filter.mp hμ).2

/-- There is a constant `C` such that `cubicSet H M` has at most `C H ^ 2` elements whenever `H ≥ 1`
and `M ≤ 2 H ^ (101 / 100)`. -/
theorem cubicSet_card : ∃ C : ℝ, ∀ H M : ℕ, 1 ≤ H →
    (M : ℝ) ≤ 2 * (H : ℝ) ^ ((101 : ℝ) / 100) →
    ((cubicSet H M).ncard : ℝ) ≤ C * (H : ℝ) ^ 2 := by
  obtain ⟨K1, hK1⟩ := pairsFor_card
  obtain ⟨K2, hK2⟩ := sum_bound1
  refine ⟨9 * max K1 0 * max K2 0, fun H M hH hM ↦ ?_⟩
  have hH' : (0 : ℝ) ≤ H := by positivity
  refine (cubicSet_card_le_pairs H M).trans ?_
  have step : ∀ u ∈ unitSet, ∑ μ ∈ normBall M,
      ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ) ≤
        max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm := by
    intro u hu
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ ↦ ?_
    obtain ⟨h1, _⟩ := norm_of_mem_normBall hμ
    have hs : 1 ≤ μ.norm.natAbs := by omega
    have hnorm : (u * (μ.norm : Eis) * μ).norm = ((μ.norm.natAbs : ℕ) : ℤ) ^ 3 := by
      rw [Eis.norm_mul, Eis.norm_mul, norm_of_mem_unitSet hu, Eis.norm_intCast,
        Int.natCast_natAbs, abs_of_nonneg (by omega)]
      ring
    have h := hK1 H _ _ hH hs hnorm
    have hb : 0 ≤ bound1 (H : ℝ) ((μ.norm.natAbs : ℕ) : ℝ) := bound1_nonneg hH' (by positivity)
    have hcast : ((μ.norm.natAbs : ℕ) : ℝ) = (μ.norm : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ μ.norm))]
    rw [hcast] at h hb
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  have hsum := hK2 H M hH hM
  have hS : 0 ≤ ∑ μ ∈ normBall M, bound1 (H : ℝ) μ.norm :=
    Finset.sum_nonneg fun μ hμ ↦ bound1_nonneg hH' (by
      have := (norm_of_mem_normBall hμ).1; exact_mod_cast (by omega : 0 ≤ μ.norm))
  calc ∑ u ∈ unitSet, ∑ μ ∈ normBall M,
        ((pairsFor H (u * (μ.norm : Eis) * μ) μ.norm.natAbs).ncard : ℝ)
      ≤ ∑ u ∈ unitSet, max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm :=
        Finset.sum_le_sum step
    _ = unitSet.card * (max K1 0 * ∑ μ ∈ normBall M, bound1 H μ.norm) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (max K1 0 * (max K2 0 * H ^ 2)) := by
        apply mul_le_mul (by exact_mod_cast unitSet_card) _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (by positivity))) (le_max_right _ _)
    _ = 9 * max K1 0 * max K2 0 * H ^ 2 := by ring

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
