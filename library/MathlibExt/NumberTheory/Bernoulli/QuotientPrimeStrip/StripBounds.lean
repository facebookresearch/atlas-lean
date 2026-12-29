/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ShortSums

/-!
# Uniform estimate with von Mangoldt weights

On a strip between `X` and `X L²`, use packets of length `R` and
Vaughan cutoffs equal to `R`. Taking `L^200 ≤ R` and `R^66 ≤ X`
leaves a saving of eighty powers of `L` for every frequency in
`[1,R]`, provided `L ≥ 42` and the logarithm of the upper endpoint
is at most `L`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

open scoped ArithmeticFunction

/-- The scale assumptions are `42 ≤ L`, `log (X L²) ≤ L`, `L^200 ≤ R` and `R^66 ≤ X`. -/
structure Scale (X L : ℝ) (R : ℕ) : Prop where
  /-- Lower bound for the logarithmic scale. -/
  low : 42 ≤ L
  /-- Upper bound for the logarithms of all positive strip indices. -/
  high : log (X * L ^ 2) ≤ L
  /-- Packet size for the prescribed saving. -/
  width : L ^ 200 ≤ R
  /-- Lower endpoint large enough for both reciprocal estimates. -/
  large : (R : ℝ) ^ 66 ≤ X

variable {X L h : ℝ} {s : Finset ℕ} {R : ℕ}

namespace Scale

/-- Under the scale assumptions, `R` dominates `L`. -/
theorem le_width (a : Scale X L R) : L ≤ R :=
  (le_self_pow₀ (by linarith [a.low]) (by decide : (200 : ℕ) ≠ 0)).trans a.width

/-- Under the scale assumptions, `X` dominates `R`. -/
theorem width_le (a : Scale X L R) : (R : ℝ) ≤ X :=
  (le_self_pow₀ (by linarith [a.low, a.le_width]) (by decide : (66 : ℕ) ≠ 0)).trans a.large

/-- With the scale assumptions, the lower endpoint dominates `L^200`. -/
theorem power_le (a : Scale X L R) : L ^ 200 ≤ X := a.width.trans a.width_le

/-- Every member of a strip with these scales is a positive integer
at most the floor of the upper endpoint. -/
theorem subset (a : Scale X L R) (hs : Strip X L s) : s ⊆ Icc 1 ⌊X * L ^ 2⌋₊ := by
  intro n hn
  have h := a.width_le.trans_lt (hs.bounds n hn).1
  exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (by exact_mod_cast (Nat.cast_nonneg R).trans_lt h),
    Nat.le_floor (hs.bounds n hn).2⟩

private lemma errors (a : Scale X L R) {N : ℕ} (hn : log N ≤ L) :
    2 * L ^ 2 * X / R ^ 2 + 2 * L ^ 2 * X / R ^ 2 +
      2 * (X / R * L ^ 5 * √R * (1 + log N)) ≤ X / L ^ 80 := by
  have hl : 1 ≤ L := by linarith [a.low]
  have hr : 1 ≤ (R : ℝ) := hl.trans a.le_width
  have hx : 0 < X := by linarith [a.width_le]
  have hR : 0 < (R : ℝ) := by linarith
  have hL : 0 < L := by linarith
  have ht : L ^ 100 ≤ √R := le_sqrt_of_sq_le (by rw [← pow_mul]; exact a.width)
  have ht' : √R ≤ (R : ℝ) ^ 2 :=
    le_of_sq_le_sq (by rw [sq_sqrt hR.le, ← pow_mul]; exact le_self_pow₀ hr (by decide))
      (by positivity)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
    (by positivity : (0 : ℝ) ≤ 2)
  have hb : 2 * L ^ 2 * X / R ^ 2 ≤ 2 * L ^ 6 * X / √R := by gcongr
  have hc : 2 * (X / R * L ^ 5 * √R * (1 + log N)) ≤ 4 * L ^ 6 * X / √R := by
    calc
      _ ≤ 2 * (X / R * L ^ 5 * √R * (2 * L)) := by gcongr; linarith
      _ = _ := by
        rw [eq_div_iff (by positivity)]
        calc
          _ = 4 * L ^ 6 * X / R * √R ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hR.le, div_mul_cancel₀ _ hR.ne']
  calc
    _ ≤ 2 * L ^ 6 * X / √R + 2 * L ^ 6 * X / √R + 4 * L ^ 6 * X / √R :=
      add_le_add (add_le_add hb hb) hc
    _ = X * (8 * L ^ 6) / √R := by ring
    _ ≤ X * (L ^ 14 * L ^ 6) / L ^ 100 := by
      have : 8 ≤ L ^ 14 := le_trans (by linarith [a.low] : 8 ≤ L)
        (le_self_pow₀ hl (by decide))
      gcongr
    _ = X / L ^ 80 := by field_simp

/-- On any strip with these scales the twisted von Mangoldt sum saves
a factor `L^80` relative to `X`, uniformly for `1 ≤ h ≤ R`. -/
theorem mangoldt (a : Scale X L R) (hs : Strip X L s) (hh : 1 ≤ h) (hh' : h ≤ R) :
    ‖∑ n ∈ s, (Λ n : ℂ) * (𝐞 (h * X ^ 2 / n) : ℂ)‖ ≤ X / L ^ 80 := by
  let N := ⌊X * L ^ 2⌋₊
  have hl : 2 ≤ L := by linarith [a.low]
  have hr := a.low.trans a.le_width
  have hr₁ : 1 ≤ (R : ℝ) := by linarith
  have hx := a.large
  have hx₀ : 0 < X := by linarith [a.width_le]
  have hm : Monotone (fun n : ℕ => log n) := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using log_natCast_nonneg n
    exact log_le_log (by positivity) (by exact_mod_cast hmn)
  have hn : log N ≤ L := by
    rcases eq_or_ne N 0 with hN | hN
    · rw [hN, Nat.cast_zero, log_zero]; linarith
    exact (log_le_log (by positivity) (Nat.floor_le (by positivity))).trans a.high
  obtain ⟨A, B, C, D, hw, ha, hb, hcd, he⟩ :=
    MathlibExt.NumberTheory.SquarefreeBinomial.vaughan_weights R
  have hA (i : ℕ) (_ : i ∈ Icc 1 N) : |A i| ≤ L := (hw i).1.trans (by linarith)
  have hB (i : ℕ) (hi : i ∈ Icc 1 N) : |B i| ≤ L :=
    (hw i).2.1.trans ((hm (mem_Icc.mp hi).2).trans hn)
  have hC (i : ℕ) (_ : i ∈ Icc 1 N) : |C i| ≤ L := (hw i).2.2.1.trans (by linarith)
  have hD (i : ℕ) (hi : i ∈ Icc 1 N) : |D i| ≤ L :=
    (hw i).2.2.2.trans ((hm (mem_Icc.mp hi).2).trans hn)
  have hr' : R ≤ R ^ 2 := Nat.le_self_pow (by decide) _
  have hxs := (pow_le_pow_right₀ hr₁ (by decide : 34 ≤ 66)).trans hx
  have he' (n) (hn : n ∈ s) : R < n := by
    exact_mod_cast a.width_le.trans_lt (hs.bounds _ hn).1
  rw [split_twist (a.subset hs) he' he]
  refine (norm_add_le _ _).trans (le_trans ?_ (a.errors hn))
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    (long_products hs hl a.le_width hr hxs hh hh' hC hD hcd)
  · exact short_products hs hl a.le_width hr hx hh hh' hA
      (fun d hd => ha d (hr'.trans_lt hd)) hm (log_natCast_nonneg _) hn
  · exact short_products hs hl a.le_width hr hx hh hh' hB hb
      monotone_const zero_le_one (by linarith)

end Scale

end MathlibExt.NumberTheory.QuotientPrimeStrip
