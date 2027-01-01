/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.NumberTheory.SquarefreeBinomial.FourierReflection
public import MathlibExt.NumberTheory.SquarefreeBinomial.PrimePhase
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean fractional parts over the prime interval

On the unit interval the function `min(t, 99(1-t))` lies below `t` and
agrees at both endpoints. Its sum with its reflection under `t ↦ 0.99 - t`
modulo one is exactly `0.99`. Approximate reflection symmetry therefore
gives a lower bound on the mean fractional part. Negation gives the other
bound without a continuity assumption at the jump.
-/

public section

open Finset Filter AddCircle
open scoped FourierTransform ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private noncomputable def tent : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨liftIco 1 0 (fun t : ℝ => (↑(min t (99 * (1 - t))) : ℂ)),
    liftIco_continuous (by norm_num) (by fun_prop)⟩

private lemma tent_apply {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    (tent t).re = min t (99 * (1 - t)) := by
  change (liftIco 1 0 (fun x : ℝ => (↑(min x (99 * (1 - x))) : ℂ)) ↑t).re = _
  rw [liftIco_zero_coe_apply ht, Complex.ofReal_re]

private lemma tent_reflection (t : ℝ) :
    (tent t).re + (tent (↑(99 / 100 : ℝ) - (t : AddCircle (1 : ℝ)))).re = 99 / 100 := by
  rw [← coe_fract t]
  set x := Int.fract t
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨hl, hu⟩ := hx
  rw [tent_apply ⟨hl, hu⟩, ← AddCircle.coe_sub]
  by_cases h : x ≤ 99 / 100
  · rw [tent_apply (show 99 / 100 - x ∈ Set.Ico (0 : ℝ) 1 by constructor <;> linarith)]
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · have he : (↑(99 / 100 - x : ℝ) : AddCircle (1 : ℝ)) = ↑(99 / 100 - x + 1 : ℝ) := by
      rw [AddCircle.coe_add, coe_period, add_zero]
    rw [he, tent_apply (show 99 / 100 - x + 1 ∈ Set.Ico (0 : ℝ) 1 by
      constructor <;> linarith)]
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    ring

private lemma tent_lower (S : Finset ℕ) (t : ℕ → ℝ)
    (h : ‖∑ i ∈ S, (tent (t i) - tent (↑(99 / 100 : ℝ) - (t i : AddCircle (1 : ℝ))))‖ ≤
      1 / 100 * S.card) :
    49 / 100 * (S.card : ℝ) ≤ ∑ i ∈ S, Int.fract (t i) := by
  have he := (Complex.abs_re_le_norm _).trans h
  rw [abs_le, Complex.re_sum] at he
  have hb (i : ℕ) (_ : i ∈ S) :
      (tent (t i) - tent (↑(99 / 100 : ℝ) - (t i : AddCircle (1 : ℝ)))).re ≤
        2 * Int.fract (t i) - 99 / 100 := by
    have ht : (tent (t i)).re ≤ Int.fract (t i) := by
      rw [← coe_fract (t i), tent_apply ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
      exact min_le_left _ _
    rw [Complex.sub_re]
    linarith [tent_reflection (t i)]
  have hh := he.1.trans (sum_le_sum hb)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hh
  linarith

/-- There are finitely many integer frequencies and a tolerance `δ > 0`
such that for any finite sample of real numbers indexed by naturals, if
the indicated nonconstant Fourier sums are at most `δ` times the sample
size in norm, the sum of fractional parts lies between `0.49` and `0.51`
times the sample size. -/
theorem fractional_test :
    ∃ I : Finset ℤ, ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Finset ℕ) (t : ℕ → ℝ),
      (∀ n ∈ I, n ≠ 0 → ‖∑ i ∈ S, fourier n (t i : AddCircle (1 : ℝ))‖ ≤ δ * S.card) →
      49 / 100 * (S.card : ℝ) ≤ ∑ i ∈ S, Int.fract (t i) ∧
      ∑ i ∈ S, Int.fract (t i) ≤ 51 / 100 * S.card := by
  obtain ⟨I, δ, hδ, h⟩ := fourier_reflection tent (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨I, δ, hδ, ?_⟩
  intro S t ht
  refine ⟨tent_lower S t (h S (fun i => ↑(t i)) _ ht), ?_⟩
  have hn (n) (h₁ : n ∈ I) (h₂ : n ≠ 0) :
      ‖∑ i ∈ S, fourier n (↑(-t i) : AddCircle (1 : ℝ))‖ ≤ δ * S.card := by
    simp only [AddCircle.coe_neg, fourier_apply, zsmul_neg, toCircle_neg, Circle.coe_inv_eq_conj,
      ← map_sum, Complex.norm_conj]
    exact ht n h₁ h₂
  have hh := tent_lower S (fun i => -t i) (h S (fun i => ↑(-t i)) _ hn)
  have he (i) (_ : i ∈ S) : Int.fract (t i) + Int.fract (-t i) ≤ 1 := by
    by_cases h : Int.fract (t i) = 0
    · rw [h, zero_add]; exact (Int.fract_lt_one _).le
    · rw [Int.fract_neg h]; linarith
  have hsum := sum_le_sum he
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

private lemma one_cut {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      49 / 100 * ((primeBlock (R ^ 64)).card : ℝ) ≤
        ∑ p ∈ primeBlock (R ^ 64), Int.fract (v / (p : ℝ) ^ d) ∧
      ∑ p ∈ primeBlock (R ^ 64), Int.fract (v / (p : ℝ) ^ d) ≤
        51 / 100 * ((primeBlock (R ^ 64)).card : ℝ) := by
  obtain ⟨I, δ, hδ, h⟩ := fractional_test
  have he : ∀ᶠ R : ℕ in atTop, ∀ n ∈ I, n ≠ 0 → ∀ v : ℕ,
      (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ‖∑ p ∈ primeBlock (R ^ 64), (𝐞 (n * (v : ℝ) / (p : ℝ) ^ d) : ℂ)‖ ≤
        δ * (primeBlock (R ^ 64)).card := by
    rw [eventually_all_finset]
    intro n _
    by_cases hn : n = 0
    · simp [hn]
    · exact (prime_phase hn hd hd' hδ).mono fun _ hr _ => hr
  filter_upwards [he] with R hR
  intro v hv hv'
  apply h _ (fun p => v / (p : ℝ) ^ d)
  intro n hn hn'
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (hR n hn hn' v hv hv')
  intro p _
  rw [fourier_coe_apply, Real.fourierChar_apply]
  push_cast
  congr 1
  ring

/-- Sum of the fractional parts of `v / p^d` for `1 ≤ d ≤ 3`. -/
@[expose] noncomputable def cutSum (p v : ℕ) : ℝ :=
  ∑ d ∈ Ico 1 4, Int.fract (v / (p : ℝ) ^ d)

/-- For every sufficiently large natural `R` with `P = R^64`, and uniformly
for natural `P^4 ≤ v ≤ P^70`, the sum of `cutSum p v` over primes in
`(P,2P]` lies between `1.47` and `1.53` times the prime count. -/
theorem cutSum_bounds :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      147 / 100 * ((primeBlock (R ^ 64)).card : ℝ) ≤
        ∑ p ∈ primeBlock (R ^ 64), cutSum p v ∧
      ∑ p ∈ primeBlock (R ^ 64), cutSum p v ≤
        153 / 100 * ((primeBlock (R ^ 64)).card : ℝ) := by
  filter_upwards [one_cut (d := 1) le_rfl (by decide), one_cut (d := 2) (by decide) (by decide),
    one_cut (d := 3) (by decide) le_rfl] with R h₁ h₂ h₃
  intro v hv hv'
  simp only [cutSum, show Ico 1 4 = ({1, 2, 3} : Finset ℕ) by decide,
    sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)), sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)),
    sum_singleton, sum_add_distrib]
  constructor <;> linarith [h₁ v hv hv', h₂ v hv hv', h₃ v hv hv']

end MathlibExt.NumberTheory.SquarefreeBinomial
