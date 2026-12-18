/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.MeanValue
import MathlibExt.NumberTheory.SiegelWalfisz.PartialSummation
import MathlibExt.NumberTheory.SiegelWalfisz.Siegel

/-!
# Lower bounds for Dirichlet `L`-functions right of `Re s = 1`

Write `s = σ + it` with `1 < σ ≤ 2` and `ℒ = log(q(|t| + 3))`. We prove lower bounds of the
shape `|L(s, χ)| ≫_ε q^{-ε} ℒ^{-K}` for non-principal `χ` modulo `q`, and
`|ζ(s)| ≫ log(|t| + 3)^{-K}` for `|t| ≥ 1`.

The argument combines the inequality `|L(σ, χ₀)^3 L(σ + it, χ)^4 L(σ + 2it, χ^2)| ≥ 1`
(from `3 + 4 cos θ + cos 2θ ≥ 0`) with the partial-summation upper bounds for `L` and `L'`.
This gives `|L(σ + it, χ)|^4 ≫ (σ - 1)^3 / ℒ^{O(1)}`; a mean value estimate on a horizontal
segment then pushes this bound from `σ = 1 + η` (with `η` a negative power of `ℒ`) to the left.
For a real character (`χ^2 = 1`) the point `s = 1` is handled by Siegel's theorem.

## Main results

* `exists_le_norm_LFunction`: `c q^{-ε} ≤ ℒ^K |L(s, χ)|` for non-principal `χ`.
* `exists_le_norm_riemannZeta`: `c ≤ log(|t| + 3)^K |ζ(s)|` for `|t| ≥ 1`.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapters 13, 14 and
  21)][davenport1980multiplicative]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Set

/-! ### Elementary estimates -/

private lemma one_le_cast_of_neZero (q : ℕ) [NeZero q] : (1 : ℝ) ≤ q :=
  Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne q))

private lemma one_le_log (q : ℕ) [NeZero q] (t : ℝ) : 1 ≤ Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq := one_le_cast_of_neZero q
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  nlinarith [abs_nonneg t]

private lemma log_le_log_of_abs_le (q : ℕ) [NeZero q] {t u : ℝ} (h : |t| ≤ u) :
    Real.log ((q : ℝ) * (|t| + 3)) ≤ Real.log ((q : ℝ) * (u + 3)) := by
  have hq := one_le_cast_of_neZero q
  apply Real.log_le_log (by positivity)
  gcongr

private lemma log_two_mul_le (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log ((q : ℝ) * (|2 * t| + 3)) ≤ 2 * Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq := one_le_cast_of_neZero q
  have h := Real.log_pow ((q : ℝ) * (|t| + 3)) 2
  push_cast at h
  rw [← h]
  apply Real.log_le_log (by positivity)
  rw [abs_mul, abs_two]
  have h3 : 3 ≤ (q : ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
  nlinarith [abs_nonneg t]

private lemma log_four_le (q : ℕ) [NeZero q] (t : ℝ) :
    Real.log ((q : ℝ) * (1 + 3)) ≤ 2 * Real.log ((q : ℝ) * (|t| + 3)) := by
  have hq := one_le_cast_of_neZero q
  have h := Real.log_pow ((q : ℝ) * (|t| + 3)) 2
  push_cast at h
  rw [← h]
  apply Real.log_le_log (by positivity)
  have h3 : 3 * q ≤ (q : ℝ) * (|t| + 3) := by nlinarith [abs_nonneg t]
  nlinarith

private lemma re_aux (σ t : ℝ) : ((σ : ℂ) + t * I).re = σ := by simp

private lemma im_aux (σ t : ℝ) : ((σ : ℂ) + t * I).im = t := by simp

/-- Mean value inequality along a segment, with the derivative bound needed only off the
endpoint `b`. -/
private lemma norm_sub_le_of_segment {f : ℂ → ℂ} {a b : ℂ} {D : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (a + x * (b - a)))
    (hD : ∀ x ∈ Ico (0 : ℝ) 1, ‖deriv f (a + x * (b - a))‖ ≤ D) :
    ‖f b - f a‖ ≤ D * ‖b - a‖ := by
  have hder : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ f (a + x * (b - a)))
      (deriv f (a + x * (b - a)) * (b - a)) (Icc 0 1) x := by
    intro x hx
    have hin : HasDerivAt (fun y : ℝ ↦ a + (y : ℂ) * (b - a)) (b - a) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).mul_const (b - a)).const_add a
    exact ((hf x hx).hasDerivAt.comp x hin).hasDerivWithinAt
  have hbd : ∀ x ∈ Ico (0 : ℝ) 1, ‖deriv f (a + x * (b - a)) * (b - a)‖ ≤ D * ‖b - a‖ := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd 1 (by simp)
  simpa using key

/-- The pushing-left argument: a lower bound for `‖f σ‖⁴` that degenerates like `(σ - 1) ^ 3`
together with a Lipschitz bound gives a uniform lower bound on `(1, 2]`. -/
private lemma one_le_of_push {f : ℝ → ℂ} {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (h16 : 1 ≤ 16 * B * D ^ 4)
    (h1 : ∀ σ ∈ Ioc (1 : ℝ) 2, (σ - 1) ^ 3 ≤ B * ‖f σ‖ ^ 4)
    (h2 : ∀ σ ∈ Ioc (1 : ℝ) 2, ∀ σ' ∈ Ioc (1 : ℝ) 2, ‖f σ - f σ'‖ ≤ D * |σ - σ'|) :
    ∀ σ ∈ Ioc (1 : ℝ) 2, 1 ≤ 16 * B * D ^ 3 * ‖f σ‖ := by
  set η := 1 / (16 * B * D ^ 4) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; exact h16
  have hηe : 16 * B * D ^ 4 * η = 1 := by rw [hη]; field_simp
  have far : ∀ σ ∈ Ioc (1 : ℝ) 2, η ≤ σ - 1 → 2 * η * D ≤ ‖f σ‖ := by
    intro σ hσ hle
    have h3 : B * (2 * η * D) ^ 4 ≤ B * ‖f σ‖ ^ 4 := by
      calc B * (2 * η * D) ^ 4 = η ^ 3 * (16 * B * D ^ 4 * η) := by ring
        _ = η ^ 3 := by rw [hηe, mul_one]
        _ ≤ (σ - 1) ^ 3 := by gcongr
        _ ≤ _ := h1 σ hσ
    have h4 := le_of_mul_le_mul_left h3 hB
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 h4
  intro σ hσ
  have hfin : η * D ≤ ‖f σ‖ := by
    by_cases hle : η ≤ σ - 1
    · have := far σ hσ hle
      nlinarith
    · push Not at hle
      have hσ' : 1 + η ∈ Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have h1' := far (1 + η) hσ' (by linarith)
      have h2' := h2 (1 + η) hσ' σ hσ
      have habs : |1 + η - σ| ≤ η := by rw [abs_le]; constructor <;> linarith [hσ.1]
      have := norm_sub_norm_le (f (1 + η)) (f σ)
      have := mul_le_mul_of_nonneg_left habs hD.le
      linarith
  calc (1 : ℝ) = 16 * B * D ^ 3 * (η * D) := by rw [← hηe]; ring
    _ ≤ _ := by gcongr

/-! ### Upper bounds from partial summation -/

/-- The upper bounds for `L` and `L'` used below. -/
private def UB (C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re → s.re ≤ 2 →
    (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖LFunction χ s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 3)) ∧
      ‖deriv (LFunction χ) s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 3)) ^ 2) ∧
    ‖LFunction (1 : DirichletCharacter ℂ q) s‖ ≤
      1 / ‖s - 1‖ + C * Real.log ((q : ℝ) * (|s.im| + 3)) ∧
    ‖deriv (LFunction (1 : DirichletCharacter ℂ q)) s‖ ≤
      1 / ‖s - 1‖ ^ 2 + C * Real.log ((q : ℝ) * (|s.im| + 3)) ^ 2

private lemma exists_UB : ∃ C : ℝ, 1 ≤ C ∧ UB C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_iteratedDeriv_LFunction_le 0
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_iteratedDeriv_LFunction_le 1
  refine ⟨max 1 (max C₀ C₁), le_max_left _ _, fun q _ s hs hs2 ↦ ?_⟩
  obtain ⟨a0, b0⟩ := h₀ q s hs hs2
  obtain ⟨a1, b1⟩ := h₁ q s hs hs2
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at a0 a1 b0 b1
  norm_num at a0 a1 b0 b1
  set L := Real.log ((q : ℝ) * (|s.im| + 3))
  have hL : 0 ≤ L := zero_le_one.trans (one_le_log q s.im)
  have hC0 : C₀ * L ≤ max 1 (max C₀ C₁) * L :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hL
  have hC1 : C₁ * L ^ 2 ≤ max 1 (max C₀ C₁) * L ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hs1 : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h ↦ by rw [h] at hs; simp at hs))
  have hq : (0 : ℝ) < q := by have := one_le_cast_of_neZero q; linarith
  have htot : (q.totient : ℝ) / q ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le q) hq.le
  refine ⟨fun χ hχ ↦ ⟨(a0 χ hχ).trans hC0, (a1 χ hχ).trans hC1⟩, ?_, ?_⟩
  · have hm : ‖(q.totient : ℂ) / q / (s - 1)‖ ≤ 1 / ‖s - 1‖ := by
      rw [show ‖(q.totient : ℂ) / q / (s - 1)‖ = ((q.totient : ℝ) / q) / ‖s - 1‖ by
        simp]
      gcongr
    have := norm_sub_norm_le (LFunction (1 : DirichletCharacter ℂ q) s)
      ((q.totient : ℂ) / q / (s - 1))
    linarith
  · have hm : ‖-((q.totient : ℂ) / q) / (s - 1) ^ 2‖ ≤ 1 / ‖s - 1‖ ^ 2 := by
      rw [show ‖-((q.totient : ℂ) / q) / (s - 1) ^ 2‖ = ((q.totient : ℝ) / q) / ‖s - 1‖ ^ 2 by
        simp]
      gcongr
    have := norm_sub_norm_le (deriv (LFunction (1 : DirichletCharacter ℂ q)) s)
      (-((q.totient : ℂ) / q) / (s - 1) ^ 2)
    linarith

/-! ### The `3 + 4 cos θ + cos 2θ` inequality and its ingredients -/

private lemma prod_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    1 ≤ ‖LFunction (1 : DirichletCharacter ℂ q) σ‖ ^ 3 * ‖LFunction χ (σ + t * I)‖ ^ 4 *
      ‖LFunction (χ ^ 2) (σ + ((2 * t : ℝ) : ℂ) * I)‖ := by
  have h := norm_LFunction_product_ge_one (χ := χ) (sub_pos.2 hσ) t
  have e1 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = σ := by push_cast; ring
  have e2 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = σ + t * I := by push_cast; ring
  have e3 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + 2 * I * t = σ + ((2 * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e2, e3, e1] at h
  simpa [norm_mul, norm_pow] using h

private lemma norm_ofReal_sub_one {σ : ℝ} (hσ : 1 < σ) : ‖(σ : ℂ) - 1‖ = σ - 1 := by
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- The principal `L`-function at the real point `σ`. -/
private lemma principal_real {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) (q : ℕ) [NeZero q] {σ : ℝ}
    (hσ : σ ∈ Ioc (1 : ℝ) 2) (t : ℝ) :
    ‖LFunction (1 : DirichletCharacter ℂ q) σ‖ * (σ - 1) ≤
      (1 + C) * Real.log ((q : ℝ) * (|t| + 3)) := by
  have h := (hC q (σ : ℂ) (by simpa using hσ.1) (by simpa using hσ.2)).2.1
  rw [norm_ofReal_sub_one hσ.1] at h
  simp only [ofReal_im, abs_zero, zero_add] at h
  have hL3 : Real.log ((q : ℝ) * 3) ≤ Real.log ((q : ℝ) * (|t| + 3)) := by
    have := log_le_log_of_abs_le q (t := 0) (u := |t|) (by simp)
    simpa using this
  have hL := one_le_log q t
  have hL0 : 0 ≤ Real.log ((q : ℝ) * 3) := by
    have := one_le_log q 0; simp only [abs_zero, zero_add] at this; linarith
  have hd : 0 < σ - 1 := by linarith [hσ.1]
  have hd1 : σ - 1 ≤ 1 := by linarith [hσ.2]
  calc ‖LFunction (1 : DirichletCharacter ℂ q) σ‖ * (σ - 1)
      ≤ (1 / (σ - 1) + C * Real.log ((q : ℝ) * 3)) * (σ - 1) := by gcongr
    _ = 1 + C * Real.log ((q : ℝ) * 3) * (σ - 1) := by field_simp
    _ ≤ 1 + C * Real.log ((q : ℝ) * (|t| + 3)) * 1 := by gcongr
    _ ≤ (1 + C) * Real.log ((q : ℝ) * (|t| + 3)) := by nlinarith

/-- The principal `L`-function at `σ + 2 i t`, away from the pole. -/
private lemma principal_two {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) (q : ℕ) [NeZero q] {σ : ℝ}
    (hσ : σ ∈ Ioc (1 : ℝ) 2) (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρs : ρ ≤ ‖(σ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1‖) :
    ‖LFunction (1 : DirichletCharacter ℂ q) (σ + ((2 * t : ℝ) : ℂ) * I)‖ ≤
      1 / ρ + 2 * C * Real.log ((q : ℝ) * (|t| + 3)) := by
  have h := (hC q ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by rw [re_aux]; exact hσ.1)
    (by rw [re_aux]; exact hσ.2)).2.1
  rw [im_aux] at h
  refine h.trans (add_le_add (one_div_le_one_div_of_le hρ hρs) ?_)
  have := mul_le_mul_of_nonneg_left (log_two_mul_le q t) (by linarith : (0 : ℝ) ≤ C)
  linarith

/-- Mean value inequality for a non-principal `L`-function on a segment in `1 ≤ Re s ≤ 2`
whose first endpoint lies in `Re s > 1`. -/
private lemma seg {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {a b : ℂ} (ha : 1 < a.re) (ha2 : a.re ≤ 2)
    (hb : 1 ≤ b.re) (hb2 : b.re ≤ 2) {T : ℝ} (hTa : |a.im| ≤ T) (hTb : |b.im| ≤ T) :
    ‖LFunction χ b - LFunction χ a‖ ≤ C * Real.log ((q : ℝ) * (T + 3)) ^ 2 * ‖b - a‖ := by
  apply norm_sub_le_of_segment (fun x _ ↦ differentiable_LFunction hχ _)
  intro x hx
  have hre : (a + x * (b - a)).re = (1 - x) * a.re + x * b.re := by simp; ring
  have him : (a + x * (b - a)).im = (1 - x) * a.im + x * b.im := by simp; ring
  obtain ⟨hx0, hx1⟩ := hx
  have h1 : 1 < (a + x * (b - a)).re := by rw [hre]; nlinarith
  have h2 : (a + x * (b - a)).re ≤ 2 := by rw [hre]; nlinarith
  have hT : |(a + x * (b - a)).im| ≤ T := by
    rw [him]
    calc |(1 - x) * a.im + x * b.im| ≤ (1 - x) * |a.im| + x * |b.im| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - x), abs_of_nonneg hx0]
      _ ≤ (1 - x) * T + x * T := by gcongr
      _ = T := by ring
  refine ((hC q _ h1 h2).1 χ hχ).2.trans ?_
  have := one_le_log q (a + x * (b - a)).im
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
    (log_le_log_of_abs_le q hT) 2) (by linarith)

/-- Lipschitz bound for a non-principal `L`-function on a horizontal segment. -/
private lemma lip {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (t : ℝ) {σ σ' : ℝ} (hσ : σ ∈ Ioc (1 : ℝ) 2)
    (hσ' : σ' ∈ Ioc (1 : ℝ) 2) :
    ‖LFunction χ (σ + t * I) - LFunction χ (σ' + t * I)‖ ≤
      C * Real.log ((q : ℝ) * (|t| + 3)) ^ 2 * |σ - σ'| := by
  have h := seg hC1 hC hχ (a := σ' + t * I) (b := σ + t * I) (T := |t|)
    (by rw [re_aux]; exact hσ'.1) (by rw [re_aux]; exact hσ'.2) (by rw [re_aux]; linarith [hσ.1])
    (by rw [re_aux]; exact hσ.2) (by rw [im_aux]) (by rw [im_aux])
  have e : (σ : ℂ) + t * I - (σ' + t * I) = ((σ - σ' : ℝ) : ℂ) := by push_cast; ring
  rwa [e, norm_real, Real.norm_eq_abs] at h

/-! ### Case `χ ^ 2 ≠ 1` -/

private lemma caseA {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (s : ℂ) (hs : 1 < s.re)
    (hs2 : s.re ≤ 2) :
    1 ≤ 32 * C ^ 4 * (1 + C) ^ 3 * Real.log ((q : ℝ) * (|s.im| + 3)) ^ 10 *
      ‖LFunction χ s‖ := by
  set t := s.im
  set L := Real.log ((q : ℝ) * (|t| + 3)) with hLdef
  have hL : 1 ≤ L := one_le_log q t
  have key := one_le_of_push (f := fun σ : ℝ ↦ LFunction χ (σ + t * I))
    (B := 2 * C * (1 + C) ^ 3 * L ^ 4) (D := C * L ^ 2) (by positivity) (by positivity)
    (by
      have : 1 ≤ C ^ 5 * (1 + C) ^ 3 * L ^ 12 := by
        have h1 : 1 ≤ C ^ 5 := one_le_pow₀ hC1
        have h2 : 1 ≤ (1 + C) ^ 3 := one_le_pow₀ (by linarith)
        have h3 : 1 ≤ L ^ 12 := one_le_pow₀ hL
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      nlinarith)
    (fun σ hσ ↦ ?_) (fun σ hσ σ' hσ' ↦ lip hC1 hC hχ t hσ hσ') s.re ⟨hs, hs2⟩
  · rw [Complex.re_add_im] at key
    calc (1 : ℝ) ≤ _ := key
      _ = _ := by ring
  · have hprod := prod_ge χ hσ.1 t
    have ha := principal_real hC1 hC q hσ t
    have hc : ‖LFunction (χ ^ 2) (σ + ((2 * t : ℝ) : ℂ) * I)‖ ≤ 2 * C * L := by
      have h := (hC q ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by rw [re_aux]; exact hσ.1)
        (by rw [re_aux]; exact hσ.2)).1 _ hχ2
      rw [im_aux] at h
      have := mul_le_mul_of_nonneg_left (log_two_mul_le q t) (by linarith : (0 : ℝ) ≤ C)
      linarith [h.1]
    have hd : 0 < σ - 1 := by linarith [hσ.1]
    set a := ‖LFunction (1 : DirichletCharacter ℂ q) σ‖
    set b := ‖LFunction χ (σ + t * I)‖
    set c := ‖LFunction (χ ^ 2) (σ + ((2 * t : ℝ) : ℂ) * I)‖
    change (σ - 1) ^ 3 ≤ 2 * C * (1 + C) ^ 3 * L ^ 4 * b ^ 4
    calc (σ - 1) ^ 3 ≤ (σ - 1) ^ 3 * (a ^ 3 * b ^ 4 * c) :=
          le_mul_of_one_le_right (by positivity) hprod
      _ = (a * (σ - 1)) ^ 3 * b ^ 4 * c := by ring
      _ ≤ ((1 + C) * L) ^ 3 * b ^ 4 * (2 * C * L) := by gcongr
      _ = _ := by ring

/-! ### Case `χ ^ 2 = 1` -/

/-- Near `s = 1`, a real character is bounded below by Siegel's theorem. -/
private lemma near {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {cs Q : ℝ} (hQ : 0 ≤ Q)
    (hS : cs ≤ Q * ‖LFunction χ 1‖) (s : ℂ) (hs : 1 < s.re) (hs2 : s.re ≤ 2)
    (ht : |s.im| ≤ 1)
    (hsm : 2 * Q * (C * Real.log ((q : ℝ) * (1 + 3)) ^ 2 * ‖s - 1‖) ≤ cs) :
    cs ≤ 2 * Q * ‖LFunction χ s‖ := by
  have h := seg hC1 hC hχ (a := s) (b := 1) (T := 1) hs hs2 (by simp) (by norm_num) ht
    (by simp)
  rw [norm_sub_rev 1 s] at h
  have h' := mul_le_mul_of_nonneg_left
    ((norm_sub_norm_le (LFunction χ 1) (LFunction χ s)).trans h) hQ
  nlinarith

/-- Away from `s = 1`, the `3 + 4 cos θ + cos 2θ` inequality for a real character. -/
private lemma far_bound {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (t : ℝ) {σ ρ : ℝ}
    (hσ : σ ∈ Ioc (1 : ℝ) 2) (hρ : 0 < ρ) (hρs : ρ ≤ ‖(σ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1‖) :
    (σ - 1) ^ 3 ≤ (1 + C) ^ 3 * Real.log ((q : ℝ) * (|t| + 3)) ^ 3 *
      (1 / ρ + 2 * C * Real.log ((q : ℝ) * (|t| + 3))) * ‖LFunction χ (σ + t * I)‖ ^ 4 := by
  have hprod := prod_ge χ hσ.1 t
  rw [hχ2] at hprod
  have ha := principal_real hC1 hC q hσ t
  have hc := principal_two hC1 hC q hσ t hρ hρs
  have hd : 0 < σ - 1 := by linarith [hσ.1]
  have hL1 := one_le_log q t
  set L := Real.log ((q : ℝ) * (|t| + 3))
  set a := ‖LFunction (1 : DirichletCharacter ℂ q) σ‖
  set b := ‖LFunction χ (σ + t * I)‖
  set c := ‖LFunction (1 : DirichletCharacter ℂ q) (σ + ((2 * t : ℝ) : ℂ) * I)‖
  calc (σ - 1) ^ 3 ≤ (σ - 1) ^ 3 * (a ^ 3 * b ^ 4 * c) :=
        le_mul_of_one_le_right (by positivity) hprod
    _ = (a * (σ - 1)) ^ 3 * b ^ 4 * c := by ring
    _ ≤ ((1 + C) * L) ^ 3 * b ^ 4 * (1 / ρ + 2 * C * L) := by
      have : 0 ≤ ((1 + C) * L) ^ 3 * b ^ 4 :=
        mul_nonneg (pow_nonneg (mul_nonneg (by linarith) (by linarith)) 3) (by positivity)
      gcongr
    _ = _ := by ring

private lemma one_le_mul_four {x y z w : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hw : 1 ≤ w) : 1 ≤ x * y * z * w := by
  calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

private lemma caseB {C : ℝ} (hC1 : 1 ≤ C) (hC : UB C) {cs Q : ℝ} (hcs : 0 < cs) (hQ : 1 ≤ Q)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    (hS : cs ≤ Q * ‖LFunction χ 1‖) (s : ℂ) (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    min (cs / 2) (min 1 (cs / (4 * C)) ^ 3 /
        (1024 * ((1 + C) ^ 3 * (4 / min 1 (cs / (4 * C)) + 2 * C)) * C ^ 3)) ≤
      Q ^ 4 * Real.log ((q : ℝ) * (|s.im| + 3)) ^ 17 * ‖LFunction χ s‖ := by
  set t := s.im with ht
  set L := Real.log ((q : ℝ) * (|t| + 3)) with hLdef
  set L₄ := Real.log ((q : ℝ) * (1 + 3)) with hL4def
  set a := min 1 (cs / (4 * C)) with hadef
  set E := (1 + C) ^ 3 * (4 / a + 2 * C) with hEdef
  set ρ := min 1 (cs / (4 * C * Q * L₄ ^ 2)) with hρdef
  have hL : 1 ≤ L := one_le_log q t
  have hL4 : 1 ≤ L₄ := by have := one_le_log q 1; simpa using this
  have hL4L : L₄ ≤ 2 * L := log_four_le q t
  have hC0 : 0 < C := by linarith
  have hQ0 : 0 < Q := by linarith
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρcs : ρ * (4 * C * Q * L₄ ^ 2) ≤ cs :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hρa : a ≤ 4 * Q * L ^ 2 * ρ := by
    rcases min_choice 1 (cs / (4 * C * Q * L₄ ^ 2)) with h | h
    · rw [hρdef, h]
      have : 1 ≤ 4 * Q * L ^ 2 * 1 := by nlinarith [one_le_pow₀ (n := 2) hL]
      linarith
    · rw [hρdef, h]
      have h1 : a ≤ cs / (4 * C) := min_le_right _ _
      have h2 : cs / (4 * C) ≤ 4 * Q * L ^ 2 * (cs / (4 * C * Q * L₄ ^ 2)) := by
        rw [show 4 * Q * L ^ 2 * (cs / (4 * C * Q * L₄ ^ 2)) =
          cs / (4 * C) * (4 * L ^ 2 / L₄ ^ 2) by field_simp]
        apply le_mul_of_one_le_right (by positivity)
        rw [one_le_div (by positivity)]
        nlinarith
      linarith
  have hb0 : 0 ≤ ‖LFunction χ s‖ := norm_nonneg _
  have hs' : (s.re : ℂ) + t * I = s := Complex.re_add_im s
  have hsI : s.re ∈ Ioc (1 : ℝ) 2 := ⟨hs, hs2⟩
  set Bρ := (1 + C) ^ 3 * L ^ 3 * (1 / ρ + 2 * C * L) with hBdef
  have hB1 : 1 ≤ Bρ := by
    have h1 : 1 ≤ (1 + C) ^ 3 * L ^ 3 * (2 * C) * L :=
      one_le_mul_four (one_le_pow₀ (by linarith)) (one_le_pow₀ hL) (by linarith) hL
    have h2 : 2 * C * L ≤ 1 / ρ + 2 * C * L := by
      have : 0 ≤ 1 / ρ := by positivity
      linarith
    calc (1 : ℝ) ≤ (1 + C) ^ 3 * L ^ 3 * (2 * C) * L := h1
      _ = (1 + C) ^ 3 * L ^ 3 * (2 * C * L) := by ring
      _ ≤ Bρ := by rw [hBdef]; gcongr
  have hcases : ρ ^ 3 ≤ 16 * Bρ * C ^ 3 * L ^ 6 * ‖LFunction χ s‖ ∨
      cs ≤ 2 * Q * ‖LFunction χ s‖ := by
    by_cases htρ : ρ ≤ |t|
    · left
      have key := one_le_of_push (f := fun σ : ℝ ↦ LFunction χ (σ + t * I))
        (B := Bρ) (D := C * L ^ 2) (by positivity) (by positivity)
        (by
          have : 1 ≤ C * L ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hL]
          have : 1 ≤ (C * L ^ 2) ^ 4 := one_le_pow₀ this
          nlinarith)
        (fun σ hσ ↦ far_bound hC1 hC hχ2 t hσ hρ0 (by
          refine htρ.trans ((?_ : |t| ≤ |(2 * t : ℝ)|).trans
            ((abs_im_le_norm _).trans_eq' (by simp)))
          rw [abs_mul, abs_two]; linarith [abs_nonneg t]))
        (fun σ hσ σ' hσ' ↦ lip hC1 hC hχ t hσ hσ') s.re hsI
      simp only [hs'] at key
      have h3 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0.le hρ1
      calc ρ ^ 3 ≤ 1 := h3
        _ ≤ 16 * Bρ * (C * L ^ 2) ^ 3 * ‖LFunction χ s‖ := key
        _ = _ := by ring
    · push Not at htρ
      by_cases hδ : s.re - 1 ≤ ρ
      · right
        apply near hC1 hC hχ hQ0.le hS s hs hs2 (by linarith)
        have hn : ‖s - 1‖ ≤ 2 * ρ := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          simp only [sub_re, one_re, sub_im, one_im, sub_zero]
          rw [abs_of_pos (by linarith)]
          linarith
        have := mul_le_mul_of_nonneg_left hn
          (by positivity : (0 : ℝ) ≤ 2 * Q * (C * L₄ ^ 2))
        nlinarith
      · left
        push Not at hδ
        have hf := far_bound hC1 hC hχ2 t (σ := s.re) hsI hρ0 (by
          refine hδ.le.trans ((le_abs_self _).trans ((abs_re_le_norm _).trans_eq' ?_))
          simp)
        rw [hs'] at hf
        have hup : ‖LFunction χ s‖ ≤ C * L := ((hC q s hs hs2).1 χ hχ).1
        have h1 : ρ ^ 3 ≤ Bρ * ‖LFunction χ s‖ ^ 4 :=
          (pow_le_pow_left₀ hρ0.le hδ.le 3).trans hf
        have h2 : ‖LFunction χ s‖ ^ 4 ≤ (C * L) ^ 3 * ‖LFunction χ s‖ := by
          rw [show ‖LFunction χ s‖ ^ 4 = ‖LFunction χ s‖ ^ 3 * ‖LFunction χ s‖ by ring]
          gcongr
        have h3 : 1 ≤ 16 * L ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hL]
        calc ρ ^ 3 ≤ Bρ * ((C * L) ^ 3 * ‖LFunction χ s‖) := h1.trans (by gcongr)
          _ = 1 * (Bρ * C ^ 3 * L ^ 3 * ‖LFunction χ s‖) := by ring
          _ ≤ (16 * L ^ 3) * (Bρ * C ^ 3 * L ^ 3 * ‖LFunction χ s‖) := by gcongr
          _ = _ := by ring
  rcases hcases with h | h
  · apply min_le_of_right_le
    have hBE : Bρ ≤ E * Q * L ^ 5 := by
      have h1 : 1 / ρ ≤ 4 * Q * L ^ 2 / a := by
        rw [div_le_div_iff₀ hρ0 ha0]; linarith
      have h2 : 2 * C * L ≤ 2 * C * (Q * L ^ 2) := by
        have : L ≤ Q * L ^ 2 := by nlinarith
        gcongr
      calc Bρ ≤ (1 + C) ^ 3 * L ^ 3 * (4 * Q * L ^ 2 / a + 2 * C * (Q * L ^ 2)) := by
            rw [hBdef]; gcongr
        _ = E * Q * L ^ 5 := by rw [hEdef]; field_simp
    rw [div_le_iff₀ (by positivity)]
    calc a ^ 3 ≤ (4 * Q * L ^ 2 * ρ) ^ 3 := by gcongr
      _ = 64 * Q ^ 3 * L ^ 6 * ρ ^ 3 := by ring
      _ ≤ 64 * Q ^ 3 * L ^ 6 * (16 * Bρ * C ^ 3 * L ^ 6 * ‖LFunction χ s‖) := by gcongr
      _ ≤ 64 * Q ^ 3 * L ^ 6 * (16 * (E * Q * L ^ 5) * C ^ 3 * L ^ 6 * ‖LFunction χ s‖) := by
        gcongr
      _ = _ := by ring
  · apply min_le_of_left_le
    have h1 : 1 ≤ Q ^ 3 * L ^ 17 := by
      have := one_le_pow₀ (n := 3) hQ
      have := one_le_pow₀ (n := 17) hL
      nlinarith
    have h2 : 0 ≤ Q * ‖LFunction χ s‖ := by positivity
    calc cs / 2 ≤ Q * ‖LFunction χ s‖ := by linarith
      _ = 1 * (Q * ‖LFunction χ s‖) := by ring
      _ ≤ (Q ^ 3 * L ^ 17) * (Q * ‖LFunction χ s‖) := by gcongr
      _ = _ := by ring

/-! ### The Riemann zeta function -/

/-- Lipschitz bound for `ζ` on a horizontal segment at height `|t| ≥ 1`. -/
private lemma lip_one {C : ℝ} (hC : UB C) {t : ℝ} (ht : 1 ≤ |t|) {σ σ' : ℝ}
    (hσ : σ ∈ Ioc (1 : ℝ) 2) (hσ' : σ' ∈ Ioc (1 : ℝ) 2) :
    ‖LFunction (1 : DirichletCharacter ℂ 1) (σ + t * I) -
        LFunction (1 : DirichletCharacter ℂ 1) (σ' + t * I)‖ ≤
      (1 + C) * Real.log (|t| + 3) ^ 2 * |σ - σ'| := by
  have hL := one_le_log 1 t
  simp only [Nat.cast_one, one_mul] at hL
  have hz : ∀ x : ℝ, ((σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I))).re =
      (1 - x) * σ' + x * σ := fun x ↦ by simp; ring
  have hzi : ∀ x : ℝ, ((σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I))).im = t :=
    fun x ↦ by simp
  have h := norm_sub_le_of_segment (f := LFunction (1 : DirichletCharacter ℂ 1))
    (a := σ' + t * I) (b := σ + t * I) (D := (1 + C) * Real.log (|t| + 3) ^ 2)
    (fun x _ ↦ by
      refine differentiableAt_LFunction _ _ (Or.inl fun h1 ↦ ?_)
      have := hzi x
      rw [h1, one_im] at this
      rw [← this, abs_zero] at ht
      linarith)
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hx
      have h1 : 1 < ((σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I))).re := by
        rw [hz]; nlinarith [hσ.1, hσ'.1]
      have h2 : ((σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I))).re ≤ 2 := by
        rw [hz]; nlinarith [hσ.2, hσ'.2]
      refine ((hC 1 _ h1 h2).2.2).trans ?_
      rw [hzi]
      simp only [Nat.cast_one, one_mul]
      have hn : 1 ≤ ‖(σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I)) - 1‖ := by
        refine ht.trans ((abs_im_le_norm _).trans_eq' ?_)
        rw [sub_im, hzi, one_im, sub_zero]
      have h3 : 1 / ‖(σ' : ℂ) + t * I + x * (σ + t * I - (σ' + t * I)) - 1‖ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ hn
      have h4 : 1 ≤ Real.log (|t| + 3) ^ 2 := one_le_pow₀ hL
      nlinarith)
  have e : (σ : ℂ) + t * I - (σ' + t * I) = ((σ - σ' : ℝ) : ℂ) := by push_cast; ring
  rwa [e, norm_real, Real.norm_eq_abs] at h

/-! ### Main results -/

/-- **Lower bound for non-principal `L`-functions right of `Re s = 1`.** For every
$\varepsilon > 0$ there are $c > 0$ and $K$ such that for every non-principal Dirichlet character
$\chi$ modulo $q \ge 1$ and every $s$ with $1 < \operatorname{Re} s \le 2$,
$$c q^{-\varepsilon} \le \log\bigl(q(|\operatorname{Im} s| + 3)\bigr)^K |L(s, \chi)|.$$

Source: derived here, from the inequality $3 + 4\cos\theta + \cos 2\theta \ge 0$ as used in
[H. Davenport, *Multiplicative Number Theory* (Chapter 14)][davenport1980multiplicative] and from
Siegel's theorem (`siegel`;
[H. Davenport, *Multiplicative Number Theory* (Chapter 21)][davenport1980multiplicative]). -/
theorem exists_le_norm_LFunction {ε : ℝ} (hε : 0 < ε) : ∃ c K : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      c * (q : ℝ) ^ (-ε) ≤ Real.log ((q : ℝ) * (|s.im| + 3)) ^ K * ‖LFunction χ s‖ := by
  obtain ⟨C, hC1, hC⟩ := exists_UB
  obtain ⟨cs, hcs, hS⟩ := siegel (ε := ε / 4) (by positivity)
  have hC0 : 0 < C := by linarith
  have ha0 : 0 < min 1 (cs / (4 * C)) := lt_min one_pos (by positivity)
  refine ⟨min (min (cs / 2) (min 1 (cs / (4 * C)) ^ 3 /
        (1024 * ((1 + C) ^ 3 * (4 / min 1 (cs / (4 * C)) + 2 * C)) * C ^ 3)))
      (1 / (32 * C ^ 4 * (1 + C) ^ 3)), 17, by positivity, ?_⟩
  intro q _ χ hχ s hs hs2
  have hq := one_le_cast_of_neZero q
  set Q := (q : ℝ) ^ (ε / 4) with hQdef
  have hQ : 1 ≤ Q := Real.one_le_rpow hq (by positivity)
  have hQ0 : 0 < Q := by linarith
  have hqε : (q : ℝ) ^ (-ε) = (Q ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by linarith), hQdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hL := one_le_log q s.im
  have hb0 : 0 ≤ ‖LFunction χ s‖ := norm_nonneg _
  rw [hqε, show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    mul_inv_le_iff₀ (by positivity)]
  by_cases hχ2 : χ ^ 2 = 1
  · have hS' : cs ≤ Q * ‖LFunction χ 1‖ := by
      have := hS q χ hχ hχ2
      rw [Real.rpow_neg (by linarith), ← hQdef, mul_inv_le_iff₀ hQ0] at this
      linarith
    calc _ ≤ _ := min_le_left _ _
      _ ≤ _ := caseB hC1 hC hcs hQ hχ hχ2 hS' s hs hs2
      _ = _ := by ring
  · have h := caseA hC1 hC hχ hχ2 s hs hs2
    have h7 : 1 ≤ Real.log ((q : ℝ) * (|s.im| + 3)) ^ 7 * Q ^ 4 := by
      have := one_le_pow₀ (n := 7) hL
      have := one_le_pow₀ (n := 4) hQ
      nlinarith
    calc _ ≤ 1 / (32 * C ^ 4 * (1 + C) ^ 3) := min_le_right _ _
      _ ≤ Real.log ((q : ℝ) * (|s.im| + 3)) ^ 10 * ‖LFunction χ s‖ := by
        rw [div_le_iff₀ (by positivity)]; linarith
      _ = 1 * (Real.log ((q : ℝ) * (|s.im| + 3)) ^ 10 * ‖LFunction χ s‖) := by ring
      _ ≤ (Real.log ((q : ℝ) * (|s.im| + 3)) ^ 7 * Q ^ 4) *
          (Real.log ((q : ℝ) * (|s.im| + 3)) ^ 10 * ‖LFunction χ s‖) := by gcongr
      _ = _ := by ring

/-- **Lower bound for the Riemann zeta function right of `Re s = 1`.** There are $c > 0$ and $K$
such that $c \le \log(|\operatorname{Im} s| + 3)^K |\zeta(s)|$ for every $s$ with
$1 < \operatorname{Re} s \le 2$ and $|\operatorname{Im} s| \ge 1$.

Source: derived here, from the inequality $3 + 4\cos\theta + \cos 2\theta \ge 0$ as used in
[H. Davenport, *Multiplicative Number Theory* (Chapter 13)][davenport1980multiplicative]. -/
theorem exists_le_norm_riemannZeta : ∃ c K : ℝ, 0 < c ∧
    ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      c ≤ Real.log (|s.im| + 3) ^ K * ‖riemannZeta s‖ := by
  obtain ⟨C, hC1, hC⟩ := exists_UB
  have hC0 : 0 < C := by linarith
  refine ⟨1 / (16 * (1 + C) ^ 6 * (1 + 2 * C)), 10, by positivity, fun s hs hs2 hts ↦ ?_⟩
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
  have hs' : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
  have hL1 := one_le_log 1 s.im
  simp only [Nat.cast_one, one_mul] at hL1
  have hL0 : 0 < Real.log (|s.im| + 3) := by linarith
  have key := one_le_of_push
    (f := fun σ : ℝ ↦ LFunction (1 : DirichletCharacter ℂ 1) (σ + s.im * I))
    (B := (1 + C) ^ 3 * Real.log (|s.im| + 3) ^ 3 * (1 / 1 + 2 * C * Real.log (|s.im| + 3)))
    (D := (1 + C) * Real.log (|s.im| + 3) ^ 2) (by positivity) (by positivity)
    (by
      have hC' : 1 ≤ 1 + C := by linarith
      have h3 : 1 ≤ 1 / 1 + 2 * C * Real.log (|s.im| + 3) := by
        have : 0 ≤ 2 * C * Real.log (|s.im| + 3) := by positivity
        norm_num; linarith
      have hB := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (n := 3) hC') (one_le_pow₀ (n := 3) hL1)) h3
      have hD := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le hC'
        (one_le_pow₀ (n := 2) hL1))
      have := one_le_mul_of_one_le_of_one_le hB hD
      nlinarith)
    (fun σ hσ ↦ by
      have h := far_bound hC1 hC (χ := (1 : DirichletCharacter ℂ 1)) (one_pow 2) s.im hσ
        one_pos (by
          refine hts.trans ((?_ : |s.im| ≤ |(2 * s.im : ℝ)|).trans
            ((abs_im_le_norm _).trans_eq' (by simp)))
          rw [abs_mul, abs_two]; linarith [abs_nonneg s.im])
      simpa only [Nat.cast_one, one_mul] using h)
    (fun σ hσ σ' hσ' ↦ lip_one hC hts hσ hσ') s.re ⟨hs, hs2⟩
  simp only [hs'] at key
  have hle : 16 * ((1 + C) ^ 3 * Real.log (|s.im| + 3) ^ 3 *
      (1 / 1 + 2 * C * Real.log (|s.im| + 3))) * ((1 + C) * Real.log (|s.im| + 3) ^ 2) ^ 3 ≤
      16 * (1 + C) ^ 6 * (1 + 2 * C) * Real.log (|s.im| + 3) ^ 10 := by
    have : 1 / 1 + 2 * C * Real.log (|s.im| + 3) ≤ (1 + 2 * C) * Real.log (|s.im| + 3) := by
      norm_num; nlinarith
    calc _ = 16 * (1 + C) ^ 6 * Real.log (|s.im| + 3) ^ 9 *
          (1 / 1 + 2 * C * Real.log (|s.im| + 3)) := by ring
      _ ≤ 16 * (1 + C) ^ 6 * Real.log (|s.im| + 3) ^ 9 *
          ((1 + 2 * C) * Real.log (|s.im| + 3)) := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ _ := key
    _ ≤ 16 * (1 + C) ^ 6 * (1 + 2 * C) * Real.log (|s.im| + 3) ^ 10 *
        ‖LFunction 1 s‖ := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.SiegelWalfisz
