/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.EnergyGcdAux
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Discrete moments of $R_W$ and the large gcd terms

This file proves a step of Section 11 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]:
the bound for the large gcd terms (Lemma 11.9) from the discrete second and fourth moments of
$R_W$ (Lemmas 11.5 and 11.6).

The pairs $(n_1, n_2)$ with $\gcd(n_1, n_2) = d \ge D = N^2/T$ are
written $n_i = d n_i'$ with $n_i'$ in a dyadic range $[M, 2M]$, $M = \lceil N/d \rceil$;
Cauchy–Schwarz bounds the third moment over that range by the second and fourth moments, and
the sum over $d$ costs a harmonic sum. What remains is exponent algebra, which uses
$T^{3/4} \le N \le T$, $|W| \le T + 1$ and $|W|^2 \le E(W) \le 3|W|^3$, and a case split on
$|W| \gtrless T^{2/3}$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

/-! ### Energy and size -/

private lemma sq_card_le_energy (W : Finset ℝ) : W.card ^ 2 ≤ energy W := by
  unfold energy
  calc W.card ^ 2 = (W ×ˢ W).card := by rw [card_product, sq]
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun p => (p.1, p.2, p.1, p.2)) (fun p hp => ?_)
          fun p _ q _ h => ?_
        · obtain ⟨h1, h2⟩ := mem_product.mp hp
          refine mem_filter.mpr ⟨?_, ?_⟩
          · simp only [mem_product]
            exact ⟨h1, h2, h1, h2⟩
          · simp
        · simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 h.2.1

private lemma energy_le_three_mul_cube {W : Finset ℝ} (hsep : Separated W 1) :
    energy W ≤ 3 * W.card ^ 3 := by
  have hin : ∀ c : ℝ, (W.filter fun t => |c - t| ≤ 1).card ≤ 3 := by
    intro c
    have hs : Separated (W.filter fun t => |c - t| ≤ 1) 1 := fun s hs t ht hst =>
      hsep s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hst
    have hI : ∀ t ∈ W.filter (fun t => |c - t| ≤ 1), t ∈ Set.Icc (c - 1) (c - 1 + 2) := by
      intro t ht
      have := (mem_filter.mp ht).2
      rw [abs_le] at this
      constructor <;> linarith
    have h := card_le_add_one_of_separated (by norm_num : (0 : ℝ) ≤ 2) hI hs
    have h' : ((W.filter fun t => |c - t| ≤ 1).card : ℝ) ≤ 3 := by linarith
    exact_mod_cast h'
  unfold energy
  rw [card_filter]
  simp only [sum_product]
  calc ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, ∑ t₄ ∈ W, (if |t₁ + t₂ - t₃ - t₄| ≤ 1 then 1 else 0)
      = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, (W.filter fun t => |(t₁ + t₂ - t₃) - t| ≤ 1).card := by
        refine sum_congr rfl fun t₁ _ => sum_congr rfl fun t₂ _ => sum_congr rfl fun t₃ _ => ?_
        rw [card_filter]
    _ ≤ ∑ _t₁ ∈ W, ∑ _t₂ ∈ W, ∑ _t₃ ∈ W, 3 :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => hin _
    _ = 3 * W.card ^ 3 := by simp only [sum_const, smul_eq_mul]; ring

/-! ### Exponent algebra -/

/-- The polynomial form of the exponent algebra of the large gcd terms. -/
private lemma gcd_poly {x e τ N : ℝ} (hx : 1 ≤ x) (hτ : 1 ≤ τ) (hN : τ ^ 6 ≤ N)
    (hxτ : x ^ 8 ≤ 2 * τ ^ 8) (hex : x ^ 2 ≤ e) (he : e ^ 8 ≤ 3 * x ^ 24) :
    (x ^ 16 * N + x ^ 8 * τ ^ 8 + x ^ 10 * τ ^ 4 * N) *
      (x ^ 32 * N + τ ^ 8 * e ^ 8 + e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤
      9 * (N * x ^ 24 + N * τ ^ 2 * x ^ 21 + e ^ 4 * x ^ 4 * N ^ 2) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have he1 : 1 ≤ e := le_trans (one_le_pow₀ hx) hex
  have he0 : 0 ≤ e := by linarith
  have hN1 : 1 ≤ N := le_trans (one_le_pow₀ hτ) hN
  have hN0 : 0 ≤ N := by linarith
  have hτ4N : τ ^ 4 ≤ N := le_trans (pow_le_pow_right₀ hτ (by norm_num)) hN
  have hτ16 : τ ^ 16 ≤ N ^ 3 := by
    calc τ ^ 16 ≤ τ ^ 18 := pow_le_pow_right₀ hτ (by norm_num)
      _ = (τ ^ 6) ^ 3 := by ring
      _ ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hN 3
  have hτ12 : τ ^ 12 ≤ N ^ 2 := by
    calc τ ^ 12 = (τ ^ 6) ^ 2 := by ring
      _ ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hN 2
  have hτ14 : τ ^ 14 ≤ N ^ 3 := le_trans (pow_le_pow_right₀ hτ (by norm_num)) hτ16
  have hτ16' : τ ^ 16 ≤ N ^ 4 := le_trans hτ16 (pow_le_pow_right₀ hN1 (by norm_num))
  have hx2 : x ^ 2 ≤ 2 * τ ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    calc (x ^ 2) ^ 4 = x ^ 8 := by ring
      _ ≤ 2 * τ ^ 8 := hxτ
      _ ≤ (2 * τ ^ 2) ^ 4 := by nlinarith [pow_nonneg hτ0 8]
  have hx4 : x ^ 4 ≤ 2 * τ ^ 4 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    calc (x ^ 4) ^ 2 = x ^ 8 := by ring
      _ ≤ 2 * τ ^ 8 := hxτ
      _ ≤ (2 * τ ^ 4) ^ 2 := by nlinarith [pow_nonneg hτ0 8]
  have he2 : x ^ 4 ≤ e ^ 2 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ e ^ 2 := pow_le_pow_left₀ (by positivity) hex 2
  have hF4 : e ^ 2 * τ ^ 4 ≤ 2 * N * x ^ 4 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    have h24 : τ ^ 24 ≤ N ^ 4 := by
      calc τ ^ 24 = (τ ^ 6) ^ 4 := by ring
        _ ≤ N ^ 4 := pow_le_pow_left₀ (by positivity) hN 4
    calc (e ^ 2 * τ ^ 4) ^ 4 = e ^ 8 * τ ^ 16 := by ring
      _ ≤ (3 * x ^ 24) * τ ^ 16 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = 3 * x ^ 8 * (x ^ 16 * τ ^ 16) := by ring
      _ ≤ (16 * τ ^ 8) * (x ^ 16 * τ ^ 16) :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hτ0 8]) (by positivity)
      _ = 16 * x ^ 16 * τ ^ 24 := by ring
      _ ≤ 16 * x ^ 16 * N ^ 4 := mul_le_mul_of_nonneg_left h24 (by positivity)
      _ = (2 * N * x ^ 4) ^ 4 := by ring
  set A := N * x ^ 24 with hA
  set B := N * τ ^ 2 * x ^ 21 with hB
  set C := e ^ 4 * x ^ 4 * N ^ 2 with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have t1 : x ^ 16 * N * (x ^ 32 * N) = A ^ 2 := by rw [hA]; ring
  have t2 : x ^ 16 * N * (τ ^ 8 * e ^ 8) ≤ 2 * C ^ 2 := by
    have : x ^ 8 * τ ^ 8 ≤ 2 * N ^ 3 := by
      calc x ^ 8 * τ ^ 8 ≤ (2 * τ ^ 8) * τ ^ 8 := mul_le_mul_of_nonneg_right hxτ (by positivity)
        _ = 2 * τ ^ 16 := by ring
        _ ≤ 2 * N ^ 3 := by linarith
    calc x ^ 16 * N * (τ ^ 8 * e ^ 8) = (x ^ 8 * τ ^ 8) * (x ^ 8 * N * e ^ 8) := by ring
      _ ≤ (2 * N ^ 3) * (x ^ 8 * N * e ^ 8) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * C ^ 2 := by rw [hC]; ring
  have t3 : x ^ 16 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤ 2 * (A * C) := by
    calc x ^ 16 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) = (e ^ 2 * τ ^ 4) * (N ^ 2 * x ^ 24 * e ^ 4) := by
          ring
      _ ≤ (2 * N * x ^ 4) * (N ^ 2 * x ^ 24 * e ^ 4) :=
          mul_le_mul_of_nonneg_right hF4 (by positivity)
      _ = 2 * (A * C) := by rw [hA, hC]; ring
  have t4 : x ^ 8 * τ ^ 8 * (x ^ 32 * N) ≤ B ^ 2 := by
    have : τ ^ 4 ≤ N * x ^ 2 := le_trans hτ4N (le_mul_of_one_le_right hN0 (one_le_pow₀ hx))
    calc x ^ 8 * τ ^ 8 * (x ^ 32 * N) = τ ^ 4 * (x ^ 40 * τ ^ 4 * N) := by ring
      _ ≤ (N * x ^ 2) * (x ^ 40 * τ ^ 4 * N) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = B ^ 2 := by rw [hB]; ring
  have t5 : x ^ 8 * τ ^ 8 * (τ ^ 8 * e ^ 8) ≤ C ^ 2 := by
    calc x ^ 8 * τ ^ 8 * (τ ^ 8 * e ^ 8) = τ ^ 16 * (x ^ 8 * e ^ 8) := by ring
      _ ≤ N ^ 4 * (x ^ 8 * e ^ 8) := mul_le_mul_of_nonneg_right hτ16' (by positivity)
      _ = C ^ 2 := by rw [hC]; ring
  have t6 : x ^ 8 * τ ^ 8 * (e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤ 2 * C ^ 2 := by
    have : x ^ 4 * τ ^ 12 ≤ 2 * N ^ 3 := by
      calc x ^ 4 * τ ^ 12 ≤ (2 * τ ^ 4) * τ ^ 12 := mul_le_mul_of_nonneg_right hx4 (by positivity)
        _ = 2 * τ ^ 16 := by ring
        _ ≤ 2 * N ^ 3 := by linarith
    calc x ^ 8 * τ ^ 8 * (e ^ 6 * x ^ 8 * τ ^ 4 * N)
        = x ^ 4 * (x ^ 4 * τ ^ 12) * (e ^ 6 * x ^ 8 * N) := by ring
      _ ≤ e ^ 2 * (2 * N ^ 3) * (e ^ 6 * x ^ 8 * N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul he2 this (by positivity) (by positivity))
            (by positivity)
      _ = 2 * C ^ 2 := by rw [hC]; ring
  have t7 : x ^ 10 * τ ^ 4 * N * (x ^ 32 * N) = B ^ 2 := by rw [hB]; ring
  have t8 : x ^ 10 * τ ^ 4 * N * (τ ^ 8 * e ^ 8) ≤ 2 * C ^ 2 := by
    have : x ^ 2 * τ ^ 12 ≤ 2 * N ^ 3 := by
      calc x ^ 2 * τ ^ 12 ≤ (2 * τ ^ 2) * τ ^ 12 := mul_le_mul_of_nonneg_right hx2 (by positivity)
        _ = 2 * τ ^ 14 := by ring
        _ ≤ 2 * N ^ 3 := by linarith
    calc x ^ 10 * τ ^ 4 * N * (τ ^ 8 * e ^ 8) = (x ^ 2 * τ ^ 12) * (x ^ 8 * N * e ^ 8) := by ring
      _ ≤ (2 * N ^ 3) * (x ^ 8 * N * e ^ 8) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * C ^ 2 := by rw [hC]; ring
  have t9 : x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤ 2 * (A * C) + C ^ 2 := by
    rcases le_total (τ ^ 2) (x ^ 3) with h | h
    · have h' : τ ^ 4 ≤ x ^ 6 := by
        calc τ ^ 4 = (τ ^ 2) ^ 2 := by ring
          _ ≤ (x ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
          _ = x ^ 6 := by ring
      have : x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤
          x ^ 16 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) := by
        calc x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N)
            = τ ^ 4 * (x ^ 10 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N)) := by ring
          _ ≤ x ^ 6 * (x ^ 10 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N)) :=
              mul_le_mul_of_nonneg_right h' (by positivity)
          _ = _ := by ring
      have := sq_nonneg C
      linarith
    · have h' : x ^ 6 ≤ τ ^ 4 := by
        calc x ^ 6 = (x ^ 3) ^ 2 := by ring
          _ ≤ (τ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
          _ = τ ^ 4 := by ring
      have h6 : x ^ 6 * τ ^ 8 ≤ N ^ 2 := by
        calc x ^ 6 * τ ^ 8 ≤ τ ^ 4 * τ ^ 8 := mul_le_mul_of_nonneg_right h' (by positivity)
          _ = τ ^ 12 := by ring
          _ ≤ N ^ 2 := hτ12
      have : x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) ≤ C ^ 2 := by
        calc x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N)
            = x ^ 4 * (x ^ 6 * τ ^ 8) * (x ^ 8 * N ^ 2 * e ^ 6) := by ring
          _ ≤ e ^ 2 * N ^ 2 * (x ^ 8 * N ^ 2 * e ^ 6) :=
              mul_le_mul_of_nonneg_right (mul_le_mul he2 h6 (by positivity) (by positivity))
                (by positivity)
          _ = C ^ 2 := by rw [hC]; ring
      have := mul_nonneg hA0 hC0
      linarith
  have hR : A ^ 2 + 2 * B ^ 2 + 8 * C ^ 2 + 4 * (A * C) ≤ 9 * (A + B + C) ^ 2 := by
    nlinarith [mul_nonneg hA0 hB0, mul_nonneg hB0 hC0, mul_nonneg hA0 hC0, sq_nonneg A,
      sq_nonneg B, sq_nonneg C]
  have expand : (x ^ 16 * N + x ^ 8 * τ ^ 8 + x ^ 10 * τ ^ 4 * N) *
      (x ^ 32 * N + τ ^ 8 * e ^ 8 + e ^ 6 * x ^ 8 * τ ^ 4 * N) =
      x ^ 16 * N * (x ^ 32 * N) + x ^ 16 * N * (τ ^ 8 * e ^ 8) +
        x ^ 16 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) + x ^ 8 * τ ^ 8 * (x ^ 32 * N) +
        x ^ 8 * τ ^ 8 * (τ ^ 8 * e ^ 8) + x ^ 8 * τ ^ 8 * (e ^ 6 * x ^ 8 * τ ^ 4 * N) +
        x ^ 10 * τ ^ 4 * N * (x ^ 32 * N) + x ^ 10 * τ ^ 4 * N * (τ ^ 8 * e ^ 8) +
        x ^ 10 * τ ^ 4 * N * (e ^ 6 * x ^ 8 * τ ^ 4 * N) := by ring
  rw [expand]
  linarith

/-- The exponent algebra of the large gcd terms: with $X = |W|$ and $E = E(W)$,
$(X^2 N + X T + X^{5/4} T^{1/2} N)(X^4 N + T E + E^{3/4} X T^{1/2} N)
\le 9 (N X^3 + N T^{1/4} X^{21/8} + E^{1/2} X^{1/2} N^2)^2$. -/
private lemma gcd_algebra {X E T N : ℝ} (hX : 1 ≤ X) (hT : 1 ≤ T) (hN : T ^ ((3 : ℝ) / 4) ≤ N)
    (hXT : X ≤ 2 * T) (hEl : X ^ 2 ≤ E) (hEu : E ≤ 3 * X ^ 3) :
    (X ^ 2 * N + X * T + X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N) *
      (X ^ 4 * N + T * E + E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * N) ≤
      9 * (N * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
        E ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) * N ^ 2) ^ 2 := by
  have root : ∀ {y : ℝ}, 0 ≤ y → ∃ z : ℝ, 0 ≤ z ∧ y = z ^ 8 := fun {y} hy =>
    ⟨y ^ ((1 : ℝ) / 8), Real.rpow_nonneg hy _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num⟩
  have hp : ∀ {z : ℝ}, 0 ≤ z → ∀ (q : ℝ) (n : ℕ), 8 * q = n → (z ^ 8) ^ q = z ^ n := by
    intro z hz q n h
    rw [← Real.rpow_natCast z 8, ← Real.rpow_mul hz, show ((8 : ℕ) : ℝ) * q = n by
      push_cast; exact h, Real.rpow_natCast]
  have hE0 : 0 ≤ E := le_trans (by positivity) hEl
  obtain ⟨x, hx0, rfl⟩ := root (by linarith : (0 : ℝ) ≤ X)
  obtain ⟨e, he0, rfl⟩ := root hE0
  obtain ⟨τ, hτ0, rfl⟩ := root (by linarith : (0 : ℝ) ≤ T)
  rw [hp hx0 (5 / 4) 10 (by norm_num), hp hτ0 (1 / 2) 4 (by norm_num),
    hp he0 (3 / 4) 6 (by norm_num), hp hτ0 (1 / 4) 2 (by norm_num),
    hp hx0 (21 / 8) 21 (by norm_num), hp he0 (1 / 2) 4 (by norm_num),
    hp hx0 (1 / 2) 4 (by norm_num)]
  rw [hp hτ0 (3 / 4) 6 (by norm_num)] at hN
  have one_le : ∀ {z : ℝ}, 0 ≤ z → 1 ≤ z ^ 8 → 1 ≤ z := by
    intro z hz h
    by_contra hlt
    have : z ^ 8 < 1 := pow_lt_one₀ hz (lt_of_not_ge hlt) (by norm_num)
    linarith
  have hx1 := one_le hx0 hX
  have hτ1 := one_le hτ0 hT
  have hex : x ^ 2 ≤ e := by
    refine (pow_le_pow_iff_left₀ (by positivity) he0 (by norm_num : (8 : ℕ) ≠ 0)).mp ?_
    calc (x ^ 2) ^ 8 = (x ^ 8) ^ 2 := by ring
      _ ≤ e ^ 8 := hEl
  have he' : e ^ 8 ≤ 3 * x ^ 24 := by
    calc e ^ 8 ≤ 3 * (x ^ 8) ^ 3 := hEu
      _ = 3 * x ^ 24 := by ring
  have h := gcd_poly hx1 hτ1 hN hXT hex he'
  calc _ = (x ^ 16 * N + x ^ 8 * τ ^ 8 + x ^ 10 * τ ^ 4 * N) *
        (x ^ 32 * N + τ ^ 8 * e ^ 8 + e ^ 6 * x ^ 8 * τ ^ 4 * N) := by ring
    _ ≤ 9 * (N * x ^ 24 + N * τ ^ 2 * x ^ 21 + e ^ 4 * x ^ 4 * N ^ 2) ^ 2 := h
    _ = _ := by ring

/-! ### Reduction of the pairs with a given gcd -/

/-- The pairs with $\gcd(n_1, n_2) = d$ in $[N, 2N]^2$ reduce to pairs in $[M, 2M]^2$ with
$M = \lceil N/d \rceil$, without changing $n_1/n_2$. -/
private lemma sum_gcd_le (W : Finset ℝ) {N d : ℕ} (hd : 0 < d) :
    ∑ p ∈ (Icc N (2 * N) ×ˢ Icc N (2 * N)).filter (fun p => Nat.gcd p.1 p.2 = d),
      ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 ≤
    ∑ q ∈ Icc ⌈(N : ℝ) / d⌉₊ (2 * ⌈(N : ℝ) / d⌉₊) ×ˢ Icc ⌈(N : ℝ) / d⌉₊ (2 * ⌈(N : ℝ) / d⌉₊),
      ‖expSum W ((q.1 : ℝ) / q.2)‖ ^ 3 := by
  set M := ⌈(N : ℝ) / d⌉₊ with hM
  set g : ℕ × ℕ → ℕ × ℕ := fun q => (d * q.1, d * q.2) with hg
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ n : ℕ, d ∣ n → N ≤ n → n ≤ 2 * N → n / d ∈ Icc M (2 * M) := by
    intro n hdn hn1 hn2
    have hn : ((n / d : ℕ) : ℝ) = (n : ℝ) / d := Nat.cast_div hdn hdR.ne'
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, ?_⟩
    · rw [hn]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn1) hdR.le
    · have : ((n / d : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
        rw [hn]
        calc (n : ℝ) / d ≤ (2 * N : ℝ) / d :=
              div_le_div_of_nonneg_right (by exact_mod_cast hn2) hdR.le
          _ = 2 * ((N : ℝ) / d) := by ring
          _ ≤ 2 * (M : ℝ) := by linarith [Nat.le_ceil ((N : ℝ) / d)]
      exact_mod_cast this
  have hsub : (Icc N (2 * N) ×ˢ Icc N (2 * N)).filter (fun p => Nat.gcd p.1 p.2 = d) ⊆
      (Icc M (2 * M) ×ˢ Icc M (2 * M)).image g := by
    intro p hp
    obtain ⟨hpS, hgd⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hpS
    obtain ⟨h1a, h1b⟩ := mem_Icc.mp h1
    obtain ⟨h2a, h2b⟩ := mem_Icc.mp h2
    have hd1 : d ∣ p.1 := hgd ▸ Nat.gcd_dvd_left _ _
    have hd2 : d ∣ p.2 := hgd ▸ Nat.gcd_dvd_right _ _
    refine mem_image.mpr ⟨(p.1 / d, p.2 / d), mem_product.mpr ⟨key _ hd1 h1a h1b,
      key _ hd2 h2a h2b⟩, ?_⟩
    simp only [hg, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
  have hinj : Set.InjOn g ↑(Icc M (2 * M) ×ˢ Icc M (2 * M)) := by
    intro q _ q' _ h
    simp only [hg, Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h.1) (Nat.eq_of_mul_eq_mul_left hd h.2)
  calc _ ≤ ∑ p ∈ (Icc M (2 * M) ×ˢ Icc M (2 * M)).image g, ‖expSum W ((p.1 : ℝ) / p.2)‖ ^ 3 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ q ∈ Icc M (2 * M) ×ˢ Icc M (2 * M), ‖expSum W (((g q).1 : ℝ) / (g q).2)‖ ^ 3 :=
        sum_image hinj
    _ = _ := by
        refine sum_congr rfl fun q _ => ?_
        have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
        simp only [hg]
        push_cast
        rw [mul_div_mul_left _ _ hd0]

/-- Cauchy–Schwarz: the third moment is at most the geometric mean of the second and fourth. -/
private lemma sum_cube_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ q ∈ s, f q ^ 3) ^ 2 ≤ (∑ q ∈ s, f q ^ 2) * ∑ q ∈ s, f q ^ 4 := by
  have e1 : ∑ q ∈ s, f q ^ 3 = ∑ q ∈ s, f q * f q ^ 2 := sum_congr rfl fun _ _ => by ring
  have e2 : ∑ q ∈ s, f q ^ 4 = ∑ q ∈ s, (f q ^ 2) ^ 2 := sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  exact sum_mul_sq_le_sq_mul_sq s f fun q => f q ^ 2

/-- The harmonic sum up to $2N \le 2T$ is at most $(1 + 1/\varepsilon) (2T)^{\varepsilon}$. -/
private lemma harmonic_sum_le {N : ℕ} {T ε : ℝ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ T) (hε : 0 < ε) :
    ∑ d ∈ Icc 1 (2 * N), (1 : ℝ) / d ≤ (1 + 1 / ε) * (2 * T) ^ ε := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∑ d ∈ Icc 1 (2 * N), (1 : ℝ) / d = (harmonic (2 * N) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [h1]
  have h2 := harmonic_le_one_add_log (2 * N)
  have h3 : Real.log ((2 * N : ℕ) : ℝ) ≤ (2 * T) ^ ε / ε := by
    refine (Real.log_le_log (by positivity) ?_).trans (Real.log_le_rpow_div (by linarith) hε)
    push_cast
    linarith
  have h4 : 1 ≤ (2 * T) ^ ε := Real.one_le_rpow (by linarith) hε.le
  calc (harmonic (2 * N) : ℝ) ≤ 1 + (2 * T) ^ ε / ε := by linarith
    _ ≤ (2 * T) ^ ε + 1 / ε * (2 * T) ^ ε := by rw [div_eq_mul_one_div, mul_comm]; linarith
    _ = (1 + 1 / ε) * (2 * T) ^ ε := by ring

/-! ### The large gcd terms -/

/-- **Large gcd terms.** The discrete second and fourth moment
bounds imply the bound for the large gcd terms: for every $\eta > 0$ there is $C$ such that
for natural $N \ge 1$ and real $T$ with $T^{3/4} \le N \le T$, and every $1$-separated finite set
$W$ contained in an interval of length $T$,
$$\sum_{N \le n_1, n_2 \le 2N,\ \gcd(n_1, n_2) \ge N^2/T} |R_W(n_1/n_2)|^3
\le C T^{\eta} \bigl(N |W|^3 + N T^{1/4} |W|^{21/8} + E(W)^{1/2} |W|^{1/2} N^2\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 11.9)][guth2024largevalues]. -/
public theorem largeGcdBound_of_discreteMomentBounds (h115 : DiscreteSecondMomentBound)
    (h116 : DiscreteFourthMomentBound) : LargeGcdBound := by
  intro η hη
  obtain ⟨C₂, hC₂⟩ := h115 (η / 3) (by positivity)
  obtain ⟨C₄, hC₄⟩ := h116 (η / 3) (by positivity)
  set K := |C₂| + |C₄| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨27 * K * (1 + 1 / (η / 3)) * 2 ^ (η / 3),
    fun N T T₀ W hN hT34 hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  set X : ℝ := (W.card : ℝ) with hX
  set E : ℝ := (energy W : ℝ) with hE
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  set R : ℝ := (N : ℝ) * X ^ 3 + N * T ^ ((1 : ℝ) / 4) * X ^ ((21 : ℝ) / 8) +
    E ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  have hTη : 0 ≤ T ^ (η / 3) := by positivity
  -- The empty set.
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · have : ∀ v, expSum ∅ v = 0 := fun v => by simp [expSum]
    simp only [this, norm_zero]
    have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
    simp only [h0, ite_self, sum_const_zero]
    positivity
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast card_pos.mpr hWne
  -- The exponent algebra.
  set a : ℝ := X ^ 2 * N + X * T + X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N with ha
  set b : ℝ := X ^ 4 * N + T * E + E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * N with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a * b ≤ 9 * R ^ 2 := by
    have hXT : X ≤ 2 * T := by
      have := card_le_add_one_of_separated hT0.le hW hsep
      linarith
    have hEl : X ^ 2 ≤ E := by rw [hX, hE]; exact_mod_cast sq_card_le_energy W
    have hEu : E ≤ 3 * X ^ 3 := by rw [hX, hE]; exact_mod_cast energy_le_three_mul_cube hsep
    exact gcd_algebra hX1 hT1 hT34 hXT hEl hEu
  set f : ℕ × ℕ → ℝ := fun q => ‖expSum W ((q.1 : ℝ) / q.2)‖ with hf
  -- The bound for one gcd.
  have hper : ∀ d : ℕ, 1 ≤ d → d ≤ 2 * N → (N : ℝ) ^ 2 / T ≤ d →
      ∑ q ∈ Icc ⌈(N : ℝ) / d⌉₊ (2 * ⌈(N : ℝ) / d⌉₊) ×ˢ Icc ⌈(N : ℝ) / d⌉₊ (2 * ⌈(N : ℝ) / d⌉₊),
        f q ^ 3 ≤ 27 * K * T ^ (η / 3) * R / d := by
    intro d hd1 hd2 hDd
    set M := ⌈(N : ℝ) / d⌉₊ with hM
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hd0 : (0 : ℝ) < d := by linarith
    have hd2R : (d : ℝ) ≤ 2 * N := by exact_mod_cast hd2
    have hNd : 0 < (N : ℝ) / d := div_pos hN0 hd0
    have hM1 : 1 ≤ M := Nat.ceil_pos.mpr hNd
    have hMN : M ≤ N := Nat.ceil_le.mpr (div_le_self hN0.le hdR)
    have hMT : (M : ℝ) ≤ T := le_trans (by exact_mod_cast hMN) hNT
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hM3 : (M : ℝ) ≤ 3 * N / d := by
      have h1 := Nat.ceil_lt_add_one hNd.le
      have h2 : 1 ≤ 2 * ((N : ℝ) / d) := by
        rw [mul_div_assoc', le_div_iff₀ hd0]; linarith
      calc (M : ℝ) ≤ N / d + 1 := h1.le
        _ ≤ N / d + 2 * (N / d) := by linarith
        _ = 3 * N / d := by ring
    have hNTd : (N : ℝ) ^ 2 ≤ T * d := by
      rw [div_le_iff₀ hT0] at hDd; linarith
    have hM2 : (M : ℝ) ^ 2 ≤ 9 * T / d := by
      calc (M : ℝ) ^ 2 ≤ (3 * N / d) ^ 2 := pow_le_pow_left₀ hM0 hM3 2
        _ = 9 * ((N : ℝ) ^ 2) / d / d := by ring
        _ ≤ 9 * (T * d) / d / d := by gcongr
        _ = 9 * T / d := by field_simp
    set Q := Icc M (2 * M) ×ˢ Icc M (2 * M) with hQ
    -- The second moment.
    have hP2 : ∑ q ∈ Q, f q ^ 2 ≤ K * T ^ (η / 3) * (9 / d * a) := by
      have h := hC₂ M T T₀ W hM1 hT1 hW hsep
      have hA : X ^ 2 * M + X * (M : ℝ) ^ 2 + X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M ≤
          9 / d * a := by
        have e1 : X ^ 2 * M ≤ X ^ 2 * (3 * N / d) := mul_le_mul_of_nonneg_left hM3 (by positivity)
        have e2 : X * (M : ℝ) ^ 2 ≤ X * (9 * T / d) := mul_le_mul_of_nonneg_left hM2 hX0
        have e3 : X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M ≤
            X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * (3 * N / d) :=
          mul_le_mul_of_nonneg_left hM3 (by positivity)
        have e4 : 0 ≤ X ^ 2 * N / d := by positivity
        have e5 : 0 ≤ X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N / d := by positivity
        have : 9 / d * a = 9 * (X ^ 2 * N / d) + X * (9 * T / d) +
            9 * (X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N / d) := by rw [ha]; ring
        rw [this]
        have : X ^ 2 * (3 * N / d) = 3 * (X ^ 2 * N / d) := by ring
        have : X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * (3 * N / d) =
            3 * (X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N / d) := by ring
        linarith
      rw [hQ, sum_product]
      refine h.trans ?_
      have hA0 : 0 ≤ X ^ 2 * M + X * (M : ℝ) ^ 2 + X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M := by
        positivity
      calc C₂ * T ^ (η / 3) * (X ^ 2 * M + X * (M : ℝ) ^ 2 +
            X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M)
          ≤ K * T ^ (η / 3) * (X ^ 2 * M + X * (M : ℝ) ^ 2 +
            X ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * M) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTη) hA0
            have := le_abs_self C₂
            have := abs_nonneg C₄
            linarith
        _ ≤ K * T ^ (η / 3) * (9 / d * a) :=
            mul_le_mul_of_nonneg_left hA (mul_nonneg hK0 hTη)
    -- The fourth moment.
    have hP4 : ∑ q ∈ Q, f q ^ 4 ≤ K * T ^ (η / 3) * (9 / d * b) := by
      have h := hC₄ M T T₀ W hM1 hMT hW hsep
      have hA : X ^ 4 * M + (M : ℝ) ^ 2 * E + E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M ≤
          9 / d * b := by
        have e1 : X ^ 4 * M ≤ X ^ 4 * (3 * N / d) := mul_le_mul_of_nonneg_left hM3 (by positivity)
        have e2 : (M : ℝ) ^ 2 * E ≤ (9 * T / d) * E := mul_le_mul_of_nonneg_right hM2 hE0
        have e3 : E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M ≤
            E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * (3 * N / d) :=
          mul_le_mul_of_nonneg_left hM3 (by positivity)
        have e4 : 0 ≤ X ^ 4 * N / d := by positivity
        have e5 : 0 ≤ E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * N / d := by positivity
        have : 9 / d * b = 9 * (X ^ 4 * N / d) + (9 * T / d) * E +
            9 * (E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * N / d) := by rw [hb]; ring
        rw [this]
        have : X ^ 4 * (3 * N / d) = 3 * (X ^ 4 * N / d) := by ring
        have : E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * (3 * N / d) =
            3 * (E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * N / d) := by ring
        linarith
      rw [hQ, sum_product]
      refine h.trans ?_
      have hA0 : 0 ≤ X ^ 4 * M + (M : ℝ) ^ 2 * E +
          E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M := by positivity
      calc C₄ * T ^ (η / 3) * (X ^ 4 * M + (M : ℝ) ^ 2 * E +
            E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M)
          ≤ K * T ^ (η / 3) * (X ^ 4 * M + (M : ℝ) ^ 2 * E +
            E ^ ((3 : ℝ) / 4) * X * T ^ ((1 : ℝ) / 2) * M) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTη) hA0
            have := le_abs_self C₄
            have := abs_nonneg C₂
            linarith
        _ ≤ K * T ^ (η / 3) * (9 / d * b) :=
            mul_le_mul_of_nonneg_left hA (mul_nonneg hK0 hTη)
    -- Cauchy–Schwarz.
    have hS0 : 0 ≤ ∑ q ∈ Q, f q ^ 3 := sum_nonneg fun q _ => by positivity
    have hsq : (∑ q ∈ Q, f q ^ 3) ^ 2 ≤ (27 * K * T ^ (η / 3) * R / d) ^ 2 := by
      have hc : 0 ≤ K * T ^ (η / 3) * (9 / d) := by positivity
      calc (∑ q ∈ Q, f q ^ 3) ^ 2 ≤ (∑ q ∈ Q, f q ^ 2) * ∑ q ∈ Q, f q ^ 4 := sum_cube_sq_le Q f
        _ ≤ (K * T ^ (η / 3) * (9 / d * a)) * (K * T ^ (η / 3) * (9 / d * b)) :=
            mul_le_mul hP2 hP4 (sum_nonneg fun q _ => by positivity)
              (by positivity)
        _ = (K * T ^ (η / 3) * (9 / d)) ^ 2 * (a * b) := by ring
        _ ≤ (K * T ^ (η / 3) * (9 / d)) ^ 2 * (9 * R ^ 2) :=
            mul_le_mul_of_nonneg_left hab (by positivity)
        _ = (27 * K * T ^ (η / 3) * R / d) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hS0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  -- Splitting by the gcd.
  set S := Icc N (2 * N) with hS
  set F : ℕ × ℕ → ℝ := fun p =>
    if (N : ℝ) ^ 2 / T ≤ (Nat.gcd p.1 p.2 : ℝ) then f p ^ 3 else 0 with hF
  have hmaps : ∀ p ∈ S ×ˢ S, Nat.gcd p.1 p.2 ∈ Icc 1 (2 * N) := by
    intro p hp
    obtain ⟨h1, -⟩ := mem_product.mp hp
    obtain ⟨h1a, h1b⟩ := mem_Icc.mp h1
    have hp1 : 0 < p.1 := by omega
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hp1, (Nat.gcd_le_left _ hp1).trans h1b⟩
  have hd_bound : ∀ d ∈ Icc 1 (2 * N),
      ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 = d), F p ≤
        27 * K * T ^ (η / 3) * R * (1 / d) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    by_cases hDd : (N : ℝ) ^ 2 / T ≤ d
    · calc ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 = d), F p
          = ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 = d), f p ^ 3 := by
            refine sum_congr rfl fun p hp => ?_
            have hg := (mem_filter.mp hp).2
            have : (N : ℝ) ^ 2 / T ≤ (Nat.gcd p.1 p.2 : ℝ) := by rw [hg]; exact hDd
            simp only [hF, ite_eq_left this]
        _ ≤ _ := sum_gcd_le W (by omega)
        _ ≤ 27 * K * T ^ (η / 3) * R / d := hper d hd1 hd2 hDd
        _ = _ := by ring
    · calc ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 = d), F p = 0 := by
            refine sum_eq_zero fun p hp => ?_
            have hg := (mem_filter.mp hp).2
            have : ¬ (N : ℝ) ^ 2 / T ≤ (Nat.gcd p.1 p.2 : ℝ) := by rw [hg]; exact hDd
            simp only [hF, ite_eq_right this]
        _ ≤ _ := by positivity
  have hharm := harmonic_sum_le hN hNT (by positivity : (0 : ℝ) < η / 3)
  have h2T : (2 * T) ^ (η / 3) = 2 ^ (η / 3) * T ^ (η / 3) :=
    Real.mul_rpow (by norm_num) hT0.le
  have hTT : T ^ (η / 3) * T ^ (η / 3) ≤ T ^ η := by
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  calc ∑ n₁ ∈ S, ∑ n₂ ∈ S, (if (N : ℝ) ^ 2 / T ≤ (Nat.gcd n₁ n₂ : ℝ) then
          ‖expSum W ((n₁ : ℝ) / n₂)‖ ^ 3 else 0)
      = ∑ p ∈ S ×ˢ S, F p := by rw [sum_product]
    _ = ∑ d ∈ Icc 1 (2 * N), ∑ p ∈ (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 = d), F p :=
        (sum_fiberwise_of_maps_to hmaps F).symm
    _ ≤ ∑ d ∈ Icc 1 (2 * N), 27 * K * T ^ (η / 3) * R * (1 / d) := sum_le_sum hd_bound
    _ = 27 * K * T ^ (η / 3) * R * ∑ d ∈ Icc 1 (2 * N), (1 : ℝ) / d := by rw [mul_sum]
    _ ≤ 27 * K * T ^ (η / 3) * R * ((1 + 1 / (η / 3)) * (2 * T) ^ (η / 3)) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 27 * K * (1 + 1 / (η / 3)) * 2 ^ (η / 3) * (T ^ (η / 3) * T ^ (η / 3)) * R := by
        rw [h2T]; ring
    _ ≤ 27 * K * (1 + 1 / (η / 3)) * 2 ^ (η / 3) * T ^ η * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTT (by positivity)) hR0
    _ = _ := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
