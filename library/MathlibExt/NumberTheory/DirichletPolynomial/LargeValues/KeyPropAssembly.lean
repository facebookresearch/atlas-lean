/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAux
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxEnergy
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley

/-!
# Assembly of the Guth–Maynard key proposition

This file proves the key proposition of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 3.1)][guth2024largevalues] from the analytic steps stated in the
companion statements file, following Section 12 of the paper: the cubic trace bound (the shape
of Proposition 4.6) bounds $|W|^3 N^{6\sigma - 3}$ by $N^3 + |S_0 - |W| g_0(0)^3| + |S_1| +
|S_2| + |S_3|$; the main term and $S_1$ are negligible, $S_2$ is bounded with $k = 4$ and $S_3$
by its bound on large value sets; with $T = N^{6/5}$ every resulting term is at most
$T N^{(12 - 20\sigma)/5}$ when $7/10 \le \sigma \le 8/10$.

It also proves the bound for $S_3$ on large value sets (Proposition 11.2) from the refined bound
for $S_3$ (Proposition 10.1) and the energy bound (Proposition 11.1).

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex
open scoped FourierTransform

/-! ### Two elementary inequalities -/

-- Solving $X^3 N^{6\sigma - 3} \le K N^a X^b$ for $X$.
private lemma le_of_cube_le {X N K a b σ e : ℝ} (hX : 0 ≤ X) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hb : b < 3) (h : X ^ (3 : ℝ) * N ^ (6 * σ - 3) ≤ K * (N ^ a * X ^ b))
    (he : (a + 3 - 6 * σ) / (3 - b) ≤ e) : X ≤ K ^ (1 / (3 - b)) * N ^ e := by
  rcases hX.eq_or_lt with rfl | hXpos
  · positivity
  have hN0 : 0 < N := by linarith
  have h3b : 0 < 3 - b := by linarith
  have hXb : 0 < X ^ b := Real.rpow_pos_of_pos hXpos b
  have hNs : 0 < N ^ (6 * σ - 3) := Real.rpow_pos_of_pos hN0 _
  have key : X ^ (3 - b) ≤ K * N ^ (a + 3 - 6 * σ) := by
    have e1 : X ^ (3 : ℝ) = X ^ b * X ^ (3 - b) := by
      rw [← Real.rpow_add hXpos]
      ring_nf
    have e2 : N ^ (a + 3 - 6 * σ) * N ^ (6 * σ - 3) = N ^ a := by
      rw [← Real.rpow_add hN0]
      ring_nf
    rw [e1] at h
    have h' : X ^ b * (X ^ (3 - b) * N ^ (6 * σ - 3)) ≤
        X ^ b * (K * N ^ (a + 3 - 6 * σ) * N ^ (6 * σ - 3)) := by
      rw [mul_assoc K, e2]
      linarith
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h' hXb) hNs
  calc X = (X ^ (3 - b)) ^ (1 / (3 - b)) := by
        rw [← Real.rpow_mul hXpos.le, mul_one_div_cancel h3b.ne', Real.rpow_one]
    _ ≤ (K * N ^ (a + 3 - 6 * σ)) ^ (1 / (3 - b)) :=
        Real.rpow_le_rpow (by positivity) key (by positivity)
    _ = K ^ (1 / (3 - b)) * N ^ ((a + 3 - 6 * σ) / (3 - b)) := by
        rw [Real.mul_rpow hK (by positivity), ← Real.rpow_mul hN0.le]
        ring_nf
    _ ≤ K ^ (1 / (3 - b)) * N ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he) (by positivity)

-- The difference of the cubes of the main term and of the Gram kernel at zero is bounded.
private lemma exists_bound_cube_sub :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ‖gramMain N 0 ^ 3 - gramKernel N 0 ^ 3‖ ≤ K := by
  obtain ⟨C, hC⟩ := norm_tsum_fourier_hFun_ne_zero_le 3
  have hC0 : 0 ≤ C := by
    have h := hC 1 le_rfl 0
    simp only [abs_zero, add_zero, one_pow, mul_one, Nat.cast_one] at h
    exact (mul_nonneg (norm_nonneg _) zero_le_one).trans (by simpa using h)
  refine ⟨3 * C * (2 + C) ^ 2, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hτ := hC N hN 0
  simp only [abs_zero, add_zero, one_pow, mul_one] at hτ
  set τ := ∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun 0) ((m : ℤ) * N)
  have he : ‖gramTail N 0‖ * (N : ℝ) ^ 2 ≤ C := by
    rw [gramTail, norm_mul, Complex.norm_natCast]
    calc (N : ℝ) * ‖τ‖ * (N : ℝ) ^ 2 = ‖τ‖ * (N : ℝ) ^ 3 := by ring
      _ ≤ C := hτ
  have he' : ‖gramTail N 0‖ ≤ C := by
    have : ‖gramTail N 0‖ ≤ ‖gramTail N 0‖ * (N : ℝ) ^ 2 :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hN1)
    linarith
  obtain ⟨hGre, hG0, hG1⟩ := gramKernel_zero_re_mem N
  have hG : ‖gramKernel N 0‖ ≤ 2 * N := by
    rw [hGre, Complex.norm_real, Real.norm_of_nonneg hG0]
    linarith
  have hsplit := gramKernel_eq_gramMain_add_gramTail N hN 0
  have hg : ‖gramMain N 0‖ ≤ 2 * N + C := by
    have : gramMain N 0 = gramKernel N 0 - gramTail N 0 := by rw [hsplit]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have hfac : gramMain N 0 ^ 3 - gramKernel N 0 ^ 3 = -gramTail N 0 *
      (gramMain N 0 ^ 2 + gramMain N 0 * gramKernel N 0 + gramKernel N 0 ^ 2) := by
    rw [hsplit]; ring
  rw [hfac, norm_mul, norm_neg]
  have hsum : ‖gramMain N 0 ^ 2 + gramMain N 0 * gramKernel N 0 + gramKernel N 0 ^ 2‖ ≤
      3 * ((2 + C) * N) ^ 2 := by
    have hg' : ‖gramMain N 0‖ ≤ (2 + C) * N := by nlinarith
    have hG' : ‖gramKernel N 0‖ ≤ (2 + C) * N := by nlinarith
    calc _ ≤ ‖gramMain N 0‖ ^ 2 + ‖gramMain N 0‖ * ‖gramKernel N 0‖ + ‖gramKernel N 0‖ ^ 2 := by
          refine (norm_add₃_le).trans ?_
          rw [norm_pow, norm_mul, norm_pow]
      _ ≤ ((2 + C) * N) ^ 2 + ((2 + C) * N) * ((2 + C) * N) + ((2 + C) * N) ^ 2 := by
          gcongr
      _ = 3 * ((2 + C) * N) ^ 2 := by ring
  calc ‖gramTail N 0‖ * ‖gramMain N 0 ^ 2 + gramMain N 0 * gramKernel N 0 +
        gramKernel N 0 ^ 2‖ ≤ ‖gramTail N 0‖ * (3 * ((2 + C) * N) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 3 * (2 + C) ^ 2 * (‖gramTail N 0‖ * (N : ℝ) ^ 2) := by ring
    _ ≤ 3 * (2 + C) ^ 2 * C := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 3 * C * (2 + C) ^ 2 := by ring

/-! ### The key proposition -/

/-- **Assembly of the key proposition.** The key proposition
(Proposition 3.1) follows from the main term of the cubic trace (Lemma 4.5), the negligibility
of $S_1$ (Proposition 5.1), the bound for $S_2$ (Proposition 6.1) and the bound for $S_3$ on
large value sets (Proposition 11.2).

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Section 12)][guth2024largevalues]. -/
public theorem keyPropBound_of_threeTailBound (h0 : CubicMainTermBound) (h1 : OneTailBound)
    (h2 : TwoTailBound) (h3 : ThreeTailBound) : KeyPropBound := by
  intro ε hε δ hδ
  set η := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C₀, hC₀⟩ := h0 ε hε
  obtain ⟨C₁, hC₁⟩ := h1 ε hε
  obtain ⟨C₂, hC₂⟩ := h2 ε hε 4 (by norm_num) η hη0
  obtain ⟨C₃, hC₃⟩ := h3 ε hε η hη0
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_bound_cube_sub
  set A := |C₀| + |C₁| with hA
  have hA0 : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  set K : ℝ := 294912 with hK
  -- The constants of the nine cases.
  set c0 := (K * A) ^ (1 / (3 - (0 : ℝ)))
  set c1 := (K * K₁) ^ (1 / (3 - (1 : ℝ)))
  set c2 := (K * |C₂|) ^ (1 / (3 - (2 : ℝ)))
  set c3 := (K * |C₂|) ^ (1 / (3 - (7 / 4 : ℝ)))
  set c4 := (K * |C₂|) ^ (1 / (3 - (29 / 16 : ℝ)))
  set c5 := (K * |C₃|) ^ (1 / (3 - (3 / 2 : ℝ)))
  set c6 := (K * |C₃|) ^ (1 / (3 - (1 : ℝ)))
  set c7 := (K * |C₃|) ^ (1 / (3 - (2 : ℝ)))
  set c8 := (K * |C₃|) ^ (1 / (3 - (29 / 16 : ℝ)))
  have hc : 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ c6 ∧ 0 ≤ c7 ∧ 0 ≤ c8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨64 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8),
    fun N a σ T₀ W hN hσ ha hW hsep hlarge => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set X : ℝ := (W.card : ℝ) with hXdef
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  set e : ℝ := 6 / 5 + ((12 - 20 * σ) / 5 + δ) with he
  have hgoal : (64 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)) * (N : ℝ) ^ ((6 : ℝ) / 5) *
      (N : ℝ) ^ ((12 - 20 * σ) / 5 + δ) = (64 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)) *
      (N : ℝ) ^ e := by
    rw [mul_assoc, ← Real.rpow_add hN0]
  rw [hgoal]
  have hNe : 0 ≤ (N : ℝ) ^ e := Real.rpow_nonneg hN0.le _
  -- The empty case.
  rcases W.eq_empty_or_nonempty with hWe | hWne
  · rw [hXdef, hWe, Finset.card_empty, Nat.cast_zero]
    have := hc
    positivity
  -- Setting $T = N^{6/5}$.
  set T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hN1 (by norm_num)
  have hT0 : 0 < T := by linarith
  have hNT : (N : ℝ) ≤ T := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hT34 : T ^ ((3 : ℝ) / 4) ≤ N := by
    rw [hT, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ ((6 : ℝ) / 5 * (3 / 4)) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _
  have hsepT : Separated W (T ^ ε) := by
    rw [hT, ← Real.rpow_mul hN0.le, show (6 : ℝ) / 5 * ε = 6 * ε / 5 by ring]
    exact hsep
  have hWT : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T) := hW
  -- The four pieces.
  have hS0 : ‖cubicPiece0 N W - (W.card : ℂ) * gramMain N 0 ^ 3‖ ≤ |C₀| := by
    refine (hC₀ N T T₀ W hN hNT hWT hsepT).trans ?_
    have : T ^ (-100 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
    calc C₀ * T ^ (-100 : ℝ) ≤ |C₀| * T ^ (-100 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₀| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₀| := mul_one _
  have hS1 : ‖cubicPiece1 N W‖ ≤ |C₁| := by
    refine (hC₁ N T T₀ W hN hNT hT34 hWT hsepT).trans ?_
    have : T ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
    calc C₁ * T ^ (-10 : ℝ) ≤ |C₁| * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| := mul_one _
  set B₂ := |C₂| * T ^ η * ((N : ℝ) ^ 2 * X ^ 2 + T * N * X ^ ((7 : ℝ) / 4) +
      (N : ℝ) ^ 2 * X ^ ((29 : ℝ) / 16) * T ^ ((1 : ℝ) / 8)) with hB₂
  have hS2 : ‖cubicPiece2 N W‖ ≤ B₂ := by
    have h := hC₂ N T T₀ W hN hNT hWT hsepT
    have e1 : (2 : ℝ) - 1 / ((4 : ℕ) : ℝ) = 7 / 4 := by norm_num
    have e2 : (2 : ℝ) - 3 / (4 * ((4 : ℕ) : ℝ)) = 29 / 16 := by norm_num
    have e3 : (1 : ℝ) / (2 * ((4 : ℕ) : ℝ)) = 1 / 8 := by norm_num
    rw [e1, e2, e3] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity)) (by positivity))
  set B₃ := |C₃| * T ^ η * (T ^ 2 * X ^ ((3 : ℝ) / 2) + T * X * (N : ℝ) ^ (3 - 2 * σ) +
      T * X ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) +
      T ^ ((9 : ℝ) / 8) * X ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) with hB₃
  have hS3 : ‖cubicPiece3 N W‖ ≤ B₃ := by
    refine (hC₃ N a σ T T₀ W hN hT34 hNT ha hWT hsepT hlarge).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity)) (by positivity)
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hB₃0 : 0 ≤ B₃ := by positivity
  -- The cubic trace bound.
  obtain ⟨hGre, hG0, hG1⟩ := gramKernel_zero_re_mem N
  set g := (gramKernel N 0).re with hg
  set S := tripleSum W (gramKernel N) (gramKernel N) (gramKernel N) with hS
  set Δ := max 0 (S.re - X * g ^ 3) with hΔ
  have hΔ0 : 0 ≤ Δ := le_max_left _ _
  have hΔle : Δ ≤ A + K₁ * X + B₂ + B₃ := by
    refine max_le (add_nonneg (add_nonneg (add_nonneg hA0 (mul_nonneg hK₁0 hX0)) hB₂0) hB₃0) ?_
    have hSre : S.re - X * g ^ 3 = (S - (W.card : ℂ) * gramKernel N 0 ^ 3).re := by
      rw [hGre, ← ofReal_pow, ← ofReal_natCast, ← ofReal_mul, sub_re, ofReal_re, hXdef]
    have hdecomp : S - (W.card : ℂ) * gramKernel N 0 ^ 3 =
        (cubicPiece0 N W - (W.card : ℂ) * gramMain N 0 ^ 3) +
        (W.card : ℂ) * (gramMain N 0 ^ 3 - gramKernel N 0 ^ 3) +
        cubicPiece1 N W + cubicPiece2 N W + cubicPiece3 N W := by
      rw [hS, tripleSum_gramKernel_eq N hN W]
      ring
    rw [hSre]
    refine (re_le_norm _).trans ?_
    rw [hdecomp]
    have hmid : ‖(W.card : ℂ) * (gramMain N 0 ^ 3 - gramKernel N 0 ^ 3)‖ ≤ K₁ * X := by
      rw [norm_mul, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK₁ N hN) hX0
    calc _ ≤ ‖cubicPiece0 N W - (W.card : ℂ) * gramMain N 0 ^ 3‖ +
          ‖(W.card : ℂ) * (gramMain N 0 ^ 3 - gramKernel N 0 ^ 3)‖ +
          ‖cubicPiece1 N W‖ + ‖cubicPiece2 N W‖ + ‖cubicPiece3 N W‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ |C₀| + K₁ * X + |C₁| + B₂ + B₃ := by gcongr
      _ = A + K₁ * X + B₂ + B₃ := by rw [hA]; ring
  have htrace := card_mul_rpow_le_cubicTrace N hN a ha σ W hWne hlarge
  rw [← hS, ← hg, ← hXdef] at htrace
  change X * (N : ℝ) ^ (2 * σ) ≤ (8 * Δ ^ ((1 : ℝ) / 3) + 8 * g) * (N + 1) at htrace
  have hcube0 : 0 ≤ Δ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hΔ0 _
  have hmain : X * (N : ℝ) ^ (2 * σ) ≤ 16 * N * Δ ^ ((1 : ℝ) / 3) + 32 * (N : ℝ) ^ 2 := by
    calc X * (N : ℝ) ^ (2 * σ) ≤ (8 * Δ ^ ((1 : ℝ) / 3) + 8 * g) * (N + 1) := htrace
      _ ≤ (8 * Δ ^ ((1 : ℝ) / 3) + 8 * (2 * N)) * (2 * N) := by
          gcongr
          · linarith only [hG1, hN1]
          · linarith only [hN1]
      _ = 16 * N * Δ ^ ((1 : ℝ) / 3) + 32 * (N : ℝ) ^ 2 := by ring
  have hN2σ : 0 < (N : ℝ) ^ (2 * σ) := Real.rpow_pos_of_pos hN0 _
  have hfinal : X ≤ 64 * (N : ℝ) ^ (2 - 2 * σ) ∨
      X ^ (3 : ℝ) * (N : ℝ) ^ (6 * σ - 3) ≤ 32768 * Δ := by
    by_cases hcase : 16 * N * Δ ^ ((1 : ℝ) / 3) ≤ 32 * (N : ℝ) ^ 2
    · left
      have h64 : X * (N : ℝ) ^ (2 * σ) ≤ 64 * (N : ℝ) ^ (2 - 2 * σ) * (N : ℝ) ^ (2 * σ) := by
        rw [mul_assoc, ← Real.rpow_add hN0, show 2 - 2 * σ + 2 * σ = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
        linarith only [hmain, hcase]
      exact le_of_mul_le_mul_right h64 hN2σ
    · right
      push Not at hcase
      have hlt : X * (N : ℝ) ^ (2 * σ) ≤ 32 * N * Δ ^ ((1 : ℝ) / 3) := by
        linarith only [hmain, hcase]
      have hpow := pow_le_pow_left₀ (mul_nonneg hX0 hN2σ.le) hlt 3
      have hcubeΔ : (Δ ^ ((1 : ℝ) / 3)) ^ 3 = Δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ0,
          show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hlhs : (X * (N : ℝ) ^ (2 * σ)) ^ 3 =
          X ^ (3 : ℝ) * (N : ℝ) ^ (6 * σ - 3) * (N : ℝ) ^ 3 := by
        have hN3 : (N : ℝ) ^ (6 * σ - 3) * (N : ℝ) ^ 3 = ((N : ℝ) ^ (2 * σ)) ^ 3 := by
          rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_natCast ((N : ℝ) ^ (2 * σ)) 3,
            ← Real.rpow_add hN0, ← Real.rpow_mul hN0.le]
          congr 1
          push_cast
          ring
        rw [mul_pow, ← hN3, ← Real.rpow_natCast X 3]
        push_cast
        ring
      have hrhs : (32 * N * Δ ^ ((1 : ℝ) / 3)) ^ 3 = 32768 * Δ * (N : ℝ) ^ 3 := by
        rw [mul_pow, mul_pow, hcubeΔ]
        ring
      rw [hlhs, hrhs] at hpow
      exact le_of_mul_le_mul_right hpow (by positivity)
  rcases hfinal with hsmall | hbig
  · -- The trivial range $|W| \le 64 N^{2 - 2\sigma}$.
    have hexp : (N : ℝ) ^ (2 - 2 * σ) ≤ (N : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [he]; linarith only [hσ1, hσ2, hδ])
    obtain ⟨h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hc
    calc X ≤ 64 * (N : ℝ) ^ (2 - 2 * σ) := hsmall
      _ ≤ 64 * (N : ℝ) ^ e := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ (64 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)) * (N : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right
            (by linarith only [h0', h1', h2', h3', h4', h5', h6', h7', h8']) hNe
  -- The nine terms.
  have hTη : T ^ η = (N : ℝ) ^ (6 / 5 * η) := by rw [hT, ← Real.rpow_mul hN0.le]
  have hpow : ∀ p : ℝ, T ^ p = (N : ℝ) ^ (6 / 5 * p) := fun p => by
    rw [hT, ← Real.rpow_mul hN0.le]
  have hXsq : X ^ 2 = X ^ (2 : ℝ) := (Real.rpow_two X).symm
  have hNsq : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
  have hT1' : T = (N : ℝ) ^ (6 / 5 : ℝ) := hT
  have hX1 : X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
  have hN1' : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  -- Each term as a power of $N$ times a power of $|W|$.
  have t0 : A = A * ((N : ℝ) ^ (0 : ℝ) * X ^ (0 : ℝ)) := by simp
  have t1 : K₁ * X = K₁ * ((N : ℝ) ^ (0 : ℝ) * X ^ (1 : ℝ)) := by simp
  have t2 : |C₂| * T ^ η * ((N : ℝ) ^ 2 * X ^ 2) =
      |C₂| * ((N : ℝ) ^ (6 / 5 * η + 2) * X ^ (2 : ℝ)) := by
    rw [hTη, hXsq, hNsq, Real.rpow_add hN0]; ring
  have t3 : |C₂| * T ^ η * (T * N * X ^ ((7 : ℝ) / 4)) =
      |C₂| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + 1) * X ^ ((7 : ℝ) / 4)) := by
    rw [hTη, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, ← hT1']; ring
  have t4 : |C₂| * T ^ η * ((N : ℝ) ^ 2 * X ^ ((29 : ℝ) / 16) * T ^ ((1 : ℝ) / 8)) =
      |C₂| * ((N : ℝ) ^ (6 / 5 * η + 2 + 6 / 5 * (1 / 8)) * X ^ ((29 : ℝ) / 16)) := by
    rw [hTη, hpow (1 / 8), hNsq, Real.rpow_add hN0, Real.rpow_add hN0]; ring
  have t5 : |C₃| * T ^ η * (T ^ 2 * X ^ ((3 : ℝ) / 2)) =
      |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 * 2) * X ^ ((3 : ℝ) / 2)) := by
    rw [hTη, show T ^ 2 = T ^ (2 : ℝ) from (Real.rpow_two T).symm, hpow 2, Real.rpow_add hN0]
    ring
  have t6 : |C₃| * T ^ η * (T * X * (N : ℝ) ^ (3 - 2 * σ)) =
      |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + (3 - 2 * σ)) * X ^ (1 : ℝ)) := by
    rw [hTη, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one, ← hT1']; ring
  have t7 : |C₃| * T ^ η * (T * X ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) =
      |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + (3 / 2 - σ)) * X ^ (2 : ℝ)) := by
    rw [hTη, hXsq, Real.rpow_add hN0, Real.rpow_add hN0, ← hT1']; ring
  have t8 : |C₃| * T ^ η * (T ^ ((9 : ℝ) / 8) * X ^ ((29 : ℝ) / 16) *
      (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) =
      |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 * (9 / 8) + (3 / 2 - σ)) * X ^ ((29 : ℝ) / 16)) := by
    rw [hTη, hpow (9 / 8), Real.rpow_add hN0, Real.rpow_add hN0]; ring
  -- The pigeonhole step.
  set L := X ^ (3 : ℝ) * (N : ℝ) ^ (6 * σ - 3) with hL
  have hsum : L ≤ 32768 * (A + K₁ * X + |C₂| * T ^ η * ((N : ℝ) ^ 2 * X ^ 2) +
      |C₂| * T ^ η * (T * N * X ^ ((7 : ℝ) / 4)) +
      |C₂| * T ^ η * ((N : ℝ) ^ 2 * X ^ ((29 : ℝ) / 16) * T ^ ((1 : ℝ) / 8)) +
      |C₃| * T ^ η * (T ^ 2 * X ^ ((3 : ℝ) / 2)) +
      |C₃| * T ^ η * (T * X * (N : ℝ) ^ (3 - 2 * σ)) +
      |C₃| * T ^ η * (T * X ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ)) +
      |C₃| * T ^ η * (T ^ ((9 : ℝ) / 8) * X ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ))) := by
    calc L ≤ 32768 * Δ := hbig
      _ ≤ 32768 * (A + K₁ * X + B₂ + B₃) := by gcongr
      _ = _ := by rw [hB₂, hB₃]; ring
  rw [t0, t1] at hsum
  rw [t2, t3, t4, t5, t6, t7, t8] at hsum
  -- Each case gives the bound.
  have hsolve : ∀ (c a b : ℝ), 0 ≤ c → b < 3 → (a + 3 - 6 * σ) / (3 - b) ≤ e →
      L ≤ K * (c * ((N : ℝ) ^ a * X ^ b)) → X ≤ (K * c) ^ (1 / (3 - b)) * (N : ℝ) ^ e :=
    fun c a b hc0 hb hab hL' => le_of_cube_le hX0 hN1 (by positivity) hb
      (by rw [← mul_assoc] at hL'; exact hL') hab
  have hfin : ∀ c' : ℝ, c' ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 → X ≤ c' * (N : ℝ) ^ e →
      X ≤ (64 + (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8)) * (N : ℝ) ^ e := by
    intro c' hc' hX
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ hNe)
    linarith only [hc']
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := hc
  have hC₂0 : 0 ≤ |C₂| := abs_nonneg _
  have hC₃0 : 0 ≤ |C₃| := abs_nonneg _
  -- Pigeonhole over the nine terms.
  by_contra hcon
  push Not at hcon
  have hno : ∀ (c a b c' : ℝ), 0 ≤ c → b < 3 → (a + 3 - 6 * σ) / (3 - b) ≤ e →
      (K * c) ^ (1 / (3 - b)) = c' → c' ≤ c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 →
      K * (c * ((N : ℝ) ^ a * X ^ b)) < L := by
    intro c a b c' hc0' hb hab hc' hcle
    by_contra hge
    push Not at hge
    have := hfin c' hcle (hc' ▸ hsolve c a b hc0' hb hab hge)
    linarith only [this, hcon]
  have n0 := hno A 0 0 c0 hA0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he]; linarith only [hσ1, hσ2, hδ])
    rfl (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n1 := hno K₁ 0 1 c1 hK₁0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he]; linarith only [hσ1, hσ2, hδ])
    rfl (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n2 := hno |C₂| (6 / 5 * η + 2) 2 c2 hC₂0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n3 := hno |C₂| (6 / 5 * η + 6 / 5 + 1) (7 / 4) c3 hC₂0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n4 := hno |C₂| (6 / 5 * η + 2 + 6 / 5 * (1 / 8)) (29 / 16) c4 hC₂0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n5 := hno |C₃| (6 / 5 * η + 6 / 5 * 2) (3 / 2) c5 hC₃0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n6 := hno |C₃| (6 / 5 * η + 6 / 5 + (3 - 2 * σ)) 1 c6 hC₃0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n7 := hno |C₃| (6 / 5 * η + 6 / 5 + (3 / 2 - σ)) 2 c7 hC₃0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have n8 := hno |C₃| (6 / 5 * η + 6 / 5 * (9 / 8) + (3 / 2 - σ)) (29 / 16) c8 hC₃0 (by norm_num)
    (by rw [div_le_iff₀ (by norm_num), he, hη]; linarith only [hσ1, hσ2, hδ]) rfl
    (by linarith only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8])
  have : L < L := by
    calc L ≤ 32768 * (A * ((N : ℝ) ^ (0 : ℝ) * X ^ (0 : ℝ)) +
        K₁ * ((N : ℝ) ^ (0 : ℝ) * X ^ (1 : ℝ)) +
        |C₂| * ((N : ℝ) ^ (6 / 5 * η + 2) * X ^ (2 : ℝ)) +
        |C₂| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + 1) * X ^ ((7 : ℝ) / 4)) +
        |C₂| * ((N : ℝ) ^ (6 / 5 * η + 2 + 6 / 5 * (1 / 8)) * X ^ ((29 : ℝ) / 16)) +
        |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 * 2) * X ^ ((3 : ℝ) / 2)) +
        |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + (3 - 2 * σ)) * X ^ (1 : ℝ)) +
        |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 + (3 / 2 - σ)) * X ^ (2 : ℝ)) +
        |C₃| * ((N : ℝ) ^ (6 / 5 * η + 6 / 5 * (9 / 8) + (3 / 2 - σ)) *
          X ^ ((29 : ℝ) / 16))) := hsum
      _ < L := by
        rw [hK] at n0 n1 n2 n3 n4 n5 n6 n7 n8
        linarith only [n0, n1, n2, n3, n4, n5, n6, n7, n8]
  exact lt_irrefl _ this

/-! ### The bound for $S_3$ on large value sets -/

private lemma rpow_half_add_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) + c ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg a,
    Real.sqrt_nonneg b, Real.sqrt_nonneg c, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c),
    mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg c)]

/-- **Bound for $S_3$ on large value sets.** The bound for
$S_3$ on large value sets follows from the refined bound for $S_3$ (Proposition 10.1) and the
bound for the energy (Proposition 11.1) applied to the coefficients $w(n/N) a_n$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 11.2)][guth2024largevalues]. -/
public theorem threeTailBound_of_refined_of_energy (h10 : RefinedThreeTailBound)
    (h11 : EnergyBound) : ThreeTailBound := by
  intro ε hε η hη
  obtain ⟨C, hC⟩ := h10 ε hε (η / 2) (by positivity)
  obtain ⟨C', hC'⟩ := h11 η hη
  refine ⟨|C| * (1 + |C'| ^ ((1 : ℝ) / 2)),
    fun N a σ T T₀ W hN hT34 hNT ha hW hsep hlarge => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  set X : ℝ := (W.card : ℝ) with hXdef
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  set E : ℝ := (energy W : ℝ) with hEdef
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  -- The energy bound for the coefficients $w(n/N) a_n$.
  have hb : ∀ n : ℕ, ‖(weight ((n : ℝ) / N) : ℂ) * a n‖ ≤ 1 := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _)]
    calc weight ((n : ℝ) / N) * ‖a n‖ ≤ 1 * 1 :=
          mul_le_mul (weight_le_one _) (ha n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsep1 : Separated W 1 := fun s hs t ht hst =>
    (Real.one_le_rpow hT1 hε.le).trans (hsep s hs t ht hst)
  have hE := hC' N (fun n => (weight ((n : ℝ) / N) : ℂ) * a n) σ T T₀ W hN hT34 hNT hb hW hsep1
    hlarge
  set P₁ := X * (N : ℝ) ^ (4 - 4 * σ) with hP₁
  set P₂ := X ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) with hP₂
  set P₃ := X ^ 3 * (N : ℝ) ^ (1 - 2 * σ) with hP₃
  have hP₁0 : 0 ≤ P₁ := by positivity
  have hP₂0 : 0 ≤ P₂ := by positivity
  have hP₃0 : 0 ≤ P₃ := by positivity
  have hE' : E ≤ |C'| * T ^ η * (P₁ + P₂ + P₃) :=
    hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity)) (by positivity))
  have hhalf : T ^ (η / 2) = (T ^ η) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul hT0.le]
    ring_nf
  have hEs : E ^ ((1 : ℝ) / 2) ≤ |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) *
      (P₁ ^ ((1 : ℝ) / 2) + P₂ ^ ((1 : ℝ) / 2) + P₃ ^ ((1 : ℝ) / 2)) := by
    calc E ^ ((1 : ℝ) / 2) ≤ (|C'| * T ^ η * (P₁ + P₂ + P₃)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hE0 hE' (by norm_num)
      _ = |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) * (P₁ + P₂ + P₃) ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (abs_nonneg _) (by positivity), hhalf]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_half_add_le hP₁0 hP₂0 hP₃0) (by positivity)
  -- The three products.
  have hXh : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
    rw [← Real.rpow_add' hX0 (by norm_num)]
    norm_num
  have hNmul : ∀ c : ℝ, (N : ℝ) * (N : ℝ) ^ c = (N : ℝ) ^ (1 + c) := fun c => by
    rw [Real.rpow_add hN0, Real.rpow_one]
  have i₁ : T * N * X ^ ((1 : ℝ) / 2) * P₁ ^ ((1 : ℝ) / 2) = T * X * (N : ℝ) ^ (3 - 2 * σ) := by
    rw [hP₁, Real.mul_rpow hX0 (by positivity), ← Real.rpow_mul hN0.le,
      show T * N * X ^ ((1 : ℝ) / 2) * (X ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((4 - 4 * σ) * (1 / 2))) =
        T * (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) * ((N : ℝ) * (N : ℝ) ^ ((4 - 4 * σ) * (1 / 2)))
        by ring, hXh, hNmul]
    ring_nf
  have i₂ : T * N * X ^ ((1 : ℝ) / 2) * P₂ ^ ((1 : ℝ) / 2) =
      T ^ ((9 : ℝ) / 8) * X ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
    rw [hP₂, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hX0, ← Real.rpow_mul hT0.le, ← Real.rpow_mul hN0.le,
      show T * N * X ^ ((1 : ℝ) / 2) * (X ^ ((21 : ℝ) / 8 * (1 / 2)) * T ^ ((1 : ℝ) / 4 * (1 / 2)) *
        (N : ℝ) ^ ((1 - 2 * σ) * (1 / 2))) = (T * T ^ ((1 : ℝ) / 4 * (1 / 2))) *
        (X ^ ((1 : ℝ) / 2) * X ^ ((21 : ℝ) / 8 * (1 / 2))) *
        ((N : ℝ) * (N : ℝ) ^ ((1 - 2 * σ) * (1 / 2))) by ring,
      ← Real.rpow_add' hX0 (by norm_num), hNmul]
    rw [show T * T ^ ((1 : ℝ) / 4 * (1 / 2)) = T ^ (1 + (1 : ℝ) / 4 * (1 / 2)) by
      rw [Real.rpow_add hT0, Real.rpow_one], show (1 : ℝ) + 1 / 4 * (1 / 2) = 9 / 8 by norm_num,
      show (1 : ℝ) / 2 + 21 / 8 * (1 / 2) = 29 / 16 by norm_num,
      show (1 : ℝ) + (1 - 2 * σ) * (1 / 2) = 3 / 2 - σ by ring]
  have i₃ : T * N * X ^ ((1 : ℝ) / 2) * P₃ ^ ((1 : ℝ) / 2) =
      T * X ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) := by
    rw [hP₃, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le,
      ← Real.rpow_natCast X 3, ← Real.rpow_mul hX0,
      show T * N * X ^ ((1 : ℝ) / 2) * (X ^ (((3 : ℕ) : ℝ) * (1 / 2)) *
        (N : ℝ) ^ ((1 - 2 * σ) * (1 / 2))) =
        T * (X ^ ((1 : ℝ) / 2) * X ^ (((3 : ℕ) : ℝ) * (1 / 2))) *
        ((N : ℝ) * (N : ℝ) ^ ((1 - 2 * σ) * (1 / 2))) by ring,
      ← Real.rpow_add' hX0 (by norm_num), hNmul, ← Real.rpow_natCast X 2,
      show (1 : ℝ) / 2 + ((3 : ℕ) : ℝ) * (1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) + (1 - 2 * σ) * (1 / 2) = 3 / 2 - σ by ring]
  -- Assembling.
  have hS := hC N T T₀ W hN hNT hT34 hW hsep
  have hTh : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT1 (by positivity)
  have hTT : T ^ (η / 2) * T ^ (η / 2) = T ^ η := by
    rw [← Real.rpow_add hT0]
    ring_nf
  set Q₁ := T ^ 2 * X ^ ((3 : ℝ) / 2) with hQ₁
  set Q₂ := T * X * (N : ℝ) ^ (3 - 2 * σ) with hQ₂
  set Q₃ := T * X ^ 2 * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) with hQ₃
  set Q₄ := T ^ ((9 : ℝ) / 8) * X ^ ((29 : ℝ) / 16) * (N : ℝ) ^ ((3 : ℝ) / 2 - σ) with hQ₄
  have hQ0 : 0 ≤ Q₁ ∧ 0 ≤ Q₂ ∧ 0 ≤ Q₃ ∧ 0 ≤ Q₄ := ⟨by positivity, by positivity, by positivity,
    by positivity⟩
  have hprod : T * N * X ^ ((1 : ℝ) / 2) * E ^ ((1 : ℝ) / 2) ≤
      |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) * (Q₂ + Q₄ + Q₃) := by
    calc T * N * X ^ ((1 : ℝ) / 2) * E ^ ((1 : ℝ) / 2) ≤ T * N * X ^ ((1 : ℝ) / 2) *
          (|C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) *
            (P₁ ^ ((1 : ℝ) / 2) + P₂ ^ ((1 : ℝ) / 2) + P₃ ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hEs (by positivity)
      _ = |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) *
            (T * N * X ^ ((1 : ℝ) / 2) * P₁ ^ ((1 : ℝ) / 2) +
              T * N * X ^ ((1 : ℝ) / 2) * P₂ ^ ((1 : ℝ) / 2) +
              T * N * X ^ ((1 : ℝ) / 2) * P₃ ^ ((1 : ℝ) / 2)) := by ring
      _ = _ := by rw [i₁, i₂, i₃]
  obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hQ0
  have hC'h : 0 ≤ |C'| ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  calc ‖cubicPiece3 N W‖ ≤ C * T ^ (η / 2) * (Q₁ + T * N * X ^ ((1 : ℝ) / 2) *
        E ^ ((1 : ℝ) / 2)) := by
        refine hS.trans (le_of_eq ?_)
        ring
    _ ≤ |C| * T ^ (η / 2) * (Q₁ + |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) * (Q₂ + Q₄ + Q₃)) := by
        gcongr
        · exact le_abs_self _
    _ ≤ |C| * T ^ (η / 2) * (T ^ (η / 2) * Q₁ + |C'| ^ ((1 : ℝ) / 2) * T ^ (η / 2) *
        (Q₂ + Q₄ + Q₃)) := by
        gcongr
        exact le_mul_of_one_le_left hq₁ hTh
    _ = |C| * (T ^ (η / 2) * T ^ (η / 2)) * (Q₁ + |C'| ^ ((1 : ℝ) / 2) * (Q₂ + Q₃ + Q₄)) := by
        ring
    _ ≤ |C| * (1 + |C'| ^ ((1 : ℝ) / 2)) * T ^ η * (Q₁ + Q₂ + Q₃ + Q₄) := by
        rw [hTT]
        have hTη : 0 ≤ T ^ η := by positivity
        have hC0 : 0 ≤ |C| := abs_nonneg _
        have key : Q₁ + |C'| ^ ((1 : ℝ) / 2) * (Q₂ + Q₃ + Q₄) ≤
            (1 + |C'| ^ ((1 : ℝ) / 2)) * (Q₁ + Q₂ + Q₃ + Q₄) := by
          have hdiff : (1 + |C'| ^ ((1 : ℝ) / 2)) * (Q₁ + Q₂ + Q₃ + Q₄) -
              (Q₁ + |C'| ^ ((1 : ℝ) / 2) * (Q₂ + Q₃ + Q₄)) =
              |C'| ^ ((1 : ℝ) / 2) * Q₁ + Q₂ + Q₃ + Q₄ := by ring
          rw [← sub_nonneg, hdiff]
          exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC'h hq₁) hq₂) hq₃) hq₄
        calc |C| * T ^ η * (Q₁ + |C'| ^ ((1 : ℝ) / 2) * (Q₂ + Q₃ + Q₄)) ≤
            |C| * T ^ η * ((1 + |C'| ^ ((1 : ℝ) / 2)) * (Q₁ + Q₂ + Q₃ + Q₄)) :=
              mul_le_mul_of_nonneg_left key (mul_nonneg hC0 hTη)
          _ = _ := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
