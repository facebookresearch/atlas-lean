/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownMajorant
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownDivisor
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownReflection
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownBootstrap
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import MathlibExt.NumberTheory.ArithmeticFunction.DivisorCountRpowBound

/-!
# Heath-Brown's large values estimate for Dirichlet polynomials over difference sets

We prove Heath-Brown's bound, in the form of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Theorem 1.6)][guth2024largevalues], who credit it to
[Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified): for every $\eta > 0$, every
$1$-separated set $\mathcal T$ of $R$ reals in an interval of length $T \ge 1$ and coefficients
$|a_n| \le A$,
$$\sum_{t_1, t_2 \in \mathcal T} \Bigl|\sum_{N \le n \le 2N} a_n n^{i(t_1 - t_2)}\Bigr|^2
\ll_\eta T^{\eta} A^2 \bigl(R^2 N + R N^2 + R^{5/4} T^{1/2} N\bigr).$$

By the majorant principle it suffices to take $a_n = 1$. For the blocks
$S(L) = \sum_{t_1, t_2} |\sum_{L \le n \le 2L} n^{i(t_1 - t_2)}|^2$ and $A(L) = S(L)/L$ we
verify the hypotheses of the bootstrap: the mean value theorem, monotonicity in the length (from
dilations and the divisor bound), squaring (from Cauchy–Schwarz and the divisor bound) and
reflection (from Poisson summation and the approximate functional equation). The bootstrap
gives $A(L) \ll T^{O(\varepsilon)} (R^2 + RL + R^{5/4} T^{1/2})$, and the parameter
$\varepsilon$ is chosen small in terms of $\eta$. No information on the Riemann zeta function is
used.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

/-! ### The hypotheses of the bootstrap for the blocks -/

-- The divisor bound in the range used by the bootstrap.
private lemma card_divisors_le_of_le {ε C T : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : 1 ≤ T)
    (hC : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε) {k : ℕ}
    (hk : (k : ℝ) ≤ 6912 * T ^ 6) :
    (k.divisors.card : ℝ) ≤ max C 1 * 6912 * T ^ (6 * ε) := by
  have hTpos : 0 < T := by linarith
  have h1 : (k : ℝ) ^ ε ≤ (6912 * T ^ 6) ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hk hε.le
  have h2 : (6912 * T ^ 6) ^ ε = (6912 : ℝ) ^ ε * T ^ (6 * ε) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast T 6,
      ← Real.rpow_mul hTpos.le]
    norm_num
  have h3 : (6912 : ℝ) ^ ε ≤ 6912 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 6912 by norm_num) hε1
    rwa [Real.rpow_one] at this
  have h4 : 0 ≤ (k : ℝ) ^ ε := by positivity
  calc (k.divisors.card : ℝ) ≤ C * (k : ℝ) ^ ε := hC k
    _ ≤ max C 1 * (k : ℝ) ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) h4
    _ ≤ max C 1 * ((6912 : ℝ) ^ ε * T ^ (6 * ε)) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ max C 1 * (6912 * T ^ (6 * ε)) := by gcongr
    _ = max C 1 * 6912 * T ^ (6 * ε) := by ring

-- The trivial bound for a double sum.
private lemma diffSum_one_le_sq (𝒯 : Finset ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) :
    diffSum 𝒯 s (fun _ => 1) ≤ (𝒯.card : ℝ) ^ 2 * (s.card : ℝ) ^ 2 := by
  have h : ∀ t₁ t₂ : ℝ, ‖∑ n ∈ s, 1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤ (s.card : ℝ) ^ 2 := by
    intro t₁ t₂
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    have hterm : ∀ n ∈ s, ‖1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ≤ 1 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hs n hn
      rw [one_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos hn0]
      simp
    calc ∑ n ∈ s, ‖1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ≤ ∑ _n ∈ s, (1 : ℝ) := sum_le_sum hterm
      _ = s.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  unfold diffSum
  calc ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ s, 1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
      ≤ ∑ _t₁ ∈ 𝒯, ∑ _t₂ ∈ 𝒯, (s.card : ℝ) ^ 2 :=
        sum_le_sum fun t₁ _ => sum_le_sum fun t₂ _ => h t₁ t₂
    _ = (𝒯.card : ℝ) ^ 2 * (s.card : ℝ) ^ 2 := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

-- Monotonicity in the length.
private lemma mono_step (𝒯 : Finset ℝ) {τ : ℝ} {K L' : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L')
    (hτ : ∀ k : ℕ, k ≤ 4 * L' → (k.divisors.card : ℝ) ≤ τ) :
    ∃ L'' : ℕ, L' ≤ 2 * L'' ∧ L'' ≤ L' ∧
      diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) / K ≤
        4 * τ * (diffSum 𝒯 (Icc L'' (2 * L'')) (fun _ => 1) / L'' +
          diffSum 𝒯 (Icc (2 * L'') (2 * (2 * L''))) (fun _ => 1) / (2 * L'' : ℕ)) := by
  set D := L' / K with hD
  have hD1 : 1 ≤ D := (Nat.one_le_div_iff (by omega)).mpr hKL
  have hDK : D * K ≤ L' := Nat.div_mul_le_self L' K
  have hDK' : L' < (D + 1) * K := by
    have := Nat.lt_div_mul_add (a := L') (b := K) (by omega)
    rw [← hD] at this
    linarith
  refine ⟨D * K, by nlinarith, hDK, ?_⟩
  have hDKpos : 1 ≤ D * K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hτ' : ∀ k ∈ Icc (D * K) (4 * (D * K)), (k.divisors.card : ℝ) ≤ τ :=
    fun k hk => hτ k (by have := (mem_Icc.mp hk).2; omega)
  have h1 := diffSum_block_dilate_le 𝒯 K D hK hD1 hτ'
  have h2 := diffSum_Icc_four_le 𝒯 (D * K) hDKpos
  have hτ0 : 0 ≤ τ := le_trans (Nat.cast_nonneg _) (hτ 1 (by omega))
  set S1 := diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1)
  set S2 := diffSum 𝒯 (Icc (D * K) (2 * (D * K))) (fun _ => 1)
  set S3 := diffSum 𝒯 (Icc (2 * (D * K)) (2 * (2 * (D * K)))) (fun _ => 1)
  have hS2 : 0 ≤ S2 := diffSum_nonneg _ _ _
  have hS3 : 0 ≤ S3 := diffSum_nonneg _ _ _
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hDKr : (0 : ℝ) < ((D * K : ℕ) : ℝ) := by exact_mod_cast hDKpos
  have hle : ((D + 1 : ℕ) : ℝ) * K ≥ ((D * K : ℕ) : ℝ) := by
    push_cast
    nlinarith
  -- `(D + 1) S1 ≤ 2 τ (S2 + S3)`
  have h3 : ((D : ℝ) + 1) * S1 ≤ 2 * τ * (S2 + S3) := by
    calc ((D : ℝ) + 1) * S1 ≤ τ * diffSum 𝒯 (Icc (D * K) (4 * (D * K))) (fun _ => 1) := h1
      _ ≤ τ * (2 * S2 + 2 * S3) := mul_le_mul_of_nonneg_left h2 hτ0
      _ = 2 * τ * (S2 + S3) := by ring
  rw [div_le_iff₀ hKr]
  set q2 := S2 / ((D * K : ℕ) : ℝ) with hq2def
  set q3 := S3 / ((2 * (D * K) : ℕ) : ℝ) with hq3def
  have e2 : ((D * K : ℕ) : ℝ) * q2 = S2 := by rw [hq2def]; field_simp
  have e3 : 2 * ((D * K : ℕ) : ℝ) * q3 = S3 := by rw [hq3def]; push_cast; field_simp
  have hq2 : 0 ≤ q2 := by positivity
  have hq3 : 0 ≤ q3 := by positivity
  have hDK1 : ((D * K : ℕ) : ℝ) ≤ ((D : ℝ) + 1) * K := by push_cast at hle ⊢; linarith
  have h5 : ((D : ℝ) + 1) * S1 ≤ ((D : ℝ) + 1) * (4 * τ * (q2 + q3) * K) := by
    have hX : 0 ≤ τ * (q2 + q3) := by positivity
    calc ((D : ℝ) + 1) * S1 ≤ 2 * τ * (S2 + S3) := h3
      _ = 2 * τ * (((D * K : ℕ) : ℝ) * q2 + 2 * ((D * K : ℕ) : ℝ) * q3) := by rw [e2, e3]
      _ ≤ 4 * ((D * K : ℕ) : ℝ) * (τ * (q2 + q3)) := by
          have : 0 ≤ τ * ((D * K : ℕ) : ℝ) * q2 := by positivity
          linarith
      _ ≤ 4 * (((D : ℝ) + 1) * K) * (τ * (q2 + q3)) := by gcongr
      _ = ((D : ℝ) + 1) * (4 * τ * (q2 + q3) * K) := by ring
  exact le_of_mul_le_mul_left h5 (by positivity)

-- Squaring.
private lemma square_step (𝒯 : Finset ℝ) {τ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q)
    (hτ : ∀ k : ℕ, k ≤ 4 * (Q * Q) → (k.divisors.card : ℝ) ≤ τ) :
    (diffSum 𝒯 (Icc Q (2 * Q)) (fun _ => 1) / Q) ^ 2 ≤
      4 * τ ^ 2 * (𝒯.card : ℝ) ^ 2 * (diffSum 𝒯 (Icc (Q * Q) (2 * (Q * Q))) (fun _ => 1) /
        (Q * Q : ℕ) + diffSum 𝒯 (Icc (2 * (Q * Q)) (2 * (2 * (Q * Q)))) (fun _ => 1) /
          (2 * (Q * Q) : ℕ)) := by
  have hQQ : 1 ≤ Q * Q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 := sq_diffSum_block_le 𝒯 Q hQ (τ := τ) fun k hk => hτ k (mem_Icc.mp hk).2
  have h2 := diffSum_Icc_four_le 𝒯 (Q * Q) hQQ
  set S1 := diffSum 𝒯 (Icc Q (2 * Q)) (fun _ => 1)
  set S2 := diffSum 𝒯 (Icc (Q * Q) (2 * (Q * Q))) (fun _ => 1)
  set S3 := diffSum 𝒯 (Icc (2 * (Q * Q)) (2 * (2 * (Q * Q)))) (fun _ => 1)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hS2 : 0 ≤ S2 := diffSum_nonneg _ _ _
  have hS3 : 0 ≤ S3 := diffSum_nonneg _ _ _
  have hRτ : 0 ≤ (𝒯.card : ℝ) ^ 2 * τ ^ 2 := by positivity
  have h3 : S1 ^ 2 ≤ (𝒯.card : ℝ) ^ 2 * τ ^ 2 * (2 * S2 + 2 * S3) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hRτ)
  have e : (S1 / Q) ^ 2 = S1 ^ 2 / ((Q : ℝ) * Q) := by rw [div_pow]; ring
  rw [e, div_le_iff₀ (by positivity)]
  have e2 : S2 / ((Q * Q : ℕ) : ℝ) * ((Q : ℝ) * Q) = S2 := by push_cast; field_simp
  have e3 : S3 / ((2 * (Q * Q) : ℕ) : ℝ) * ((Q : ℝ) * Q) = S3 / 2 := by push_cast; field_simp
  have e4 : 4 * τ ^ 2 * (𝒯.card : ℝ) ^ 2 * (S2 / ((Q * Q : ℕ) : ℝ) +
      S3 / ((2 * (Q * Q) : ℕ) : ℝ)) * ((Q : ℝ) * Q) =
      4 * τ ^ 2 * (𝒯.card : ℝ) ^ 2 * (S2 / ((Q * Q : ℕ) : ℝ) * ((Q : ℝ) * Q) +
        S3 / ((2 * (Q * Q) : ℕ) : ℝ) * ((Q : ℝ) * Q)) := by ring
  rw [e4, e2, e3]
  have : 0 ≤ (𝒯.card : ℝ) ^ 2 * τ ^ 2 * S2 := by positivity
  nlinarith

/-! ### Coefficients one, large `T` -/

-- The normalized blocks `A(L) = S(L) / L`.
private def blockA (𝒯 : Finset ℝ) (L : ℕ) : ℝ := diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) / L

private lemma blockA_nonneg (𝒯 : Finset ℝ) (L : ℕ) : 0 ≤ blockA 𝒯 L :=
  div_nonneg (diffSum_nonneg _ _ _) (Nat.cast_nonneg _)

private lemma blockA_one_le (𝒯 : Finset ℝ) : blockA 𝒯 1 ≤ 4 * (𝒯.card : ℝ) ^ 2 := by
  have h := diffSum_one_le_sq 𝒯 (Icc 1 (2 * 1)) (fun n hn => by
    have := (mem_Icc.mp hn).1
    omega)
  unfold blockA
  rw [Nat.cast_one, div_one]
  rw [Nat.card_Icc] at h
  norm_num at h
  linarith

private lemma blockA_le_meanValue {𝒯 : Finset ℝ} {CM T : ℝ} {L : ℕ} (hCM : 0 ≤ CM) (hT : 1 ≤ T)
    (hL : 1 ≤ L) (h : diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ≤ CM * 𝒯.card * (T + L) * (L + 1)) :
    blockA 𝒯 L ≤ 2 * CM * 𝒯.card * (T + L) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold blockA
  rw [div_le_iff₀ (by linarith)]
  have h0 : 0 ≤ CM * 𝒯.card * (T + L) := by positivity
  calc diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ≤ CM * 𝒯.card * (T + L) * (L + 1) := h
    _ ≤ CM * 𝒯.card * (T + L) * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) h0
    _ = 2 * CM * 𝒯.card * (T + L) * L := by ring

-- The comparisons of the constants.
private lemma kappa_facts {CM Cd CR T ε : ℝ} (hCM : 0 ≤ CM) (hCd : 0 ≤ Cd) (hCR : 0 ≤ CR)
    (hT : 1 ≤ T) (hε : 0 < ε) :
    let κ := (4 + 2 * CM + 4 * Cd + 4 * Cd ^ 2 + CR) * T ^ (12 * ε)
    1 ≤ κ ∧ 4 ≤ κ ∧ 2 * CM ≤ κ ∧ 4 * (Cd * T ^ (6 * ε)) ≤ κ ∧
      4 * (Cd * T ^ (6 * ε)) ^ 2 ≤ κ ∧ CR * T ^ (6 * ε) ≤ κ := by
  intro κ
  have hTpos : 0 < T := by linarith
  have hT6 : 1 ≤ T ^ (6 * ε) := Real.one_le_rpow hT (by linarith)
  have hT12 : T ^ (6 * ε) ≤ T ^ (12 * ε) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hT12' : 1 ≤ T ^ (12 * ε) := hT6.trans hT12
  have e : (Cd * T ^ (6 * ε)) ^ 2 = Cd ^ 2 * T ^ (12 * ε) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast (T ^ (6 * ε)) 2, ← Real.rpow_mul hTpos.le]
    norm_num
    ring_nf
  set κ₀ := 4 + 2 * CM + 4 * Cd + 4 * Cd ^ 2 + CR with hκ₀def
  have hCd2 : 0 ≤ Cd ^ 2 := sq_nonneg Cd
  have hκ₀ : 4 ≤ κ₀ := by rw [hκ₀def]; linarith
  have h0 : 0 ≤ T ^ (6 * ε) := by positivity
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ κ₀ → x * T ^ (12 * ε) ≤ κ := fun x _ hx =>
    mul_le_mul_of_nonneg_right hx (by positivity)
  have key1 : ∀ x : ℝ, 0 ≤ x → x ≤ κ₀ → x ≤ κ := fun x hx0 hx =>
    le_trans (le_mul_of_one_le_right hx0 hT12') (key x hx0 hx)
  refine ⟨key1 1 (by norm_num) (by linarith), key1 4 (by norm_num) hκ₀,
    key1 _ (by positivity) (by rw [hκ₀def]; linarith), ?_, ?_, ?_⟩
  · calc 4 * (Cd * T ^ (6 * ε)) = (4 * Cd) * T ^ (6 * ε) := by ring
      _ ≤ (4 * Cd) * T ^ (12 * ε) := mul_le_mul_of_nonneg_left hT12 (by positivity)
      _ ≤ κ := key _ (by positivity) (by rw [hκ₀def]; linarith)
  · rw [e]
    calc 4 * (Cd ^ 2 * T ^ (12 * ε)) = (4 * Cd ^ 2) * T ^ (12 * ε) := by ring
      _ ≤ κ := key _ (by positivity) (by rw [hκ₀def]; linarith)
  · calc CR * T ^ (6 * ε) ≤ CR * T ^ (12 * ε) := mul_le_mul_of_nonneg_left hT12 hCR
      _ ≤ κ := key _ hCR (by rw [hκ₀def]; linarith)

-- The final algebra.
private lemma final_algebra {R T ε κ₀ AN : ℝ} {N : ℕ} (hT : 1 ≤ T) (hε : 0 < ε) (hR : 0 ≤ R)
    (hκ₀ : 0 ≤ κ₀) (hN : 1 ≤ N)
    (h : AN ≤ 24000 * (κ₀ * T ^ (12 * ε)) ^ 7 *
      (R ^ 2 + R * N + R ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * (3 * T ^ (1 + ε) / T))) :
    N * AN ≤ 72000 * κ₀ ^ 7 * T ^ (85 * ε) *
      (R ^ 2 * N + R * (N : ℝ) ^ 2 + R ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N) := by
  have hTpos : 0 < T := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hYT : 3 * T ^ (1 + ε) / T = 3 * T ^ ε := by
    rw [Real.rpow_add hTpos, Real.rpow_one]
    field_simp
  have hκ7 : (κ₀ * T ^ (12 * ε)) ^ 7 = κ₀ ^ 7 * T ^ (84 * ε) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast (T ^ (12 * ε)) 7, ← Real.rpow_mul hTpos.le]
    norm_num
    ring_nf
  have h85 : T ^ (84 * ε) * T ^ ε = T ^ (85 * ε) := by
    rw [← Real.rpow_add hTpos]
    ring_nf
  rw [hYT, hκ7] at h
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  set Z := R ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2)
  have hZ0 : 0 ≤ Z := by positivity
  have hk : 0 ≤ 24000 * (κ₀ ^ 7 * T ^ (84 * ε)) := by positivity
  have h1 : 0 ≤ R ^ 2 * N + R * (N : ℝ) ^ 2 := by positivity
  have h2 : R ^ 2 * N + R * (N : ℝ) ^ 2 + 3 * T ^ ε * (Z * N) ≤
      3 * T ^ ε * (R ^ 2 * N + R * (N : ℝ) ^ 2 + Z * N) := by
    have : 1 * (R ^ 2 * N + R * (N : ℝ) ^ 2) ≤ (3 * T ^ ε) * (R ^ 2 * N + R * (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    linarith
  calc (N : ℝ) * AN ≤ N * (24000 * (κ₀ ^ 7 * T ^ (84 * ε)) * (R ^ 2 + R * N + Z * (3 * T ^ ε))) :=
        mul_le_mul_of_nonneg_left h hNr.le
    _ = 24000 * (κ₀ ^ 7 * T ^ (84 * ε)) * (R ^ 2 * N + R * (N : ℝ) ^ 2 + 3 * T ^ ε * (Z * N)) := by
        ring
    _ ≤ 24000 * (κ₀ ^ 7 * T ^ (84 * ε)) * (3 * T ^ ε * (R ^ 2 * N + R * (N : ℝ) ^ 2 + Z * N)) :=
        mul_le_mul_of_nonneg_left h2 hk
    _ = 72000 * κ₀ ^ 7 * (T ^ (84 * ε) * T ^ ε) * (R ^ 2 * N + R * (N : ℝ) ^ 2 + Z * N) := by
        ring
    _ = 72000 * κ₀ ^ 7 * T ^ (85 * ε) * (R ^ 2 * N + R * (N : ℝ) ^ 2 + Z * N) := by rw [h85]

private lemma block_bound {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T T₀ : ℝ) (𝒯 : Finset ℝ) (N : ℕ), 4 ≤ T → 1 ≤ N →
      (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) → Separated 𝒯 1 → 1 ≤ 𝒯.card →
      diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) ≤ C * T ^ (85 * ε) *
        ((𝒯.card : ℝ) ^ 2 * N + 𝒯.card * (N : ℝ) ^ 2 +
          (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N) := by
  obtain ⟨CM, hCM0, hCM⟩ := exists_diffSum_Icc_le_meanValue
  obtain ⟨CR, hCR0, hCR⟩ := exists_diffSum_block_le_reflect hε hε2
  obtain ⟨Cd, hCd⟩ := MathlibExt.NumberTheory.ArithmeticFunction.card_divisors_le_rpow hε
  have hCd'0 : 0 ≤ max Cd 1 * 6912 := by positivity
  refine ⟨72000 * (4 + 2 * CM + 4 * (max Cd 1 * 6912) + 4 * (max Cd 1 * 6912) ^ 2 + CR) ^ 7,
    by positivity, ?_⟩
  intro T T₀ 𝒯 N hT4 hN h𝒯 hsep hR1
  have hT1 : 1 ≤ T := by linarith
  have hR1' : (1 : ℝ) ≤ 𝒯.card := by exact_mod_cast hR1
  have hR2T : (𝒯.card : ℝ) ≤ 2 * T := by
    have := card_le_add_one_of_separated (by linarith) h𝒯 hsep
    linarith
  obtain ⟨hκ1, hκ4, hκM, hκτ, hκτ2, hκR⟩ := kappa_facts hCM0 hCd'0 hCR0 hT1 hε
  set κ := (4 + 2 * CM + 4 * (max Cd 1 * 6912) + 4 * (max Cd 1 * 6912) ^ 2 + CR) * T ^ (12 * ε)
    with hκ
  set τ := max Cd 1 * 6912 * T ^ (6 * ε) with hτ
  have hY1 : T ≤ 3 * T ^ (1 + ε) := by
    have := Real.rpow_le_rpow_of_exponent_le hT1 (show (1 : ℝ) ≤ 1 + ε by linarith)
    rw [Real.rpow_one] at this
    linarith
  have hYT2 : 3 * T ^ (1 + ε) ≤ 3 * T ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hT1 (show 1 + ε ≤ (2 : ℝ) by linarith)
    rw [show T ^ (2 : ℝ) = T ^ 2 by norm_cast] at this
    linarith
  have hdiv : ∀ k : ℕ, (k : ℝ) ≤ 256 * (3 * T ^ (1 + ε)) ^ 3 → (k.divisors.card : ℝ) ≤ τ := by
    intro k hk
    have hY3 : (3 * T ^ (1 + ε)) ^ 3 ≤ 27 * T ^ 6 := by
      calc (3 * T ^ (1 + ε)) ^ 3 ≤ (3 * T ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hYT2 3
        _ = 27 * T ^ 6 := by ring
    exact card_divisors_le_of_le hε (by linarith) hT1 hCd (by linarith)
  have hboot := bootstrap_bound (A := blockA 𝒯) (R := (𝒯.card : ℝ)) (T := T)
    (Y := 3 * T ^ (1 + ε)) (κ := κ)
    (Z := (𝒯.card : ℝ) ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2)) hR1' hR2T hT1 hY1 hκ1
    (by positivity) ?_ (fun L _ => blockA_nonneg 𝒯 L) ?_ ?_ ?_ ?_ ?_ N hN
  · have h := final_algebra hT1 hε (Nat.cast_nonneg _) (by positivity) hN hboot
    have hAN : diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) = N * blockA 𝒯 N := by
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      unfold blockA
      field_simp
    rw [hAN]
    exact h
  · -- `Z ^ 4 ≥ R ^ 5 T ^ 2`.
    have hTpos : 0 < T := by linarith
    have e1 : ((𝒯.card : ℝ) ^ ((5 : ℝ) / 4)) ^ 4 = (𝒯.card : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have e2 : (T ^ ((1 : ℝ) / 2)) ^ 4 = T ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      norm_num
    rw [mul_pow, e1, e2]
  · -- `A 1 ≤ κ R ^ 2`.
    refine (blockA_one_le 𝒯).trans ?_
    exact mul_le_mul_of_nonneg_right hκ4 (sq_nonneg _)
  · -- Mean value bound.
    intro L hL
    refine (blockA_le_meanValue hCM0 hT1 hL (hCM L T T₀ 𝒯 hL hT1 h𝒯 hsep)).trans ?_
    have : 0 ≤ (𝒯.card : ℝ) * (T + L) := by positivity
    calc 2 * CM * 𝒯.card * (T + L) = 2 * CM * (𝒯.card * (T + L)) := by ring
      _ ≤ κ * (𝒯.card * (T + L)) := mul_le_mul_of_nonneg_right hκM this
      _ = κ * 𝒯.card * (T + L) := by ring
  · -- Monotonicity in the length.
    intro K L' hK hKL hL'
    obtain ⟨L'', h1, h2, h3⟩ := mono_step 𝒯 (τ := τ) hK hKL fun k hk => hdiv k (by
      have : (k : ℝ) ≤ 4 * L' := by exact_mod_cast hk
      linarith)
    refine ⟨L'', h1, h2, ?_⟩
    have h3' : blockA 𝒯 K ≤ 4 * τ * (blockA 𝒯 L'' + blockA 𝒯 (2 * L'')) := h3
    refine h3'.trans (mul_le_mul_of_nonneg_right hκτ ?_)
    have := blockA_nonneg 𝒯 L''
    have := blockA_nonneg 𝒯 (2 * L'')
    positivity
  · -- Squaring.
    intro Q hQ hQY
    have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have h := square_step 𝒯 (τ := τ) hQ fun k hk => hdiv k (by
      have : (k : ℝ) ≤ 4 * ((Q : ℝ) * Q) := by exact_mod_cast hk
      have hQQ : (Q : ℝ) * Q ≤ (2 * (3 * T ^ (1 + ε))) * (2 * (3 * T ^ (1 + ε))) :=
        mul_le_mul hQY hQY hQr (by linarith)
      have hY1' : 1 ≤ 3 * T ^ (1 + ε) := by linarith
      have : (3 * T ^ (1 + ε)) ^ 2 ≤ (3 * T ^ (1 + ε)) ^ 3 := pow_le_pow_right₀ hY1' (by norm_num)
      nlinarith)
    have h' : blockA 𝒯 Q ^ 2 ≤ 4 * τ ^ 2 * (𝒯.card : ℝ) ^ 2 *
        (blockA 𝒯 (Q * Q) + blockA 𝒯 (2 * (Q * Q))) := h
    refine h'.trans ?_
    have := blockA_nonneg 𝒯 (Q * Q)
    have := blockA_nonneg 𝒯 (2 * (Q * Q))
    have h0 : 0 ≤ (𝒯.card : ℝ) ^ 2 * (blockA 𝒯 (Q * Q) + blockA 𝒯 (2 * (Q * Q))) := by
      positivity
    calc 4 * τ ^ 2 * (𝒯.card : ℝ) ^ 2 * (blockA 𝒯 (Q * Q) + blockA 𝒯 (2 * (Q * Q))) =
        4 * τ ^ 2 * ((𝒯.card : ℝ) ^ 2 * (blockA 𝒯 (Q * Q) + blockA 𝒯 (2 * (Q * Q)))) := by ring
      _ ≤ κ * ((𝒯.card : ℝ) ^ 2 * (blockA 𝒯 (Q * Q) + blockA 𝒯 (2 * (Q * Q)))) :=
        mul_le_mul_of_nonneg_right hκτ2 h0
      _ = _ := by ring
  · -- Reflection.
    intro L hL2 hLT β hβ
    have h := hCR T T₀ β 𝒯 hT4 h𝒯 hsep L hL2 hLT hβ
    have h' : blockA 𝒯 L ≤ CR * T ^ (6 * ε) * (𝒯.card * L + β) := h
    refine h'.trans (mul_le_mul_of_nonneg_right hκR ?_)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h1 : ((1 : ℕ) : ℝ) ≤ 3 * T ^ (1 + ε) / L := by
      rw [Nat.cast_one, le_div_iff₀ hLpos]
      linarith
    have hβ0 : 0 ≤ β := le_trans (blockA_nonneg 𝒯 1) (hβ 1 le_rfl h1)
    positivity

/-! ### Heath-Brown's theorem -/

/-- **Heath-Brown's large values estimate over difference sets.** For every $\eta > 0$ there is
$C$ such that for natural
$N \ge 1$, real $T \ge 1$, complex coefficients $a_n$ with $|a_n| \le A$, and every
$1$-separated finite set $\mathcal T$ contained in an interval of length $T$,
$$\sum_{t_1, t_2 \in \mathcal T} \Bigl|\sum_{N \le n \le 2N} a_n n^{i(t_1 - t_2)}\Bigr|^2
\le C T^{\eta} A^2 \bigl(|\mathcal T|^2 N + |\mathcal T| N^2
+ |\mathcal T|^{5/4} T^{1/2} N\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Theorem 1.6)][guth2024largevalues], who credit it to [Heath-Brown, *A large values estimate for
Dirichlet polynomials*][heathbrown1979largevalues] (not read; unverified). -/
public theorem heathBrownBound : HeathBrownBound := by
  intro η hη
  set ε := min (η / 85) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hε85 : 85 * ε ≤ η := by
    have := min_le_left (η / 85) (1 / 2)
    rw [← hε] at this
    linarith
  obtain ⟨CB, hCB0, hCB⟩ := block_bound hε0 hε2
  obtain ⟨CM, hCM0, hCM⟩ := exists_diffSum_Icc_le_meanValue
  refine ⟨CB + 10 * CM, fun N a A T T₀ 𝒯 hN hT ha h𝒯 hsep => ?_⟩
  have hA0 : 0 ≤ A := le_trans (norm_nonneg _) (ha 0)
  have hTpos : 0 < T := by linarith
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT hη.le
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set R := (𝒯.card : ℝ) with hR
  have hpos : ∀ n ∈ Icc N (2 * N), 0 < n := fun n hn => by
    have := (mem_Icc.mp hn).1
    omega
  -- Reduction to the coefficients `1`.
  have hmaj : diffSum 𝒯 (Icc N (2 * N)) a ≤ A ^ 2 * diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) :=
    diffSum_le_of_norm_le_const subset_rfl hpos hA0 fun n _ => ha n
  change diffSum 𝒯 (Icc N (2 * N)) a ≤ _
  refine hmaj.trans ?_
  set B := R ^ 2 * N + R * (N : ℝ) ^ 2 + R ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N with hB
  have hB0 : 0 ≤ B := by positivity
  have hBN : R * (N : ℝ) ^ 2 ≤ B := by
    have : 0 ≤ R ^ 2 * N := by positivity
    have : 0 ≤ R ^ ((5 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * N := by positivity
    linarith
  suffices hS : diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) ≤ (CB + 10 * CM) * T ^ η * B by
    calc A ^ 2 * diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) ≤ A ^ 2 * ((CB + 10 * CM) * T ^ η * B) :=
          mul_le_mul_of_nonneg_left hS (sq_nonneg A)
      _ = (CB + 10 * CM) * T ^ η * A ^ 2 * B := by ring
  rcases Nat.eq_zero_or_pos 𝒯.card with h0 | h0
  · -- The empty set.
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp only [diffSum, Finset.sum_empty]
    positivity
  by_cases hT4 : 4 ≤ T
  · -- Large `T`: the bootstrap.
    have h := hCB T T₀ 𝒯 N hT4 hN h𝒯 hsep h0
    have h85 : T ^ (85 * ε) ≤ T ^ η := Real.rpow_le_rpow_of_exponent_le hT hε85
    calc diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) ≤ CB * T ^ (85 * ε) * B := h
      _ ≤ CB * T ^ η * B := by gcongr
      _ ≤ (CB + 10 * CM) * T ^ η * B := by
          have : 0 ≤ 10 * CM * T ^ η * B := by positivity
          nlinarith
  · -- Small `T`: the mean value theorem.
    push Not at hT4
    have h := hCM N T T₀ 𝒯 hN hT h𝒯 hsep
    have hR0 : 0 ≤ R := Nat.cast_nonneg _
    calc diffSum 𝒯 (Icc N (2 * N)) (fun _ => 1) ≤ CM * R * (T + N) * (N + 1) := h
      _ ≤ CM * R * (5 * N) * (2 * N) := by
          have : 0 ≤ CM * R := by positivity
          gcongr <;> linarith
      _ = 10 * CM * (R * (N : ℝ) ^ 2) := by ring
      _ ≤ 10 * CM * B := by gcongr
      _ ≤ (CB + 10 * CM) * T ^ η * B := by
          have : 0 ≤ CB * T ^ η * B := by positivity
          have : 10 * CM * B ≤ 10 * CM * T ^ η * B := by
            have : 0 ≤ 10 * CM * B := by positivity
            nlinarith
          nlinarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
