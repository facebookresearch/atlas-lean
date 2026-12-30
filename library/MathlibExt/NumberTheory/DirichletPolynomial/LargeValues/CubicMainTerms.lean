/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.GramPoisson
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley

/-!
# The main term of the cubic trace and the pieces $S_1$ and $S_3$

This file proves three steps of Sections 4 and 5 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
about the cubic trace
$\sum_{t_1, t_2, t_3 \in W} G_N(t_1 - t_2) G_N(t_2 - t_3) G_N(t_3 - t_1)$ of the Gram kernel,
split by Poisson summation $G_N = g_0 + g'$ into the pieces $S_0, S_1, S_2, S_3$:

* the main term (Lemma 4.5): for a $T^{\varepsilon}$-separated set $W$ in an interval of length
  $T \ge N$, $S_0 = |W| g_0(0)^3 + O_\varepsilon(T^{-100})$, since $\hat h_s(0)$ decays faster
  than any power of $|s|$ and so only the diagonal $t_1 = t_2 = t_3$ contributes;
* the piece $S_1$ is negligible (Proposition 5.1): $S_1 = O_\varepsilon(T^{-10})$ when moreover
  $T^{3/4} \le N$; off the diagonal one of the two factors $g_0$ is evaluated at a point
  $|s| \ge T^{\varepsilon}$, and on the diagonal the factor $g'(0)$ is $O_j(N^{1 - j})$;
* the Fourier expansion of $S_3$ (Lemma 4.5): $S_3 = \sum_{m \in (\mathbb{Z} \setminus \{0\})^3}
  I_m$, the series converging absolutely.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex
open scoped FourierTransform

/-! ### Cyclic triple sums -/

-- Trivial bound for a triple sum from a bound on each term.
private lemma norm_sum_sum_sum_le {W : Finset ℝ} {F : ℝ → ℝ → ℝ → ℂ} {B : ℝ}
    (hB : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W, ‖F t₁ t₂ t₃‖ ≤ B) :
    ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, F t₁ t₂ t₃‖ ≤ (W.card : ℝ) ^ 3 * B := by
  calc ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, F t₁ t₂ t₃‖
      ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, ‖F t₁ t₂ t₃‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ => norm_sum_le _ _)
    _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, B :=
        Finset.sum_le_sum fun t₁ h₁ => Finset.sum_le_sum fun t₂ h₂ =>
          Finset.sum_le_sum fun t₃ h₃ => hB t₁ h₁ t₂ h₂ t₃ h₃
    _ = (W.card : ℝ) ^ 3 * B := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

-- The diagonal of a triple sum.
private lemma sum_diag_eq (W : Finset ℝ) (c : ℂ) :
    ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, (if t₁ = t₂ ∧ t₂ = t₃ then c else 0) = (W.card : ℂ) * c := by
  have h : ∀ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, (if t₁ = t₂ ∧ t₂ = t₃ then c else 0) = c := by
    intro t₁ h₁
    simp [ite_and, Finset.sum_ite_eq, h₁]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

-- A cyclic triple sum minus its diagonal, bounded by a bound on the off-diagonal terms.
private lemma norm_tripleSum_sub_le {W : Finset ℝ} {f g h : ℝ → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W, (t₁ ≠ t₂ ∨ t₂ ≠ t₃) →
      ‖f (t₁ - t₂) * g (t₂ - t₃) * h (t₃ - t₁)‖ ≤ B) :
    ‖tripleSum W f g h - (W.card : ℂ) * (f 0 * g 0 * h 0)‖ ≤ (W.card : ℝ) ^ 3 * B := by
  rw [← sum_diag_eq, tripleSum]
  simp only [← Finset.sum_sub_distrib]
  refine norm_sum_sum_sum_le fun t₁ h₁ t₂ h₂ t₃ h₃ => ?_
  by_cases hd : t₁ = t₂ ∧ t₂ = t₃
  · obtain ⟨e₁, e₂⟩ := hd
    subst e₁ e₂
    simpa using hB0
  · simp only [hd, ↓reduceIte, sub_zero]
    exact hB t₁ h₁ t₂ h₂ t₃ h₃ (not_and_or.mp hd)

-- In a separated set, a triple off the diagonal has two far differences.
private lemma far_of_ne {W : Finset ℝ} {δ : ℝ} (hW : Separated W δ) {t₁ t₂ t₃ : ℝ}
    (h₁ : t₁ ∈ W) (h₂ : t₂ ∈ W) (h₃ : t₃ ∈ W) (hne : t₁ ≠ t₂ ∨ t₂ ≠ t₃) :
    (δ ≤ |t₁ - t₂| ∨ δ ≤ |t₂ - t₃|) ∧ (δ ≤ |t₂ - t₃| ∨ δ ≤ |t₃ - t₁|) ∧
      (δ ≤ |t₁ - t₂| ∨ δ ≤ |t₃ - t₁|) := by
  rcases hne with hne | hne
  · have ha := hW t₁ h₁ t₂ h₂ hne
    by_cases e : t₃ = t₁
    · have hb : δ ≤ |t₂ - t₃| := hW t₂ h₂ t₃ h₃ (by rw [e]; exact Ne.symm hne)
      exact ⟨Or.inl ha, Or.inl hb, Or.inl ha⟩
    · have hc := hW t₃ h₃ t₁ h₁ e
      exact ⟨Or.inl ha, Or.inr hc, Or.inl ha⟩
  · have hb := hW t₂ h₂ t₃ h₃ hne
    by_cases e : t₁ = t₂
    · have hc : δ ≤ |t₃ - t₁| := hW t₃ h₃ t₁ h₁ (by rw [e]; exact Ne.symm hne)
      exact ⟨Or.inr hb, Or.inl hb, Or.inr hc⟩
    · have ha := hW t₁ h₁ t₂ h₂ e
      exact ⟨Or.inl ha, Or.inl hb, Or.inl ha⟩

-- A product of three bounded factors, one of which is small.
private lemma mul_mul_le_of_le {x y z M e : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hx : x ≤ M) (hy : y ≤ M) (hz : z ≤ M) (he : x ≤ e ∨ y ≤ e ∨ z ≤ e) :
    x * y * z ≤ M ^ 2 * e := by
  have hM : 0 ≤ M := hx0.trans hx
  rcases he with h | h | h
  · have he0 : 0 ≤ e := hx0.trans h
    have := mul_le_mul (mul_le_mul h hy hy0 he0) hz hz0 (mul_nonneg he0 hM)
    linarith
  · have he0 : 0 ≤ e := hy0.trans h
    have := mul_le_mul (mul_le_mul hx h hy0 hM) hz hz0 (mul_nonneg hM he0)
    linarith
  · have he0 : 0 ≤ e := hz0.trans h
    have := mul_le_mul (mul_le_mul hx hy hy0 hM) h hz0 (mul_nonneg hM hM)
    linarith

/-! ### Size of the factors -/

-- Dividing out a positive power.
private lemma le_mul_rpow_neg {x C T a : ℝ} (hT : 0 < T) (h : x * T ^ a ≤ C) :
    x ≤ C * T ^ (-a) := by
  calc x = x * T ^ a * T ^ (-a) := by
        rw [mul_assoc, ← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ C * T ^ (-a) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hT.le _)

-- Decay of `ĥ_s(0)` for `|s| ≥ T^ε`, from the non-stationary phase bound.
private lemma exists_bound_fourier_hFun_zero {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T s : ℝ, 1 ≤ T → T ^ ε ≤ |s| → ‖𝓕 (hFun s) 0‖ ≤ C * T ^ (-D) := by
  obtain ⟨C, hC⟩ := fourier_hFun_decay_time ⌈D / ε⌉₊
  have hC0 : 0 ≤ C := by
    have h := hC 0 0
    rw [abs_zero, add_zero, one_pow, mul_one] at h
    exact (mul_nonneg (norm_nonneg _) (pow_nonneg le_rfl _)).trans h
  refine ⟨C, hC0, fun T s hT hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hεj : D ≤ ε * ⌈D / ε⌉₊ := by
    have := Nat.le_ceil (D / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  have h1 : T ^ (ε * ⌈D / ε⌉₊) ≤ |s| ^ ⌈D / ε⌉₊ := by
    rw [Real.rpow_mul hT0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hs _
  have h2 := hC s 0
  rw [abs_zero, add_zero, one_pow, mul_one] at h2
  have h3 := le_mul_rpow_neg hT0 ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans h2)
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith))
    hC0)

private lemma norm_gramMain (N : ℕ) (s : ℝ) : ‖gramMain N s‖ = N * ‖𝓕 (hFun s) 0‖ := by
  rw [gramMain, norm_mul, Complex.norm_natCast]

private lemma norm_gramMain_le (N : ℕ) (s : ℝ) : ‖gramMain N s‖ ≤ N := by
  rw [norm_gramMain]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_fourier_hFun_le s 0)

-- The constants in the bound for the non-zero frequencies are nonnegative.
private lemma nonneg_of_tail_bound {j : ℕ} {C : ℝ}
    (hC : ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ * (N : ℝ) ^ j ≤ C * (1 + |t|) ^ j) :
    0 ≤ C := by
  have h := hC 1 le_rfl 0
  rw [Nat.cast_one, one_pow, mul_one, abs_zero, add_zero, one_pow, mul_one] at h
  exact (norm_nonneg _).trans h

-- Size of `g'`: `‖g'(s)‖ ≤ A N` for all natural `N ≥ 1` and real `s`.
private lemma exists_bound_gramTail : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ s : ℝ,
    ‖gramTail N s‖ ≤ N * A := by
  obtain ⟨A, hA⟩ := norm_tsum_fourier_hFun_ne_zero_le 0
  refine ⟨A, nonneg_of_tail_bound hA, fun N hN s => ?_⟩
  have h := hA N hN s
  rw [pow_zero, mul_one, pow_zero, mul_one] at h
  rw [norm_gramTail]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-! ### The main term -/

-- Packing: a `T^ε`-separated set in an interval of length `T ≥ 1` has at most `2T` points.
private lemma card_le_two_mul {W : Finset ℝ} {T T₀ ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W (T ^ ε)) :
    (W.card : ℝ) ≤ 2 * T := by
  have h1 : Separated W 1 := fun s hs t ht hst =>
    (Real.one_le_rpow hT hε.le).trans (hsep s hs t ht hst)
  have := card_le_add_one_of_separated (by linarith) hW h1
  linarith

private lemma pow_six_mul_rpow {T : ℝ} (hT : 0 < T) (a : ℝ) :
    T ^ 6 * T ^ a = T ^ (a + 6) := by
  rw [Real.rpow_add hT, mul_comm]
  norm_cast

/-- **Main term of the cubic trace.** For every $\varepsilon > 0$
there is $C$ such that for natural $N \ge 1$ and $T \ge N$, and every finite set $W$ contained
in an interval of length $T$ and $T^{\varepsilon}$-separated,
$|S_0 - |W|\, g_0(0)^3| \le C T^{-100}$, where
$S_0 = \sum_{t_1, t_2, t_3 \in W} g_0(t_1 - t_2)\, g_0(t_2 - t_3)\, g_0(t_3 - t_1)$ and
$g_0(t) = N \hat h_t(0)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 4.5)][guth2024largevalues]. -/
public theorem cubicMainTermBound : CubicMainTermBound := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := exists_bound_fourier_hFun_zero hε 106
  refine ⟨8 * C, fun N T T₀ W hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hcard := card_le_two_mul hT1 hε hW hsep
  set e : ℝ := N * (C * T ^ (-106 : ℝ)) with he
  have he0 : 0 ≤ e := by positivity
  have hfar : ∀ s, T ^ ε ≤ |s| → ‖gramMain N s‖ ≤ e := fun s hs => by
    rw [norm_gramMain]
    exact mul_le_mul_of_nonneg_left (hC T s hT1 hs) (Nat.cast_nonneg _)
  have hmain := norm_tripleSum_sub_le (W := W) (f := gramMain N) (g := gramMain N)
    (h := gramMain N) (B := (N : ℝ) ^ 2 * e) (by positivity)
    fun t₁ h₁ t₂ h₂ t₃ h₃ hne => by
      have hf := (far_of_ne hsep h₁ h₂ h₃ hne).1
      rw [norm_mul, norm_mul]
      refine mul_mul_le_of_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_gramMain_le _ _) (norm_gramMain_le _ _) (norm_gramMain_le _ _) ?_
      rcases hf with hf | hf
      · exact Or.inl (hfar _ hf)
      · exact Or.inr (Or.inl (hfar _ hf))
  have hcube : gramMain N 0 ^ 3 = gramMain N 0 * gramMain N 0 * gramMain N 0 := by ring
  rw [cubicPiece0, hcube]
  calc _ ≤ (W.card : ℝ) ^ 3 * ((N : ℝ) ^ 2 * e) := hmain
    _ ≤ (2 * T) ^ 3 * (T ^ 2 * (T * (C * T ^ (-106 : ℝ)))) := by
        rw [he]
        gcongr
    _ = 8 * C * (T ^ 6 * T ^ (-106 : ℝ)) := by ring
    _ = 8 * C * T ^ (-100 : ℝ) := by
        rw [pow_six_mul_rpow hT0]
        norm_num

/-! ### The piece $S_1$ -/

-- One term of the piece `S₁`, with the tail factor first.
private lemma norm_oneTail_term_le {N : ℕ} {ε T M e : ℝ}
    (hg₀ : ∀ s, ‖gramMain N s‖ ≤ M) (hg' : ∀ s, ‖gramTail N s‖ ≤ M)
    (hfar : ∀ s, T ^ ε ≤ |s| → ‖gramMain N s‖ ≤ e) (h0 : ‖gramTail N 0‖ ≤ e) {u v w : ℝ}
    (huvw : (u = 0 ∧ v = 0 ∧ w = 0) ∨ (T ^ ε ≤ |v| ∨ T ^ ε ≤ |w|)) :
    ‖gramTail N u * gramMain N v * gramMain N w‖ ≤ M ^ 2 * e := by
  rw [norm_mul, norm_mul]
  refine mul_mul_le_of_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hg' u) (hg₀ v)
    (hg₀ w) ?_
  rcases huvw with ⟨rfl, -, -⟩ | hv | hw
  · exact Or.inl h0
  · exact Or.inr (Or.inl (hfar v hv))
  · exact Or.inr (Or.inr (hfar w hw))

/-- **The piece $S_1$ is negligible.** For every
$\varepsilon > 0$ there is $C$ such that for natural $N \ge 1$ and real $T$ with
$T^{3/4} \le N \le T$, and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated, the sum $S_1$ of the three cyclic triple sums with one factor
$g'$ and two factors $g_0$ satisfies $|S_1| \le C T^{-10}$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 5.1)][guth2024largevalues]. -/
public theorem oneTailBound : OneTailBound := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := exists_bound_fourier_hFun_zero hε 16
  obtain ⟨A, hA0, hA⟩ := exists_bound_gramTail
  obtain ⟨A', hA'⟩ := norm_tsum_fourier_hFun_ne_zero_le 24
  have hA'0 := nonneg_of_tail_bound hA'
  refine ⟨24 * (A + 1) ^ 2 * (C + A'), fun N T T₀ W hN hNT hTN hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hcard := card_le_two_mul hT1 hε hW hsep
  set δ : ℝ := T ^ (-16 : ℝ) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hT0.le _
  set M : ℝ := N * (A + 1) with hM
  set e : ℝ := N * ((C + A') * δ) with he
  have hg₀ : ∀ s, ‖gramMain N s‖ ≤ M := fun s =>
    (norm_gramMain_le N s).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hg' : ∀ s, ‖gramTail N s‖ ≤ M := fun s =>
    (hA N hN s).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hfar : ∀ s, T ^ ε ≤ |s| → ‖gramMain N s‖ ≤ e := fun s hs => by
    rw [norm_gramMain]
    refine mul_le_mul_of_nonneg_left ((hC T s hT1 hs).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) hδ0
  -- The diagonal factor `g'(0)` is `O(N^{-23})`, and `N^{24} ≥ T^{18}`.
  have h0 : ‖gramTail N 0‖ ≤ e := by
    have hT18 : T ^ (18 : ℝ) ≤ (N : ℝ) ^ 24 := by
      calc T ^ (18 : ℝ) = (T ^ ((3 : ℝ) / 4)) ^ (24 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
            norm_num
        _ ≤ (N : ℝ) ^ 24 := pow_le_pow_left₀ (Real.rpow_nonneg hT0.le _) hTN _
    have h := hA' N hN 0
    rw [abs_zero, add_zero, one_pow, mul_one] at h
    have h' := le_mul_rpow_neg hT0
      ((mul_le_mul_of_nonneg_left hT18 (norm_nonneg _)).trans h)
    rw [norm_gramTail]
    refine mul_le_mul_of_nonneg_left (h'.trans ?_) (Nat.cast_nonneg _)
    calc A' * T ^ (-18 : ℝ) ≤ A' * δ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)) hA'0
      _ ≤ (C + A') * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
  -- Each term of each of the three cyclic triple sums is at most `M² e`.
  have hdiag : ∀ {t₁ t₂ t₃ : ℝ}, t₁ = t₂ ∧ t₂ = t₃ → t₁ - t₂ = 0 ∧ t₂ - t₃ = 0 ∧ t₃ - t₁ = 0 :=
    fun ⟨e₁, e₂⟩ => by
      subst e₁ e₂
      simp
  have h₁ : ‖tripleSum W (gramTail N) (gramMain N) (gramMain N)‖ ≤
      (W.card : ℝ) ^ 3 * (M ^ 2 * e) :=
    norm_sum_sum_sum_le fun t₁ h₁ t₂ h₂ t₃ h₃ => by
      refine norm_oneTail_term_le hg₀ hg' hfar h0 ?_
      by_cases hd : t₁ = t₂ ∧ t₂ = t₃
      · exact Or.inl (hdiag hd)
      · exact Or.inr (far_of_ne hsep h₁ h₂ h₃ (not_and_or.mp hd)).2.1
  have h₂ : ‖tripleSum W (gramMain N) (gramTail N) (gramMain N)‖ ≤
      (W.card : ℝ) ^ 3 * (M ^ 2 * e) :=
    norm_sum_sum_sum_le fun t₁ h₁ t₂ h₂ t₃ h₃ => by
      rw [show gramMain N (t₁ - t₂) * gramTail N (t₂ - t₃) * gramMain N (t₃ - t₁) =
        gramTail N (t₂ - t₃) * gramMain N (t₁ - t₂) * gramMain N (t₃ - t₁) by ring]
      refine norm_oneTail_term_le hg₀ hg' hfar h0 ?_
      by_cases hd : t₁ = t₂ ∧ t₂ = t₃
      · obtain ⟨d₁, d₂, d₃⟩ := hdiag hd
        exact Or.inl ⟨d₂, d₁, d₃⟩
      · exact Or.inr (far_of_ne hsep h₁ h₂ h₃ (not_and_or.mp hd)).2.2
  have h₃ : ‖tripleSum W (gramMain N) (gramMain N) (gramTail N)‖ ≤
      (W.card : ℝ) ^ 3 * (M ^ 2 * e) :=
    norm_sum_sum_sum_le fun t₁ h₁ t₂ h₂ t₃ h₃ => by
      rw [show gramMain N (t₁ - t₂) * gramMain N (t₂ - t₃) * gramTail N (t₃ - t₁) =
        gramTail N (t₃ - t₁) * gramMain N (t₁ - t₂) * gramMain N (t₂ - t₃) by ring]
      refine norm_oneTail_term_le hg₀ hg' hfar h0 ?_
      by_cases hd : t₁ = t₂ ∧ t₂ = t₃
      · obtain ⟨d₁, d₂, d₃⟩ := hdiag hd
        exact Or.inl ⟨d₃, d₁, d₂⟩
      · exact Or.inr (far_of_ne hsep h₁ h₂ h₃ (not_and_or.mp hd)).1
  have hbound : (W.card : ℝ) ^ 3 * (M ^ 2 * e) ≤ 8 * (A + 1) ^ 2 * (C + A') * T ^ (-10 : ℝ) := by
    calc (W.card : ℝ) ^ 3 * (M ^ 2 * e)
        ≤ (2 * T) ^ 3 * ((T * (A + 1)) ^ 2 * (T * ((C + A') * δ))) := by
          rw [hM, he]
          gcongr
      _ = 8 * (A + 1) ^ 2 * (C + A') * (T ^ 6 * T ^ (-16 : ℝ)) := by
          rw [hδ]
          ring
      _ = 8 * (A + 1) ^ 2 * (C + A') * T ^ (-10 : ℝ) := by
          rw [pow_six_mul_rpow hT0]
          norm_num
  rw [cubicPiece1]
  calc _ ≤ ‖tripleSum W (gramTail N) (gramMain N) (gramMain N)‖ +
        ‖tripleSum W (gramMain N) (gramTail N) (gramMain N)‖ +
        ‖tripleSum W (gramMain N) (gramMain N) (gramTail N)‖ := norm_add₃_le
    _ ≤ _ := by linarith

/-! ### The Fourier expansion of $S_3$ -/

/-- **Fourier expansion of $S_3$.** For natural $N \ge 1$ and every
finite set $W$ of reals, the terms
$I_m = N^3 \sum_{t_1, t_2, t_3 \in W} \hat h_{t_1 - t_2}(m_1 N)\, \hat h_{t_2 - t_3}(m_2 N)\,
\hat h_{t_3 - t_1}(m_3 N)$ with $m \in (\mathbb{Z} \setminus \{0\})^3$ are absolutely summable
and $S_3 = \sum_{m_1, m_2, m_3 \ne 0} I_m$, where
$S_3 = \sum_{t_1, t_2, t_3 \in W} g'(t_1 - t_2)\, g'(t_2 - t_3)\, g'(t_3 - t_1)$ and
$g'(t) = N \sum_{m \ne 0} \hat h_t(mN)$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 4.5)][guth2024largevalues]. -/
public theorem cubicTailExpansion : CubicTailExpansion := by
  intro N W hN
  -- The frequencies of one factor, and the terms of the expansion.
  set φ : ℝ → {m : ℤ // m ≠ 0} → ℂ := fun x m => 𝓕 (hFun x) ((m : ℤ) * N) with hφ_def
  have hφ : ∀ x, Summable fun m => ‖φ x m‖ := fun x =>
    summable_norm_iff.mpr
      ((summable_fourier_hFun_real (X := N) (by exact_mod_cast hN) x).subtype _)
  set P : ℝ × ℝ × ℝ → {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} → ℂ :=
    fun t m => φ (t.1 - t.2.1) m.1 * φ (t.2.1 - t.2.2) m.2.1 * φ (t.2.2 - t.1) m.2.2 with hP_def
  have hP : ∀ t, Summable fun m => ‖P t m‖ := fun t =>
    ((hφ (t.1 - t.2.1)).mul_norm ((hφ (t.2.1 - t.2.2)).mul_norm (hφ (t.2.2 - t.1)))).congr
      fun m => by simp only [hP_def, mul_assoc]
  have hprod : ∀ t : ℝ × ℝ × ℝ, gramTail N (t.1 - t.2.1) * gramTail N (t.2.1 - t.2.2) *
      gramTail N (t.2.2 - t.1) = (N : ℂ) ^ 3 * ∑' m, P t m := by
    intro t
    simp only [gramTail]
    rw [show ∀ a b c : ℂ, (N * a) * (N * b) * (N * c) = (N : ℂ) ^ 3 * (a * (b * c)) by
      intros; ring]
    rw [tsum_mul_tsum_of_summable_norm (hφ _) (hφ _),
      tsum_mul_tsum_of_summable_norm (hφ _) ((hφ _).mul_norm (hφ _))]
    simp only [hP_def, mul_assoc]
  have hI : ∀ m : {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0},
      cubicFourierTerm N W m.1 m.2.1 m.2.2 = (N : ℂ) ^ 3 * ∑ t ∈ W ×ˢ W ×ˢ W, P t m := by
    intro m
    simp only [cubicFourierTerm, Finset.sum_product, hP_def, hφ_def]
  have hS : cubicPiece3 N W = (N : ℂ) ^ 3 * ∑ t ∈ W ×ˢ W ×ˢ W, ∑' m, P t m := by
    rw [Finset.mul_sum]
    simp only [cubicPiece3, tripleSum, Finset.sum_product]
    exact Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
      Finset.sum_congr rfl fun t₃ _ => hprod (t₁, t₂, t₃)
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_sum (s := W ×ˢ W ×ˢ W) fun t _ => hP t).mul_left ((N : ℝ) ^ 3))
    rw [hI, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  · rw [hS, ← (Summable.tsum_finsetSum fun t _ => (hP t).of_norm), ← tsum_mul_left]
    exact tsum_congr fun m => (hI m).symm

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
