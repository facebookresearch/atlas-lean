/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Weight

/-!
# Assembly of the Montgomery–Halász–Huxley large values estimate

This file proves the Montgomery–Halász–Huxley estimate
$|W| \ll_\varepsilon T^{\varepsilon}(N^2 V^{-2} + T N^4 V^{-6})$ for $1$-separated sets
$W \subseteq [0, T]$ on which a Dirichlet polynomial with $1$-bounded coefficients of length $N$
is at least $V$, from the Halász–Montgomery inequality and the bound
$|\sum_n w(n/X) n^{i\tau}| \ll_j |\tau|^{1/2} + X |\tau|^{-j}$ for smoothly weighted exponential
sums, following Huxley's subdivision argument
([Huxley, *On the difference between consecutive primes*][huxley1972difference]
(not read; unverified)). The polynomial is split into the parts with $N \le n \le 3N/2$ and
$3N/2 < n \le 2N$, on each of which a dilate of the smooth weight equals $1$; the interval
$[0, T]$ is cut into pieces of length $T_1 = (V^2/(64 C N))^2$, and on each piece the
Halász–Montgomery inequality gives $\ll T^{\varepsilon} N^2 V^{-2}$ points.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (§1, (1.1))][guth2024largevalues], who attribute the estimate to Montgomery, Halász and Huxley
* [Huxley, *On the difference between consecutive primes*][huxley1972difference]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex

/-! ### One piece of the polynomial -/

/-- **Trivial bound for a Dirichlet polynomial.** If every `n ∈ S` is positive and `‖c n‖ ≤ 1` for
every `n ∈ S`, then for real `t` the sum `∑ n ∈ S, c n * n ^ (I * t)` has norm at most the number
of its terms. -/
private lemma norm_sum_mul_cpow_le_card {S : Finset ℕ} {c : ℕ → ℂ} (hS : ∀ n ∈ S, 0 < n)
    (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) (t : ℝ) : ‖∑ n ∈ S, c n * (n : ℂ) ^ (I * t)‖ ≤ S.card := by
  refine (norm_sum_le_of_le S (n := fun _ => (1 : ℝ)) fun n hn => ?_).trans_eq (by simp)
  rw [norm_mul, norm_natCast_cpow_of_pos (hS n hn)]
  simpa using hc n hn

private lemma norm_weightedExpSum_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    ‖weightedExpSum X τ‖ ≤ X + 1 := by
  unfold weightedExpSum
  refine (norm_sum_mul_cpow_le_card
    (fun n hn => (Nat.ceil_pos.mpr (by linarith)).trans_le (Finset.mem_Icc.mp hn).1)
    (fun n _ => ?_) τ).trans ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _)]
    exact weight_le_one _
  rw [Nat.card_Icc]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  rcases le_or_gt ⌈X⌉₊ (⌊2 * X⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    push_cast
    linarith

private lemma piece_card_le (hHM : HalaszMontgomeryInequality) {C : ℝ} (hC : 1 ≤ C) {j : ℕ}
    (hCexp : ∀ X τ : ℝ, 1 ≤ X → 1 ≤ |τ| →
      ‖weightedExpSum X τ‖ ≤ C * (|τ| ^ ((1 : ℝ) / 2) + X * |τ| ^ (-(j : ℝ))))
    {ε : ℝ} (hε : 0 < ε) (hεj : 1 ≤ ε * j) {N : ℕ} {X T V : ℝ} {S : Finset ℕ} (b : ℕ → ℂ)
    {W : Finset ℝ} (hNT : (N : ℝ) ≤ T) (hX1 : 1 ≤ X) (hX2 : X ≤ 2 * N)
    (hSX : ∀ n ∈ S, 6 / 5 * X ≤ n ∧ n ≤ 9 / 5 * X)
    (hb : ∑ n ∈ S, ‖b n‖ ^ 2 ≤ 2 * N)
    (hW : ∀ t ∈ W, t ∈ Set.Icc 0 T) (hsep : Separated W 1) (hV0 : 0 < V)
    (hV : 128 * C * N < V ^ 2)
    (hlarge : ∀ t ∈ W, V ≤ ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * t)‖) :
    (W.card : ℝ) ≤ 20 * T ^ ε * (4096 * C ^ 2 * T * (N : ℝ) ^ 4 / V ^ 6 + (N : ℝ) ^ 2 / V ^ 2) := by
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) / 2 ≤ N := by linarith
    have hN0 : N ≠ 0 := by rintro rfl; norm_num at this
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hC0 : 0 < C := by linarith
  have hX0 : 0 < X := by linarith
  have hS : S ⊆ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ := fun n hn => Finset.mem_Icc.mpr
    ⟨Nat.ceil_le.mpr (by linarith [(hSX n hn).1]), Nat.le_floor (by linarith [(hSX n hn).2])⟩
  have hφ : ∀ n ∈ S, 1 ≤ weight ((n : ℝ) / X) := fun n hn =>
    (weight_eq_one ⟨(le_div_iff₀ hX0).mpr (hSX n hn).1, (div_le_iff₀ hX0).mpr (hSX n hn).2⟩).ge
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  set T₁ : ℝ := (V ^ 2 / (64 * C * N)) ^ 2 with hT₁
  have hq0 : 0 < V ^ 2 / (64 * C * N) := by positivity
  have hT₁0 : 0 < T₁ := by positivity
  have hsqrt : T₁ ^ ((1 : ℝ) / 2) = V ^ 2 / (64 * C * N) := by
    rw [hT₁, ← Real.sqrt_eq_rpow, Real.sqrt_sq hq0.le]
  -- Classes of points by the piece of length $T_1$ containing them.
  set f : ℝ → ℕ := fun t => ⌊t / T₁⌋₊ with hf
  have hmaps : Set.MapsTo f ↑W ↑(Finset.range (⌊T / T₁⌋₊ + 1)) := by
    intro t ht
    have := hW t ht
    simp only [Finset.coe_range, Set.mem_Iio, hf]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right this.2 hT₁0.le))
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  -- Each class is small.
  have hclass : ∀ k : ℕ,
      ((W.filter fun t => f t = k).card : ℝ) ≤ 20 * T ^ ε * (N : ℝ) ^ 2 / V ^ 2 := by
    intro k
    set Wk := W.filter fun t => f t = k with hWk
    have hWkW : Wk ⊆ W := Finset.filter_subset _ _
    have hclose : ∀ t ∈ Wk, ∀ t' ∈ Wk, |t' - t| ≤ T₁ := by
      have hmem : ∀ s ∈ Wk, k * T₁ ≤ s ∧ s < (k + 1) * T₁ := fun s hs => by
        obtain ⟨hsW, hsk⟩ := Finset.mem_filter.mp hs
        rwa [hf, Nat.floor_eq_iff (div_nonneg (hW s hsW).1 hT₁0.le), le_div_iff₀ hT₁0,
          div_lt_iff₀ hT₁0] at hsk
      intro t ht t' ht'
      rw [abs_le]
      constructor <;> linarith [hmem t ht, hmem t' ht']
    -- The kernel bound for the Halász–Montgomery inequality.
    set K₀ : ℝ := 9 * N * T ^ ε + Wk.card * (C * (T₁ ^ ((1 : ℝ) / 2) + 2)) with hK₀
    have hker : ∀ t ∈ Wk, ∑ t' ∈ Wk,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          ((weight ((n : ℝ) / X) : ℝ) : ℂ) * (n : ℂ) ^ (I * (t' - t))‖
          ≤ K₀ := by
      intro t ht
      have hrw : ∀ t' : ℝ, ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          ((weight ((n : ℝ) / X) : ℝ) : ℂ) * (n : ℂ) ^ (I * (t' - t)) =
          weightedExpSum X (t' - t) := fun t' => by
        unfold weightedExpSum
        push_cast
        rfl
      simp only [hrw]
      rw [← Finset.sum_filter_add_sum_filter_not Wk (fun t' => |t' - t| < T ^ ε)]
      have hnear : ∑ t' ∈ Wk with |t' - t| < T ^ ε, ‖weightedExpSum X (t' - t)‖ ≤
          9 * N * T ^ ε := by
        have hcnt : ((Wk.filter fun t' => |t' - t| < T ^ ε).card : ℝ) ≤ 3 * T ^ ε := by
          have := card_le_add_one_of_separated (W := Wk.filter fun t' => |t' - t| < T ^ ε)
            (a := t - T ^ ε) (L := 2 * T ^ ε) (by positivity)
            (fun u hu => by
              have := (Finset.mem_filter.mp hu).2
              rw [abs_lt] at this
              exact ⟨by linarith, by linarith⟩)
            (fun u hu v hv huv => hsep u (hWkW (Finset.mem_filter.mp hu).1) v
              (hWkW (Finset.mem_filter.mp hv).1) huv)
          linarith
        refine (Finset.sum_le_card_nsmul _ _ (3 * (N : ℝ)) fun t' _ =>
          (norm_weightedExpSum_le hX1 _).trans (by linarith)).trans ?_
        rw [nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right hcnt (by positivity : (0 : ℝ) ≤ 3 * N)]
      have hfar : ∑ t' ∈ Wk with ¬|t' - t| < T ^ ε, ‖weightedExpSum X (t' - t)‖ ≤
          Wk.card * (C * (T₁ ^ ((1 : ℝ) / 2) + 2)) := by
        have hterm : ∀ t' ∈ Wk.filter (fun t' => ¬|t' - t| < T ^ ε),
            ‖weightedExpSum X (t' - t)‖ ≤ C * (T₁ ^ ((1 : ℝ) / 2) + 2) := by
          intro t' ht'
          obtain ⟨ht'W, hfar'⟩ := Finset.mem_filter.mp ht'
          push Not at hfar'
          have hτ1 : 1 ≤ |t' - t| := hTε.trans hfar'
          have hτ0 : 0 < |t' - t| := by linarith
          refine (hCexp X (t' - t) hX1 hτ1).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
          have e1 : |t' - t| ^ ((1 : ℝ) / 2) ≤ T₁ ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hτ0.le (hclose t ht t' ht'W) (by norm_num)
          have e2 : |t' - t| ^ (-(j : ℝ)) ≤ T ^ (-(1 : ℝ)) := by
            calc |t' - t| ^ (-(j : ℝ)) ≤ (T ^ ε) ^ (-(j : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hfar' (by
                    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                    linarith)
              _ = T ^ (-(ε * j)) := by rw [← Real.rpow_mul hT0.le]; ring_nf
              _ ≤ T ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          have e3 : X * T ^ (-(1 : ℝ)) ≤ 2 := by
            rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hT0]
            linarith
          have e4 : X * |t' - t| ^ (-(j : ℝ)) ≤ 2 :=
            (mul_le_mul_of_nonneg_left e2 (by linarith)).trans e3
          linarith
        refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        gcongr
        exact Finset.filter_subset _ Wk
      rw [hK₀]
      linarith
    have hK0 : 0 ≤ K₀ := by positivity
    have hpos' : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 < n := by
      intro n hn
      have h1 : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact h1.trans_le (Finset.mem_Icc.mp hn).1
    have hHMk := hHM S (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) b (fun n => weight ((n : ℝ) / X)) Wk K₀ hS
      hpos' hφ (fun n _ => weight_nonneg _) hK0 hker
    -- Lower bound from the large values.
    have hlow : (Wk.card : ℝ) * V ^ 2 ≤ ∑ t ∈ Wk, ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * t)‖ ^ 2 := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun t ht =>
        pow_le_pow_left₀ hV0.le (hlarge t (hWkW ht)) 2
    have hmain : (Wk.card : ℝ) * V ^ 2 ≤ K₀ * (2 * N) :=
      hlow.trans (hHMk.trans (mul_le_mul_of_nonneg_left hb hK0))
    have hsmall : 2 * N * (C * (T₁ ^ ((1 : ℝ) / 2) + 2)) ≤ V ^ 2 / 16 := by
      rw [hsqrt]
      have hNpos : (0 : ℝ) < N := by linarith
      have e : 2 * N * (C * (V ^ 2 / (64 * C * N) + 2)) = V ^ 2 / 32 + 4 * C * N := by
        field_simp
        ring
      rw [e]
      linarith
    have hfin : (Wk.card : ℝ) * V ^ 2 * (15 / 16) ≤ 18 * (N : ℝ) ^ 2 * T ^ ε := by
      have : K₀ * (2 * N) = 18 * (N : ℝ) ^ 2 * T ^ ε +
          Wk.card * (2 * N * (C * (T₁ ^ ((1 : ℝ) / 2) + 2))) := by rw [hK₀]; ring
      rw [this] at hmain
      have := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg Wk.card)
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- Summing over the classes.
  have hnum : ((⌊T / T₁⌋₊ + 1 : ℕ) : ℝ) ≤ 4096 * C ^ 2 * (N : ℝ) ^ 2 * T / V ^ 4 + 1 := by
    push_cast
    have h1 : (⌊T / T₁⌋₊ : ℝ) ≤ T / T₁ := Nat.floor_le (by positivity)
    have h2 : T / T₁ = 4096 * C ^ 2 * (N : ℝ) ^ 2 * T / V ^ 4 := by
      rw [hT₁]
      have hNpos : (0 : ℝ) < N := by linarith
      field_simp
      ring
    linarith
  calc (W.card : ℝ) ≤ ((⌊T / T₁⌋₊ + 1 : ℕ) : ℝ) * (20 * T ^ ε * (N : ℝ) ^ 2 / V ^ 2) := by
        rw [hcard, Nat.cast_sum]
        refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hclass k).trans_eq ?_
        rw [Finset.card_range, nsmul_eq_mul]
    _ ≤ (4096 * C ^ 2 * (N : ℝ) ^ 2 * T / V ^ 4 + 1) * (20 * T ^ ε * (N : ℝ) ^ 2 / V ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 20 * T ^ ε * (4096 * C ^ 2 * T * (N : ℝ) ^ 4 / V ^ 6 + (N : ℝ) ^ 2 / V ^ 2) := by
        field_simp

/-! ### The Montgomery–Halász–Huxley estimate -/

private lemma norm_dirichlet_le {N : ℕ} (hN : 1 ≤ N) {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖ ≤ N + 1 := by
  refine (norm_sum_mul_cpow_le_card (fun n hn => hN.trans (Finset.mem_Icc.mp hn).1)
    (fun n _ => hb n) t).trans_eq ?_
  rw [Nat.card_Icc, show 2 * N + 1 - N = N + 1 by omega, Nat.cast_succ]

private lemma sum_norm_sq_le_of_subset {N : ℕ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc N (2 * N)) (hN : 1 ≤ N) : ∑ n ∈ S, ‖b n‖ ^ 2 ≤ 2 * N := by
  have hsum := Finset.sum_le_card_nsmul S (fun n => ‖b n‖ ^ 2) 1
    fun n _ => pow_le_one₀ (norm_nonneg _) (hb n)
  have hcard : S.card ≤ 2 * N := by
    have := Finset.card_le_card hS
    rw [Nat.card_Icc] at this
    omega
  rw [nsmul_eq_mul, mul_one] at hsum
  exact hsum.trans (by exact_mod_cast hcard)

/-- **Assembly of the Montgomery–Halász–Huxley estimate.** The large values estimate
$|W| \ll_\varepsilon T^{\varepsilon}(N^2 V^{-2} + T N^4 V^{-6})$ follows from the
Halász–Montgomery inequality and the bound for smoothly weighted exponential sums, by Huxley's
subdivision of $[0, T]$ into intervals of length about $V^4 N^{-2}$. -/
public theorem huxleyBound_of_halaszMontgomery (hHM : HalaszMontgomeryInequality)
    (hE : WeightedExpSumBound) : HuxleyBound := by
  intro ε hε
  set j : ℕ := ⌈1 / ε⌉₊ with hj
  obtain ⟨C₀, hC₀⟩ := hE j
  set C : ℝ := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  have hCexp : ∀ X τ : ℝ, 1 ≤ X → 1 ≤ |τ| →
      ‖weightedExpSum X τ‖ ≤ C * (|τ| ^ ((1 : ℝ) / 2) + X * |τ| ^ (-(j : ℝ))) := by
    intro X τ hX hτ
    refine (hC₀ X τ hX hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    have : 0 ≤ |τ| := abs_nonneg τ
    positivity
  have hεj : 1 ≤ ε * j := by
    have := Nat.le_ceil (1 / ε)
    rw [← hj] at this
    have h1 : ε * (1 / ε) = 1 := by field_simp
    nlinarith
  set Cf : ℝ := 2 * (512 * C) ^ 3 + 40 * 262144 * C ^ 2 + 160 with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf, fun N b V T W hN hNT hV hb hW hsep hlarge => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  have hz2 : V ^ (-2 : ℤ) = 1 / V ^ 2 := by rw [zpow_neg, one_div]; norm_cast
  have hz6 : V ^ (-6 : ℤ) = 1 / V ^ 6 := by rw [zpow_neg, one_div]; norm_cast
  rw [hz2, hz6]
  have hrhs0 : 0 ≤ Cf * T ^ ε * ((N : ℝ) ^ 2 * (1 / V ^ 2) + T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by
    positivity
  have hA : 0 ≤ (N : ℝ) ^ 2 * (1 / V ^ 2) := by positivity
  have hB : 0 ≤ T * (N : ℝ) ^ 4 * (1 / V ^ 6) := by positivity
  rcases W.eq_empty_or_nonempty with hWe | ⟨t₀, ht₀⟩
  · rw [hWe, Finset.card_empty, Nat.cast_zero]
    exact hrhs0
  by_cases hVsmall : V ^ 2 ≤ 512 * C * N
  · -- Small $V$: the trivial bound $|W| \le T + 1$.
    have hpack := card_le_add_one_of_separated (a := 0) hT0.le
      (fun t ht => by rw [zero_add]; exact hW t ht) hsep
    have hV6 : V ^ 6 ≤ (512 * C * N) ^ 3 := by
      calc V ^ 6 = (V ^ 2) ^ 3 := by ring
        _ ≤ (512 * C * N) ^ 3 := pow_le_pow_left₀ (by positivity) hVsmall 3
    have hkey : T ≤ (512 * C) ^ 3 * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by
      have hV6pos : 0 < V ^ 6 := by positivity
      rw [mul_one_div, mul_div_assoc', le_div_iff₀ hV6pos]
      calc T * V ^ 6 ≤ T * (512 * C * N) ^ 3 := mul_le_mul_of_nonneg_left hV6 hT0.le
        _ = (512 * C) ^ 3 * (T * (N : ℝ) ^ 3) := by ring
        _ ≤ (512 * C) ^ 3 * (T * (N : ℝ) ^ 4) := by
            have h34 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h34 hT0.le) (by positivity)
    calc (W.card : ℝ) ≤ T + 1 := hpack
      _ ≤ 2 * T := by linarith
      _ ≤ 2 * (512 * C) ^ 3 * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by linarith
      _ ≤ Cf * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by
          have h1 : 0 ≤ 40 * 262144 * C ^ 2 := by positivity
          have h2 : 2 * (512 * C) ^ 3 ≤ Cf := by rw [hCf]; linarith
          exact mul_le_mul_of_nonneg_right h2 hB
      _ ≤ Cf * T ^ ε * ((N : ℝ) ^ 2 * (1 / V ^ 2) + T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by
          calc Cf * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) ≤
                Cf * T ^ ε * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by
                rw [mul_assoc Cf]
                exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB hTε) hCf0
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  push Not at hVsmall
  -- Large $V$: split the polynomial into two pieces.
  have hVle : V ≤ 2 * N := (hlarge t₀ ht₀).trans ((norm_dirichlet_le hN hb t₀).trans (by linarith))
  have hN2 : (2 : ℝ) ≤ N := by nlinarith
  set S₁ := (Finset.Icc N (2 * N)).filter (fun n => 2 * n ≤ 3 * N) with hS₁
  set S₂ := (Finset.Icc N (2 * N)).filter (fun n => ¬ 2 * n ≤ 3 * N) with hS₂
  have hsplit : ∀ t : ℝ, ∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t) =
      ∑ n ∈ S₁, b n * (n : ℂ) ^ (I * t) + ∑ n ∈ S₂, b n * (n : ℂ) ^ (I * t) := fun t =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set W₁ := W.filter (fun t : ℝ => V / 2 ≤ ‖∑ n ∈ S₁, b n * (n : ℂ) ^ (I * t)‖) with hW₁
  set W₂ := W.filter (fun t : ℝ => V / 2 ≤ ‖∑ n ∈ S₂, b n * (n : ℂ) ^ (I * t)‖) with hW₂
  have hcover : W ⊆ W₁ ∪ W₂ := by
    intro t ht
    have h := hlarge t ht
    rw [hsplit t] at h
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    have h1 := hcon.1 ht
    have h2 := hcon.2 ht
    have := norm_add_le (∑ n ∈ S₁, b n * (n : ℂ) ^ (I * t)) (∑ n ∈ S₂, b n * (n : ℂ) ^ (I * t))
    linarith
  have hVpos : 0 < V := by linarith
  have hpiece : ∀ (S : Finset ℕ) (X : ℝ), S ⊆ Finset.Icc N (2 * N) → 1 ≤ X → X ≤ 2 * N →
      (∀ n ∈ S, 6 / 5 * X ≤ n ∧ n ≤ 9 / 5 * X) →
      ((W.filter fun t : ℝ => V / 2 ≤ ‖∑ n ∈ S, b n * (n : ℂ) ^ (I * t)‖).card : ℝ) ≤
        20 * T ^ ε * (262144 * C ^ 2 * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) +
          4 * ((N : ℝ) ^ 2 * (1 / V ^ 2))) := by
    intro S X hS hX1 hX2 hSX
    refine (piece_card_le hHM hC1 hCexp hε hεj b hNT hX1 hX2 hSX (sum_norm_sq_le_of_subset hb hS hN)
      (fun t ht => hW t (Finset.mem_filter.mp ht).1)
      (fun u hu v hv => hsep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
      (half_pos hVpos) (by nlinarith) fun t ht => (Finset.mem_filter.mp ht).2).trans_eq ?_
    field_simp
    ring
  have h₁ := hpiece S₁ (5 * N / 6) (Finset.filter_subset _ _) (by linarith) (by linarith)
    fun n hn => by
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have hlo : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn1).1
      have hhi : 2 * (n : ℝ) ≤ 3 * N := by exact_mod_cast hn2
      constructor <;> linarith
  have h₂ := hpiece S₂ (5 * N / 4) (Finset.filter_subset _ _) (by linarith) (by linarith)
    fun n hn => by
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      have hlo : 3 * (N : ℝ) < 2 * n := by exact_mod_cast not_le.mp hn2
      have hhi : (n : ℝ) ≤ 2 * N := by exact_mod_cast (Finset.mem_Icc.mp hn1).2
      constructor <;> linarith
  have hcard : (W.card : ℝ) ≤ W₁.card + W₂.card := by
    have := (Finset.card_le_card hcover).trans (Finset.card_union_le W₁ W₂)
    exact_mod_cast this
  have hTεpos : 0 < T ^ ε := by positivity
  calc (W.card : ℝ) ≤ W₁.card + W₂.card := hcard
    _ ≤ 2 * (20 * T ^ ε * (262144 * C ^ 2 * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) +
          4 * ((N : ℝ) ^ 2 * (1 / V ^ 2)))) := by linarith
    _ = T ^ ε * ((40 * 262144 * C ^ 2) * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) +
          160 * ((N : ℝ) ^ 2 * (1 / V ^ 2))) := by ring
    _ ≤ T ^ ε * (Cf * (T * (N : ℝ) ^ 4 * (1 / V ^ 6)) + Cf * ((N : ℝ) ^ 2 * (1 / V ^ 2))) := by
        have h1 : 0 ≤ 2 * (512 * C) ^ 3 := by positivity
        have h2 : 0 ≤ 40 * 262144 * C ^ 2 := by positivity
        have h3 : 40 * 262144 * C ^ 2 ≤ Cf := by rw [hCf]; linarith
        have h4 : (160 : ℝ) ≤ Cf := by rw [hCf]; linarith
        refine mul_le_mul_of_nonneg_left ?_ hTεpos.le
        exact add_le_add (mul_le_mul_of_nonneg_right h3 hB) (mul_le_mul_of_nonneg_right h4 hA)
    _ = Cf * T ^ ε * ((N : ℝ) ^ 2 * (1 / V ^ 2) + T * (N : ℝ) ^ 4 * (1 / V ^ 6)) := by ring

/-! ### The Halász–Montgomery inequality -/

private lemma norm_kernel_neg (S' : Finset ℕ) (φ : ℕ → ℝ) (hpos : ∀ n ∈ S', (0 : ℝ) < n)
    (τ : ℝ) : ‖∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * ((-τ : ℝ) : ℂ))‖ =
      ‖∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * (τ : ℂ))‖ := by
  have h : ∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * ((-τ : ℝ) : ℂ)) =
      (starRingEnd ℂ) (∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * (τ : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hc := cpow_I_mul_conj_same (hpos n hn) 0 τ
    rw [show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl] at hc
    simp only [ofReal_zero, mul_zero, cpow_zero, one_mul, zero_sub] at hc
    rw [map_mul, conj_ofReal, hc]
    push_cast
    ring_nf
  rw [h, Complex.norm_conj]

/-- **Schur's test for a symmetric kernel.** Let `k` be a kernel that is nonnegative and symmetric.
If `∑ t' ∈ W, k t t' ≤ K` for every `t ∈ W`, then
`∑ t ∈ W, ∑ t' ∈ W, d t * d t' * k t t' ≤ K * ∑ t ∈ W, d t ^ 2` for every real function `d`. -/
private lemma sum_mul_mul_le_of_row_sum_le {W : Finset ℝ} {k : ℝ → ℝ → ℝ} {K : ℝ} (d : ℝ → ℝ)
    (hk0 : ∀ t t', 0 ≤ k t t') (hsymm : ∀ t t', k t t' = k t' t)
    (hrow : ∀ t ∈ W, ∑ t' ∈ W, k t t' ≤ K) :
    ∑ t ∈ W, ∑ t' ∈ W, d t * d t' * k t t' ≤ K * ∑ t ∈ W, d t ^ 2 := by
  have hamgm : ∑ t ∈ W, ∑ t' ∈ W, d t * d t' * k t t' ≤
      ∑ t ∈ W, ∑ t' ∈ W, (d t ^ 2 / 2 * k t t' + d t' ^ 2 / 2 * k t' t) := by
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    rw [hsymm t' t]
    nlinarith [two_mul_le_add_sq (d t) (d t'), hk0 t t']
  simp only [Finset.sum_add_distrib] at hamgm
  rw [Finset.sum_comm (f := fun t t' => d t' ^ 2 / 2 * k t' t)] at hamgm
  simp only [← Finset.mul_sum] at hamgm
  have hbound : ∑ t ∈ W, d t ^ 2 / 2 * ∑ t' ∈ W, k t t' ≤ ∑ t ∈ W, d t ^ 2 / 2 * K :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hrow t ht) (by positivity)
  rw [← Finset.sum_mul, ← Finset.sum_div] at hbound
  linarith

/-- **The Halász–Montgomery inequality.** Proof of the statement of the same name: duality,
the Cauchy–Schwarz inequality with the weight $\varphi$, and $|ab| \le (|a|^2 + |b|^2)/2$. -/
public theorem halaszMontgomeryInequality : HalaszMontgomeryInequality := by
  intro S S' b φ W K hSS hpos hφ1 hφ0 hK0 hker
  have hposR : ∀ n ∈ S', (0 : ℝ) < n := fun n hn => by exact_mod_cast hpos n hn
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, ∀ t, D t = ∑ n ∈ S, b n * (n : ℂ) ^ (I * t) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℂ, ∀ n, Y n = ∑ t ∈ W, (starRingEnd ℂ) (D t) * (n : ℂ) ^ (I * t) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ker, hKer⟩ : ∃ Ker : ℝ → ℂ, ∀ τ, Ker τ = ∑ n ∈ S', (φ n : ℂ) * (n : ℂ) ^ (I * τ) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hD]
  have hker' : ∀ t ∈ W, ∑ t' ∈ W, ‖Ker (t' - t)‖ ≤ K := by
    intro t ht
    simpa only [hKer, ofReal_sub] using hker t ht
  have hkerneg : ∀ τ, ‖Ker (-τ)‖ = ‖Ker τ‖ := fun τ => by
    rw [hKer, hKer]; exact norm_kernel_neg S' φ hposR τ
  set Q : ℝ := ∑ t ∈ W, ‖D t‖ ^ 2 with hQ
  set B : ℝ := ∑ n ∈ S, ‖b n‖ ^ 2 with hB
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Duality.
  have h1 : (Q : ℂ) = ∑ n ∈ S, b n * Y n := by
    rw [hQ]
    simp only [Complex.ofReal_sum, ofReal_norm_sq]
    calc ∑ t ∈ W, D t * (starRingEnd ℂ) (D t)
        = ∑ t ∈ W, ∑ n ∈ S, b n * ((n : ℂ) ^ (I * t) * (starRingEnd ℂ) (D t)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          nth_rewrite 1 [hD t]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ S, ∑ t ∈ W, b n * ((n : ℂ) ^ (I * t) * (starRingEnd ℂ) (D t)) := Finset.sum_comm
      _ = ∑ n ∈ S, b n * Y n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hY n, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
  -- Cauchy–Schwarz with the weight.
  have h2 : Q ^ 2 ≤ B * ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 := by
    have hle : Q ≤ ∑ n ∈ S, ‖b n‖ * ‖Y n‖ := by
      rw [← Real.norm_of_nonneg hQ0, ← Complex.norm_real, h1]
      exact norm_sum_le_of_le _ fun n _ => (norm_mul _ _).le
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖b n‖) (fun n => ‖Y n‖)
    have hYS : ∑ n ∈ S, ‖Y n‖ ^ 2 ≤ ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 := by
      calc ∑ n ∈ S, ‖Y n‖ ^ 2 ≤ ∑ n ∈ S, φ n * ‖Y n‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => le_mul_of_one_le_left (sq_nonneg _) (hφ1 n hn)
        _ ≤ ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hSS fun n hn _ =>
              mul_nonneg (hφ0 n hn) (sq_nonneg _)
    calc Q ^ 2 ≤ (∑ n ∈ S, ‖b n‖ * ‖Y n‖) ^ 2 := pow_le_pow_left₀ hQ0 hle 2
      _ ≤ B * ∑ n ∈ S, ‖Y n‖ ^ 2 := hCS
      _ ≤ B * ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 := mul_le_mul_of_nonneg_left hYS hB0
  -- The weighted sum of $|Y_n|^2$ through the kernel.
  have h3 : ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 ≤ K * Q := by
    have hexp : ((∑ n ∈ S', φ n * ‖Y n‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ W, ∑ t' ∈ W, (starRingEnd ℂ) (D t) * D t' * Ker (t - t') := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_norm_sq]
      calc ∑ n ∈ S', (φ n : ℂ) * (Y n * (starRingEnd ℂ) (Y n))
          = ∑ n ∈ S', ∑ t ∈ W, ∑ t' ∈ W, (starRingEnd ℂ) (D t) * D t' *
              ((φ n : ℂ) * ((n : ℂ) ^ (I * t) * (starRingEnd ℂ) ((n : ℂ) ^ (I * t')))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hY n, map_sum, Finset.sum_mul_sum]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
            rw [map_mul, Complex.conj_conj]
            ring
        _ = ∑ t ∈ W, ∑ t' ∈ W, ∑ n ∈ S', (starRingEnd ℂ) (D t) * D t' *
              ((φ n : ℂ) * ((n : ℂ) ^ (I * t) * (starRingEnd ℂ) ((n : ℂ) ^ (I * t')))) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
            rw [← Finset.mul_sum, hKer, ofReal_sub]
            congr 1
            refine Finset.sum_congr rfl fun n hn => ?_
            have hc := cpow_I_mul_conj_same (hposR n hn) t t'
            rw [show ((n : ℝ) : ℂ) = (n : ℂ) by push_cast; rfl] at hc
            rw [hc]
    have hre : ∑ n ∈ S', φ n * ‖Y n‖ ^ 2 ≤
        ∑ t ∈ W, ∑ t' ∈ W, ‖D t‖ * ‖D t'‖ * ‖Ker (t - t')‖ := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hexp]
      refine norm_sum_le_of_le _ fun t _ => norm_sum_le_of_le _ fun t' _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
    exact hre.trans (sum_mul_mul_le_of_row_sum_le (fun t => ‖D t‖) (fun _ _ => norm_nonneg _)
      (fun t t' => by rw [← hkerneg, neg_sub])
      fun t ht => by simpa only [← hkerneg (_ - t), neg_sub] using hker' t ht)
  -- Conclusion.
  rcases hQ0.eq_or_lt with hQz | hQpos
  · rw [← hQz]; positivity
  · have : Q ^ 2 ≤ Q * (K * B) := by
      calc Q ^ 2 ≤ B * (K * Q) := h2.trans (mul_le_mul_of_nonneg_left h3 hB0)
        _ = Q * (K * B) := by ring
    rw [sq] at this
    exact le_of_mul_le_mul_left this hQpos

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
