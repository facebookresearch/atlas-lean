/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens

/-!
# Parameters of Maynard's sieve

The bound `D₀(N) = max(h₀, 2, ⌊log log N⌋)` on the primes dividing `W`, the modulus
`W = ∏_{p ≤ D₀} p` of the `W`-trick and the logarithm `L(N) = (θ/2 - δ) log (N + 3)` of the sieve
range `R = e^L`, with the elementary growth facts the error terms use: `W ≪ (log N)^2` and powers
of `log log N` are `o(log N)`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 4 (the `W`-trick and Proposition 4.1, with
`R = N^{θ/2 - δ}`). Maynard takes `D₀ = log log log N` in (4.1); the choice of `D₀` and the
shift `N + 3` are made here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology


/-- `sieveD h₀ N = D₀(N) = max(h₀, 2, ⌊log log N⌋)`, the bound on the primes dividing the
`W`-trick modulus `W = ∏_{p ≤ D₀(N)} p`. The sieve level `R` is `sieveLevel`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Section 4, which takes `D₀ = log log log N` in (4.1); this choice of `D₀`
is made here. -/
noncomputable def sieveD (h₀ N : ℕ) : ℕ := max (max h₀ 2) ⌊Real.log (Real.log N)⌋₊

/-- `sieveL θ δ N = L(N) = (θ/2 - δ) log (N + 3)`, the logarithm of the sieve range `R = e^L`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Proposition 4.1, where `R = N^{θ/2 - δ}`; the shift `N + 3`, which keeps
`log (N + 3) ≥ 1`, is made here. -/
noncomputable def sieveL (θ δ : ℝ) (N : ℕ) : ℝ := (θ / 2 - δ) * Real.log (N + 3)

/-- **`D₀(N) ≥ 2`.**

Source: derived here. -/
theorem two_le_sieveD (h₀ N : ℕ) : 2 ≤ sieveD h₀ N := by unfold sieveD; omega

/-- **`D₀(N) ≥ h₀`.**

Source: derived here. -/
theorem le_sieveD (h₀ N : ℕ) : h₀ ≤ sieveD h₀ N := by unfold sieveD; omega

/-- **`D₀(N) → ∞`** as `N → ∞`.

Source: derived here. -/
theorem tendsto_sieveD (h₀ : ℕ) : Tendsto (sieveD h₀) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono (fun N => le_max_right _ _) (tendsto_nat_floor_atTop.comp h1)

/-- **`log (N + 3) ≥ 1`** for every natural number `N`.

Source: derived here, from `e < 3`. -/
theorem one_le_log_add_three (N : ℕ) : 1 ≤ Real.log ((N : ℝ) + 3) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- **`L(N) > 0`** for every natural number `N` when `θ/2 - δ > 0`.

Source: derived here. -/
theorem sieveL_pos {θ δ : ℝ} (h : 0 < θ / 2 - δ) (N : ℕ) : 0 < sieveL θ δ N :=
  mul_pos h (by linarith [one_le_log_add_three N])

/-- `D₀(N) ≤ max(h₀, 2) + log (log (N + 3))` -/
private theorem sieveD_le (h₀ N : ℕ) :
    (sieveD h₀ N : ℝ) ≤ max h₀ 2 + Real.log (Real.log ((N : ℝ) + 3)) := by
  unfold sieveD
  have hl : 0 ≤ Real.log (Real.log ((N : ℝ) + 3)) := Real.log_nonneg (one_le_log_add_three N)
  rcases le_total (max h₀ 2) ⌊Real.log (Real.log N)⌋₊ with hle | hle
  · rw [max_eq_right hle]
    have h1 : (⌊Real.log (Real.log N)⌋₊ : ℝ) ≤ Real.log (Real.log ((N : ℝ) + 3)) := by
      by_cases hx : 0 ≤ Real.log (Real.log N)
      · refine (Nat.floor_le hx).trans ?_
        rcases Nat.lt_or_ge N 2 with hN | hN
        · interval_cases N <;> simpa using hl
        have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
        exact Real.log_le_log hlogN (Real.log_le_log (by positivity) (by linarith))
      · push Not at hx
        rw [Nat.floor_eq_zero.mpr (by linarith)]
        simpa using hl
    have : (0 : ℝ) ≤ (max h₀ 2 : ℕ) := Nat.cast_nonneg _
    push_cast at this ⊢
    linarith
  · rw [max_eq_left hle]; push_cast; linarith

/-- `log (N + 3) → ∞` as `N → ∞`. -/
private theorem tendsto_log_add_three : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 3)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

/-- powers of `log ℓ` are `o(ℓ)` -/
private theorem tendsto_one_add_log_pow_div (a : ℕ) :
    Tendsto (fun N : ℕ => (1 + Real.log (Real.log ((N : ℝ) + 3))) ^ a /
      Real.log ((N : ℝ) + 3)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (1 + Real.log x) ^ a / x) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 a one_ne_zero).const_mul (2 ^ a)
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have := Real.log_nonneg hx
      positivity
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
      have hlx : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
      rw [one_mul, add_zero, mul_div_assoc', div_le_div_iff_of_pos_right hx0, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) a
  exact h.comp tendsto_log_add_three

/-- **`W = ∏_{p ≤ D₀(N)} p ≤ 4^{max(h₀, 2)} (log (N + 3))²`** for all natural numbers `h₀`
and `N`.

Source: derived here, from the bound `primorial n ≤ 4 ^ n`. Maynard (Section 4) notes
`W ≪ (log log N)²` for his choice `D₀ = log log log N`. -/
theorem primorial_sieveD_le (h₀ N : ℕ) :
    (primorial (sieveD h₀ N) : ℝ) ≤ 4 ^ max h₀ 2 * Real.log ((N : ℝ) + 3) ^ 2 := by
  have hℓ := one_le_log_add_three N
  have hP : (primorial (sieveD h₀ N) : ℝ) ≤ 4 ^ sieveD h₀ N := by
    exact_mod_cast primorial_le_four_pow _
  refine hP.trans ?_
  have hD := sieveD_le h₀ N
  have hll : 0 ≤ Real.log (Real.log ((N : ℝ) + 3)) := Real.log_nonneg hℓ
  calc (4 : ℝ) ^ sieveD h₀ N = (4 : ℝ) ^ ((sieveD h₀ N : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (4 : ℝ) ^ (((max h₀ 2 : ℕ) : ℝ) + Real.log (Real.log ((N : ℝ) + 3))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact hD
    _ = 4 ^ max h₀ 2 * (4 : ℝ) ^ (Real.log (Real.log ((N : ℝ) + 3))) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ 4 ^ max h₀ 2 * Real.log ((N : ℝ) + 3) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (4 : ℝ) ^ (Real.log (Real.log ((N : ℝ) + 3))) =
            Real.log ((N : ℝ) + 3) ^ Real.log 4 := by
          rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith), mul_comm]
        rw [this, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hℓ ?_
        have : Real.log 4 < 2 := by
          have := Real.log_two_lt_d9
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        push_cast; linarith

/-- `1 + log (1 + log (W + 1)) ≪ 1 + log log (N + 3)` for `W = primorial D₀(N)`. -/
private theorem one_add_log_one_add_log_primorial_le (h₀ N : ℕ) :
    1 + Real.log (1 + Real.log ((primorial (sieveD h₀ N) : ℕ) + 1)) ≤
      (2 + Real.log (4 ^ max h₀ 2 + 1)) * (1 + Real.log (Real.log ((N : ℝ) + 3))) := by
  set ℓ := Real.log ((N : ℝ) + 3) with hℓdef
  have hℓ : 1 ≤ ℓ := one_le_log_add_three N
  have hll : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  set W : ℝ := ((primorial (sieveD h₀ N) : ℕ) : ℝ) with hWdef
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hW : W ≤ 4 ^ max h₀ 2 * ℓ ^ 2 := primorial_sieveD_le h₀ N
  have h4 : (0 : ℝ) < 4 ^ max h₀ 2 + 1 := by positivity
  have hW1 : W + 1 ≤ (4 ^ max h₀ 2 + 1) * ℓ ^ 2 := by nlinarith
  have hlogW : Real.log (W + 1) ≤ Real.log (4 ^ max h₀ 2 + 1) + 2 * Real.log ℓ := by
    calc Real.log (W + 1) ≤ Real.log ((4 ^ max h₀ 2 + 1) * ℓ ^ 2) :=
          Real.log_le_log (by linarith) hW1
      _ = Real.log (4 ^ max h₀ 2 + 1) + 2 * Real.log ℓ := by
          rw [Real.log_mul h4.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (W + 1) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + Real.log (W + 1)) ≤ Real.log (W + 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (W + 1) by linarith)
    linarith
  have hc0 : 0 ≤ Real.log (4 ^ max h₀ 2 + 1) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ max h₀ 2 := one_le_pow₀ (by norm_num)
    linarith)
  nlinarith

/-- **Power savings beat logarithms:** `(log (N + 3))^a (N + 3)^β / N → 0` as `N → ∞`, for
every `a : ℕ` and real `β < 1`.

Source: derived here. -/
theorem tendsto_log_pow_mul_rpow_div (a : ℕ) {β : ℝ} (hβ : β < 1) :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 3) ^ a * ((N : ℝ) + 3) ^ β / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ (a : ℝ) / x ^ (1 - β)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (a : ℝ) (sub_pos.mpr hβ)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + 3)) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ => ((N : ℝ) + 3) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + 3 * (1 / (N : ℝ))) atTop (𝓝 (1 + 3 * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul 3)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have := (h1.comp h2).mul h3
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hx : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.rpow_sub hx, Real.rpow_one]
  field_simp

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## Growth of the `W`-trick modulus

For `W = ∏_{p ≤ D₀(N)} p` and `L = (θ/2 - δ) log (N + 3)`, the quantity
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L)` tends to `0` for every
`a`; this is the smallness of the error terms in Maynard's one-dimensional sums relative to the
main term `(φ(W)/W) log R`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 6 (the error terms of the applications of Lemma 6.1).
The ratio estimate, for the choice `D₀ = max(h₀, 2, ⌊log log N⌋)` made here, is derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology

private theorem one_add_log_one_add_mul_le {c₀ ℓ : ℝ} (hc : 0 < c₀) (hℓ : 1 ≤ ℓ) :
    1 + Real.log (1 + c₀ * ℓ) ≤ (1 + Real.log (1 + c₀)) * (1 + Real.log ℓ) := by
  have h1 : 1 + c₀ * ℓ ≤ (1 + c₀) * ℓ := by
    have : (1 + c₀) * ℓ = ℓ + c₀ * ℓ := by ring
    linarith
  have h2 : Real.log (1 + c₀ * ℓ) ≤ Real.log (1 + c₀) + Real.log ℓ := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) h1
  have h3 : 0 ≤ Real.log (1 + c₀) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have h5 : 0 ≤ Real.log (1 + c₀) * Real.log ℓ := mul_nonneg h3 h4
  have h6 : (1 + Real.log (1 + c₀)) * (1 + Real.log ℓ) =
      1 + Real.log ℓ + Real.log (1 + c₀) + Real.log (1 + c₀) * Real.log ℓ := by ring
  rw [h6]; linarith

private theorem key_bound {r S G K K' lam ℓ c₀ : ℝ} (a : ℕ) (hr0 : 0 ≤ r)
    (hr : r ≤ Real.exp 200 * (K * lam) ^ 98) (hS0 : 0 ≤ S) (hS : S ≤ 20 * (K * lam))
    (hG0 : 0 ≤ G) (hG : G ≤ K' * lam) (hK : 1 ≤ K) (hlam : 1 ≤ lam) (hℓ : 0 < ℓ)
    (hc : 0 < c₀) :
    r * (1 + S) * G ^ a / (c₀ * ℓ / r) ≤
      Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ * (lam ^ (197 + a) / ℓ) := by
  rcases eq_or_lt_of_le hr0 with hr' | hr'
  · rw [← hr']; simp only [zero_mul, zero_div]
    have : 0 ≤ K' := by
      have := hG0.trans hG
      exact nonneg_of_mul_nonneg_left this (by linarith) |> fun h => by nlinarith
    positivity
  have hK0 : 0 ≤ K * lam := by positivity
  have hK'0 : 0 ≤ K' * lam := hG0.trans hG
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  calc r * (1 + S) * G ^ a * r = r ^ 2 * (1 + S) * G ^ a := by ring
    _ ≤ (Real.exp 200 * (K * lam) ^ 98) ^ 2 * (1 + 20 * (K * lam)) * (K' * lam) ^ a := by
        gcongr
    _ ≤ (Real.exp 200 * (K * lam) ^ 98) ^ 2 * ((1 + 20 * K) * lam) * (K' * lam) ^ a := by
        gcongr
        have : 1 + 20 * (K * lam) ≤ lam + 20 * K * lam := by nlinarith
        linarith [show (1 + 20 * K) * lam = lam + 20 * K * lam by ring]
    _ = Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ * (lam ^ (197 + a) / ℓ) *
          (c₀ * ℓ) := by
        have hℓ0 : ℓ ≠ 0 := hℓ.ne'
        have hc0 : c₀ ≠ 0 := hc.ne'
        rw [show Real.exp 400 = Real.exp 200 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        field_simp
        ring

/-- **The error-to-main ratio of Maynard's one-dimensional sums tends to zero.** For
`W = ∏_{p ≤ D₀(N)} p`, `L = (θ/2 - δ) log (N + 3)` with `θ/2 - δ > 0`, and every `a : ℕ`,
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L) → 0` as `N → ∞`.

Source: derived here. It shows that error terms of this size, as in the applications of Lemma 6.1
in J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413 (arXiv:1311.4600v3),
Section 6, are negligible against the main term `(φ(W)/W) log R`. -/
theorem tendsto_sieve_error_ratio (h₀ : ℕ) {θ δ : ℝ} (hθδ : 0 < θ / 2 - δ) (a : ℕ) :
    Tendsto (fun N : ℕ =>
      ((primorial (sieveD h₀ N) : ℝ) / (primorial (sieveD h₀ N)).totient) *
        (1 + ∑ p ∈ (primorial (sieveD h₀ N)).primeFactors, Real.log p / p) *
          (1 + Real.log (1 + sieveL θ δ N)) ^ a /
        (((primorial (sieveD h₀ N)).totient : ℝ) / primorial (sieveD h₀ N) * sieveL θ δ N))
      atTop (𝓝 0) := by
  set c₀ := θ / 2 - δ with hc₀
  set K : ℝ := 2 + Real.log (4 ^ max h₀ 2 + 1) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ Real.log (4 ^ max h₀ 2 + 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 4 ^ max h₀ 2 := one_le_pow₀ (by norm_num)
      linarith)
    rw [hK]; linarith
  set K' : ℝ := 1 + Real.log (1 + c₀) with hK'
  have hK'1 : 1 ≤ K' := by
    have : 0 ≤ Real.log (1 + c₀) := Real.log_nonneg (by linarith)
    rw [hK']; linarith
  set C : ℝ := Real.exp 400 * K ^ 196 * (1 + 20 * K) * K' ^ a / c₀ with hC
  have hlim := (tendsto_one_add_log_pow_div (197 + a)).const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_) hlim
  · set W := primorial (sieveD h₀ N)
    have hW : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (primorial_pos _).ne'
    have hL := sieveL_pos hθδ N
    have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
    have hS : 0 ≤ ∑ p ∈ W.primeFactors, Real.log p / p :=
      Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hlog : 0 ≤ 1 + Real.log (1 + sieveL θ δ N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + sieveL θ δ N by linarith); linarith
    positivity
  · have hX := one_add_log_one_add_log_primorial_le h₀ N
    have hW : 1 ≤ primorial (sieveD h₀ N) :=
      Nat.one_le_iff_ne_zero.mpr (primorial_pos _).ne'
    have hℓ := one_le_log_add_three N
    have hL : sieveL θ δ N = c₀ * Real.log ((N : ℝ) + 3) := rfl
    rw [hL]
    generalize primorial (sieveD h₀ N) = W at hX hW ⊢
    generalize Real.log ((N : ℝ) + 3) = ℓ at hX hℓ ⊢
    have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
    have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
    have hlam : 1 ≤ 1 + Real.log ℓ := by have := Real.log_nonneg hℓ; linarith
    have hX0 : 0 ≤ 1 + Real.log (1 + Real.log ((W : ℝ) + 1)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((W : ℝ) + 1) by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (W : ℝ) + 1 by linarith); linarith)
      linarith
    have hden : ((W.totient : ℝ) / W * (c₀ * ℓ)) = c₀ * ℓ / ((W : ℝ) / W.totient) := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm (c₀ * ℓ)]
    rw [hden]
    refine key_bound a (by positivity) ((self_div_totient_le hW).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hX 98) (Real.exp_pos _).le))
      (Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
      ((sum_primeFactors_log_div_le hW).trans (mul_le_mul_of_nonneg_left hX (by norm_num)))
      ?_ (one_add_log_one_add_mul_le hθδ hℓ) hK1 hlam (by linarith) hθδ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + c₀ * ℓ by nlinarith)
    linarith

end MathlibExt.NumberTheory.MaynardSieve
