/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.QuadraticFormS1
public import MathlibExt.NumberTheory.MaynardSieve.SieveSums
public import MathlibExt.NumberTheory.MaynardSieve.Parameters
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import Mathlib.Tactic

/-!
# The sieve weights of the assembly of Maynard's Proposition 4.1

For a level `θ`, a parameter `δ` with `0 < θ/2 - δ` and a bound `h₀` for the shifts, the
assembly uses at scale `N`

* `W_N = D_N#` with `D_N = sieveD h₀ N`, the primorial of `D_N`;
* `L_N = sieveL θ δ N = (θ/2 - δ) log (N + 3)` and the level `M_N = sieveLevel θ δ N = ⌊exp L_N⌋`,
  that is `⌊R⌋` for `R = (N + 3)^{θ/2 - δ}`;
* Maynard's coefficients `λ_d = sieveCoeff k F θ δ h₀ N d`, built from `y_r = F(log r / L_N)`;
* the normalisation `B_N = sieveNorm k θ δ h₀ N = (N / W_N) (φ(W_N) L_N / W_N)^k`.

This file proves the size estimates for these quantities used in the error terms: `λ_d` is
polylogarithmic in `N`, `∑_d |λ_d| ≪ (log N)^a R`, `1 / B_N ≪ (log N)^a / N`, and
`W_N M_N² ≤ N^{θ - 3δ/2}` for large `N`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413 (numbering
of arXiv:1311.4600v3), Sections 5 and 6, proofs of Lemmas 5.1 and 5.2.
-/

/-!
## Size of Maynard's sieve weights

For Maynard's smooth choice of `y`, the sieve weights satisfy
`|λ_d| ≤ y_max · e^{200} (1 + log (1 + log (M + 1)))^{98} · (log M + C)^k`, a power of
`log M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 5, display (5.9) (`λ_max ≪ y_max (log R)^k`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

/-- **`∑_{u ≤ M} μ(u)² / φ(u) ≤ log M + 17 e² + 1`** for `M ≥ 1` (from the one-dimensional
asymptotic with modulus `1`). -/
private theorem sumInvTotient_le {M : ℕ} (hM : 1 ≤ M) :
    sumInvTotient M ≤ Real.log M + (17 * Real.exp 2 + 1) := by
  have h := abs_sum_moebius_sq_div_totient_sub_le' (M := 1) le_rfl
    (x := M) (by exact_mod_cast hM)
  simp only [Nat.coprime_one_right_eq_true, Finset.filter_true, Nat.floor_natCast,
    Nat.totient_one, Nat.cast_one, div_one, one_mul, Nat.primeFactors_one, Finset.sum_empty,
    add_zero, mul_one] at h
  have := (le_abs_self _).trans h
  unfold sumInvTotient
  linarith

/-- **Size of Maynard's `λ_d`.** If `|F| ≤ C_F`, `M ≥ 1` and `y_r = F(log r / L)` on its support,
then `|λ_d| ≤ C_F · e^{200} (1 + log (1 + log (M + 1)))^{98} · (log M + 17 e² + 1)^k` for every
`d` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, display (5.9)). -/
private theorem abs_sieveLambda_maynardY_le {k : ℕ} {F : (Fin k → ℝ) → ℝ} {CF : ℝ}
    (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {M : ℕ} (hM : 1 ≤ M) (W : ℕ) (d : Fin k → ℕ) :
    |sieveLambda M (maynardY k F L M W) d| ≤
      CF * (Real.exp 200 * (1 + Real.log (1 + Real.log ((M : ℝ) + 1))) ^ 98) *
        (Real.log M + (17 * Real.exp 2 + 1)) ^ k := by
  have hy := isSieveSupported_maynardY k F L M W
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hT0 : 0 ≤ sumInvTotient M :=
    sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hlogM : 0 ≤ Real.log (1 + Real.log ((M : ℝ) + 1)) :=
    Real.log_nonneg (by have := Real.log_nonneg (show (1 : ℝ) ≤ M + 1 by linarith); linarith)
  by_cases hl : sieveLambda M (maynardY k F L M W) d = 0
  · rw [hl, abs_zero]
    have : 0 ≤ Real.log M + (17 * Real.exp 2 + 1) := by
      have := Real.log_natCast_nonneg M; positivity
    positivity
  obtain ⟨hdB, hdsq, -, hdM⟩ := sieveLambda_support hy hl
  have hd0 : ∀ i, d i ≠ 0 := fun i => by
    have := (mem_sieveBox.mp hdB i).1; omega
  have hprod : ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) =
      ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ) := by
    rw [totient_prod_of_pairwise _ _ fun i _ j _ hij => coprime_apply_of_squarefree_prod hdsq hij]
    push_cast
    rw [Finset.prod_div_distrib]
  have hP1 : 1 ≤ ∏ i, d i := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    fun i _ => hd0 i)
  have hratio : ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) ≤
      Real.exp 200 * (1 + Real.log (1 + Real.log ((M : ℝ) + 1))) ^ 98 := by
    rw [hprod]
    refine (self_div_totient_le hP1).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 98) (Real.exp_pos _).le
    · have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((∏ i, d i : ℕ) + 1) by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (∏ i, d i : ℕ) + 1 by
          have : (0 : ℝ) ≤ (∏ i, d i : ℕ) := Nat.cast_nonneg _
          linarith)
        linarith)
      linarith
    · have hle : ((∏ i, d i : ℕ) : ℝ) ≤ M := by exact_mod_cast hdM
      have h1 : Real.log ((∏ i, d i : ℕ) + 1) ≤ Real.log ((M : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 := Real.log_nonneg (show (1 : ℝ) ≤ (∏ i, d i : ℕ) + 1 by
        have : (0 : ℝ) ≤ (∏ i, d i : ℕ) := Nat.cast_nonneg _
        linarith)
      have h3 : Real.log (1 + Real.log ((∏ i, d i : ℕ) + 1)) ≤
          Real.log (1 + Real.log ((M : ℝ) + 1)) := Real.log_le_log (by linarith) (by linarith)
      linarith
  refine (abs_sieveLambda_le_mul_sumInvTotient_pow hy (abs_maynardY_le hCF L M W) d).trans
    ?_
  have hratio0 : 0 ≤ ∏ i, ((d i : ℝ) / ((d i).totient : ℝ)) :=
    Finset.prod_nonneg fun i _ => by positivity
  gcongr
  exact sumInvTotient_le hM

end MathlibExt.NumberTheory.MaynardSieve

end

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

/-- **Maynard's sieve level at scale `N`:** `M_N = ⌊exp L_N⌋`, where `L_N = sieveL θ δ N`, so
that `M_N = ⌊R⌋` for `R = (N + 3)^{θ/2 - δ}`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Proposition 4.1 (`R = N^{θ/2 - δ}`) and Section 5 (`λ_d` is
supported on `∏ dᵢ < R`); the shift `N + 3` is a choice made here. -/
noncomputable def sieveLevel (θ δ : ℝ) (N : ℕ) : ℕ := ⌊Real.exp (sieveL θ δ N)⌋₊

/-- **Maynard's sieve coefficients at scale `N`:** `λ_d` of (5.8) for the level
`M_N = sieveLevel θ δ N`, the modulus `W_N = (sieveD h₀ N)#` and
`y_r = F(log r₁ / L_N, …, log r_k / L_N)` on squarefree `r` coprime to `W_N` with
`∏ rᵢ ≤ M_N`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Proposition 4.1, and display (5.8) with the choice (6.3) of `y`. -/
noncomputable def sieveCoeff (k : ℕ) (F : (Fin k → ℝ) → ℝ) (θ δ : ℝ) (h₀ N : ℕ) :
    (Fin k → ℕ) → ℝ :=
  sieveLambda (sieveLevel θ δ N)
    (maynardY k F (sieveL θ δ N) (sieveLevel θ δ N) (primorial (sieveD h₀ N)))

/-- **Maynard's normalisation at scale `N`:** `B_N = (N / W) (φ(W) L / W)^k` with
`W = (sieveD h₀ N)#` and `L = sieveL θ δ N`, that is `φ(W)^k N (log R)^k / W^{k+1}` for
`log R = L`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Proposition 4.1 (the factor `φ(W)^k N (log R)^k / W^{k+1}` of
the main term of `S₁`). -/
noncomputable def sieveNorm (k : ℕ) (θ δ : ℝ) (h₀ N : ℕ) : ℝ :=
  N / primorial (sieveD h₀ N) *
    (((primorial (sieveD h₀ N)).totient : ℝ) / primorial (sieveD h₀ N) * sieveL θ δ N) ^ k

variable {θ δ : ℝ}

/-- **The sieve level is positive:** if `0 < θ/2 - δ`, then `1 ≤ M_N = ⌊exp L_N⌋` for every `N`.

Source: derived here. -/
theorem one_le_sieveLevel (hα : 0 < θ / 2 - δ) (N : ℕ) : 1 ≤ sieveLevel θ δ N :=
  Nat.le_floor (by exact_mod_cast Real.one_le_exp (sieveL_pos hα N).le)

/-- **`exp L_N` is a power of `N + 3`:** `exp (sieveL θ δ N) = (N + 3)^{θ/2 - δ}`. -/
private theorem exp_sieveL (θ δ : ℝ) (N : ℕ) :
    Real.exp (sieveL θ δ N) = ((N : ℝ) + 3) ^ (θ / 2 - δ) := by
  rw [Real.rpow_def_of_pos (by positivity), sieveL, mul_comm]

/-- **The sieve level is at most `R`:** `M_N ≤ (N + 3)^{θ/2 - δ}`. -/
private theorem sieveLevel_le_rpow (θ δ : ℝ) (N : ℕ) :
    (sieveLevel θ δ N : ℝ) ≤ ((N : ℝ) + 3) ^ (θ / 2 - δ) := by
  rw [← exp_sieveL]
  exact Nat.floor_le (Real.exp_pos _).le

/-- **The sieve level is at most `N + 3`:** if `θ/2 - δ ≤ 1`, then `M_N ≤ N + 3` for every `N`.

Source: derived here. -/
theorem sieveLevel_le_add_three (hα1 : θ / 2 - δ ≤ 1) (N : ℕ) :
    (sieveLevel θ δ N : ℝ) ≤ N + 3 := by
  have h1 : (1 : ℝ) ≤ N + 3 := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  calc _ ≤ ((N : ℝ) + 3) ^ (θ / 2 - δ) := sieveLevel_le_rpow θ δ N
    _ ≤ ((N : ℝ) + 3) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hα1
    _ = _ := Real.rpow_one _

/-- **Support of the sieve coefficients:** `λ_d ≠ 0` only for `d` in the box with `∏ dᵢ`
squarefree, coprime to `W_N` and at most `M_N`, that is, `sieveCoeff k F θ δ h₀ N` satisfies
`IsSieveSupported M_N W_N`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), Section 5 (the support of `λ_d`); derived here for these
coefficients. -/
theorem isSieveSupported_sieveCoeff (k : ℕ) (F : (Fin k → ℝ) → ℝ) (θ δ : ℝ) (h₀ N : ℕ) :
    IsSieveSupported (sieveLevel θ δ N) (primorial (sieveD h₀ N))
      (sieveCoeff k F θ δ h₀ N) :=
  fun _ hd => sieveLambda_support (isSieveSupported_maynardY _ _ _ _ _) hd

private theorem polylog_aux {CF C₀ x y ℓ : ℝ} (k : ℕ) (hCF : 0 ≤ CF) (hx0 : 0 ≤ x)
    (hx : x ≤ 3 * ℓ) (hy0 : 0 ≤ y) (hy : y ≤ (1 + C₀) * ℓ) :
    CF * (Real.exp 200 * x ^ 98) * y ^ k ≤
      CF * (Real.exp 200 * 3 ^ 98) * (1 + C₀) ^ k * ℓ ^ (98 + k) := by
  calc CF * (Real.exp 200 * x ^ 98) * y ^ k
      ≤ CF * (Real.exp 200 * (3 * ℓ) ^ 98) * ((1 + C₀) * ℓ) ^ k := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-- **The sieve coefficients are polylogarithmic:** for a smooth Maynard profile `F` and
`0 < θ/2 - δ ≤ 1` there is `K ≥ 0` with `|λ_d| ≤ K (log (N + 3))^{98 + k}` for all `N` and `d`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), proof of Lemma 5.1, display (5.9) (`λ_max ≪ y_max (log R)^k`);
the explicit exponent `98 + k`, from an explicit bound for `d / φ(d)`, is derived here. -/
theorem exists_abs_sieveCoeff_le {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1) (h₀ : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ N d, |sieveCoeff k F θ δ h₀ N d| ≤
      K * Real.log ((N : ℝ) + 3) ^ (98 + k) := by
  obtain ⟨CF, hCF⟩ := IsSmoothMaynardProfile.exists_abs_le hF
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hC₀ : (0 : ℝ) ≤ 17 * Real.exp 2 + 1 := by positivity
  refine ⟨CF * (Real.exp 200 * 3 ^ 98) * (1 + (17 * Real.exp 2 + 1)) ^ k, by positivity,
    fun N d => ?_⟩
  have hM1 := one_le_sieveLevel hα N
  refine (abs_sieveLambda_maynardY_le hCF (sieveL θ δ N) hM1 (primorial (sieveD h₀ N)) d).trans
    ?_
  have hMle := sieveLevel_le_add_three hα1 N
  have hM1' : (1 : ℝ) ≤ sieveLevel θ δ N := by exact_mod_cast hM1
  have hℓ := one_le_log_add_three N
  generalize (sieveLevel θ δ N : ℝ) = M at hMle hM1' ⊢
  have hN3 : (1 : ℝ) ≤ N + 3 := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1'
  have hlogM : Real.log M ≤ Real.log ((N : ℝ) + 3) := Real.log_le_log (by linarith) hMle
  have hlogM1 : Real.log (M + 1) ≤ 2 * Real.log ((N : ℝ) + 3) := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  have hlogM10 : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith)
  have hll : Real.log (1 + Real.log (M + 1)) ≤ Real.log (M + 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (M + 1) by linarith)
    linarith
  have hll0 : 0 ≤ Real.log (1 + Real.log (M + 1)) := Real.log_nonneg (by linarith)
  generalize Real.log ((N : ℝ) + 3) = ℓ at *
  exact polylog_aux k hCF0 (by linarith) (by linarith) (by linarith) (by nlinarith)

/-- **The sieve coefficients have small `ℓ¹` norm:** for a smooth Maynard profile `F` and
`0 < θ/2 - δ ≤ 1` there is `K ≥ 0` with
`∑_d |λ_d| ≤ K (log (N + 3))^{98 + 2k} (N + 3)^{θ/2 - δ}` for all `N`, the sum running over
`d ∈ [1, M_N]^k`, since `λ_d` is polylogarithmic and supported on `∏ dᵢ ≤ M_N`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), proof of Lemma 5.1, displays (5.3) and (5.9); derived here in
this form. -/
theorem exists_sum_abs_sieveCoeff_le {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1) (h₀ : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ N, ∑ d ∈ sieveBox k (sieveLevel θ δ N), |sieveCoeff k F θ δ h₀ N d| ≤
      K * (Real.log ((N : ℝ) + 3) ^ (98 + 2 * k) * ((N : ℝ) + 3) ^ (θ / 2 - δ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_sieveCoeff_le hF hα hα1 h₀
  refine ⟨K * 2 ^ k, by positivity, fun N => ?_⟩
  have hsupp := isSieveSupported_sieveCoeff k F θ δ h₀ N
  rw [← Finset.sum_filter_of_ne (p := fun d => ∏ i, d i ≤ sieveLevel θ δ N)
    (fun d _ hd => (hsupp d (abs_ne_zero.mp hd)).2.2.2)]
  have hcard := card_sieveBox_prod_le (k := k) (M := sieveLevel θ δ N)
  have hsum := Finset.sum_le_card_nsmul
    ({d ∈ sieveBox k (sieveLevel θ δ N) | ∏ i, d i ≤ sieveLevel θ δ N})
    (fun d => |sieveCoeff k F θ δ h₀ N d|) (K * Real.log ((N : ℝ) + 3) ^ (98 + k))
    (fun d _ => hK N d)
  rw [nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hMle := sieveLevel_le_add_three hα1 N
  have hMR := sieveLevel_le_rpow θ δ N
  have hM1' : (1 : ℝ) ≤ sieveLevel θ δ N := by exact_mod_cast one_le_sieveLevel hα N
  have hℓ := one_le_log_add_three N
  have hR0 : 0 ≤ ((N : ℝ) + 3) ^ (θ / 2 - δ) := by positivity
  generalize ((#{d ∈ sieveBox k (sieveLevel θ δ N) | ∏ i, d i ≤ sieveLevel θ δ N} : ℕ) : ℝ) = c
    at hcard ⊢
  generalize (sieveLevel θ δ N : ℝ) = M at hMle hMR hM1' hcard
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1'
  have hlogM : Real.log M ≤ Real.log ((N : ℝ) + 3) := Real.log_le_log (by linarith) hMle
  generalize ((N : ℝ) + 3) ^ (θ / 2 - δ) = R at hMR hR0 ⊢
  generalize Real.log ((N : ℝ) + 3) = ℓ at *
  have h2 : c ≤ R * (2 * ℓ) ^ k :=
    hcard.trans (mul_le_mul hMR (pow_le_pow_left₀ (by linarith) (by linarith) k)
      (by positivity) hR0)
  calc c * (K * ℓ ^ (98 + k)) ≤ R * (2 * ℓ) ^ k * (K * ℓ ^ (98 + k)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = K * 2 ^ k * (ℓ ^ (98 + 2 * k) * R) := by ring

/-- **The normalisation is positive:** if `0 < θ/2 - δ`, then `0 < B_N` for every `N ≥ 1`.

Source: derived here. -/
theorem sieveNorm_pos (k : ℕ) (hα : 0 < θ / 2 - δ) (h₀ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    0 < sieveNorm k θ δ h₀ N := by
  have hW := primorial_pos (sieveD h₀ N)
  have hφ : 0 < (primorial (sieveD h₀ N)).totient := Nat.totient_pos.mpr hW
  have hL := sieveL_pos hα N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sieveNorm
  positivity

private theorem inv_norm_aux {N W φ L α c ℓ : ℝ} (k : ℕ) (hN : 0 < N) (hW : 1 ≤ W) (hφ : 1 ≤ φ)
    (hα : 0 < α) (hL : α ≤ L) (hWc : W ≤ c * ℓ ^ 2) :
    1 / (N / W * (φ / W * L) ^ k) ≤ c ^ (k + 1) / α ^ k * (ℓ ^ (2 * k + 2) / N) := by
  have hW0 : 0 < W := by linarith
  have h1 : α / W ≤ φ / W * L := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hW0.le
  have h2 : N / W * (α / W) ^ k ≤ N / W * (φ / W * L) ^ k := by gcongr
  calc 1 / (N / W * (φ / W * L) ^ k) ≤ 1 / (N / W * (α / W) ^ k) :=
        one_div_le_one_div_of_le (by positivity) h2
    _ = W ^ (k + 1) / α ^ k / N := by rw [div_pow, pow_succ]; field_simp
    _ ≤ (c * ℓ ^ 2) ^ (k + 1) / α ^ k / N := by gcongr
    _ = c ^ (k + 1) / α ^ k * (ℓ ^ (2 * k + 2) / N) := by
        rw [mul_pow, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]; ring

/-- **Lower bound for the normalisation:** there is `K ≥ 0` with
`1 / B_N ≤ K (log (N + 3))^{2k + 2} / N` for all `N ≥ 1`, since `W_N ≪ (log (N + 3))²`,
`φ(W_N) ≥ 1` and `L_N ≥ θ/2 - δ` (this uses `0 < θ/2 - δ`).

Source: derived here. -/
theorem exists_one_div_sieveNorm_le (k : ℕ) (hα : 0 < θ / 2 - δ) (h₀ : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ N, 1 ≤ N →
      1 / sieveNorm k θ δ h₀ N ≤ K * (Real.log ((N : ℝ) + 3) ^ (2 * k + 2) / N) := by
  refine ⟨((4 : ℝ) ^ max h₀ 2) ^ (k + 1) / (θ / 2 - δ) ^ k, by positivity, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hW : (1 : ℝ) ≤ primorial (sieveD h₀ N) := by exact_mod_cast primorial_pos _
  have hφ : (1 : ℝ) ≤ (primorial (sieveD h₀ N)).totient := by
    exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hL : θ / 2 - δ ≤ sieveL θ δ N := by
    unfold sieveL
    nlinarith [one_le_log_add_three N]
  exact inv_norm_aux k hN' hW hφ hα hL (primorial_sieveD_le h₀ N)

/-- **The moduli stay below the level of distribution:** for `0 < δ < θ/2`, eventually
`W_N M_N² ≤ ⌊N^{θ - 3δ/2}⌋`, since `W_N M_N² ≪ (log N)² N^{θ - 2δ}`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(arXiv:1311.4600v3), proof of Lemma 5.2 (the moduli `q = W ∏ᵢ [dᵢ, eᵢ]` satisfy
`q < R² W`); the explicit exponent `θ - 3δ/2` is derived here. -/
theorem eventually_primorial_mul_sieveLevel_mul_le (hδ : 0 < δ) (hδθ : δ < θ / 2) (h₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N ≤
      ⌊(N : ℝ) ^ (θ - 3 * δ / 2)⌋₊ := by
  set γ : ℝ := θ - 7 * δ / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set c : ℝ := (4 : ℝ) ^ max h₀ 2 with hc
  set K : ℝ := c * (8 / δ) ^ 2 * 2 ^ γ with hK
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (δ / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop K, eventually_ge_atTop 3] with N hNK hN3
  apply Nat.le_floor
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hX : (0 : ℝ) < N + 3 := by linarith
  have hWle := primorial_sieveD_le h₀ N
  have hMR := sieveLevel_le_rpow θ δ N
  have hℓ0 : 0 ≤ Real.log ((N : ℝ) + 3) := (zero_le_one).trans (one_le_log_add_three N)
  have hℓ : Real.log ((N : ℝ) + 3) ≤ ((N : ℝ) + 3) ^ (δ / 8) / (δ / 8) :=
    Real.log_le_rpow_div hX.le (by linarith)
  have hℓ2 : Real.log ((N : ℝ) + 3) ^ 2 ≤ (8 / δ) ^ 2 * ((N : ℝ) + 3) ^ (δ / 4) := by
    calc Real.log ((N : ℝ) + 3) ^ 2 ≤ (((N : ℝ) + 3) ^ (δ / 8) / (δ / 8)) ^ 2 :=
          pow_le_pow_left₀ hℓ0 hℓ 2
      _ = (8 / δ) ^ 2 * (((N : ℝ) + 3) ^ (δ / 8) * ((N : ℝ) + 3) ^ (δ / 8)) := by
          field_simp
      _ = _ := by rw [← Real.rpow_add hX]; ring_nf
  have hR2 : ((N : ℝ) + 3) ^ (θ / 2 - δ) * ((N : ℝ) + 3) ^ (θ / 2 - δ) *
      ((N : ℝ) + 3) ^ (δ / 4) = ((N : ℝ) + 3) ^ γ := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX, hγ]; ring_nf
  have h2N : ((N : ℝ) + 3) ^ γ ≤ 2 ^ γ * (N : ℝ) ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hX.le (by linarith) hγ0.le
  have hsplit : (N : ℝ) ^ (θ - 3 * δ / 2) = (N : ℝ) ^ γ * (N : ℝ) ^ (δ / 4) := by
    rw [← Real.rpow_add (by linarith), hγ]; ring_nf
  push_cast
  rw [hsplit]
  have hM0 : (0 : ℝ) ≤ sieveLevel θ δ N := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ primorial (sieveD h₀ N) := Nat.cast_nonneg _
  have hNγ : 0 ≤ (N : ℝ) ^ γ := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hℓ20 : 0 ≤ Real.log ((N : ℝ) + 3) ^ 2 := by positivity
  generalize (sieveLevel θ δ N : ℝ) = M at hMR hM0
  generalize (primorial (sieveD h₀ N) : ℝ) = W at hWle hW0
  generalize ((N : ℝ) + 3) ^ (θ / 2 - δ) = R at hMR hR2
  generalize ((N : ℝ) + 3) ^ (δ / 4) = E at hℓ2 hR2
  generalize ((N : ℝ) + 3) ^ γ = G at hR2 h2N
  generalize Real.log ((N : ℝ) + 3) ^ 2 = ℓ2 at hℓ2 hWle hℓ20
  generalize (N : ℝ) ^ γ = Nγ at h2N hNγ ⊢
  generalize (N : ℝ) ^ (δ / 4) = Nδ at hNK ⊢
  rw [← hc] at hWle
  have hR0 : 0 ≤ R := hM0.trans hMR
  calc W * M * M ≤ (c * ℓ2) * R * R := by gcongr
    _ ≤ (c * ((8 / δ) ^ 2 * E)) * R * R := by gcongr
    _ = c * (8 / δ) ^ 2 * G := by rw [← hR2]; ring
    _ ≤ c * (8 / δ) ^ 2 * (2 ^ γ * Nγ) := by gcongr
    _ = K * Nγ := by rw [hK]; ring
    _ ≤ Nδ * Nγ := by gcongr
    _ = Nγ * Nδ := by ring

end MathlibExt.NumberTheory.MaynardSieve
