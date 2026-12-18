/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Parameters
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
public import MathlibExt.NumberTheory.MaynardSieve.Weights
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import MathlibExt.NumberTheory.MaynardSieve.QuadraticFormS2
import MathlibExt.NumberTheory.MaynardSieve.ErrorTerm
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.DivisorBound

/-!
# Maynard's sieve asymptotics from a level of distribution

`maynardAsymptotics_of_level`: if the primes have level of distribution `θ'`, in the sense of the
dyadic von Mangoldt Elliott–Halberstam estimate of Polymath8b, for every `θ' < θ`, with
`0 < θ ≤ 1`, then `MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ` holds. The limits
are those of Maynard's Proposition 4.1, in existential form, and are proved by building Maynard's
weights.

For `k ≥ 1` shifts `h₀ < ⋯ < h_{k-1}` (the elements of `H` in increasing order) the weights are
`w_N(n) = 1[n ≡ v₀ (W)] (∑_{dᵢ ∣ n + hᵢ} λ_d)²` with `W = D#`, `D = sieveD (max H) N`, Maynard's
`λ_d` at level `R = (N + 3)^{θ/2 - δ}`, and `v₀` chosen by the Chinese remainder theorem so that
every `v₀ + hᵢ` is coprime to `W`; the normalisation is `B_N = sieveNorm k θ δ (max H) N`. For
these weights the file proves

* `(∑_{N ≤ n < 2N} w_N(n)) / B_N → I_k(F)`, from the limit of the quadratic form `Q₁`
  (`tendsto_sieveQ₁_div`; Maynard's Lemmas 5.1 and 6.2);
* `(∑_{N ≤ n < 2N} w_N(n) Λ(n + h_m)) / (B_N log N) → (θ/2 - δ) J_k^{(m)}(F)` for each `m`, from
  the limit of `Q₂` (`tendsto_sieveQ₂_div`), the prime number theorem on dyadic ranges and the
  level of distribution (Lemmas 5.2 and 6.3);
* the same limit for `(∑_{N ≤ n < 2N} 1_ℙ(n + h_m) w_N(n)) / B_N`.

With no shifts (`k = 0`) the weights `w_N(n) = 1` suffice.

What is cited and what is derived here. Maynard's Proposition 4.1 takes a fixed smooth profile `F`
supported on the simplex `R_k`, assumes `I_k(F) ≠ 0` and `J_k^{(m)}(F) ≠ 0` for each `m`, and states
`S₁` and `S₂` multiplicatively, as `(1 + o(1))` times their main terms, under the level of
distribution (1.3). The profiles here are smooth with closed support in the interior of `R_k`, a
restriction of his class, and only `I_k(F) ≠ 0` is assumed. The limits of the normalised sums
make sense, and are proved here, also when some or all of the marginal integrals
`J_k^{(m)}(F)` vanish, and for `k = 0`; these two extensions are derived here, from the main terms
with additive error terms of Maynard's Lemmas 6.2 and 6.3, which assume no nonvanishing. The
hypothesis is Polymath8b's dyadic von Mangoldt estimate rather than (1.3), and the sums are
proved first with the weight `Λ(n + h_m)` and then with the prime indicator.

## References

* [J. Maynard, *Small gaps between primes* (Proposition 4.1, Sections 5 and
  6)][maynard2015smallgaps]
* [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes* (Claim 2.2)][polymath2014variants]
-/

/-!
## Analytic and arithmetic helpers

Elementary facts used to prove the limits of Maynard's Proposition 4.1:

* `exists_forall_coprime_add_primorial`: for shifts missing a residue class modulo every prime
  there is `v₀` with every `v₀ + hᵢ` coprime to the primorial `D#` (Chinese remainder theorem);
* `tendsto_div_of_abs_sub_le`: a main term plus a negligible error;
* `tendsto_div_of_log_squeeze`: passing from von Mangoldt weights to prime indicators;
* `tendsto_log_div_log_of_le`, `tendsto_mul_log_add_three_pow_div_log_pow`,
  `tendsto_zero_of_abs_le_log_pow_mul_rpow_div`, `natLog_two_le_two_mul_log` and
  `log_two_mul_add_le`: growth rates;
* `card_filter_properPrimePow_le`, `log_mul_indicator_prime_le_vonMangoldt` and
  `vonMangoldt_le_log_mul_indicator`: from the von Mangoldt function to the primes;
* `sieveWeight_le`: the size of the sieve weight;
* `exists_shiftDiscMax_eq`: residues attaining the maximal shifted discrepancy.

Source: [J. Maynard, *Small gaps between primes* (Sections 4 and 5)][maynard2015smallgaps]; the
explicit forms of these facts are derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology

/-- **Choice of the residue class `v₀`.** If the shifts `h₀, …, h_{k-1}` miss some residue class
modulo every prime `p`, then for every `D` there is `v₀` with `v₀ + hᵢ` coprime to the
primorial `D#` for every `i` (Chinese remainder theorem).

Source: [J. Maynard, *Small gaps between primes* (Section 4, the choice of
`v₀`)][maynard2015smallgaps]. -/
private theorem exists_forall_coprime_add_primorial {k : ℕ} (h : Fin k → ℕ)
    (hadm : ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i, (h i : ZMod p) ≠ r) (D : ℕ) :
    ∃ v : ℕ, ∀ i, Nat.Coprime (v + h i) (primorial D) := by
  classical
  choose r hr using hadm
  let a : ℕ → ℕ := fun p => if hp : p.Prime then (-(r p hp)).val else 0
  let t : Finset ℕ := {p ∈ range (D + 1) | p.Prime}
  have hs : ∀ p ∈ t, (id p : ℕ) ≠ 0 := fun p hp => (mem_filter.mp hp).2.ne_zero
  have hpw : (t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset a id t hs hpw
  refine ⟨v, fun i => Nat.coprime_of_dvd fun q hq hqv hqW => ?_⟩
  have hqD : q ≤ D := (hq.dvd_primorial_iff).mp hqW
  have hqt : q ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩
  have : Fact q.Prime := ⟨hq⟩
  have h1 : (v : ZMod q) = -(r q hq) := by
    rw [(ZMod.natCast_eq_natCast_iff v (a q) q).mpr (hv q hqt)]
    simp [a, hq]
  have h2 : ((v + h i : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqv
  push_cast at h2
  rw [h1] at h2
  exact hr q hq i (by linear_combination h2)

/-- **Main term plus negligible error.** If `|f N - g N| ≤ e N` eventually, `g N / B N → τ`,
`e N / B N → 0` and `B N > 0` eventually, then `f N / B N → τ`. -/
private theorem tendsto_div_of_abs_sub_le {f g e B : ℕ → ℝ} {τ : ℝ}
    (h : ∀ᶠ N in atTop, |f N - g N| ≤ e N) (hg : Tendsto (fun N => g N / B N) atTop (𝓝 τ))
    (he : Tendsto (fun N => e N / B N) atTop (𝓝 0)) (hB : ∀ᶠ N in atTop, 0 < B N) :
    Tendsto (fun N => f N / B N) atTop (𝓝 τ) := by
  have h0 : Tendsto (fun N => (f N - g N) / B N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [h, hB] with N hN hBN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hBN]
    exact div_le_div_of_nonneg_right hN hBN.le
  have := hg.add h0
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards with N
  ring

/-- **From von Mangoldt weights to primes.** Suppose that eventually
`l N · P N ≤ S N ≤ G N · (P N + PP N)` with `B N, l N > 0`, and that `S N / (B N l N) → τ`,
`PP N / B N → 0` and `G N / l N → 1`. Then `P N / B N → τ`. In the application `P` counts
primes, `S` weighs by `Λ`, `PP` counts proper prime powers, `l = log N` and `G = log (2N + h)`. -/
private theorem tendsto_div_of_log_squeeze {P S PP B G l : ℕ → ℝ} {τ : ℝ}
    (hlow : ∀ᶠ N in atTop, l N * P N ≤ S N) (hup : ∀ᶠ N in atTop, S N ≤ G N * (P N + PP N))
    (hS : Tendsto (fun N => S N / (B N * l N)) atTop (𝓝 τ))
    (hPP : Tendsto (fun N => PP N / B N) atTop (𝓝 0))
    (hG : Tendsto (fun N => G N / l N) atTop (𝓝 1))
    (hB : ∀ᶠ N in atTop, 0 < B N) (hl : ∀ᶠ N in atTop, 0 < l N) :
    Tendsto (fun N => P N / B N) atTop (𝓝 τ) := by
  have hG' : Tendsto (fun N => l N / G N) atTop (𝓝 1) := by
    simpa using hG.inv₀ one_ne_zero |>.congr' (by
      filter_upwards with N
      simp [inv_div])
  have hGpos : ∀ᶠ N in atTop, 0 < G N := by
    have := hG.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [this, hl] with N hN hlN
    by_contra hc
    rw [not_lt] at hc
    have : G N / l N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hlN.le
    linarith
  have hlowT : Tendsto (fun N => S N / (B N * l N) * (l N / G N) - PP N / B N) atTop
      (𝓝 τ) := by
    simpa using (hS.mul hG').sub hPP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hS ?_ ?_
  · filter_upwards [hup, hB, hl, hGpos] with N hN hBN hlN hGN
    rw [show S N / (B N * l N) * (l N / G N) = S N / (B N * G N) by
      field_simp]
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) hBN]
    calc S N * B N ≤ G N * (P N + PP N) * B N := mul_le_mul_of_nonneg_right hN hBN.le
      _ = (P N + PP N) * (B N * G N) := by ring
  · filter_upwards [hlow, hB, hl] with N hN hBN hlN
    rw [div_le_div_iff₀ hBN (by positivity)]
    calc P N * (B N * l N) = l N * P N * B N := by ring
      _ ≤ S N * B N := mul_le_mul_of_nonneg_right hN hBN.le

/-- **Logarithms of comparable quantities.** If eventually `N ≤ g N ≤ c N` with `c ≥ 1`, then
`log (g N) / log N → 1`. -/
private theorem tendsto_log_div_log_of_le {g : ℕ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hg : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ g N ∧ g N ≤ c * N) :
    Tendsto (fun N : ℕ => Real.log (g N) / Real.log N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => 1 + Real.log c / Real.log N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (Tendsto.div_atTop (tendsto_const_nhds (x := Real.log c)) hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hg, eventually_ge_atTop 2] with N hN hN2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos hN1
    rw [le_div_iff₀ hl, one_mul]
    exact Real.log_le_log (by linarith) hN.1
  · filter_upwards [hg, eventually_ge_atTop 2] with N hN hN2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos hN1
    rw [div_le_iff₀ hl, add_mul, one_mul, div_mul_cancel₀ _ hl.ne']
    calc Real.log (g N) ≤ Real.log (c * N) := Real.log_le_log (by linarith) hN.2
      _ = Real.log N + Real.log c := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring

/-- **Powers of `log (N + 3)` against a larger power of `log N`.** For every real `C` and natural
`a`, `C (log (N + 3))^a / (log N)^{a+1} → 0`. -/
private theorem tendsto_mul_log_add_three_pow_div_log_pow (C : ℝ) (a : ℕ) :
    Tendsto (fun N : ℕ => C * Real.log ((N : ℝ) + 3) ^ a / Real.log N ^ (a + 1)) atTop
      (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun N : ℕ => |C| * 2 ^ a / Real.log N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hlog
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have h1 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have h2 : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by norm_num; nlinarith)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg h1 a),
    abs_of_pos (pow_pos hl _), div_le_div_iff₀ (pow_pos hl _) hl]
  calc |C| * Real.log ((N : ℝ) + 3) ^ a * Real.log N
      ≤ |C| * (2 * Real.log N) ^ a * Real.log N := by gcongr
    _ = |C| * 2 ^ a * Real.log N ^ (a + 1) := by ring

/-- **Polylogarithmic factors against a power saving.** If eventually
`|f N| ≤ C (log (N + 3))^a (N + 3)^β / N` with `β < 1`, then `f N → 0`. -/
private theorem tendsto_zero_of_abs_le_log_pow_mul_rpow_div {f : ℕ → ℝ} {C β : ℝ} {a : ℕ}
    (hβ : β < 1)
    (hf : ∀ᶠ N in atTop, |f N| ≤ C * (Real.log ((N : ℝ) + 3) ^ a * ((N : ℝ) + 3) ^ β / N)) :
    Tendsto f atTop (𝓝 0) := by
  have := (tendsto_log_pow_mul_rpow_div a hβ).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hf) this

/-- **The binary logarithm of a natural number:** `⌊log₂ n⌋ ≤ 2 log n`. -/
private theorem natLog_two_le_two_mul_log (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h := Real.natLog_le_logb n 2
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  push_cast at h
  rw [Real.logb, le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **Logarithm of `2N + h`:** for `1 ≤ N` and `h ≤ h₀`,
`log (2N + h) ≤ (log (h₀ + 2) + 1) log (N + 3)`. -/
private theorem log_two_mul_add_le (h₀ : ℕ) {N hm : ℕ} (hN : 1 ≤ N) (hhm : hm ≤ h₀) :
    Real.log ((2 * N + hm : ℕ) : ℝ) ≤
      (Real.log ((h₀ : ℝ) + 2) + 1) * Real.log ((N : ℝ) + 3) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hhm' : (hm : ℝ) ≤ h₀ := by exact_mod_cast hhm
  have hℓ := one_le_log_add_three N
  have hc : 0 ≤ Real.log ((h₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)])
  have h1 : ((2 * N + hm : ℕ) : ℝ) ≤ ((h₀ : ℝ) + 2) * ((N : ℝ) + 3) := by
    push_cast; nlinarith
  calc Real.log ((2 * N + hm : ℕ) : ℝ) ≤ Real.log (((h₀ : ℝ) + 2) * ((N : ℝ) + 3)) :=
        Real.log_le_log (by have := (Nat.cast_nonneg hm : (0 : ℝ) ≤ hm); push_cast; linarith) h1
    _ = Real.log ((h₀ : ℝ) + 2) + Real.log ((N : ℝ) + 3) :=
        Real.log_mul (by positivity) (by positivity)
    _ ≤ _ := by nlinarith

/-- **Proper prime powers are rare.** A finite set `s ⊆ [0, X]` contains at most `⌊√X⌋ ⌊log₂ X⌋`
prime powers that are not primes. -/
private theorem card_filter_properPrimePow_le (s : Finset ℕ) (X : ℕ) (hs : ∀ m ∈ s, m ≤ X) :
    #{m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ≤ Nat.sqrt X * Nat.log 2 X := by
  classical
  have hsub : {m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ⊆
      (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).image
        (fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    obtain ⟨hms, hpp, hnp⟩ := hm
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    have hX := hs _ hms
    refine Finset.mem_image.mpr ⟨(p, j), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hp.one_lt.le, Nat.le_sqrt.mpr ?_⟩, hj2, ?_⟩
    · calc p * p = p ^ 2 := by ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        _ ≤ X := hX
    · exact Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le j).trans hX)
  calc #{m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ Nat.sqrt X * Nat.log 2 X := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **Size of the sieve sum.** If `|λ_d| ≤ λ_max`, then `|∑_{dᵢ ∣ n + hᵢ} λ_d| ≤ λ_max ∏ᵢ τ(n +
hᵢ)`. -/
private theorem abs_sieveSum_le {k M : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (lamMax : ℝ)
    (hlam : ∀ d, |lam d| ≤ lamMax) (n : ℕ) (hn : ∀ i, n + h i ≠ 0) :
    |sieveSum M h lam n| ≤ lamMax * ∏ i, ((n + h i).divisors.card : ℝ) := by
  have h0 : 0 ≤ lamMax := (abs_nonneg _).trans (hlam 0)
  unfold sieveSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : {d ∈ sieveBox k M | ∀ i, d i ∣ n + h i} ⊆
      Fintype.piFinset fun i => (n + h i).divisors := by
    intro d hd
    simp only [Finset.mem_filter] at hd
    exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨hd.2 i, hn i⟩
  calc ∑ d ∈ sieveBox k M with ∀ i, d i ∣ n + h i, |lam d|
      ≤ ∑ d ∈ sieveBox k M with ∀ i, d i ∣ n + h i, lamMax := Finset.sum_le_sum fun d _ => hlam d
    _ = #{d ∈ sieveBox k M | ∀ i, d i ∣ n + h i} * lamMax := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.piFinset fun i => (n + h i).divisors).card * lamMax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) h0
    _ = lamMax * ∏ i, ((n + h i).divisors.card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; ring

/-- **Size of the sieve weight.** If `|λ_d| ≤ λ_max`, then `w(n) ≤ (λ_max ∏ᵢ τ(n + hᵢ))²`. -/
private theorem sieveWeight_le {k M W v₀ : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (lamMax : ℝ)
    (hlam : ∀ d, |lam d| ≤ lamMax) (n : ℕ) (hn : ∀ i, n + h i ≠ 0) :
    sieveWeight M W v₀ h lam n ≤ (lamMax * ∏ i, ((n + h i).divisors.card : ℝ)) ^ 2 := by
  unfold sieveWeight
  split_ifs
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sieveSum_le h lam lamMax hlam n hn) 2
  · positivity

/-- **Primes in a shifted range.** For `N ≤ n`, `log N · 1_ℙ(n + h) ≤ Λ(n + h)`. -/
private theorem log_mul_indicator_prime_le_vonMangoldt {N n h : ℕ} (hN : N ≤ n) :
    Real.log N * (if (n + h).Prime then 1 else 0) ≤ ArithmeticFunction.vonMangoldt (n + h) := by
  split_ifs with hp
  · rw [mul_one, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      exact_mod_cast Real.log_natCast_nonneg (n + h)
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (by omega : N ≤ n + h))
  · rw [mul_zero]; exact ArithmeticFunction.vonMangoldt_nonneg

/-- **The von Mangoldt function on a shifted dyadic range.** For `n < 2N`, `Λ(n + h) ≤ log (2N + h)
(1_ℙ(n + h) + 1_{proper prime power}(n + h))`. -/
private theorem vonMangoldt_le_log_mul_indicator {N n h : ℕ} (hn : n < 2 * N) :
    ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (2 * N + h : ℕ) *
      ((if (n + h).Prime then 1 else 0) +
        (if IsPrimePow (n + h) ∧ ¬ (n + h).Prime then 1 else 0)) := by
  have hlog : ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (2 * N + h : ℕ) := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos (n + h) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (by omega : n + h ≤ 2 * N + h))
  by_cases hp : (n + h).Prime
  · simp only [hp, ite_true, not_true, and_false, ite_false, add_zero, mul_one]
    exact hlog
  · by_cases hpp : IsPrimePow (n + h)
    · simp only [hp, hpp, ite_false, not_false_eq_true, and_self, ite_true, zero_add, mul_one]
      exact hlog
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      simp [hp, hpp]

/-- **The maximal shifted discrepancy is attained.** There is a choice of residues `a(q)` coprime to
`q` with `Δ*(q) = |Δ(a(q) mod q)|` for every `q > 0`. -/
private theorem exists_shiftDiscMax_eq (N h : ℕ) : ∃ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) ∧
    ∀ q, 0 < q → shiftDiscMax N h q = |shiftDisc N h q (a q)| := by
  have hne : ∀ q, 0 < q → Nonempty {a : Fin q // Nat.Coprime a q} := by
    intro q hq
    rcases Nat.lt_or_ge q 2 with h2 | h2
    · have : q = 1 := by omega
      subst this
      exact ⟨⟨⟨0, by norm_num⟩, by norm_num⟩⟩
    · exact ⟨⟨⟨1, h2⟩, Nat.coprime_one_left q⟩⟩
  have hmax : ∀ q, 0 < q → ∃ a : ℕ, Nat.Coprime a q ∧ shiftDiscMax N h q = |shiftDisc N h q a| := by
    intro q hq
    have := hne q hq
    obtain ⟨⟨a, ha⟩, hmax⟩ := exists_eq_ciSup_of_finite
      (f := fun a : {a : Fin q // Nat.Coprime a q} =>
      |shiftDisc N h q a|)
    exact ⟨a, ha, by rw [shiftDiscMax, ← hmax]⟩
  classical
  refine ⟨fun q => if hq : 0 < q then (hmax q hq).choose else 1, fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : 0 < q
    · simp only [hq, dite_true]; exact (hmax q hq).choose_spec.1
    · simp only [hq, dite_false]; exact Nat.coprime_one_left q
  · simp only [hq, dite_true]; exact (hmax q hq).choose_spec.2

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## Maynard's sieve asymptotics with no shifts

The limits of `MaynardAsymptotics` for the empty set of shifts (`k = 0`): with no shifts the
sieve sums are trivial. Maynard does not treat this case; it is an extension derived here.

Source: derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **`I_k` of a smooth Maynard profile is positive.** If `F` is a smooth Maynard profile in
dimension `k`, then `I_k(F) = ∫_{[0,1]^k} F² > 0`. -/
private theorem maynardI_pos_of_isSmoothMaynardProfile {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F) :
    0 < maynardI k F :=
  lt_of_le_of_ne (MeasureTheory.integral_nonneg fun x => sq_nonneg (F x)) (Ne.symm hF.2.2)

/-- **Maynard's sieve asymptotics without shifts.** For the empty set of shifts (`k = 0`), every
smooth Maynard profile `F` and every `θ, δ`, the weights `w_N(n) = 1` and the normalisation
`B(N) = N / I_0(F)` satisfy `S₁ / B → I_0(F)` and `S₂ / B = 0 → (θ/2 - δ) · 0`.

Source: derived here; Maynard's Proposition 4.1 does not treat `k = 0`. -/
private theorem maynardAsymptotics_zero (θ δ : ℝ) (H : Finset ℕ) (hH : H.card = 0)
    (F : (Fin 0 → ℝ) → ℝ) (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile 0 F) :
    ∃ (w : ℕ → ℕ → ℝ) (B : ℕ → ℝ), (∀ N n, 0 ≤ w N n) ∧ (∀ᶠ N in atTop, 0 < B N) ∧
      Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), w N n) / B N) atTop
        (𝓝 (maynardI 0 F)) ∧
      Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount H n : ℝ) * w N n) / B N)
        atTop (𝓝 ((θ / 2 - δ) * ∑ m, maynardJ 0 m F)) := by
  have hI := maynardI_pos_of_isSmoothMaynardProfile hF
  have hH0 : H = ∅ := Finset.card_eq_zero.mp hH
  refine ⟨fun _ _ => 1, fun N => N / maynardI 0 F, fun _ _ => zero_le_one, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hcard : (∑ n ∈ Finset.Ico N (2 * N), (1 : ℝ)) = N := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      push_cast [show 2 * N - N = N by omega]
      ring
    rw [hcard]
    field_simp
  · simp [hH0, primeShiftCount]

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## The first sieve sum in Maynard's Proposition 4.1

With the weights of `MathlibExt.NumberTheory.MaynardSieve.Weights`,
`S₁ = ∑_{N ≤ n < 2N} w_N(n)` satisfies `S₁ / B_N → I_k(F)`: the main term is
`(N / W) Q₁` with `Q₁ / (φ(W) L / W)^k → I_k(F)` (`tendsto_sieveQ₁_div`), and the error
`(∑_d |λ_d|)²` is `O((log N)^a N^{θ - 2δ})`, which is `o(B_N)`.

Source: [J. Maynard, *Small gaps between primes* (Lemmas 5.1 and 6.2)][maynard2015smallgaps]; the
explicit error terms and the normalised limit are derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting

private theorem err_aux {s K ℓ R KB B N : ℝ} {a b : ℕ} (hs0 : 0 ≤ s) (hK0 : 0 ≤ K)
    (hs : s ≤ K * (ℓ ^ a * R)) (hB : 0 < B) (hinv : 1 / B ≤ KB * (ℓ ^ b / N))
    (hR0 : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    s * s / B ≤ K ^ 2 * KB * (ℓ ^ a * ℓ ^ a * ℓ ^ b * (R * R) / N) := by
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := (one_div_pos.mpr hB).le.trans hinv
  calc s * s / B = s * s * (1 / B) := by ring
    _ ≤ (K * (ℓ ^ a * R)) * (K * (ℓ ^ a * R)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ = K ^ 2 * KB * (ℓ ^ a * ℓ ^ a * ℓ ^ b * (R * R) / N) := by ring

/-- **The first sieve sum (Maynard's Proposition 4.1, `S₁`).** Let `F` be a smooth Maynard
profile, `0 < θ/2 - δ < 1/2`, `h : Fin k → ℕ` injective with `hᵢ ≤ h₀`, and `v₀ N` arbitrary.
With `w_N(n) = 1[n ≡ v₀ (W_N)] (∑_{dᵢ ∣ n + hᵢ} λ_d)²` for Maynard's coefficients
`λ = sieveCoeff k F θ δ h₀ N` at level `M_N = sieveLevel θ δ N` and `W_N = (sieveD h₀ N)#`,
`(∑_{N ≤ n < 2N} w_N(n)) / B_N → I_k(F)` with `B_N = sieveNorm k θ δ h₀ N`.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.1, first asymptotic; Lemmas 5.1
and 6.2)][maynard2015smallgaps]; the normalised limit for profiles with closed support in the
interior of `R_k` and `I_k(F) ≠ 0` is derived here. -/
private theorem tendsto_sum_sieveWeight_div_sieveNorm {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ < 1 / 2)
    {h : Fin k → ℕ} (hinj : Function.Injective h) {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀)
    (v₀ : ℕ → ℕ) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
        (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n) /
          sieveNorm k θ δ h₀ N) atTop (𝓝 (maynardI k F)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sum_abs_sieveCoeff_le hF hα (by linarith) h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  refine tendsto_div_of_abs_sub_le
    (g := fun N => ((N : ℝ) / primorial (sieveD h₀ N)) *
      sieveQ₁ k (sieveLevel θ δ N) (sieveCoeff k F θ δ h₀ N))
    (e := fun N => ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
      |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e|) ?_ ?_ ?_ ?_
  · filter_upwards with N
    exact abs_sum_sieveWeight_sub_le (primorial_pos _).ne' hinj
      (fun i => (hh i).trans (le_sieveD h₀ N)) (fun p hp hpD => hp.dvd_primorial_iff.mpr hpD)
      (isSieveSupported_sieveCoeff k F θ δ h₀ N) N
  · have hE := tendsto_sieve_error_ratio h₀ hα 0
    simp only [pow_zero, mul_one] at hE
    have := tendsto_sieveQ₁_div hF (W := fun N => primorial (sieveD h₀ N)) (D := sieveD h₀)
      (L := sieveL θ δ) (fun N => primorial_pos _)
      (fun N p hp hpD => hp.dvd_primorial_iff.mpr hpD) (tendsto_sieveD h₀) (sieveL_pos hα) hE
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNW : (N : ℝ) / primorial (sieveD h₀ N) ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have : (0 : ℝ) < primorial (sieveD h₀ N) := by exact_mod_cast primorial_pos _
      positivity
    simp only [sieveNorm]
    rw [mul_div_mul_left _ _ hNW]
    rfl
  · refine tendsto_zero_of_abs_le_log_pow_mul_rpow_div (C := K ^ 2 * KB)
      (a := (98 + 2 * k) + (98 + 2 * k) + (2 * k + 2)) (β := θ - 2 * δ) (by linarith) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hB := sieveNorm_pos k hα h₀ hN
    have hs0 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), |sieveCoeff k F θ δ h₀ N d| :=
      sum_nonneg fun _ _ => abs_nonneg _
    have hX : (0 : ℝ) < N + 3 := by positivity
    have hRR : ((N : ℝ) + 3) ^ (θ / 2 - δ) * ((N : ℝ) + 3) ^ (θ / 2 - δ) =
        ((N : ℝ) + 3) ^ (θ - 2 * δ) := by
      rw [← Real.rpow_add hX]; ring_nf
    have hℓ : 0 ≤ Real.log ((N : ℝ) + 3) := (zero_le_one).trans (one_le_log_add_three N)
    rw [← Finset.sum_mul_sum, pow_add, pow_add, ← hRR]
    have := err_aux hs0 hK0 (hK N) hB (hKB N hN) (by positivity) hℓ
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs0 hs0) hB.le)]
    exact this
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k hα h₀ hN

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## The prime number theorem on shifted dyadic ranges

From Mathlib's prime number theorem in Chebyshev's form `ψ(x) ~ x`
(`Chebyshev.isEquivalent_psi_id`) this section derives the average `(∑_{n < M} Λ(n)) / M → 1`
over the natural numbers, and, for every fixed shift `h`, the limit
`(∑_{N ≤ n < 2N} Λ(n + h)) / N → 1`. The last statement plays the role of
`X_N = N / log N + O(N / (log N)²)` at the end of Maynard's proof of his Lemma 5.2.

Sources: [H. Davenport, *Multiplicative Number Theory* (Chapter 18)][davenport1980multiplicative];
[J. Maynard, *Small gaps between primes* (proof of Lemma 5.2)][maynard2015smallgaps].
-/

@[expose] public section

open Filter Topology Asymptotics

namespace MathlibExt.NumberTheory.MaynardSieve

/-- **Average of the von Mangoldt function.** Let $\Lambda$ be the von Mangoldt function. Then
$$\frac{1}{M} \sum_{0 \le n < M} \Lambda(n) \to 1$$
as the natural number $M$ tends to infinity.

Source: [H. Davenport, *Multiplicative Number Theory* (Chapter 18)][davenport1980multiplicative],
the prime number theorem in the form $\psi(x) \sim x$; the average over the natural numbers is
derived here. -/
private theorem tendsto_sum_range_vonMangoldt_div :
    Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n) / M)
      atTop (𝓝 1) := by
  have hx1 : (fun x : ℝ => x) ~[atTop] fun x : ℝ => x + 1 :=
    ((IsEquivalent.refl (u := fun x : ℝ => x) (l := atTop)).add_isLittleO
      (isLittleO_const_id_atTop (1 : ℝ))).symm
  have hψ := (Chebyshev.isEquivalent_psi_id.trans hx1).comp_tendsto tendsto_natCast_atTop_atTop
  have hne : ∀ᶠ k : ℕ in atTop, ((fun x : ℝ => x + 1) ∘ ((↑) : ℕ → ℝ)) k ≠ 0 :=
    Eventually.of_forall fun k => (Nat.cast_add_one_pos k).ne'
  have ht := (isEquivalent_iff_tendsto_one hne).mp hψ
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ht.congr fun k => ?_
  simp only [Pi.div_apply, Function.comp_apply, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.range_succ_eq_Icc_zero]
  push_cast
  rfl

/-- **Prime number theorem on shifted dyadic ranges.** Let $\Lambda$ be the von Mangoldt
function and let $h$ be a fixed natural number. Then
$$\frac{1}{N} \sum_{N \le n < 2N} \Lambda(n + h) \to 1$$
as the natural number $N$ tends to infinity. Equivalently,
$\psi(2N + h - 1) - \psi(N + h - 1) \sim N$.

Source: [H. Davenport, *Multiplicative Number Theory* (Chapter 18)][davenport1980multiplicative],
the prime number theorem in the form $\psi(x) \sim x$; the shifted dyadic form is derived
here. -/
private theorem tendsto_sum_Ico_vonMangoldt_add_div (h : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h)) / N)
      atTop (𝓝 1) := by
  set a : ℕ → ℝ := fun M => (∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n) / M
    with ha_def
  have h2 : Tendsto (fun N : ℕ => 2 * N + h) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id
  have h1 : Tendsto (fun N : ℕ => N + h) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id
  have hc : Tendsto (fun N : ℕ => (h : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (h : ℝ)
  have hlim : Tendsto (fun N : ℕ => a (2 * N + h) * (2 + (h : ℝ) / N)
      - a (N + h) * (1 + (h : ℝ) / N)) atTop (𝓝 (1 * (2 + 0) - 1 * (1 + 0))) :=
    ((tendsto_sum_range_vonMangoldt_div.comp h2).mul (tendsto_const_nhds.add hc)).sub
      ((tendsto_sum_range_vonMangoldt_div.comp h1).mul (tendsto_const_nhds.add hc))
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hA : ((2 * N + h : ℕ) : ℝ) ≠ 0 := by positivity
  have hB : ((N + h : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_Ico_add' (fun n => ArithmeticFunction.vonMangoldt n) N (2 * N) h,
    Finset.sum_Ico_eq_sub _ (by omega)]
  simp only [ha_def]
  field_simp
  push_cast
  ring

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## The second sieve sum with von Mangoldt weights

With the weights of `MathlibExt.NumberTheory.MaynardSieve.Weights`, for each shift index `m`,
`(∑_{N ≤ n < 2N} w_N(n) Λ(n + h_m)) / (B_N log N) → (θ/2 - δ) J_k^{(m)}(F)`, assuming the
Elliott–Halberstam estimate at level `θ - δ`. The main term is `(T_m / φ(W)) Q₂` with
`T_m = ∑_{N ≤ n < 2N} Λ(n + h_m)`, `T_m / N → 1` and `Q₂ / (φ(W) L / W)^{k+1} → J_k^{(m)}(F)`
(`tendsto_sieveQ₂_div`); the discrepancy part of the error is controlled by the level of
distribution and the rest by `(∑_d |λ_d|)²`.

Source: [J. Maynard, *Small gaps between primes* (Lemmas 5.2 and 6.3)][maynard2015smallgaps],
there with the prime indicator `χ_ℙ(n + h_m)` and the level of distribution (1.3); the von Mangoldt
version under Polymath8b's dyadic estimate is derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

private theorem sum_sum_mul_add_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (X : ι → ι → ℝ)
    (c : ℝ) :
    ∑ d ∈ s, ∑ e ∈ s, f d * f e * (X d e + c) =
      ∑ d ∈ s, ∑ e ∈ s, f d * f e * X d e + c * (∑ d ∈ s, f d) * (∑ d ∈ s, f d) := by
  rw [mul_assoc c, Finset.sum_mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

private theorem final_aux {E1 B0 S CE N l KB ℓ B KB0 Ks R Kl : ℝ} {a₁ as b : ℕ}
    (hN : 0 < N) (hl : 1 ≤ l) (hB : 0 < B) (hE10 : 0 ≤ E1)
    (hE1 : E1 ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)))
    (hB00 : 0 ≤ B0) (hB0 : B0 ≤ KB0 * ℓ ^ 3) (hS0 : 0 ≤ S) (hS : S ≤ Ks * (ℓ ^ as * R))
    (hinv : 1 / B ≤ KB * (ℓ ^ b / N)) :
    (E1 + B0 * S * S) / (B * l) ≤
      Kl ^ 2 * CE * KB * ℓ ^ (a₁ + a₁ + b) / l ^ (a₁ + a₁ + b + 1) +
        KB0 * Ks ^ 2 * KB * (ℓ ^ (3 + as + as + b) * (R * R) / N) := by
  have hl0 : 0 < l := by linarith
  have hiB : 0 ≤ 1 / B := (one_div_pos.mpr hB).le
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := hiB.trans hinv
  have hX : 0 ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)) := hE10.trans hE1
  have hsplit : (E1 + B0 * S * S) / (B * l) = (E1 * (1 / B) + B0 * S * S * (1 / B)) / l := by
    field_simp
  rw [hsplit, add_div]
  gcongr ?_ + ?_
  · calc E1 * (1 / B) / l ≤ (Kl * ℓ ^ a₁) ^ 2 * (CE * N / l ^ (a₁ + a₁ + b)) *
          (KB * (ℓ ^ b / N)) / l := by gcongr
      _ = Kl ^ 2 * CE * KB * ℓ ^ (a₁ + a₁ + b) / l ^ (a₁ + a₁ + b + 1) := by
          field_simp
          ring
  · have hSS : 0 ≤ B0 * S * S * (1 / B) := by positivity
    have h1 : 0 ≤ KB0 * ℓ ^ 3 := hB00.trans hB0
    have h2 : 0 ≤ Ks * (ℓ ^ as * R) := hS0.trans hS
    have h3 := mul_nonneg h1 h2
    have h4 := mul_nonneg h3 h2
    calc B0 * S * S * (1 / B) / l ≤ B0 * S * S * (1 / B) := div_le_self hSS hl
      _ ≤ (KB0 * ℓ ^ 3) * (Ks * (ℓ ^ as * R)) * (Ks * (ℓ ^ as * R)) * (KB * (ℓ ^ b / N)) := by
          gcongr
      _ = KB0 * Ks ^ 2 * KB * (ℓ ^ (3 + as + as + b) * (R * R) / N) := by ring

private theorem B0_le {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1) (h₀ : ℕ) {N hm : ℕ}
    (hN : 1 ≤ N) (hhm : hm ≤ h₀) :
    ((Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N) *
        Nat.log 2 (2 * N + hm) : ℕ) : ℝ) * Real.log ((2 * N + hm : ℕ) : ℝ) ≤
      (2 * (Real.log ((4 : ℝ) ^ max h₀ 2) + 4)) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) *
        (Real.log ((h₀ : ℝ) + 2) + 1) * Real.log ((N : ℝ) + 3) ^ 3 := by
  have hℓ := one_le_log_add_three N
  have hc : 0 ≤ Real.log ((h₀ : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)])
  have hc4 : 0 ≤ Real.log ((4 : ℝ) ^ max h₀ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hW1 : (1 : ℝ) ≤ primorial (sieveD h₀ N) := by exact_mod_cast primorial_pos _
  have hM1 : (1 : ℝ) ≤ sieveLevel θ δ N := by exact_mod_cast one_le_sieveLevel hα N
  have hMle := sieveLevel_le_add_three hα1 N
  have hWle := primorial_sieveD_le h₀ N
  have hx3 := log_two_mul_add_le h₀ hN hhm
  have hx2 := (natLog_two_le_two_mul_log (2 * N + hm)).trans
    (mul_le_mul_of_nonneg_left hx3 (by norm_num))
  have hx1 := natLog_two_le_two_mul_log
    (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N)
  have hlogWMM : Real.log ((primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N : ℕ) :
      ℝ) ≤ (Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * Real.log ((N : ℝ) + 3) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity)]
    have hlogM : Real.log (sieveLevel θ δ N : ℝ) ≤ Real.log ((N : ℝ) + 3) :=
      Real.log_le_log (by linarith) hMle
    have hlogW : Real.log (primorial (sieveD h₀ N) : ℝ) ≤
        Real.log ((4 : ℝ) ^ max h₀ 2) + 2 * Real.log ((N : ℝ) + 3) := by
      calc Real.log (primorial (sieveD h₀ N) : ℝ) ≤
            Real.log ((4 : ℝ) ^ max h₀ 2 * Real.log ((N : ℝ) + 3) ^ 2) :=
            Real.log_le_log (by linarith) hWle
        _ = Real.log ((4 : ℝ) ^ max h₀ 2) + 2 * Real.log (Real.log ((N : ℝ) + 3)) := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_pow (Real.log ((N : ℝ) + 3)) 2]
            push_cast; ring
        _ ≤ _ := by
            have := Real.log_le_sub_one_of_pos (show 0 < Real.log ((N : ℝ) + 3) by linarith)
            linarith
    nlinarith
  have hx1' := hx1.trans (mul_le_mul_of_nonneg_left hlogWMM (by norm_num))
  have h0a : (0 : ℝ) ≤ Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N *
      sieveLevel θ δ N) := Nat.cast_nonneg _
  have h0b : (0 : ℝ) ≤ Nat.log 2 (2 * N + hm) := Nat.cast_nonneg _
  have h0c : 0 ≤ Real.log ((2 * N + hm : ℕ) : ℝ) := Real.log_natCast_nonneg _
  rw [Nat.cast_mul]
  generalize Real.log ((N : ℝ) + 3) = ℓ at *
  have p1 : 0 ≤ 2 * ((Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * ℓ) := by positivity
  have p2 : 0 ≤ 2 * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ) := by positivity
  calc _ ≤ (2 * ((Real.log ((4 : ℝ) ^ max h₀ 2) + 4) * ℓ)) *
        (2 * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ)) * ((Real.log ((h₀ : ℝ) + 2) + 1) * ℓ) := by
        gcongr
    _ = _ := by ring

private theorem E1_le {k : ℕ} {F : (Fin k → ℝ) → ℝ} {θ δ : ℝ} (h : Fin k → ℕ) (h₀ N : ℕ)
    (m : Fin k) {ϑ lamMax CE A : ℝ}
    (hlam : ∀ d, |sieveCoeff k F θ δ h₀ N d| ≤ lamMax)
    (hWMM : primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N ≤ ⌊(N : ℝ) ^ ϑ⌋₊)
    (hCE : ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ (2 * k) * |shiftDisc N (h m) q (a q)| ≤
          CE * N / Real.log N ^ A) :
    ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
        |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
          (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i))
          else 0) ≤
      lamMax ^ 2 * (CE * N / Real.log N ^ A) := by
  have h1 := sum_good_pairs_le (primorial_pos (sieveD h₀ N)).ne' (squarefree_primorial _)
    (isSieveSupported_sieveCoeff k F θ δ h₀ N) lamMax hlam m (shiftDiscMax N (h m))
    (shiftDiscMax_nonneg N (h m))
  obtain ⟨a, ha, hsa⟩ := exists_shiftDiscMax_eq N (h m)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  calc ∑ q ∈ Finset.Icc 1 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          shiftDiscMax N (h m) q =
      ∑ q ∈ Finset.Icc 1 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          |shiftDisc N (h m) q (a q)| :=
        sum_congr rfl fun q hq => by rw [hsa q (Finset.mem_Icc.mp hq).1]
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) *
          |shiftDisc N (h m) q (a q)| :=
        sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hWMM)
          fun _ _ _ => by positivity
    _ ≤ _ := hCE a ha

/-- **The second sieve sum with von Mangoldt weights (Maynard's Lemma 5.2 with Lemma 6.3).**
Let `F` be a smooth Maynard profile, `0 < δ < θ/2`, `θ ≤ 1`, and assume the Elliott–Halberstam
estimate at level `θ - δ`. Let `h : Fin k → ℕ` be injective with `hᵢ ≤ h₀` and let `v₀ N` make
every `v₀ N + hᵢ` coprime to `W_N = (sieveD h₀ N)#`. With the weights `w_N` of
`tendsto_sum_sieveWeight_div_sieveNorm`, for every `m`,
`(∑_{N ≤ n < 2N} w_N(n) Λ(n + h_m)) / (B_N log N) → (θ/2 - δ) J_k^{(m)}(F)`.

Source: [J. Maynard, *Small gaps between primes* (Lemmas 5.2 and 6.3)][maynard2015smallgaps],
there with the prime indicator `χ_ℙ(n + h_m)`; the von Mangoldt version and the normalised limit
are derived here. -/
private theorem tendsto_sum_sieveWeight_mul_vonMangoldt_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hδ : 0 < δ) (hδθ : δ < θ / 2) (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt (θ - δ)) {h : Fin k → ℕ} (hinj : Function.Injective h)
    {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) {v₀ : ℕ → ℕ}
    (hv₀ : ∀ N i, Nat.Coprime (v₀ N + h i) (primorial (sieveD h₀ N))) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
        (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n *
          ArithmeticFunction.vonMangoldt (n + h m)) / (sieveNorm k θ δ h₀ N * Real.log N))
      atTop (𝓝 ((θ / 2 - δ) * maynardJ k m F)) := by
  have hα : 0 < θ / 2 - δ := by linarith
  have hα1 : θ / 2 - δ ≤ 1 := by linarith
  obtain ⟨Kl, hKl0, hKl⟩ := exists_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨Ks, hKs0, hKs⟩ := exists_sum_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  obtain ⟨CE, hCE⟩ := sum_moebius_sq_mul_card_divisors_pow_mul_abs_shiftDisc_le
    (ϑ := θ - 3 * δ / 2) (θ' := θ - δ) (by linarith) (by linarith) (by linarith) hEH (h m)
    (2 * k) (A := ((98 + k + (98 + k) + (2 * k + 2) : ℕ) : ℝ)) (by positivity)
  refine tendsto_div_of_abs_sub_le
    (g := fun N => (∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m)) /
      Nat.totient (primorial (sieveD h₀ N)) *
        sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N))
    (e := fun N => ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
      |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
        ((if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i)) else 0) +
          (Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N * sieveLevel θ δ N) *
            Nat.log 2 (2 * N + h m) : ℕ) * Real.log (2 * N + h m : ℕ))) ?_ ?_ ?_ ?_
  · filter_upwards with N
    exact abs_sum_sieveWeight_mul_vonMangoldt_sub_le (primorial_pos _).ne' hinj
      (fun i => (hh i).trans (le_sieveD h₀ N)) (fun p hp hpD => hp.dvd_primorial_iff.mpr hpD)
      (hv₀ N) (isSieveSupported_sieveCoeff k F θ δ h₀ N) N m
  · have hT := tendsto_sum_Ico_vonMangoldt_add_div (h m)
    have hQ : Tendsto (fun N => sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N) /
        (((primorial (sieveD h₀ N)).totient : ℝ) / primorial (sieveD h₀ N) * sieveL θ δ N) ^
          (k + 1)) atTop (𝓝 (maynardJ k m F)) :=
      tendsto_sieveQ₂_div hF m (W := fun N => primorial (sieveD h₀ N)) (D := sieveD h₀)
        (L := sieveL θ δ) (fun N => primorial_pos _)
        (fun N => (Nat.prime_two.dvd_primorial_iff).mpr (two_le_sieveD h₀ N))
        (fun N p hp hpD => hp.dvd_primorial_iff.mpr hpD) (tendsto_sieveD h₀) (sieveL_pos hα)
        (fun a => tendsto_sieve_error_ratio h₀ hα a)
    have hl : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 3) / Real.log N) atTop (𝓝 1) := by
      refine tendsto_log_div_log_of_le (c := 4) (by norm_num) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      constructor <;> linarith
    have := (hT.mul hQ).mul (hl.const_mul (θ / 2 - δ))
    rw [show (1 : ℝ) * maynardJ k m F * ((θ / 2 - δ) * 1) = (θ / 2 - δ) * maynardJ k m F by
      ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlN : Real.log N ≠ 0 := (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)).ne'
    have hW0 : (primorial (sieveD h₀ N) : ℝ) ≠ 0 := by
      have := primorial_pos (sieveD h₀ N); positivity
    have hφ0 : ((primorial (sieveD h₀ N)).totient : ℝ) ≠ 0 := by
      have := Nat.totient_pos.mpr (primorial_pos (sieveD h₀ N)); positivity
    have hL0 : Real.log ((N : ℝ) + 3) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_log_add_three N)).ne'
    simp only [sieveNorm]
    generalize sieveQ₂ k (sieveLevel θ δ N) m (sieveCoeff k F θ δ h₀ N) = Q
    generalize ∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m) = T
    rw [sieveL]
    generalize (primorial (sieveD h₀ N) : ℝ) = W at hW0 ⊢
    generalize ((primorial (sieveD h₀ N)).totient : ℝ) = φ at hφ0 ⊢
    generalize Real.log ((N : ℝ) + 3) = ℓ at hL0 ⊢
    generalize Real.log N = l at hlN ⊢
    generalize (N : ℝ) = n at hN0 ⊢
    have hX0 : (φ / W * ((θ / 2 - δ) * ℓ)) ^ k ≠ 0 := pow_ne_zero _ (by
      have := hα.ne'; positivity)
    rw [pow_succ]
    generalize (φ / W * ((θ / 2 - δ) * ℓ)) ^ k = X at hX0 ⊢
    have := hα.ne'
    have : θ - 2 * δ ≠ 0 := (show (0 : ℝ) < θ - 2 * δ by linarith).ne'
    field_simp
  · have ht1 := tendsto_mul_log_add_three_pow_div_log_pow (Kl ^ 2 * CE * KB)
      (98 + k + (98 + k) + (2 * k + 2))
    have ht2 := (tendsto_log_pow_mul_rpow_div (3 + (98 + 2 * k) + (98 + 2 * k) + (2 * k + 2))
      (β := θ - 2 * δ) (by linarith)).const_mul
      ((2 * (Real.log ((4 : ℝ) ^ max h₀ 2) + 4)) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) *
        (Real.log ((h₀ : ℝ) + 2) + 1) * Ks ^ 2 * KB)
    rw [mul_zero] at ht2
    have ht := ht1.add ht2
    rw [add_zero] at ht
    have hWMM := eventually_primorial_mul_sieveLevel_mul_le hδ hδθ h₀
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hB := sieveNorm_pos k hα h₀ (by omega : 1 ≤ N)
      have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
      refine div_nonneg (sum_nonneg fun d _ => sum_nonneg fun e _ => ?_) (by positivity)
      refine mul_nonneg (by positivity) (add_nonneg ?_ (by positivity))
      split_ifs
      · exact shiftDiscMax_nonneg _ _ _
      · exact le_rfl
    · filter_upwards [eventually_ge_atTop 3, hWMM, hCE] with N hN3 hWMMN hCEN
      have hN1 : 1 ≤ N := by omega
      have hB := sieveNorm_pos k hα h₀ hN1
      have hN' : (0 : ℝ) < N := by positivity
      have hlN : 1 ≤ Real.log N := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        linarith [Real.exp_one_lt_d9]
      have hX : (0 : ℝ) < N + 3 := by positivity
      have hRR : ((N : ℝ) + 3) ^ (θ / 2 - δ) * ((N : ℝ) + 3) ^ (θ / 2 - δ) =
          ((N : ℝ) + 3) ^ (θ - 2 * δ) := by
        rw [← Real.rpow_add hX]; ring_nf
      have hE1 := E1_le h h₀ N m (hKl N) hWMMN hCEN
      rw [Real.rpow_natCast] at hE1
      have hE10 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), ∑ e ∈ sieveBox k (sieveLevel θ δ N),
          |sieveCoeff k F θ δ h₀ N d| * |sieveCoeff k F θ δ h₀ N e| *
            (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
              shiftDiscMax N (h m) (primorial (sieveD h₀ N) * ∏ i, Nat.lcm (d i) (e i))
            else 0) := by
        refine sum_nonneg fun d _ => sum_nonneg fun e _ => mul_nonneg (by positivity) ?_
        split_ifs
        · exact shiftDiscMax_nonneg _ _ _
        · exact le_rfl
      have hB0 := B0_le hα hα1 h₀ hN1 (hh m)
      have hB00 : (0 : ℝ) ≤ ((Nat.log 2 (primorial (sieveD h₀ N) * sieveLevel θ δ N *
          sieveLevel θ δ N) * Nat.log 2 (2 * N + h m) : ℕ) : ℝ) *
            Real.log ((2 * N + h m : ℕ) : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
      have hS0 : 0 ≤ ∑ d ∈ sieveBox k (sieveLevel θ δ N), |sieveCoeff k F θ δ h₀ N d| :=
        sum_nonneg fun _ _ => abs_nonneg _
      have := final_aux hN' hlN hB hE10 hE1 hB00 hB0 hS0 (hKs N) (hKB N hN1)
      rw [hRR] at this
      rw [sum_sum_mul_add_eq]
      exact this
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hB := sieveNorm_pos k hα h₀ (by omega : 1 ≤ N)
    have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    positivity

end MathlibExt.NumberTheory.MaynardSieve

end

/-!
## The second sieve sum in Maynard's Proposition 4.1

For each shift index `m`, `∑_{N ≤ n < 2N} 1_ℙ(n + h_m) w_N(n) / B_N → (θ/2 - δ) J_k^{(m)}(F)`,
assuming the Elliott–Halberstam estimate at level `θ - δ`. The von Mangoldt version is
`tendsto_sum_sieveWeight_mul_vonMangoldt_div`; pointwise, `log N · 1_ℙ ≤ Λ ≤ log (2N + h)
(1_ℙ + 1_{proper prime power})`, and proper prime powers contribute `O(N^{3/4 + o(1)})`
because `w_N(n) ≪ N^{1/4 + o(1)}` by the divisor bound.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.1)][maynard2015smallgaps]; the
passage from the von Mangoldt weight to the prime indicator is derived here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

private theorem card_shift_properPrimePow_le (N hm : ℕ) :
    (#{n ∈ Ico N (2 * N) | IsPrimePow (n + hm) ∧ ¬ (n + hm).Prime} : ℝ) ≤
      (Nat.sqrt (2 * N + hm) : ℝ) * (Nat.log 2 (2 * N + hm) : ℝ) := by
  have h1 : #{n ∈ Ico N (2 * N) | IsPrimePow (n + hm) ∧ ¬ (n + hm).Prime} ≤
      #{x ∈ Ico (N + hm) (2 * N + hm) | IsPrimePow x ∧ ¬ x.Prime} := by
    refine Finset.card_le_card_of_injOn (· + hm) (fun n hn => ?_)
      (fun a _ b _ hab => by simpa using hab)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ico] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have h2 := card_filter_properPrimePow_le (Ico (N + hm) (2 * N + hm)) (2 * N + hm)
    (fun x hx => (mem_Ico.mp hx).2.le)
  exact_mod_cast h1.trans h2

private theorem pp_aux {PP c w B KB ℓ N sq lg KL lm Cd Y c34 R34 : ℝ} {a b k : ℕ}
    (hPP : PP ≤ c * w) (hc0 : 0 ≤ c) (hc : c ≤ sq * lg) (hw0 : 0 ≤ w)
    (hw : w ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y) (hB : 0 < B)
    (hinv : 1 / B ≤ KB * (ℓ ^ b / N)) (hsq0 : 0 ≤ sq) (hlg : lg ≤ KL * ℓ)
    (hsqY : sq * Y ≤ c34 * R34) (hlg0 : 0 ≤ lg) (hCd : 0 ≤ Cd) :
    PP / B ≤ c34 * KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) * R34 / N) := by
  have hiB : 0 ≤ 1 / B := (one_div_pos.mpr hB).le
  have hKB : 0 ≤ KB * (ℓ ^ b / N) := hiB.trans hinv
  have hY : 0 ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y := hw0.trans hw
  have hKL : 0 ≤ KL * ℓ := hlg0.trans hlg
  have hA : 0 ≤ (lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) := mul_nonneg (sq_nonneg _) (pow_nonneg hCd _)
  have hsqlg : 0 ≤ sq * lg := hc0.trans hc
  have hcw : 0 ≤ c * w := mul_nonneg hc0 hw0
  calc PP / B = PP * (1 / B) := by ring
    _ ≤ (c * w) * (1 / B) := mul_le_mul_of_nonneg_right hPP hiB
    _ ≤ ((sq * lg) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ ≤ ((sq * (KL * ℓ)) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k) * Y)) * (KB * (ℓ ^ b / N)) := by
        gcongr
    _ = (sq * Y) * (KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N)) := by ring
    _ ≤ (c34 * R34) * (KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N)) := by
        refine mul_le_mul_of_nonneg_right hsqY ?_
        have : 0 ≤ KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N) := by
          have h' : KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) / N) =
              (KL * ℓ) * ((lm * ℓ ^ a) ^ 2 * Cd ^ (2 * k)) * (KB * (ℓ ^ b / N)) := by ring
          rw [h']
          exact mul_nonneg (mul_nonneg hKL hA) hKB
        exact this
    _ = c34 * KL * lm ^ 2 * Cd ^ (2 * k) * KB * (ℓ ^ (1 + a + a + b) * R34 / N) := by ring

/-- **Proper prime powers are negligible.** Let `F` be a smooth Maynard profile,
`0 < θ/2 - δ ≤ 1`, `hᵢ ≤ h₀` and `v₀ N` arbitrary. For every `m`, the contribution of the `n`
with `n + h_m` a proper prime power is `o(B_N)`:
`(∑_{N ≤ n < 2N} 1[n + h_m proper prime power] w_N(n)) / B_N → 0`.

Source: derived here. Maynard's sums use the prime indicator, so no prime powers occur there. -/
private theorem tendsto_sum_properPrimePow_mul_sieveWeight_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hα : 0 < θ / 2 - δ) (hα1 : θ / 2 - δ ≤ 1)
    {h : Fin k → ℕ} {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) (v₀ : ℕ → ℕ) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N),
        (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n) / sieveNorm k θ δ h₀ N) atTop (𝓝 0) := by
  have hk : 0 < k := m.pos
  obtain ⟨Kl, hKl0, hKl⟩ := exists_abs_sieveCoeff_le hF hα hα1 h₀
  obtain ⟨KB, hKB0, hKB⟩ := exists_one_div_sieveNorm_le k hα h₀
  have hε0 : (0 : ℝ) < 1 / (8 * k) := by positivity
  obtain ⟨Cd, hCd0, hCd⟩ := card_divisors_le_mul_rpow hε0
  have hc1 : (1 : ℝ) ≤ (h₀ : ℝ) + 2 := by linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  refine tendsto_zero_of_abs_le_log_pow_mul_rpow_div
    (C := ((h₀ : ℝ) + 2) ^ (3 / 4 : ℝ) * (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) * Kl ^ 2 *
      Cd ^ (2 * k) * KB) (a := 1 + (98 + k) + (98 + k) + (2 * k + 2)) (β := 3 / 4)
    (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hB := sieveNorm_pos k hα h₀ hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X : ℝ := ((2 * N + h₀ : ℕ) : ℝ) with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; push_cast; linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  set lm : ℝ := Kl * Real.log ((N : ℝ) + 3) ^ (98 + k) with hlm
  have hlm0 : 0 ≤ lm := by
    have := one_le_log_add_three N
    positivity
  set wmax : ℝ := (lm * (Cd * X ^ (1 / (8 * k) : ℝ)) ^ k) ^ 2 with hwmax
  have hw : ∀ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N)
      h (sieveCoeff k F θ δ h₀ N) n ≤ wmax := by
    intro n hn
    have hn' := mem_Ico.mp hn
    refine (sieveWeight_le h _ lm (hKl N) n (fun i => by omega)).trans ?_
    have hprod : ∏ i, ((n + h i).divisors.card : ℝ) ≤ (Cd * X ^ (1 / (8 * k) : ℝ)) ^ k := by
      calc ∏ i, ((n + h i).divisors.card : ℝ) ≤ ∏ _i : Fin k, Cd * X ^ (1 / (8 * k) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            refine (hCd (n + h i) (by omega)).trans ?_
            gcongr
            rw [hX]
            have := hh i
            exact_mod_cast (show n + h i ≤ 2 * N + h₀ by omega)
        _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
    have h0 : 0 ≤ ∏ i, ((n + h i).divisors.card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact pow_le_pow_left₀ (mul_nonneg hlm0 h0) (mul_le_mul_of_nonneg_left hprod hlm0) 2
  have hwmax0 : 0 ≤ wmax := sq_nonneg _
  have hPP : ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n ≤
      (#{n ∈ Ico N (2 * N) | IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime} : ℝ) * wmax := by
    calc _ ≤ ∑ n ∈ Ico N (2 * N),
          (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) * wmax :=
          sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hw n hn) (by split_ifs <;> norm_num)
      _ = _ := by rw [← sum_mul, sum_boole]
  have hPP0 : 0 ≤ ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n :=
    sum_nonneg fun n _ => mul_nonneg (by split_ifs <;> norm_num) (sieveWeight_nonneg _ _ _ _ _ _)
  have hcard := card_shift_properPrimePow_le N (h m)
  have hX' : ((2 * N + h m : ℕ) : ℝ) ≤ X := by
    rw [hX]; have := hh m; exact_mod_cast (show 2 * N + h m ≤ 2 * N + h₀ by omega)
  have hsq : (Nat.sqrt (2 * N + h m) : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hX')
  have hlg : (Nat.log 2 (2 * N + h m) : ℝ) ≤
      (2 * (Real.log ((h₀ : ℝ) + 2) + 1)) * Real.log ((N : ℝ) + 3) := by
    have := (natLog_two_le_two_mul_log (2 * N + h m)).trans
      (mul_le_mul_of_nonneg_left (log_two_mul_add_le h₀ hN (hh m)) (by norm_num))
    linarith
  have hwmax' : wmax ≤ (Kl * Real.log ((N : ℝ) + 3) ^ (98 + k)) ^ 2 * Cd ^ (2 * k) *
      X ^ (1 / 4 : ℝ) := by
    have hXε : (X ^ (1 / (8 * k) : ℝ)) ^ (2 * k) = X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by linarith)]
      congr 1
      push_cast
      field_simp
      ring
    rw [hwmax, hlm, ← hXε]
    ring_nf
    exact le_rfl
  have hsqY : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) ≤
      ((h₀ : ℝ) + 2) ^ (3 / 4 : ℝ) * ((N : ℝ) + 3) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by linarith), ← Real.mul_rpow (by linarith) (by positivity)]
    norm_num
    refine Real.rpow_le_rpow (by linarith) ?_ (by norm_num)
    rw [hX]; push_cast; nlinarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
  rw [abs_of_nonneg (div_nonneg hPP0 hB.le)]
  have hc0 : (0 : ℝ) ≤ #{n ∈ Ico N (2 * N) | IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime} :=
    Nat.cast_nonneg _
  have hsqY' := (mul_le_mul_of_nonneg_right hsq (by positivity)).trans hsqY
  have := pp_aux hPP hc0 hcard hwmax0 hwmax' hB (hKB N hN) (Nat.cast_nonneg _) hlg hsqY'
    (Nat.cast_nonneg _) hCd0.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The second sieve sum (Maynard's Proposition 4.1, `S₂`), one shift at a time.** Let `F`
be a smooth Maynard profile, `0 < δ < θ/2`, `θ ≤ 1`, and assume the Elliott–Halberstam estimate
at level `θ - δ`. Let `h : Fin k → ℕ` be injective with `hᵢ ≤ h₀` and let `v₀ N` make every
`v₀ N + hᵢ` coprime to `W_N = (sieveD h₀ N)#`. With the weights `w_N` and the normalisation
`B_N` of `tendsto_sum_sieveWeight_div_sieveNorm`, for every `m`,
`(∑_{N ≤ n < 2N} 1_ℙ(n + h_m) w_N(n)) / B_N → (θ/2 - δ) J_k^{(m)}(F)`.

Source: [J. Maynard, *Small gaps between primes* (Proposition 4.1, second asymptotic; Lemmas 5.2
and 6.3)][maynard2015smallgaps]; the normalised limit, one shift at a time, for profiles with
closed support in the interior of `R_k`, `I_k(F) ≠ 0` and possibly vanishing `J_k^{(m)}(F)`, is
derived here. -/
private theorem tendsto_sum_indicator_prime_mul_sieveWeight_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : IsSmoothMaynardProfile k F) {θ δ : ℝ} (hδ : 0 < δ) (hδθ : δ < θ / 2) (hθ1 : θ ≤ 1)
    (hEH : ElliottHalberstamAt (θ - δ)) {h : Fin k → ℕ} (hinj : Function.Injective h)
    {h₀ : ℕ} (hh : ∀ i, h i ≤ h₀) {v₀ : ℕ → ℕ}
    (hv₀ : ∀ N i, Nat.Coprime (v₀ N + h i) (primorial (sieveD h₀ N))) (m : Fin k) :
    Tendsto (fun N => (∑ n ∈ Ico N (2 * N), (if (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n) / sieveNorm k θ δ h₀ N)
      atTop (𝓝 ((θ / 2 - δ) * maynardJ k m F)) := by
  have hα : 0 < θ / 2 - δ := by linarith
  refine tendsto_div_of_log_squeeze
    (S := fun N => ∑ n ∈ Ico N (2 * N), sieveWeight (sieveLevel θ δ N)
      (primorial (sieveD h₀ N)) (v₀ N) h (sieveCoeff k F θ δ h₀ N) n *
        ArithmeticFunction.vonMangoldt (n + h m))
    (PP := fun N => ∑ n ∈ Ico N (2 * N),
      (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then (1 : ℝ) else 0) *
        sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n)
    (G := fun N => Real.log ((2 * N + h m : ℕ) : ℝ)) (l := fun N => Real.log N) ?_ ?_
    (tendsto_sum_sieveWeight_mul_vonMangoldt_div hF hδ hδθ hθ1 hEH hinj hh hv₀ m)
    (tendsto_sum_properPrimePow_mul_sieveWeight_div hF hα (by linarith) hh v₀ m) ?_ ?_ ?_
  · filter_upwards with N
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    calc Real.log N * ((if (n + h m).Prime then (1 : ℝ) else 0) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n) =
        (Real.log N * (if (n + h m).Prime then (1 : ℝ) else 0)) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n := by ring
      _ ≤ ArithmeticFunction.vonMangoldt (n + h m) *
          sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
            (sieveCoeff k F θ δ h₀ N) n :=
        mul_le_mul_of_nonneg_right (log_mul_indicator_prime_le_vonMangoldt (mem_Ico.mp hn).1)
          (sieveWeight_nonneg _ _ _ _ _ _)
      _ = _ := mul_comm _ _
  · filter_upwards with N
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hw := sieveWeight_nonneg (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
      (sieveCoeff k F θ δ h₀ N) n
    calc _ ≤ sieveWeight (sieveLevel θ δ N) (primorial (sieveD h₀ N)) (v₀ N) h
          (sieveCoeff k F θ δ h₀ N) n * (Real.log ((2 * N + h m : ℕ) : ℝ) *
            ((if (n + h m).Prime then 1 else 0) +
              (if IsPrimePow (n + h m) ∧ ¬ (n + h m).Prime then 1 else 0))) :=
          mul_le_mul_of_nonneg_left (vonMangoldt_le_log_mul_indicator (mem_Ico.mp hn).2) hw
      _ = _ := by ring
  · refine tendsto_log_div_log_of_le (c := 2 + h m) (by linarith [(Nat.cast_nonneg (h m) :
      (0 : ℝ) ≤ h m)]) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) ≤ h m := Nat.cast_nonneg _
    push_cast
    constructor <;> nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k hα h₀ hN
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact Real.log_pos (by exact_mod_cast hN)

end MathlibExt.NumberTheory.MaynardSieve

end

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard MathlibExt.NumberTheory.MaynardSieve
open MetaMathlibExt.NumberTheory.PrimeCounting
  WantedExt.NumberTheory.Polymath8b

/-- **Maynard's sieve asymptotics from a level of distribution.** Let `0 < θ ≤ 1` and suppose
that the Elliott–Halberstam estimate holds at every level `θ'` with `0 < θ' < θ`. Then Maynard's
sieve asymptotics hold at level `θ`: for every `k ≥ 0`, every admissible set `H` of `k`
non-negative integers, every smooth Maynard profile `F` (infinitely differentiable, closed
support in the interior of the simplex `R_k`, `I_k(F) ≠ 0`; the marginal integrals
`J_k^{(m)}(F)` may vanish) and every `0 < δ < θ/2` there are weights `w_N(n) ≥ 0` and
normalisations `B(N)`, with `B(N) > 0` for all large `N`, such that
`(1/B) ∑_{N ≤ n < 2N} w_N(n) → I_k(F)` and
`(1/B) ∑_{N ≤ n < 2N} (∑_{h ∈ H} 1_ℙ(n + h)) w_N(n) → (θ/2 - δ) ∑_m J_k^{(m)}(F)`.

Sources: [J. Maynard, *Small gaps between primes* (Proposition 4.1; Lemmas 6.2 and
6.3)][maynard2015smallgaps]; [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded
intervals containing many primes* (Claim 2.2)][polymath2014variants] for the hypothesis. The
extensions to vanishing `J_k^{(m)}(F)` and to `k = 0` are derived here.

Source claims: Maynard's Proposition 4.1 concerns his specific sieve weights for a fixed smooth
`F` supported on `R_k` with `I_k(F) ≠ 0` and `J_k^{(m)}(F) ≠ 0` for each `m`, assumes the primes
have level of distribution `θ` in the sense of his (1.3), and states
`S₁ = (1 + o(1)) φ(W)^k N (log R)^k I_k(F) / W^{k+1}` and
`S₂ = (1 + o(1)) φ(W)^k N (log R)^{k+1} ∑_m J_k^{(m)}(F) / (W^{k+1} log N)` with
`R = N^{θ/2 - δ}`. -/
theorem maynardAsymptotics_of_level (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlevel : ∀ θ' : ℝ, 0 < θ' → θ' < θ →
      WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ') :
    MathlibExt.NumberTheory.MaynardSieve.MaynardAsymptotics θ := by
  intro k H hHk hadm F hF δ hδ hδθ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact maynardAsymptotics_zero θ δ H hHk F hF
  have hmem : ∀ i, H.orderEmbOfFin hHk i ∈ H := fun i => H.orderEmbOfFin_mem hHk i
  have hinj : Function.Injective fun i => H.orderEmbOfFin hHk i :=
    (H.orderEmbOfFin hHk).injective
  have hh : ∀ i, H.orderEmbOfFin hHk i ≤ H.sup id := fun i => Finset.le_sup (f := id) (hmem i)
  have hadm' : ∀ p : ℕ, p.Prime →
      ∃ r : ZMod p, ∀ i, ((H.orderEmbOfFin hHk i : ℕ) : ZMod p) ≠ r := by
    intro p hp
    obtain ⟨r, hr⟩ := hadm p hp
    refine ⟨r, fun i => ?_⟩
    have := hr (H.orderEmbOfFin hHk i : ℤ) (Finset.mem_image_of_mem _ (hmem i))
    simpa using this
  choose v₀ hv₀ using fun N =>
    exists_forall_coprime_add_primorial (fun i => H.orderEmbOfFin hHk i) hadm' (sieveD (H.sup id) N)
  have hEH : ElliottHalberstamAt (θ - δ) :=
    hlevel (θ - δ) (sub_pos.mpr (hδθ.trans (half_lt_self hθ))) (by linarith)
  refine ⟨fun N n => sieveWeight (sieveLevel θ δ N) (primorial (sieveD (H.sup id) N)) (v₀ N)
      (fun i => H.orderEmbOfFin hHk i) (sieveCoeff k F θ δ (H.sup id) N) n,
    sieveNorm k θ δ (H.sup id), fun N n => sieveWeight_nonneg _ _ _ _ _ _, ?_,
    tendsto_sum_sieveWeight_div_sieveNorm hF (by linarith) (by linarith) hinj hh v₀, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sieveNorm_pos k (by linarith) _ hN
  · have hcount : ∀ n, (primeShiftCount H n : ℝ) =
        ∑ i, if (n + H.orderEmbOfFin hHk i).Prime then (1 : ℝ) else 0 := by
      intro n
      unfold primeShiftCount
      rw [Finset.card_filter]
      push_cast
      conv_lhs => rw [← H.map_orderEmbOfFin_univ hHk]
      rw [Finset.sum_map]
      rfl
    have := tendsto_finsetSum Finset.univ fun m _ =>
      tendsto_sum_indicator_prime_mul_sieveWeight_div hF hδ hδθ hθ1 hEH hinj hh hv₀ m
    rw [← Finset.mul_sum] at this
    refine this.congr' (Eventually.of_forall fun N => ?_)
    simp only
    rw [← Finset.sum_div]
    congr 1
    simp only [hcount, Finset.sum_mul]
    exact Finset.sum_comm

end MathlibExt.NumberTheory.MaynardSieve
