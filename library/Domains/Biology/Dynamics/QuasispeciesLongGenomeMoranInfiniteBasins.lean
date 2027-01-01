/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.QuasispeciesLongGenome
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Basins of attraction of the infinite deterministic Moran quasispecies model

In the notation of `Domains.Biology.Dynamics.QuasispeciesLongGenome`, the infinite deterministic
Moran model is `yₖ ↦ ∑_{i ≤ k} yᵢ f(i) e^{-a} a^{k-i}/(k-i)! / ∑ᵢ yᵢ f(i)`. For `a > 0` and
positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, this module determines the
basin of each stationary probability vector `ρⁱ`, `i ∈ I(f)`, and shows that outside every basin
every coordinate tends to `0` when `f(i) e^{-a} ≠ 1` for every strict record `i` from the right.

## Main statements

* `moran_infinite_basins`: for `i ∈ I(f)`, the orbit converges coordinatewise to `ρⁱ` iff the
  initial vector satisfies the basin condition `InBasin`, and then it converges in `ℓ¹`;
  outside every basin, under the extra hypothesis, every coordinate tends to `0`.

## Proof outline

Let `i₀` be the first index with `yᵢ₀(0) > 0`. Coordinates below `i₀` stay `0` and all
coordinates from `i₀` on are positive after one step. In the basin of `b ∈ I(f)` (the smallest
element of `I(f)` that is at least `i₀`), `f(k) ≤ f(b)` for `k ≥ i₀`. The ratios `yₖ(n) / y_b(n)`
solve a closed recursion, and by induction on `k` they converge to `ρᵇₖ / ρᵇ_b`; a tail estimate,
using `f(k) → 1 < f(b) e^{-a}`, shows that their sum converges to `1 / ρᵇ_b`. Outside every
basin, assuming that no strict record `i` from the right has `f(i) e^{-a} = 1`, `f(k) e^{-a}` stays
below some `θ < 1` for `k ≥ i₀`, and the ratios of the coordinates to the mass far out, where
`f > θ`, tend to `0`. Convergence in `ℓ¹` follows from coordinatewise convergence
of probability vectors (Scheffé's lemma, through dominated convergence).

## References

* J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017):
  Section 2 (the model (DM∞)) and the sentence after Theorem 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted

open Domains.Biology.Dynamics.QuasispeciesLongGenome Filter Topology
open scoped lp

/-- **Basin condition of the infinite quasispecies system.** For fitnesses `f : ℕ → ℝ`, a real
`a`, a sequence `y₀ : ℕ → ℝ` and an index `i`, let `I(f)` be the set of `j` with
`f(j) e^{-a} > 1` and `f(m) < f(j)` for all `m > j`, and let `i⁻` be the largest element of
`I(f)` smaller than `i`, or `-1` if there is none. The condition is that `y₀ₖ = 0` for every
`k ≤ i⁻` and `y₀ₘ > 0` for some `m` with `i⁻ < m ≤ i`.

Dalmau (2017), Theorem 3.1, uses this condition for `i = i_h ∈ I(f) = {i₁ < ⋯ < i_N}`, where
`i⁻ = i_{h-1}` with the convention `i₀ = -1`, for `a > 0` and fitnesses satisfying
Assumption (B): `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Theorem 3.1. -/
def InBasin (f : ℕ → ℝ) (a : ℝ) (y₀ : ℕ → ℝ) (i : ℕ) : Prop :=
  (∀ j ∈ recordSet f a, j < i → ∀ k ≤ j, y₀ k = 0) ∧
    ∃ m ≤ i, 0 < y₀ m ∧ ∀ j ∈ recordSet f a, j < i → j < m

/-! ### Poisson weights and the convolution -/

-- The Poisson weight `e^{-a} aᵐ / m!`.
private noncomputable def pw (a : ℝ) (m : ℕ) : ℝ := Real.exp (-a) * a ^ m / m.factorial

-- The numerator `∑_{i ≤ k} yᵢ f(i) e^{-a} a^{k-i}/(k-i)!` of the Moran map.
private noncomputable def conv (f : ℕ → ℝ) (a : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), y i * f i * pw a (k - i)

private theorem pw_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : 0 ≤ pw a m := by
  unfold pw
  positivity

private theorem pw_pos {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < pw a m := by
  unfold pw
  positivity

private theorem hasSum_pw {a : ℝ} (ha : 0 ≤ a) : HasSum (pw a) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure (Real.toNNReal a)
  have h2 : HasSum (fun m : ℕ => Real.exp (-a) * a ^ m / m.factorial) 1 := by
    simpa [Real.coe_toNNReal a ha] using h
  exact h2

private theorem hasSum_conv {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) {y : ℕ → ℝ}
    (hs : Summable fun j => ‖y j * f j‖) : HasSum (conv f a y) (∑' j, y j * f j) := by
  have hp := hasSum_pw ha
  have hpn : Summable fun m : ℕ => ‖pw a m‖ :=
    hp.summable.congr fun m => (Real.norm_of_nonneg (pw_nonneg ha m)).symm
  have h := hasSum_sum_range_mul_of_summable_norm hs hpn
  rwa [hp.tsum_eq, mul_one] at h

private theorem conv_succ (f : ℕ → ℝ) (a : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    conv f a y k = f k * Real.exp (-a) * y k +
      ∑ i ∈ Finset.range k, y i * f i * pw a (k - i) := by
  rw [conv, Finset.sum_range_succ, Nat.sub_self]
  simp only [pw, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  ring

private theorem conv_smul (f : ℕ → ℝ) (a c : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    conv f a (fun i => c * y i) k = c * conv f a y k := by
  simp only [conv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem conv_nonneg {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (k : ℕ) : 0 ≤ conv f a y k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hy i) (hf0 i).le) (pw_nonneg ha _)

private theorem le_conv {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) {i k : ℕ} (hik : i ≤ k) :
    y i * f i * pw a (k - i) ≤ conv f a y k :=
  Finset.single_le_sum (f := fun i => y i * f i * pw a (k - i))
    (fun j _ => mul_nonneg (mul_nonneg (hy j) (hf0 j).le) (pw_nonneg ha _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hik))

-- `∑_{k < K} ∑_{i ≤ k} yᵢ f(i) pₖ₋ᵢ ≤ ∑_{i < K} yᵢ f(i)` for `y ≥ 0`.
private theorem sum_conv_le {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    {y : ℕ → ℝ} (hy : ∀ k, 0 ≤ y k) (K : ℕ) :
    ∑ k ∈ Finset.range K, conv f a y k ≤ ∑ i ∈ Finset.range K, y i * f i := by
  simp only [conv]
  rw [Finset.sum_range_diag_flip K (fun i m => y i * f i * pw a m)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  calc y i * f i * ∑ m ∈ Finset.range (K - i), pw a m ≤ y i * f i * 1 :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun m _ => pw_nonneg ha m) (hasSum_pw ha))
          (mul_nonneg (hy i) (hf0 i).le)
    _ = y i * f i := mul_one _

/-! ### General facts -/

private theorem exists_abs_le_of_tendsto {f : ℕ → ℝ} (hlim : Tendsto f atTop (𝓝 1)) :
    ∃ B, ∀ k, |f k| ≤ B := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto f hlim).exists_norm_le
  exact ⟨B, fun k => hB _ ⟨k, rfl⟩⟩

private theorem summable_norm_mul {f : ℕ → ℝ} {y : ℕ → ℝ} (hy : Summable y)
    (hy0 : ∀ k, 0 ≤ y k) {B : ℝ} (hB : ∀ k, |f k| ≤ B) : Summable fun j => ‖y j * f j‖ :=
  (hy.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hy0 j)]
    exact mul_le_mul_of_nonneg_left (hB j) (hy0 j)

private theorem exists_pos_of_hasSum_one {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k) (hy1 : HasSum y 1) :
    ∃ k, 0 < y k := by
  by_contra h
  push Not at h
  have : HasSum y 0 := by
    rw [show y = 0 from funext fun k => le_antisymm (h k) (hy0 k)]
    exact hasSum_zero
  exact one_ne_zero (hy1.unique this)

private theorem mean_pos {f : ℕ → ℝ} (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, |f k| ≤ B)
    {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k) (hy1 : HasSum y 1) : 0 < ∑' i, y i * f i := by
  obtain ⟨k, hk⟩ := exists_pos_of_hasSum_one hy0 hy1
  exact (summable_norm_mul hy1.summable hy0 hB).of_norm.tsum_pos
    (fun i => mul_nonneg (hy0 i) (hf0 i).le) k (mul_pos hk (hf0 k))

private theorem mean_eq_of_field {f : ℕ → ℝ} {a : ℝ} {y : ℕ → ℝ} {i : ℕ}
    (hzero : ∀ k < i, y k = 0) (hi : 0 < y i)
    (hfield : infiniteField f a y i = 0) : ∑' j, y j * f j = f i * Real.exp (-a) := by
  have h : ∑ j ∈ Finset.range (i + 1), y j * f j *
      (Real.exp (-a) * a ^ (i - j) / (i - j).factorial) = y i * (f i * Real.exp (-a)) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hzero j (Finset.mem_range.1 hj)]; ring]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have h2 := sub_eq_zero.1 hfield
  rw [h] at h2
  exact (mul_left_cancel₀ hi.ne' h2).symm

-- The last maximizer of `f` on `[k, K]`.
private theorem exists_last_max (f : ℕ → ℝ) {k K : ℕ} (hkK : k ≤ K) :
    ∃ b, k ≤ b ∧ b ≤ K ∧ (∀ j, k ≤ j → j ≤ K → f j ≤ f b) ∧
      ∀ j, b < j → j ≤ K → f j < f b := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc k K) f
    ⟨k, Finset.mem_Icc.2 ⟨le_rfl, hkK⟩⟩
  set S := (Finset.Icc k K).filter (fun j => f j = f m) with hS
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
  have hb' := Finset.mem_filter.1 (Finset.max'_mem S hSne)
  have hb : (k ≤ S.max' hSne ∧ S.max' hSne ≤ K) ∧ f (S.max' hSne) = f m :=
    ⟨Finset.mem_Icc.1 hb'.1, hb'.2⟩
  refine ⟨S.max' hSne, hb.1.1, hb.1.2, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
  · rw [hb.2]
    exact hmax j (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
  · have hle : f j ≤ f (S.max' hSne) := by
      rw [hb.2]
      exact hmax j (Finset.mem_Icc.2 ⟨by omega, hj2⟩)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hjS : j ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hj2⟩, heq.trans hb.2⟩
    exact absurd (Finset.le_max' S j hjS) (not_le.2 hj1)

/-! ### Linear recursive inequalities -/

-- If `xₙ₊₁ ≤ q xₙ + βₙ` with `0 ≤ q < 1` and `βₙ → B`, then eventually `xₙ ≤ B/(1-q) + δ`.
private theorem eventually_le_of_rec {x β : ℕ → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : Tendsto β atTop (𝓝 B)) (hx : ∀ n, x (n + 1) ≤ q * x n + β n) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in atTop, x n ≤ B / (1 - q) + δ := by
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hβ.eventually (ge_mem_nhds (show B < B + δ * (1 - q) / 2 by nlinarith)))
  set L := B / (1 - q) + δ / 2 with hL
  have hL' : (1 - q) * L = B + δ * (1 - q) / 2 := by
    rw [hL]
    field_simp
  have hstep : ∀ m, x (N + m) - L ≤ q ^ m * |x N - L| := by
    intro m
    induction m with
    | zero => simpa using le_abs_self (x N - L)
    | succ m ih =>
      have h1 := hx (N + m)
      have h2 := hN (N + m) (by omega)
      have h3 : x (N + m + 1) - L ≤ q * (x (N + m) - L) := by linarith
      calc x (N + (m + 1)) - L = x (N + m + 1) - L := rfl
        _ ≤ q * (x (N + m) - L) := h3
        _ ≤ q * (q ^ m * |x N - L|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (m + 1) * |x N - L| := by ring
  have hlim : Tendsto (fun m => q ^ m * |x N - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |x N - L|
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (half_pos hδ)))
  refine eventually_atTop.2 ⟨N + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := hstep (M + m)
  have h2 := hM (M + m) (by omega)
  rw [← add_assoc] at h1
  linarith

private theorem tendsto_zero_of_rec {s β : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : Tendsto β atTop (𝓝 0)) (hs : ∀ n, |s (n + 1)| ≤ q * |s n| + β n) :
    Tendsto s atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_le_of_rec (x := fun n => |s n|) hq0 hq1 hβ hs (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [zero_div, zero_add] at this
  rw [Real.dist_eq, sub_zero]
  linarith

private theorem tendsto_zero_of_rec' {x β : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hβ : Tendsto β atTop (𝓝 0)) (hx0 : ∀ n, 0 ≤ x n) (hx : ∀ n, x (n + 1) ≤ q * x n + β n) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_rec hq0 hq1 hβ fun n => by
    rw [abs_of_nonneg (hx0 _), abs_of_nonneg (hx0 _)]
    exact hx n

-- If `xₙ ≥ 0` and `xₙ₊₁ (l + c xₙ) ≤ l xₙ + gₙ` with `l, c > 0` and `gₙ → 0`, then `xₙ → 0`.
private theorem tendsto_zero_of_rec_head {x g : ℕ → ℝ} {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hg : Tendsto g atTop (𝓝 0)) (hx0 : ∀ n, 0 ≤ x n)
    (hx : ∀ n, x (n + 1) * (l + c * x n) ≤ l * x n + g n) : Tendsto x atTop (𝓝 0) := by
  have key : ∀ ε > 0, ∀ᶠ n in atTop, x n ≤ ε := by
    intro ε hε
    set s := min (ε / 2) (c * ε ^ 2 / (4 * l)) with hs
    set δ := min (l * ε) (c * ε ^ 2 / 4) with hδ
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hs1 : s ≤ ε / 2 := min_le_left _ _
    have hs2 : s * (4 * l) ≤ c * ε ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hδ1 : δ ≤ l * ε := min_le_left _ _
    have hδ2 : δ ≤ c * ε ^ 2 / 4 := min_le_right _ _
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (ge_mem_nhds hδ0))
    have hA : ∀ n, N ≤ n → x n ≤ ε → x (n + 1) ≤ ε := by
      intro n hn hxn
      have h1 := hx n
      have h2 := hN n hn
      have hpos : 0 < l + c * x n := by have := hx0 n; positivity
      have h4 : ε * δ ≤ ε * (l * (ε - x n) + c * ε * x n) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxn) (sub_nonneg.2 hδ1),
          mul_nonneg (hx0 n) (show 0 ≤ c * ε ^ 2 - δ by nlinarith)]
      have h5 := le_of_mul_le_mul_left h4 hε
      have h3 : x (n + 1) * (l + c * x n) ≤ ε * (l + c * x n) := by nlinarith
      exact le_of_mul_le_mul_right h3 hpos
    have hB : ∀ n, N ≤ n → ε < x n → x (n + 1) ≤ x n - s := by
      intro n hn hxn
      have h1 := hx n
      have h2 := hN n hn
      have hpos : 0 < l + c * x n := by have := hx0 n; positivity
      have h6 : ε * (ε / 2) ≤ x n * (x n - s) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hxn.le) (show 0 ≤ x n - s by linarith)]
      have h7 : c * (ε * (ε / 2)) ≤ c * (x n * (x n - s)) := mul_le_mul_of_nonneg_left h6 hc.le
      have h3 : x (n + 1) * (l + c * x n) ≤ (x n - s) * (l + c * x n) := by nlinarith
      exact le_of_mul_le_mul_right h3 hpos
    have hex : ∃ M, N ≤ M ∧ x M ≤ ε := by
      by_contra hcon
      push Not at hcon
      have hdec : ∀ m : ℕ, x (N + m) ≤ x N - m * s := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have := hB (N + m) (by omega) (hcon _ (by omega))
          push_cast
          calc x (N + (m + 1)) = x (N + m + 1) := rfl
            _ ≤ x N - (m + 1) * s := by linarith
      obtain ⟨m, hm⟩ := exists_nat_gt (x N / s)
      have h1 := hdec m
      have h2 := hx0 (N + m)
      have h3 : x N < m * s := by rwa [div_lt_iff₀ hs0] at hm
      linarith
    obtain ⟨M, hNM, hM⟩ := hex
    refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hM
    | succ n hn ih => exact hA n (hNM.trans hn) ih
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (hx0 n),
    fun a ha => (key (a / 2) (half_pos ha)).mono fun n hn => by linarith⟩

/-! ### The Moran orbit -/

section Orbit

variable {f : ℕ → ℝ} {a : ℝ} {y : ℕ → ℕ → ℝ}

private theorem moran_prob (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, |f k| ≤ B)
    (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hy : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i) :
    ∀ n, (∀ k, 0 ≤ y n k) ∧ HasSum (y n) 1 := by
  intro n
  induction n with
  | zero => exact ⟨hy0, hy1⟩
  | succ n ih =>
    have hm := mean_pos hf0 hB ih.1 ih.2
    refine ⟨fun k => ?_, ?_⟩
    · rw [hy n k]
      exact div_nonneg (conv_nonneg ha hf0 ih.1 k) hm.le
    · have h := (hasSum_conv ha (summable_norm_mul ih.2.summable ih.1 hB)).div_const
        (∑' i, y n i * f i)
      rw [div_self hm.ne'] at h
      convert h using 1
      exact funext (hy n)

private theorem moran_zero {i0 : ℕ} (hyz : ∀ k < i0, y 0 k = 0)
    (hy : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i) :
    ∀ n, ∀ k < i0, y n k = 0 := by
  intro n
  induction n with
  | zero => exact hyz
  | succ n ih =>
    intro k hk
    rw [hy n k, conv, Finset.sum_eq_zero fun i hi => by
      rw [ih i (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hk)]; ring,
      zero_div]

private theorem moran_pos (ha : 0 < a) (hf0 : ∀ k, 0 < f k) {B : ℝ} (hB : ∀ k, |f k| ≤ B)
    (hP : ∀ n, (∀ k, 0 ≤ y n k) ∧ HasSum (y n) 1) {i0 : ℕ} (hyi : 0 < y 0 i0)
    (hy : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i) :
    ∀ n k, i0 ≤ k → 0 < y (n + 1) k := by
  have hi0 : ∀ n, 0 < y n i0 := by
    intro n
    induction n with
    | zero => exact hyi
    | succ n ih =>
      rw [hy n i0]
      exact div_pos (lt_of_lt_of_le (mul_pos (mul_pos ih (hf0 i0)) (pw_pos ha _))
        (le_conv ha.le hf0 (hP n).1 le_rfl)) (mean_pos hf0 hB (hP n).1 (hP n).2)
  intro n k hk
  rw [hy n k]
  exact div_pos (lt_of_lt_of_le (mul_pos (mul_pos (hi0 n) (hf0 i0)) (pw_pos ha _))
    (le_conv ha.le hf0 (hP n).1 hk)) (mean_pos hf0 hB (hP n).1 (hP n).2)

/-! ### Convergence inside a basin -/

private theorem moran_tendsto_of_basin (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {b i0 : ℕ} (hb : b ∈ recordSet f a) (hi0b : i0 ≤ b)
    (hle : ∀ k, i0 ≤ k → k < b → f k ≤ f b) {ρ : ℕ → ℝ} (hρ : IsStationaryProb f a ρ)
    (hρz : ∀ k < b, ρ k = 0) (hρb : 0 < ρ b)
    (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hyz : ∀ k < i0, y 0 k = 0) (hyi : 0 < y 0 i0)
    (hy : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i) :
    ∀ k, Tendsto (fun n => y n k) atTop (𝓝 (ρ k)) := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hP := moran_prob ha.le hf0 hB hy0 hy1 hy
  have hZ := moran_zero hyz hy
  have hPos := moran_pos ha hf0 hB hP hyi hy
  obtain ⟨hρ0, hρ1, hρf⟩ := hρ
  set l := f b * Real.exp (-a) with hl
  have hl1 : 1 < l := hb.1
  have hlpos : 0 < l := by linarith
  have hmean : ∑' j, ρ j * f j = l := mean_eq_of_field hρz hρb (hρf b)
  -- the normalized stationary vector `w = ρ / ρ_b`
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ k, w k = (ρ b)⁻¹ * ρ k := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ k, 0 ≤ w k := fun k => by rw [hw]; exact mul_nonneg (inv_nonneg.2 hρb.le) (hρ0 k)
  have hwz : ∀ k < b, w k = 0 := fun k hk => by rw [hw, hρz k hk, mul_zero]
  have hwb : w b = 1 := by rw [hw, inv_mul_cancel₀ hρb.ne']
  have hwfun : w = fun k => (ρ b)⁻¹ * ρ k := funext hw
  have hwsum : HasSum w (ρ b)⁻¹ := by
    rw [hwfun]
    simpa using hρ1.mul_left (ρ b)⁻¹
  have hwconv : ∀ k, conv f a w k = l * w k := by
    intro k
    have h : conv f a ρ k = ρ k * l := by
      have h1 := sub_eq_zero.1 (hρf k)
      rw [hmean] at h1
      exact h1
    rw [hwfun, conv_smul, h]
    dsimp only
    ring
  have hyb : ∀ n, 0 < y (n + 1) b := fun n => hPos n b hi0b
  -- the ratios `R n k = yₖ(n+1) / y_b(n+1)`
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → ℝ, ∀ n k, R n k = y (n + 1) k / y (n + 1) b :=
    ⟨_, fun _ _ => rfl⟩
  have hR0 : ∀ n k, 0 ≤ R n k := fun n k => by
    rw [hR]; exact div_nonneg ((hP (n + 1)).1 k) (hyb n).le
  have hRb : ∀ n, R n b = 1 := fun n => by rw [hR]; exact div_self (hyb n).ne'
  have hRsum : ∀ n, HasSum (R n) (1 / y (n + 1) b) := fun n => by
    have h := (hP (n + 1)).2.div_const (y (n + 1) b)
    convert h using 1
    exact funext fun k => hR n k
  have hRs : ∀ n, Summable fun j => ‖R n j * f j‖ := fun n =>
    summable_norm_mul (hRsum n).summable (hR0 n) hB
  have hRrec : ∀ n k, R (n + 1) k = conv f a (R n) k / conv f a (R n) b := by
    intro n k
    have hm := mean_pos hf0 hB (hP (n + 1)).1 (hP (n + 1)).2
    have hc : ∀ j, conv f a (y (n + 1)) j = y (n + 1) b * conv f a (R n) j := by
      intro j
      rw [← conv_smul]
      congr 1
      funext i
      rw [hR]
      field_simp [(hyb n).ne']
    rw [hR, hy (n + 1) k, hy (n + 1) b, div_div_div_cancel_right₀ hm.ne', hc, hc,
      mul_div_mul_left _ _ (hyb n).ne']
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ n, E n = ∑ i ∈ Finset.range b, R n i * f i * pw a (b - i) :=
    ⟨_, fun _ => rfl⟩
  have hE0 : ∀ n, 0 ≤ E n := fun n => by
    rw [hE]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hR0 n i) (hf0 i).le) (pw_nonneg ha.le _)
  have hD : ∀ n, conv f a (R n) b = l + E n := fun n => by
    rw [conv_succ, hRb, hE, mul_one]
  -- coordinatewise convergence of the ratios
  have hRw : ∀ k, Tendsto (fun n => R n k) atTop (𝓝 (w k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hΓ : Tendsto (fun n => ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i)) atTop
          (𝓝 (∑ i ∈ Finset.range k, w i * f i * pw a (k - i))) :=
        tendsto_finsetSum _ fun i hi =>
          ((ih i (Finset.mem_range.1 hi)).mul_const _).mul_const _
      rcases lt_trichotomy k b with hkb | rfl | hkb
      · rw [hwz k hkb]
        by_cases hk0 : k < i0
        · have : (fun n => R n k) = fun _ => 0 :=
            funext fun n => by rw [hR, hZ (n + 1) k hk0, zero_div]
          rw [this]
          exact tendsto_const_nhds
        · push Not at hk0
          have hΓ0 : ∑ i ∈ Finset.range k, w i * f i * pw a (k - i) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [hwz i (lt_trans (Finset.mem_range.1 hi) hkb)]; ring
          rw [hΓ0] at hΓ
          have hc : 0 < f k * pw a (b - k) := mul_pos (hf0 k) (pw_pos ha _)
          refine tendsto_zero_of_rec_head hlpos hc hΓ (fun n => hR0 n k) fun n => ?_
          have hEk : f k * pw a (b - k) * R n k ≤ E n := by
            rw [hE]
            have := Finset.single_le_sum (f := fun i => R n i * f i * pw a (b - i))
              (fun j _ => mul_nonneg (mul_nonneg (hR0 n j) (hf0 j).le) (pw_nonneg ha.le _))
              (Finset.mem_range.2 hkb)
            linarith
          have hDpos : 0 < conv f a (R n) b := by rw [hD]; linarith [hE0 n]
          have hΓn : 0 ≤ ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) :=
            Finset.sum_nonneg fun i _ =>
              mul_nonneg (mul_nonneg (hR0 n i) (hf0 i).le) (pw_nonneg ha.le _)
          have hdk : f k * Real.exp (-a) ≤ l :=
            mul_le_mul_of_nonneg_right (hle k hk0 hkb) (Real.exp_pos _).le
          have hnum : conv f a (R n) k ≤
              l * R n k + ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) := by
            rw [conv_succ]
            have := mul_le_mul_of_nonneg_right hdk (hR0 n k)
            linarith
          rw [hRrec n k, div_mul_eq_mul_div, div_le_iff₀ hDpos]
          have hpos1 : 0 ≤ l + f k * pw a (b - k) * R n k := by
            have := hR0 n k; positivity
          have hpos2 : 0 ≤ l * R n k + ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) := by
            have := hR0 n k; positivity
          calc conv f a (R n) k * (l + f k * pw a (b - k) * R n k)
              ≤ (l * R n k + ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i)) *
                  (l + f k * pw a (b - k) * R n k) := mul_le_mul_of_nonneg_right hnum hpos1
            _ ≤ (l * R n k + ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i)) *
                  conv f a (R n) b := by
                rw [hD]
                exact mul_le_mul_of_nonneg_left (by linarith) hpos2
      · rw [hwb]
        exact tendsto_const_nhds.congr fun n => (hRb n).symm
      · set G := ∑ i ∈ Finset.range k, w i * f i * pw a (k - i) with hG
        set d := f k * Real.exp (-a) with hd_def
        have hd0 : 0 ≤ d := mul_nonneg (hf0 k).le (Real.exp_pos _).le
        have hd : d < l := mul_lt_mul_of_pos_right (hb.2 k hkb) (Real.exp_pos _)
        have hwk : w k * (l - d) = G := by
          have := hwconv k
          rw [conv_succ] at this
          linarith
        have hEt : Tendsto E atTop (𝓝 0) := by
          have h := tendsto_finsetSum (Finset.range b) fun i hi =>
            ((ih i (lt_trans (Finset.mem_range.1 hi) hkb)).mul_const (f i)).mul_const
              (pw a (b - i))
          rw [Finset.sum_eq_zero fun i hi => by
            rw [hwz i (Finset.mem_range.1 hi)]; ring] at h
          exact h.congr fun n => (hE n).symm
        have hs : Tendsto (fun n => R n k - w k) atTop (𝓝 0) := by
          refine tendsto_zero_of_rec (q := d / l) (div_nonneg hd0 hlpos.le)
            ((div_lt_one hlpos).2 hd)
            (β := fun n => (|∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) - G| +
              E n * |w k|) / l) ?_ fun n => ?_
          · have h : Tendsto (fun n => (|∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) - G| +
                E n * |w k|) / l) atTop (𝓝 ((|G - G| + 0 * |w k|) / l)) :=
              (((hΓ.sub_const G).abs).add (hEt.mul_const _)).div_const l
            simpa using h
          · set Γ := ∑ i ∈ Finset.range k, R n i * f i * pw a (k - i) with hΓdef
            have hDl : 0 < l + E n := by linarith [hE0 n]
            rw [hRrec n k, hD n, conv_succ, ← hd_def, ← hΓdef]
            have hfrac : (d * R n k + Γ) / (l + E n) - w k =
                (d * (R n k - w k) + (Γ - G) - E n * w k) / (l + E n) := by
              field_simp
              rw [← hwk]
              ring
            have e1 : |d * (R n k - w k)| = d * |R n k - w k| := by
              rw [abs_mul, abs_of_nonneg hd0]
            have e2 : |E n * w k| = E n * |w k| := by rw [abs_mul, abs_of_nonneg (hE0 n)]
            have hnum : |d * (R n k - w k) + (Γ - G) - E n * w k| ≤
                d * |R n k - w k| + (|Γ - G| + E n * |w k|) := by
              rw [abs_le]
              constructor <;>
              linarith [le_abs_self (d * (R n k - w k)), neg_abs_le (d * (R n k - w k)),
                le_abs_self (Γ - G), neg_abs_le (Γ - G), le_abs_self (E n * w k),
                neg_abs_le (E n * w k)]
            have hX : 0 ≤ d * |R n k - w k| + (|Γ - G| + E n * |w k|) := by
              have := hE0 n; positivity
            rw [hfrac, abs_div, abs_of_pos hDl]
            calc |d * (R n k - w k) + (Γ - G) - E n * w k| / (l + E n)
                ≤ (d * |R n k - w k| + (|Γ - G| + E n * |w k|)) / (l + E n) :=
                  div_le_div_of_nonneg_right hnum hDl.le
              _ ≤ (d * |R n k - w k| + (|Γ - G| + E n * |w k|)) / l :=
                  div_le_div_of_nonneg_left hX hlpos (by linarith [hE0 n])
              _ = d / l * |R n k - w k| + (|Γ - G| + E n * |w k|) / l := by ring
        simpa using hs.add_const (w k)
  -- tail estimate
  set θ := (1 + l) / 2 with hθ
  have hθ1 : 1 < θ := by linarith
  have hθl : θ < l := by linarith
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hθ1))
  have hwfs : Summable fun j => ‖w j * f j‖ := summable_norm_mul hwsum.summable hw0 hB
  have hwf : ∑' j, w j * f j = l * ∑' j, w j := by
    have h := hasSum_conv ha.le hwfs
    rw [show conv f a w = fun k => l * w k from funext hwconv] at h
    exact h.unique (hwsum.summable.hasSum.mul_left l)
  have htail : ∀ K, K0 ≤ K → ∀ δ > 0, ∀ᶠ n in atTop,
      ∑' j, R n (j + K) ≤ l * (∑' j, w (j + K)) / (l - θ) + δ := by
    intro K hK δ hδ
    set A := ∑ i ∈ Finset.range K, w i * f i - ∑ k ∈ Finset.range K, conv f a w k with hA
    have hAle : A ≤ l * ∑' j, w (j + K) := by
      have h1 : ∑ i ∈ Finset.range K, w i * f i ≤ ∑' j, w j * f j :=
        hwfs.of_norm.sum_le_tsum _ fun i _ => mul_nonneg (hw0 i) (hf0 i).le
      have h2 := hwsum.summable.sum_add_tsum_nat_add K
      have h3 : ∑ k ∈ Finset.range K, conv f a w k = l * ∑ k ∈ Finset.range K, w k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => hwconv k
      rw [hA, h3]
      rw [hwf, ← h2] at h1
      linarith
    have hβ : Tendsto (fun n => (∑ i ∈ Finset.range K, R n i * f i -
        ∑ k ∈ Finset.range K, conv f a (R n) k) / l) atTop (𝓝 (A / l)) := by
      refine ((tendsto_finsetSum _ fun i _ => (hRw i).mul_const (f i)).sub
        (tendsto_finsetSum _ fun k _ => ?_)).div_const l
      exact tendsto_finsetSum _ fun i _ => ((hRw i).mul_const (f i)).mul_const _
    have hq0 : 0 ≤ θ / l := by positivity
    have hq1 : θ / l < 1 := (div_lt_one hlpos).2 hθl
    have hrec : ∀ n, ∑' j, R (n + 1) (j + K) ≤ θ / l * ∑' j, R n (j + K) +
        (∑ i ∈ Finset.range K, R n i * f i - ∑ k ∈ Finset.range K, conv f a (R n) k) / l := by
      intro n
      have hDl : l ≤ conv f a (R n) b := by rw [hD]; linarith [hE0 n]
      have hconvs := hasSum_conv ha.le (hRs n)
      have hX : ∑' j, conv f a (R n) (j + K) =
          ∑' i, R n i * f i - ∑ k ∈ Finset.range K, conv f a (R n) k := by
        rw [← hconvs.tsum_eq, ← hconvs.summable.sum_add_tsum_nat_add K]
        ring
      have hX0 : 0 ≤ ∑' j, conv f a (R n) (j + K) :=
        tsum_nonneg fun j => conv_nonneg ha.le hf0 (hR0 n) _
      have hRK : Summable fun j => R n (j + K) :=
        (summable_nat_add_iff K).2 (hRsum n).summable
      have hRfK : ∑' j, R n (j + K) * f (j + K) ≤ θ * ∑' j, R n (j + K) := by
        rw [← tsum_mul_left]
        exact ((summable_nat_add_iff K).2 (hRs n).of_norm).tsum_le_tsum
          (fun j => by
            rw [mul_comm θ]
            exact mul_le_mul_of_nonneg_left (hK0 (j + K) (by omega)) (hR0 n _))
          (hRK.mul_left θ)
      have hsplit := (hRs n).of_norm.sum_add_tsum_nat_add K
      have hstep : ∑' j, R (n + 1) (j + K) = (∑' j, conv f a (R n) (j + K)) /
          conv f a (R n) b := by
        rw [← tsum_div_const]
        exact tsum_congr fun j => hRrec n _
      rw [hstep]
      calc (∑' j, conv f a (R n) (j + K)) / conv f a (R n) b
          ≤ (∑' j, conv f a (R n) (j + K)) / l := div_le_div_of_nonneg_left hX0 hlpos hDl
        _ ≤ (θ * ∑' j, R n (j + K) + (∑ i ∈ Finset.range K, R n i * f i -
            ∑ k ∈ Finset.range K, conv f a (R n) k)) / l := by
          refine div_le_div_of_nonneg_right ?_ hlpos.le
          rw [hX, ← hsplit]
          linarith
        _ = _ := by ring
    have hev := eventually_le_of_rec (x := fun n => ∑' j, R n (j + K)) hq0 hq1 hβ hrec hδ
    refine hev.mono fun n hn => hn.trans ?_
    have hlθ : 0 < l - θ := by linarith
    have : A / l / (1 - θ / l) = A / (l - θ) := by
      field_simp
    rw [this]
    have := div_le_div_of_nonneg_right hAle hlθ.le
    linarith
  -- convergence of `∑ₖ R n k`
  have hsumR : Tendsto (fun n => ∑' k, R n k) atTop (𝓝 (ρ b)⁻¹) := by
    rw [tendsto_order]
    constructor
    · intro c hc
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hwsum.tendsto_sum_nat.eventually (lt_mem_nhds hc))
      have h := tendsto_finsetSum (Finset.range K) fun k _ => hRw k
      refine (h.eventually (lt_mem_nhds (hK K le_rfl))).mono fun n hn => ?_
      exact lt_of_lt_of_le hn ((hRsum n).summable.sum_le_tsum _ fun k _ => hR0 n k)
    · intro c hc
      set η := (c - (ρ b)⁻¹) / 3 with hη
      have hη0 : 0 < η := by rw [hη]; linarith
      have hlθ : 0 < l - θ := by linarith
      have htl : Tendsto (fun K => l * (∑' j, w (j + K)) / (l - θ)) atTop (𝓝 0) := by
        simpa using ((tendsto_sum_nat_add w).const_mul l).div_const (l - θ)
      obtain ⟨K, hK1, hK2⟩ := ((htl.eventually (gt_mem_nhds hη0)).and
        (eventually_ge_atTop K0)).exists
      have h := tendsto_finsetSum (Finset.range K) fun k _ => hRw k
      have hpart : ∑ k ∈ Finset.range K, w k ≤ (ρ b)⁻¹ :=
        sum_le_hasSum _ (fun k _ => hw0 k) hwsum
      filter_upwards [h.eventually (gt_mem_nhds (show ∑ k ∈ Finset.range K, w k <
          ∑ k ∈ Finset.range K, w k + η by linarith)), htail K hK2 η hη0] with n hn1 hn2
      rw [← (hRsum n).summable.sum_add_tsum_nat_add K]
      linarith
  have hybt : Tendsto (fun n => y (n + 1) b) atTop (𝓝 (ρ b)) := by
    have h := hsumR.inv₀ (inv_ne_zero hρb.ne')
    rw [inv_inv] at h
    refine h.congr fun n => ?_
    rw [(hRsum n).tsum_eq, one_div, inv_inv]
  intro k
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (hRw k).mul hybt
  rw [hw, mul_comm (ρ b)⁻¹, inv_mul_cancel_right₀ hρb.ne'] at h
  refine h.congr fun n => ?_
  rw [hR, div_mul_cancel₀ _ (hyb n).ne']

/-! ### Convergence to `0` outside every basin -/

private theorem moran_tendsto_zero (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {i0 : ℕ} {θ : ℝ} (hθ : θ < 1)
    (hfθ : ∀ k, i0 ≤ k → f k * Real.exp (-a) ≤ θ)
    (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hyz : ∀ k < i0, y 0 k = 0) (hyi : 0 < y 0 i0)
    (hy : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i) :
    ∀ k, Tendsto (fun n => y n k) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hP := moran_prob ha.le hf0 hB hy0 hy1 hy
  have hZ := moran_zero hyz hy
  have hPos := moran_pos ha hf0 hB hP hyi hy
  set c := (1 + max θ 0) / 2 with hc
  have hc0 : 0 < c := by have := le_max_right θ 0; linarith
  have hc1 : c < 1 := by have := max_lt hθ zero_lt_one; linarith
  have hθc : θ < c := by have := le_max_left θ 0; linarith
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 (hlim.eventually (le_mem_nhds hc1))
  set K := max K1 i0 with hK
  -- the mass `Y n` of `y(n+1)` from `K` on
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → ℝ, ∀ n, Y n = ∑' j, y (n + 1) (j + K) := ⟨_, fun _ => rfl⟩
  have hYs : ∀ n, Summable fun j => y (n + 1) (j + K) := fun n =>
    (summable_nat_add_iff K).2 (hP (n + 1)).2.summable
  have hYpos : ∀ n, 0 < Y n := fun n => by
    rw [hYdef]
    exact (hYs n).tsum_pos (fun j => (hP (n + 1)).1 _) 0
      (hPos n _ (by rw [zero_add, hK]; exact le_max_right _ _))
  have hY1 : ∀ n, Y n ≤ 1 := fun n => by
    rw [hYdef, ← (hP (n + 1)).2.tsum_eq, ← (hP (n + 1)).2.summable.sum_add_tsum_nat_add K]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range K) => (hP (n + 1)).1 k
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℝ, ∀ n k, Q n k = y (n + 1) k / Y n := ⟨_, fun _ _ => rfl⟩
  have hQ0 : ∀ n k, 0 ≤ Q n k := fun n k => by
    rw [hQ]; exact div_nonneg ((hP (n + 1)).1 k) (hYpos n).le
  have hQrec : ∀ n k, Q (n + 1) k ≤ (f k * Real.exp (-a) * Q n k +
      ∑ i ∈ Finset.range k, Q n i * f i * pw a (k - i)) / c := by
    intro n k
    have hy1' := hP (n + 1)
    have hm := mean_pos hf0 hB hy1'.1 hy1'.2
    have hs := summable_norm_mul hy1'.2.summable hy1'.1 hB
    have hconvs := hasSum_conv ha.le hs
    -- lower bound on the numerator of `Y (n+1)`
    have hX : c * Y n ≤ ∑' j, conv f a (y (n + 1)) (j + K) := by
      have h1 : ∑' j, conv f a (y (n + 1)) (j + K) =
          ∑' i, y (n + 1) i * f i - ∑ k ∈ Finset.range K, conv f a (y (n + 1)) k := by
        rw [← hconvs.tsum_eq, ← hconvs.summable.sum_add_tsum_nat_add K]
        ring
      have h2 := hs.of_norm.sum_add_tsum_nat_add K
      have h3 := sum_conv_le ha.le hf0 hy1'.1 K
      have h4 : c * Y n ≤ ∑' j, y (n + 1) (j + K) * f (j + K) := by
        rw [hYdef, ← tsum_mul_left]
        exact ((hYs n).mul_left c).tsum_le_tsum (fun j => by
            rw [mul_comm c]
            exact mul_le_mul_of_nonneg_left
              (hK1 (j + K) (le_trans (le_max_left K1 i0) (Nat.le_add_left _ _))) (hy1'.1 _))
          ((summable_nat_add_iff K).2 hs.of_norm)
      rw [h1, ← h2]
      linarith
    have hYn1 : Y (n + 1) = (∑' j, conv f a (y (n + 1)) (j + K)) / ∑' i, y (n + 1) i * f i := by
      rw [hYdef, ← tsum_div_const]
      exact tsum_congr fun j => hy (n + 1) _
    have hcY : 0 < c * Y n := mul_pos hc0 (hYpos n)
    have hconvQ : conv f a (y (n + 1)) k = Y n * conv f a (Q n) k := by
      rw [← conv_smul]
      congr 1
      funext i
      rw [hQ]
      field_simp [(hYpos n).ne']
    rw [hQ, hy (n + 1) k, hYn1, div_div_div_cancel_right₀ hm.ne', hconvQ, ← conv_succ]
    calc Y n * conv f a (Q n) k / ∑' j, conv f a (y (n + 1)) (j + K)
        ≤ Y n * conv f a (Q n) k / (c * Y n) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (hYpos n).le (conv_nonneg ha.le hf0 (hQ0 n) k)) hcY hX
      _ = conv f a (Q n) k / c := by
          field_simp [(hYpos n).ne']
  have hQt : ∀ k, Tendsto (fun n => Q n k) atTop (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k < i0
      · have : (fun n => Q n k) = fun _ => 0 :=
          funext fun n => by rw [hQ, hZ (n + 1) k hk0, zero_div]
        rw [this]
        exact tendsto_const_nhds
      · push Not at hk0
        have hdk := hfθ k hk0
        have hβ : Tendsto (fun n => (∑ i ∈ Finset.range k, Q n i * f i * pw a (k - i)) / c)
            atTop (𝓝 0) := by
          have h := (tendsto_finsetSum (Finset.range k) fun i hi =>
            ((ih i (Finset.mem_range.1 hi)).mul_const (f i)).mul_const (pw a (k - i))).div_const c
          simpa using h
        refine tendsto_zero_of_rec' (q := f k * Real.exp (-a) / c)
          (div_nonneg (mul_nonneg (hf0 k).le (Real.exp_pos _).le) hc0.le)
          ((div_lt_one hc0).2 (by linarith)) hβ (fun n => hQ0 n k) fun n => ?_
        refine (hQrec n k).trans (le_of_eq ?_)
        ring
  intro k
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun n => (hP (n + 1)).1 k) (fun n => ?_) (hQt k)
  have h : y (n + 1) k = Q n k * Y n := by rw [hQ, div_mul_cancel₀ _ (hYpos n).ne']
  rw [h]
  exact mul_le_of_le_one_right (hQ0 n k) (hY1 n)

end Orbit

-- Scheffé's lemma for sequences: coordinatewise convergence of probability vectors to a
-- probability vector implies convergence in `ℓ¹`.
private theorem tendsto_tsum_abs_sub {x : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ} (hx0 : ∀ n k, 0 ≤ x n k)
    (hx1 : ∀ n, HasSum (x n) 1) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1)
    (hx : ∀ k, Tendsto (fun n => x n k) atTop (𝓝 (ρ k))) :
    Tendsto (fun n => ∑' k, |x n k - ρ k|) atTop (𝓝 0) := by
  have hpos : ∀ n k, max (ρ k - x n k) 0 ≤ ρ k := fun n k =>
    max_le (by linarith [hx0 n k]) (hρ0 k)
  have hms : ∀ n, Summable fun k => max (ρ k - x n k) 0 := fun n =>
    hρ1.summable.of_nonneg_of_le (fun _ => le_max_right _ _) (hpos n)
  have hid : ∀ n, ∑' k, |x n k - ρ k| = 2 * ∑' k, max (ρ k - x n k) 0 := by
    intro n
    have h1 : ∀ k, |x n k - ρ k| = (x n k - ρ k) + 2 * max (ρ k - x n k) 0 := by
      intro k
      rcases le_total 0 (x n k - ρ k) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]
        ring
    rw [tsum_congr h1, ((hx1 n).summable.sub hρ1.summable).tsum_add ((hms n).mul_left 2),
      (hx1 n).summable.tsum_sub hρ1.summable, (hx1 n).tsum_eq, hρ1.tsum_eq, tsum_mul_left]
    ring
  have hlim : Tendsto (fun n => ∑' k, max (ρ k - x n k) 0) atTop
      (𝓝 (∑' k, max (ρ k - ρ k) 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := ρ) hρ1.summable
      (fun k => (((hx k).const_sub (ρ k)).max tendsto_const_nhds)) ?_
    exact Eventually.of_forall fun n k => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact hpos n k
  simp only [sub_self, max_self, tsum_zero] at hlim
  simpa [hid] using hlim.const_mul 2

/-- **Basins of attraction of the infinite deterministic Moran quasispecies model.** Let `a > 0`,
let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and let
`I(f)` be the set of `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`. For every
`i ∈ I(f)` let `ρⁱ` be a stationary probability vector of the infinite class system with
`ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`, and let `i⁻` be the largest element of `I(f)` smaller than `i`, or
`-1` if there is none. Let `y : ℕ → ℕ → ℝ` have `y(0)` with nonnegative entries summing to one
and `yₖ(n + 1) = ∑_{i=0}^{k} yᵢ(n) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(n) f(i)` for all `n`
and `k`. Then, for every `i ∈ I(f)`, `yₖ(n) → ρⁱₖ` as `n → ∞` for every `k` iff `yₖ(0) = 0` for
every `k ≤ i⁻` and `yₘ(0) > 0` for some `m` with `i⁻ < m ≤ i`; in that case
`∑ₖ |yₖ(n) - ρⁱₖ| → 0`. If moreover `f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all
`j > i`, and `y(0)` satisfies that condition for no `i ∈ I(f)`, then `yₖ(n) → 0` for every `k`.

Dalmau (2017) states this, by analogy with Theorem 3.1, with the last clause without the
condition on `f(i) e^{-a}`; the condition corrects it.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the model (DM∞)) and the sentence after Theorem 3.3. -/
public theorem moran_infinite_basins {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1)) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ i ∈ recordSet f a, IsStationaryProb f a (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i)
    {y : ℕ → ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hy : ∀ n k, y (n + 1) k = (∑ i ∈ Finset.range (k + 1), y n i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, y n i * f i) :
    (∀ i ∈ recordSet f a,
      ((∀ k, Tendsto (fun n => y n k) atTop (𝓝 (ρ i k))) ↔ InBasin f a (y 0) i) ∧
      (InBasin f a (y 0) i → Tendsto (fun n => ∑' k, |y n k - ρ i k|) atTop (𝓝 0))) ∧
    ((∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) →
      (∀ i ∈ recordSet f a, ¬ InBasin f a (y 0) i) →
      ∀ k, Tendsto (fun n => y n k) atTop (𝓝 0)) := by
  -- `f(k) < f(0)` for `k ≥ 1` (Dalmau's Assumption (B)) is not needed.
  have _ := hmax
  classical
  have hy' : ∀ n k, y (n + 1) k = conv f a (y n) k / ∑' i, y n i * f i := hy
  have hex : ∃ k, 0 < y 0 k := exists_pos_of_hasSum_one hy0 hy1
  set i0 := Nat.find hex with hi0
  have hyi : 0 < y 0 i0 := Nat.find_spec hex
  have hyz : ∀ k < i0, y 0 k = 0 := fun k hk =>
    le_antisymm (not_lt.1 (Nat.find_min hex hk)) (hy0 k)
  have hZ : ∀ n, ∀ k < i0, y n k = 0 := moran_zero hyz hy'
  -- the basin condition in terms of `i0`
  have hbasin : ∀ i, InBasin f a (y 0) i ↔ i0 ≤ i ∧ ∀ j ∈ recordSet f a, j < i → j < i0 := by
    intro i
    constructor
    · rintro ⟨h1, m, hmi, hm, -⟩
      refine ⟨(Nat.find_min' hex hm).trans hmi, fun j hj hji => ?_⟩
      by_contra hcon
      push Not at hcon
      exact hyi.ne' (h1 j hj hji i0 hcon)
    · rintro ⟨h1, h2⟩
      exact ⟨fun j hj hji k hk => hyz k (lt_of_le_of_lt hk (h2 j hj hji)),
        i0, h1, hyi, h2⟩
  have hconv : ∀ i ∈ recordSet f a, i0 ≤ i → (∀ j ∈ recordSet f a, j < i → j < i0) →
      ∀ k, Tendsto (fun n => y n k) atTop (𝓝 (ρ i k)) := by
    intro i hi hi0 hmin
    refine moran_tendsto_of_basin ha hf0 hlim hi hi0 (fun k hk1 hk2 => ?_) (hρ i hi).1
      (hρ i hi).2.1 (hρ i hi).2.2 hy0 hy1 hyz hyi hy'
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hkb, hbi, hbmax, hblast⟩ := exists_last_max f hk2.le
    have hfb : f i < f b := lt_of_lt_of_le hcon (hbmax k le_rfl hk2.le)
    have hbi' : b < i := lt_of_le_of_ne hbi fun h => by rw [h] at hfb; exact lt_irrefl _ hfb
    have hbrec : b ∈ recordSet f a := by
      refine ⟨lt_of_lt_of_le hi.1 (mul_le_mul_of_nonneg_right hfb.le (Real.exp_pos _).le),
        fun j hj => ?_⟩
      by_cases hji : j ≤ i
      · exact hblast j hj hji
      · exact lt_trans (hi.2 j (not_le.1 hji)) hfb
    have := hmin b hbrec hbi'
    omega
  refine ⟨fun i hi => ⟨⟨fun hlim' => ?_, fun hB => ?_⟩, fun hB => ?_⟩, fun hne hnot k => ?_⟩
  · -- the limit determines the basin
    have hi0 : i0 ≤ i := by
      by_contra hcon
      push Not at hcon
      have h := hlim' i
      have h0 : Tendsto (fun n => y n i) atTop (𝓝 0) := by
        simp only [hZ _ i hcon]
        exact tendsto_const_nhds
      exact (hρ i hi).2.2.ne' (tendsto_nhds_unique h h0)
    have hexb : ∃ j, j ∈ recordSet f a ∧ i0 ≤ j := ⟨i, hi, hi0⟩
    obtain ⟨hbI, hb0⟩ := Nat.find_spec hexb
    have hbmin : ∀ j ∈ recordSet f a, j < Nat.find hexb → j < i0 := fun j hj hjb => by
      by_contra hcon
      exact Nat.find_min hexb hjb ⟨hj, not_lt.1 hcon⟩
    have hbi : Nat.find hexb ≤ i := Nat.find_min' hexb ⟨hi, hi0⟩
    have hb := hconv _ hbI hb0 hbmin
    have heq : Nat.find hexb = i := by
      by_contra hne
      have hlt : Nat.find hexb < i := lt_of_le_of_ne hbi hne
      have h1 := tendsto_nhds_unique (hlim' (Nat.find hexb)) (hb (Nat.find hexb))
      rw [(hρ i hi).2.1 _ hlt] at h1
      exact (hρ _ hbI).2.2.ne h1
    rw [hbasin]
    exact ⟨hi0, heq ▸ hbmin⟩
  · obtain ⟨h1, h2⟩ := (hbasin i).1 hB
    exact hconv i hi h1 h2
  · obtain ⟨h1, h2⟩ := (hbasin i).1 hB
    obtain ⟨B, hB'⟩ := exists_abs_le_of_tendsto hlim
    have hP := moran_prob ha.le hf0 hB' hy0 hy1 hy'
    exact tendsto_tsum_abs_sub (fun n => (hP n).1) (fun n => (hP n).2) (hρ i hi).1.1
      (hρ i hi).1.2.1 (hconv i hi h1 h2)
  · -- outside every basin
    have hnoI : ∀ j ∈ recordSet f a, j < i0 := by
      intro j hj
      by_contra hcon
      push Not at hcon
      have hexb : ∃ j, j ∈ recordSet f a ∧ i0 ≤ j := ⟨j, hj, hcon⟩
      obtain ⟨hbI, hb0⟩ := Nat.find_spec hexb
      refine hnot _ hbI ((hbasin _).2 ⟨hb0, fun j' hj' hjb => ?_⟩)
      by_contra hcon'
      exact Nat.find_min hexb hjb ⟨hj', not_lt.1 hcon'⟩
    have hea : 1 < Real.exp a := Real.one_lt_exp_iff.2 ha
    have hlt1 : ∀ k, i0 ≤ k → f k * Real.exp (-a) < 1 := by
      intro k hk
      by_contra hcon
      push Not at hcon
      have hfk : Real.exp a ≤ f k := by
        have h := mul_le_mul_of_nonneg_right hcon (Real.exp_pos a).le
        rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
      obtain ⟨K2, hK2⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hea))
      obtain ⟨b, hkb, hbK, hbmax, hblast⟩ := exists_last_max f (le_max_left k K2)
      have hfb : f k ≤ f b := hbmax k le_rfl (le_max_left _ _)
      have hrec : ∀ j, b < j → f j < f b := by
        intro j hj
        by_cases hjK : j ≤ max k K2
        · exact hblast j hj hjK
        · exact lt_of_lt_of_le (hK2 j (le_trans (le_max_right _ _) (not_le.1 hjK).le))
            (hfk.trans hfb)
      have h1 : 1 ≤ f b * Real.exp (-a) :=
        hcon.trans (mul_le_mul_of_nonneg_right hfb (Real.exp_pos _).le)
      have hbI : b ∈ recordSet f a :=
        ⟨lt_of_le_of_ne h1 (hne b hrec).symm, hrec⟩
      have := hnoI b hbI
      omega
    -- a uniform bound `θ < 1`
    have hea' : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨K1, hK1⟩ := eventually_atTop.1 ((hlim.mul_const (Real.exp (-a))).eventually
      (ge_mem_nhds (show 1 * Real.exp (-a) < (1 + Real.exp (-a)) / 2 by linarith)))
    set S := insert ((1 + Real.exp (-a)) / 2)
      ((Finset.Ico i0 K1).image fun k => f k * Real.exp (-a)) with hS
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    have hθ : S.max' hSne < 1 := by
      rw [Finset.max'_lt_iff]
      intro t ht
      rw [hS, Finset.mem_insert, Finset.mem_image] at ht
      rcases ht with rfl | ⟨j, hj, rfl⟩
      · linarith
      · exact hlt1 j (Finset.mem_Ico.1 hj).1
    refine moran_tendsto_zero ha hf0 hlim hθ (fun j hj => ?_) hy0 hy1 hyz hyi hy' k
    by_cases hjK : j < K1
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨hj, hjK⟩)))
    · exact (hK1 j (not_lt.1 hjK)).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))

end WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted
