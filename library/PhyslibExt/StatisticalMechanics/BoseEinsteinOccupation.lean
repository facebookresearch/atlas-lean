/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecificLimits.Normed
public import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bose–Einstein occupation of independent modes

The grand-canonical ensemble of finitely many independent bosonic modes: factorization of the
grand partition function, geometric occupation laws, and the Bose–Einstein mean occupation.

## i. Overview

A finite nonempty type `K` of single-particle modes has energies `ε : K → ℝ`. A configuration is
`n : K → ℕ`, with particle number `N n = ∑ k, n k` and energy `E n = ∑ k, n k * ε k`. At inverse
temperature `β > 0` and chemical potential `μ`, the grand-canonical weight of `n` is
`w n = exp (-β * (E n - μ * N n))`, the grand partition function is the sum `Ξ = ∑' n, w n` over
all configurations, and the probability of `n` is `P n = w n / Ξ`. With
`q k = exp (-β * (ε k - μ))`, the weight factorizes as `w n = ∏ k, q k ^ n k`, so for
`μ < min ε` the sum is a product of geometric series (`MetaMathlibExt.hasSum_prod_pi`):

- `Ξ = ∏ k, 1 / (1 - q k)`, and the series converges exactly when `μ < min ε`;
- `P n = ∏ k, (1 - q k) * q k ^ n k`: the occupations are independent and geometric;
- the mean occupation of mode `k` is the Bose–Einstein value `1 / (exp (β * (ε k - μ)) - 1)`,
  the mean particle number is their sum and equals `β⁻¹ * d/dμ (log Ξ)`, the mean energy is
  `∑ k, ε k * n_B (ε k)`, and the occupation variance is `n_B * (1 + n_B)`.

The states are occupation numbers, as for non-interacting bosons; no Fock space or Hamiltonian
is constructed. Means are sums over the countable configuration space, stated with `HasSum`, so
each asserts convergence. `Ξ μ` is Physlib's mathematical partition function
(`CanonicalEnsemble.mathematicalPartitionFunction`) of a canonical ensemble on the configurations
with counting measure and energy `E - μ * N`, at the temperature of inverse temperature `β`
(`tsum_weight_eq_mathematicalPartitionFunction`).

## ii. Key results

- `boseEinstein_occupation`: the factorization, convergence criterion, geometric laws and moments
- `tsum_weight_eq_mathematicalPartitionFunction`: the grand partition function is Physlib's
  mathematical partition function of the counting-measure ensemble with energy `E - μ * N`

## iii. Table of contents

- A. One mode
- B. The grand-canonical ensemble of independent modes
- C. Bridge to Physlib's canonical ensemble

## iv. References

[D. Tong, *Statistical Physics* (§3.5.1, pp. 78–79, (3.16) and (3.17))][tong2021statistical].
-/

@[expose] public section

open Real Filter Topology

namespace BoseEinsteinOccupation

/-! ## A. One mode -/

section OneMode

variable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
include hq0 hq1

private lemma norm_lt_one_of : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]

private lemma hasSum_geometric_law : HasSum (fun m : ℕ => (1 - q) * q ^ m) 1 := by
  convert (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q) using 1
  field_simp [(sub_pos.mpr hq1).ne']

private lemma hasSum_geometric_law_mul_coe :
    HasSum (fun m : ℕ => (1 - q) * q ^ m * m) (q / (1 - q)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (norm_lt_one_of hq0 hq1)).mul_left (1 - q)
  convert h using 1
  · funext m; ring
  · field_simp [(sub_pos.mpr hq1).ne']

private lemma hasSum_geometric_law_mul_sq :
    HasSum (fun m : ℕ => (1 - q) * q ^ m * (m : ℝ) ^ 2) (q * (1 + q) / (1 - q) ^ 2) := by
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one (norm_lt_one_of hq0 hq1)).mul_left (1 - q)
  convert h using 1
  · funext m; ring
  · field_simp [(sub_pos.mpr hq1).ne']

omit hq0 hq1 in
private lemma hasSum_geometric_law_mul_ite (m : ℕ) :
    HasSum (fun m' : ℕ => (1 - q) * q ^ m' * (if m' = m then 1 else 0)) ((1 - q) * q ^ m) := by
  convert hasSum_ite_eq m ((1 - q) * q ^ m) using 1
  funext m'
  split_ifs with h <;> simp [h]

end OneMode

/-! ## B. The grand-canonical ensemble of independent modes -/

section Modes

variable {K : Type*} [Fintype K]

/-- **Factorization of the grand-canonical weight.** Let `K` be a finite set of modes with energies
`ε : K → ℝ`, let `β` and `μ` be real numbers, and let `n : K → ℕ` be a configuration. Then
`exp (-β * (∑ k, n k * ε k - μ * ∑ k, n k)) = ∏ k, exp (-β * (ε k - μ)) ^ n k`: the weight of a
configuration is a product over the modes. Neither `β` nor `μ` is restricted. -/
lemma exp_neg_mul_sub_eq_prod (ε : K → ℝ) (β μ : ℝ) (n : K → ℕ) :
    exp (-β * (∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ))) =
      ∏ k, exp (-β * (ε k - μ)) ^ n k := by
  have h : -β * (∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ)) =
      ∑ k, (n k : ℝ) * (-β * (ε k - μ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h, Real.exp_sum]
  exact Finset.prod_congr rfl fun k _ => Real.exp_nat_mul _ _

private lemma exp_neg_mul_sub_lt_one {β ε μ : ℝ} (hβ : 0 < β) (h : μ < ε) :
    exp (-β * (ε - μ)) < 1 := by
  rw [Real.exp_lt_one_iff]
  nlinarith

/-- **The grand partition function below the ground-mode energy.** Let `K` be a finite set of modes
with energies `ε : K → ℝ`, let `β > 0`, and let `μ < ε k` for every mode `k`. Then the weights
`exp (-β * (∑ k, n k * ε k - μ * ∑ k, n k))` of all configurations `n : K → ℕ` are summable, with
sum `∏ k, (1 - exp (-β * (ε k - μ)))⁻¹`. This is a step of the proof of
`boseEinstein_occupation`. -/
lemma hasSum_weight (ε : K → ℝ) {β μ : ℝ} (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    HasSum (fun n : K → ℕ => exp (-β * (∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ))))
      (∏ k, (1 - exp (-β * (ε k - μ)))⁻¹) := by
  simp_rw [exp_neg_mul_sub_eq_prod]
  exact MetaMathlibExt.hasSum_prod_pi (f := fun k m => exp (-β * (ε k - μ)) ^ m)
    (fun k m => pow_nonneg (exp_pos _).le _)
    fun k => hasSum_geometric_of_lt_one (exp_pos _).le (exp_neg_mul_sub_lt_one hβ (hμ k))

/-- **Divergence at or above the energy of a mode.** Let `K` be a finite set of modes with energies
`ε : K → ℝ`, let `β > 0`, and let `ε k ≤ μ` for some mode `k`. Then the weights
`exp (-β * (∑ k, n k * ε k - μ * ∑ k, n k))` of all configurations `n : K → ℕ` are not summable:
already those of the configurations in which only mode `k` is occupied are not. This is a step of
the proof of `boseEinstein_occupation`. -/
lemma not_summable_weight (ε : K → ℝ) {β μ : ℝ} (hβ : 0 < β) {k : K} (hk : ε k ≤ μ) :
    ¬ Summable (fun n : K → ℕ => exp (-β * (∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ)))) := by
  classical
  intro hs
  simp_rw [exp_neg_mul_sub_eq_prod] at hs
  have h1 := hs.comp_injective (Pi.single_injective (M := fun _ : K => ℕ) k)
  have h2 : ∀ m : ℕ, (∏ j, exp (-β * (ε j - μ)) ^ (Pi.single k m : K → ℕ) j) =
      exp (-β * (ε k - μ)) ^ m := by
    intro m
    rw [Fintype.prod_eq_single k]
    · simp
    · intro j hj
      simp [hj]
  have hq : 1 ≤ exp (-β * (ε k - μ)) := Real.one_le_exp (by nlinarith)
  have ht := h1.tendsto_atTop_zero
  simp only [Function.comp_def, h2] at ht
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  exact absurd hm (not_lt.2 (one_le_pow₀ hq))

/-- **Mean of a function of one occupation number.** Let `K` be a finite set of modes with energies
`ε : K → ℝ`, let `β > 0`, let `μ < ε j` for every mode `j`, and put `q j = exp (-β * (ε j - μ))`.
Let `k` be a mode and `g : ℕ → ℝ` a nonnegative function such that the series
`∑ m, (1 - q k) * q k ^ m * g m` converges with sum `c`. Then the series
`∑ n, (∏ j, (1 - q j) * q j ^ n j) * g (n k)` over all configurations `n : K → ℕ` converges with the
same sum `c`. So under the product of the geometric laws `m ↦ (1 - q j) * q j ^ m`, the mean of
`g (n k)` depends only on the law of mode `k`. This is a step of the proof of
`boseEinstein_occupation`. -/
lemma hasSum_prod_geometric_mul (ε : K → ℝ) {β μ : ℝ} (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (k : K) {g : ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m) {c : ℝ}
    (hg : HasSum (fun m => (1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ m * g m) c) :
    HasSum (fun n : K → ℕ =>
      (∏ j, (1 - exp (-β * (ε j - μ))) * exp (-β * (ε j - μ)) ^ n j) * g (n k)) c := by
  classical
  have hq0 : ∀ j, 0 ≤ exp (-β * (ε j - μ)) := fun j => (exp_pos _).le
  have hq1 : ∀ j, exp (-β * (ε j - μ)) < 1 := fun j => exp_neg_mul_sub_lt_one hβ (hμ j)
  have h := MetaMathlibExt.hasSum_prod_pi
    (f := fun j m => (1 - exp (-β * (ε j - μ))) * exp (-β * (ε j - μ)) ^ m *
      if j = k then g m else 1)
    (a := fun j => if j = k then c else 1)
    (fun j m => mul_nonneg (mul_nonneg (sub_nonneg.2 (hq1 j).le) (pow_nonneg (hq0 j) _))
      (by split_ifs <;> simp [hg0]))
    (fun j => by
      split_ifs with hj
      · subst hj; simpa using hg
      · simpa using hasSum_geometric_law (hq0 j) (hq1 j))
  convert h using 1
  · funext n
    conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k fun j => g (n j)]
    simp
  · simp

/-- **Bose–Einstein occupation of independent modes.** Let `K` be a nonempty finite set of
single-particle modes with energies `ε : K → ℝ`, let `β > 0`, and let the chemical potential `μ`
lie strictly below the ground-mode energy, `μ < min_k ε k`. A configuration is `n : K → ℕ`, with
particle number `N n = ∑ k, n k` and energy `E n = ∑ k, n k * ε k`. Put
`q k = exp (-β * (ε k - μ))`, `w μ' n = exp (-β * (E n - μ' * N n))`, `Ξ μ' = ∑' n, w μ' n`
(the sum over all configurations), `P n = w μ n / Ξ μ`, and
`n_B x = 1 / (exp (β * (x - μ)) - 1)`. Then:

1. the series `Ξ μ` converges (in `ℝ`, unconditionally, which for its nonnegative terms is
   absolute convergence) and `Ξ μ = ∏ k, 1 / (1 - exp (-β * (ε k - μ)))`; with `β` fixed, the
   series `Ξ μ'` converges exactly when `μ' < min_k ε k`;
2. under `P` the occupations are mutually independent and geometric:
   `P n = ∏ k, (1 - q k) * q k ^ n k` for every `n`, and the probability that `n k = m` is
   `(1 - q k) * q k ^ m` for every mode `k` and every `m : ℕ`;
3. the mean occupation of mode `k` is `n_B (ε k)`; the mean particle number is
   `∑ k, n_B (ε k)`, and `μ' ↦ log (Ξ μ')` is differentiable at `μ` with derivative
   `β * ∑ k, n_B (ε k)`, so the mean particle number is `β⁻¹ * d/dμ (log Ξ)`; the mean energy is
   `∑ k, ε k * n_B (ε k)`; the second moment of `n k` converges and its variance is
   `n_B (ε k) * (1 + n_B (ε k))`, which exceeds the mean `n_B (ε k)`.

Means are sums over all configurations weighted by `P`, stated with `HasSum`, so each also
asserts that its series converges. The derivative is in `μ`, at fixed `β`.

Source: [D. Tong, *Statistical Physics* (§3.5.1, pp. 78–79: the grand partition function of one
state, which converges only for E_r − μ > 0, (3.16), the product over states, the mean particle
number as a μ-derivative of log Z, and (3.17))][tong2021statistical]. The geometric laws, the
mean energy and the variance are derived here. -/
theorem boseEinstein_occupation {K : Type*} [Fintype K] [Nonempty K] (ε : K → ℝ) {β : ℝ}
    (hβ : 0 < β) {μ : ℝ} (hμ : μ < Finset.univ.inf' Finset.univ_nonempty ε) :
    let N : (K → ℕ) → ℝ := fun n => ∑ k, (n k : ℝ)
    let E : (K → ℕ) → ℝ := fun n => ∑ k, (n k : ℝ) * ε k
    let w : ℝ → (K → ℕ) → ℝ := fun μ' n => exp (-β * (E n - μ' * N n))
    let Ξ : ℝ → ℝ := fun μ' => ∑' n, w μ' n
    let q : K → ℝ := fun k => exp (-β * (ε k - μ))
    let P : (K → ℕ) → ℝ := fun n => w μ n / Ξ μ
    let nB : ℝ → ℝ := fun x => 1 / (exp (β * (x - μ)) - 1)
    (Summable (w μ) ∧ Ξ μ = ∏ k, 1 / (1 - exp (-β * (ε k - μ))) ∧
      ∀ μ', Summable (w μ') ↔ μ' < Finset.univ.inf' Finset.univ_nonempty ε) ∧
    ((∀ n, P n = ∏ k, (1 - q k) * q k ^ n k) ∧
      ∀ k m, HasSum (fun n => if n k = m then P n else 0) ((1 - q k) * q k ^ m)) ∧
    (∀ k, HasSum (fun n => P n * n k) (nB (ε k))) ∧
    HasSum (fun n => P n * N n) (∑ k, nB (ε k)) ∧
    HasDerivAt (fun μ' => log (Ξ μ')) (β * ∑ k, nB (ε k)) μ ∧
    HasSum (fun n => P n * E n) (∑ k, ε k * nB (ε k)) ∧
    ∀ k, Summable (fun n => P n * (n k : ℝ) ^ 2) ∧
      ∑' n, P n * (n k : ℝ) ^ 2 - (∑' n, P n * (n k : ℝ)) ^ 2 = nB (ε k) * (1 + nB (ε k)) ∧
      nB (ε k) < nB (ε k) * (1 + nB (ε k)) := by
  intro N E w Ξ q P nB
  have hμk : ∀ k, μ < ε k := fun k => hμ.trans_le (Finset.inf'_le _ (Finset.mem_univ k))
  have hq0 : ∀ k, 0 ≤ q k := fun k => (exp_pos _).le
  have hq1 : ∀ k, q k < 1 := fun k => exp_neg_mul_sub_lt_one hβ (hμk k)
  have hW : ∀ μ', (∀ k, μ' < ε k) →
      HasSum (w μ') (∏ k, (1 - exp (-β * (ε k - μ')))⁻¹) := fun μ' h => hasSum_weight ε hβ h
  have hΞ : Ξ μ = ∏ k, (1 - q k)⁻¹ := (hW μ hμk).tsum_eq
  have hP : ∀ n, P n = ∏ k, (1 - q k) * q k ^ n k := by
    intro n
    change w μ n / Ξ μ = _
    rw [hΞ, show w μ n = ∏ k, q k ^ n k from exp_neg_mul_sub_eq_prod ε β μ n,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [div_inv_eq_mul, mul_comm]
  have hnB : ∀ k, nB (ε k) = q k / (1 - q k) := by
    intro k
    have hq : 0 < q k := exp_pos _
    have he : exp (β * (ε k - μ)) = (q k)⁻¹ := by
      simp only [q, neg_mul, Real.exp_neg, inv_inv]
    change 1 / (exp (β * (ε k - μ)) - 1) = _
    rw [he]
    field_simp [hq.ne', (sub_pos.mpr (hq1 k)).ne']
  have hmode : ∀ k {g : ℕ → ℝ}, (∀ m, 0 ≤ g m) → ∀ {c : ℝ},
      HasSum (fun m => (1 - q k) * q k ^ m * g m) c → HasSum (fun n => P n * g (n k)) c := by
    intro k g hg0 c hg
    have h := hasSum_prod_geometric_mul ε hβ hμk k hg0 hg
    convert h using 2 with n
    rw [hP]
  have hmean : ∀ k, HasSum (fun n => P n * n k) (nB (ε k)) := fun k => by
    rw [hnB]
    exact hmode k (fun m => Nat.cast_nonneg m) (hasSum_geometric_law_mul_coe (hq0 k) (hq1 k))
  have hsq : ∀ k, HasSum (fun n => P n * (n k : ℝ) ^ 2) (q k * (1 + q k) / (1 - q k) ^ 2) :=
    fun k => hmode k (fun m => sq_nonneg _) (hasSum_geometric_law_mul_sq (hq0 k) (hq1 k))
  refine ⟨⟨(hW μ hμk).summable, ?_, ?_⟩, ⟨hP, ?_⟩, hmean, ?_, ?_, ?_, ?_⟩
  · rw [hΞ]
    simp only [q, one_div]
  · intro μ'
    constructor
    · intro hs
      by_contra h
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ε
      exact not_summable_weight ε hβ (k := k) (by rw [← hk]; exact not_lt.1 h) hs
    · intro h
      exact (hW μ' fun k => h.trans_le (Finset.inf'_le _ (Finset.mem_univ k))).summable
  · intro k m
    have h := hmode k (g := fun m' => if m' = m then 1 else 0) (fun m' => by split_ifs <;> simp)
      (hasSum_geometric_law_mul_ite m)
    convert h using 2 with n
    split_ifs <;> simp
  · have h := hasSum_sum (s := Finset.univ) fun k _ => hmean k
    convert h using 2 with n
    simp only [N, Finset.mul_sum]
  · -- near `μ`, `log Ξ = -∑ k, log (1 - exp (-β * (ε k - μ')))`
    set G : ℝ → ℝ := fun μ' => -∑ k, log (1 - exp (-β * (ε k - μ'))) with hG
    have hev : (fun μ' => log (Ξ μ')) =ᶠ[𝓝 μ] G := by
      filter_upwards [eventually_all.2 fun k => eventually_lt_nhds (hμk k)] with μ' h
      have hne : ∀ k, 1 - exp (-β * (ε k - μ')) ≠ 0 := fun k =>
        (sub_pos.mpr (exp_neg_mul_sub_lt_one hβ (h k))).ne'
      change log (∑' n, w μ' n) = G μ'
      rw [(hW μ' h).tsum_eq, Real.log_prod fun k _ => inv_ne_zero (hne k)]
      simp only [Real.log_inv, Finset.sum_neg_distrib, G]
    have hd : ∀ k, HasDerivAt (fun μ' => log (1 - exp (-β * (ε k - μ'))))
        (-(q k * (-β * -1)) / (1 - q k)) μ := fun k =>
      ((((hasDerivAt_id μ).const_sub (ε k)).const_mul (-β)).exp.const_sub 1).log
        (sub_pos.mpr (hq1 k)).ne'
    have hG' : HasDerivAt G (-∑ k, -(q k * (-β * -1)) / (1 - q k)) μ :=
      (HasDerivAt.fun_sum fun k _ => hd k).neg
    refine (hG'.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [hnB]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [(sub_pos.mpr (hq1 k)).ne']
  · have h := hasSum_sum (s := Finset.univ) fun k _ => (hmean k).mul_left (ε k)
    convert h using 2 with n
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro k
    have hq : 0 < q k := exp_pos _
    have h1 : 0 < 1 - q k := sub_pos.mpr (hq1 k)
    refine ⟨(hsq k).summable, ?_, ?_⟩
    · rw [(hsq k).tsum_eq, (hmean k).tsum_eq, hnB]
      field_simp
      ring
    · rw [hnB]
      have : 0 < q k / (1 - q k) := div_pos hq h1
      nlinarith

end Modes

/-! ## C. Bridge to Physlib's canonical ensemble -/

section Physlib

open MeasureTheory Temperature

/-- **The grand partition function as a canonical partition function.** Let `K` be a finite set of
modes with energies `ε : K → ℝ`, let `β > 0`, and let `μ < ε k` for every mode `k`. Let `𝓒` be a
canonical ensemble of Physlib on the configurations `n : K → ℕ` whose measure is the counting
measure and whose energy is `∑ k, n k * ε k - μ * ∑ k, n k`. Then the grand partition function
`∑' n, exp (-β * (∑ k, n k * ε k - μ * ∑ k, n k))` equals the mathematical partition function of
`𝓒` at the temperature with inverse temperature `β`, for every value `kB` of the Boltzmann
constant. -/
lemma tsum_weight_eq_mathematicalPartitionFunction {K : Type} [Fintype K] (ε : K → ℝ) {β : ℝ}
    (hβ : 0 < β) {μ : ℝ} (hμ : ∀ k, μ < ε k) (kB : BoltzmannConstant)
    (𝓒 : CanonicalEnsemble (K → ℕ))
    (henergy : 𝓒.energy = fun n => ∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ))
    (hcount : 𝓒.μ = Measure.count) :
    ∑' n : K → ℕ, exp (-β * (∑ k, (n k : ℝ) * ε k - μ * ∑ k, (n k : ℝ))) =
      𝓒.mathematicalPartitionFunction kB (ofβ kB β.toNNReal) := by
  have hT : ((ofβ kB β.toNNReal).β kB : ℝ) = β := by
    rw [β_ofβ, Real.coe_toNNReal _ hβ.le]
  have hs := (hasSum_weight ε hβ hμ).summable
  rw [CanonicalEnsemble.mathematicalPartitionFunction_eq_integral, hcount, henergy, hT,
    integral_countable]
  · simp
  · rw [integrable_count_iff]
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hs

end Physlib

end BoseEinsteinOccupation
