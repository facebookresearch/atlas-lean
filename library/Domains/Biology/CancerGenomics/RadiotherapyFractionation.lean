/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal radiotherapy fractionation with dose bounds: maximizing the tumor effect

Under the linear-quadratic model, a treatment of `N` fractions with doses `d = (d₁, …, d_N)`
has tumor effect and organ-at-risk (OAR) effect

  `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ ²`,  `E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ ²`,

where `δ > 0` is the sparing factor (the fraction of the dose reaching the OAR). The healing
problem `(P₁)` maximizes `E_T(N, d)` over `N ≥ 1` and `d ∈ ℝᴺ` subject to `E_OAR(N, d) ≤ γ_OAR`
and `d_min ≤ dᵢ ≤ d_max`, with `0 < d_min < d_max`. Write `φ₀ r = α₀ δ r + β₀ δ² r²`,
`λ₀ = max 1 (γ_OAR / φ₀ d_max)`, `ρ₀ = γ_OAR / φ₀ d_min`, `ω_δ = α_T / β_T - α₀ / (β₀ δ)` and
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)`, the equal dose with
`N φ₀ (d̄₀ N) = γ_OAR`.

The exact identity `E_T = β_T / (β₀ δ²) · E_OAR + β_T ω_δ ∑ dᵢ` (`tumorEffect_eq`) implies that
on the budget surface `E_OAR = γ_OAR` the tumor effect is an affine function of the total dose,
increasing when `ω_δ > 0` and decreasing when `ω_δ < 0`. This reduces `(P₁)` on the budget surface
to maximizing (`ω_δ > 0`) or minimizing (`ω_δ < 0`) the total dose.

## Conventions

* All radiosensitivities `α_T, β_T, α₀, β₀` and `δ`, `d_min`, `γ_OAR` are positive and
  `d_min < d_max`. The source takes `δ ∈ (0, 1]`; the proofs use only `δ > 0`.
* A treatment is a number of fractions `N : ℕ` with `1 ≤ N` and a dose vector `Fin N → ℝ`.
  `IsOptimal` means feasible and with tumor effect at least that of every feasible treatment.
* Floors and ceilings are `Nat.floor` and `Nat.ceil`; all of `λ₀`, `ρ₀` are positive, so they
  agree with the integer ones.

## Main results

* `optimal_fractionation`: all four regimes, including permutation invariance, ties and
  exclusion of every other optimal fraction count when `ω_δ ≠ 0`.
* `tumorEffect_eq`: the identity relating `E_T`, `E_OAR` and `ω_δ`.
* `sum_le_mul_equalDose`, `eq_equalDose_of_mul_le_sum`: under the budget, the total dose is at
  most `N d̄₀(N)`, with equality only for the equal schedule (Theorem 4).
* `isOptimal_iff_of_floor_eq`: if `⌊λ₀⌋ = ⌊ρ₀⌋` and `ρ₀ ≥ 2`, the unique solution is
  `⌊λ₀⌋` fractions at `d_max` (Theorem 6).
* `isOptimal_of_omega_eq_zero`, `isOptimal_iff_of_omega_eq_zero`,
  `isOptimal_equalDose_of_omega_eq_zero`: the case `ω_δ = 0` (Proposition 3); every feasible
  treatment that exhausts the budget is optimal, with no condition on `⌊λ₀⌋` and `⌊ρ₀⌋`.
* `isOptimal_iff_of_omega_pos`: if `⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ > 0`, the unique solution is
  hyperfractionation, `⌊ρ₀⌋` fractions of `d̄₀(⌊ρ₀⌋)` (Theorem 7).
* `tumorEffect_le_hypoSchedule`: for `ω_δ < 0` and `N φ₀ d_min ≤ γ_OAR ≤ N φ₀ d_max`, the
  schedule with `K` doses `d_min`, one dose `d*` and the rest `d_max` beats every feasible
  treatment of at least `N` fractions (Theorem 5 and the monotonicity in `N`).
* `isOptimal_hypoSchedule_of_omega_neg`, `isOptimal_floor_of_omega_neg`,
  `isOptimal_floor_or_hypoSchedule_of_omega_neg`: if `⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ < 0`, a solution is
  hypofractionation, the better of `⌊λ₀⌋` fractions at `d_max` and the `⌈λ₀⌉`-fraction schedule
  with `K` doses `d_min`, one dose `d*` and the rest `d_max` (Theorem 8).
* `intermediateDose_eq_dmax`: `d* = d_max` when the quotient defining `K` is a natural number
  (zero included) (Theorem 8 ii)).
* `floor_rho0_mono`, `floor_ceil_lambda0_mono`: how the optimal numbers of fractions depend on
  the data (Corollary 1).

## References

* L. A. Fernández and L. Fernández, *Analytical solution to the radiotherapy fractionation
  problem including dose bound constraints*, arXiv:2102.08237 (2021), Section 2, equations
  (2)–(6), (8)–(9), (13), (22)–(26), (28), (43), Theorems 4–8, Proposition 3, Corollary 1
  and Table 1;
  published in Operations Research Forum 3 (2022), 40.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.RadiotherapyFractionation

open Finset

/-- **Data of the healing fractionation problem.** Tumor radiosensitivities `α_T, β_T`, OAR
radiosensitivities `α₀, β₀`, sparing factor `δ`, dose bounds `d_min < d_max` and OAR budget `γ_OAR`,
all positive.

Source: Fernández and Fernández, arXiv:2102.08237, Section 2, problem `(P₁)`, (2)–(3). -/
structure Params where
  /-- Linear tumor radiosensitivity `α_T` (Gy⁻¹). -/
  αT : ℝ
  /-- Quadratic tumor radiosensitivity `β_T` (Gy⁻²). -/
  βT : ℝ
  /-- Linear OAR radiosensitivity `α₀` (Gy⁻¹). -/
  α0 : ℝ
  /-- Quadratic OAR radiosensitivity `β₀` (Gy⁻²). -/
  β0 : ℝ
  /-- Sparing factor `δ`: the OAR receives the dose `δ d` when the tumor receives `d`. -/
  δ : ℝ
  /-- Minimum dose per fraction `d_min` (Gy). -/
  dmin : ℝ
  /-- Maximum dose per fraction `d_max` (Gy). -/
  dmax : ℝ
  /-- Budget `γ_OAR` for the effect on the organ at risk. -/
  γ : ℝ
  αT_pos : 0 < αT
  βT_pos : 0 < βT
  α0_pos : 0 < α0
  β0_pos : 0 < β0
  δ_pos : 0 < δ
  dmin_pos : 0 < dmin
  dmin_lt_dmax : dmin < dmax
  γ_pos : 0 < γ

namespace Params

variable (P : Params)

/-- **Per-fraction tumor effect.** One fraction of dose `r` has tumor effect `α_T r + β_T r²`.

Source: Fernández and Fernández, arXiv:2102.08237, (2). -/
def phiT (r : ℝ) : ℝ := P.αT * r + P.βT * r ^ 2

/-- **Per-fraction organ-at-risk effect.** One fraction of dose `r` has OAR effect
`φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, (4). -/
def phi0 (r : ℝ) : ℝ := P.α0 * P.δ * r + P.β0 * P.δ ^ 2 * r ^ 2

/-- **Tumor effect of a treatment.** `N` fractions of doses `d` have tumor effect
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²`.

Source: Fernández and Fernández, arXiv:2102.08237, (2). -/
def tumorEffect (N : ℕ) (d : Fin N → ℝ) : ℝ :=
  P.αT * ∑ i, d i + P.βT * ∑ i, d i ^ 2

/-- **Organ-at-risk effect of a treatment.** `N` fractions of doses `d` have OAR effect
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ²`.

Source: Fernández and Fernández, arXiv:2102.08237, (3). -/
def oarEffect (N : ℕ) (d : Fin N → ℝ) : ℝ :=
  P.α0 * P.δ * ∑ i, d i + P.β0 * P.δ ^ 2 * ∑ i, d i ^ 2

/-- **Number of fractions at maximal dose that fit the budget.** `λ₀ = max 1 (γ_OAR / φ₀ d_max)`,
where `φ₀ r = α₀ δ r + β₀ δ² r²`: the number of fractions at `d_max` whose OAR effect is `γ_OAR`,
but at least `1`.

Source: Fernández and Fernández, arXiv:2102.08237, (5). -/
noncomputable def lambda0 : ℝ := max 1 (P.γ / P.phi0 P.dmax)

/-- **Number of fractions at minimal dose that fit the budget.** `ρ₀ = γ_OAR / φ₀ d_min`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`: the number of fractions at `d_min` whose OAR effect is `γ_OAR`.

Source: Fernández and Fernández, arXiv:2102.08237, (6). -/
noncomputable def rho0 : ℝ := P.γ / P.phi0 P.dmin

/-- **Hyper- versus hypofractionation discriminant.** `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, the tumor
`α/β` ratio minus the effective OAR ratio `α₀ / (β₀ δ)`.

Source: Fernández and Fernández, arXiv:2102.08237, (9). -/
noncomputable def omega : ℝ := P.αT / P.βT - P.α0 / (P.β0 * P.δ)

/-- **Budget-exhausting equal dose.** `d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)`;
for `N ≥ 1` it satisfies `N φ₀ (d̄₀ N) = γ_OAR`, where `φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, (13) and (28). -/
noncomputable def equalDose (N : ℕ) : ℝ :=
  (-P.α0 * N + √((P.α0 * N) ^ 2 + 4 * P.β0 * N * P.γ)) / (2 * P.β0 * P.δ * N)

/-- **Feasible treatment.** A treatment of `N ≥ 1` fractions `d` is feasible for the healing problem
when every dose lies in `[d_min, d_max]` and `E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR`.

Source: Fernández and Fernández, arXiv:2102.08237, Section 2, problem `(P₁)`. -/
def Feasible (N : ℕ) (d : Fin N → ℝ) : Prop :=
  1 ≤ N ∧ (∀ i, P.dmin ≤ d i ∧ d i ≤ P.dmax) ∧ P.oarEffect N d ≤ P.γ

/-- **Solution of the healing problem.** `(N, d)` solves the healing problem `(P₁)` (maximize
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`): it is feasible and its
tumor effect is at least that of every feasible treatment `(M, e)`.

Source: Fernández and Fernández, arXiv:2102.08237, Section 2, problem `(P₁)`. -/
def IsOptimal (N : ℕ) (d : Fin N → ℝ) : Prop :=
  P.Feasible N d ∧ ∀ (M : ℕ) (e : Fin M → ℝ), P.Feasible M e → P.tumorEffect M e ≤ P.tumorEffect N d

/-- **Nonnegative inverse of the per-fraction OAR effect.** `(-α₀ + √(α₀² + 4 β₀ u)) / (2 β₀ δ)`,
the nonnegative root `r` of `φ₀ r = u` for `u ≥ 0`, where `φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, (24) and Table 1. -/
noncomputable def phi0Inv (u : ℝ) : ℝ :=
  (-P.α0 + √(P.α0 ^ 2 + 4 * P.β0 * u)) / (2 * P.β0 * P.δ)

/-- **Number of minimal doses in the hypofractionated schedule.**
`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. The floor is
`Nat.floor`, which is `0` when the quotient is negative.

Source: Fernández and Fernández, arXiv:2102.08237, (25)–(26). -/
noncomputable def minDoseCount (N : ℕ) : ℕ :=
  ⌊((N : ℝ) * P.phi0 P.dmax - P.γ) / (P.phi0 P.dmax - P.phi0 P.dmin)⌋₊

/-- **Intermediate dose of the hypofractionated schedule.**
`d* = φ₀⁻¹(γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max)`, with `K = minDoseCount N`,
`φ₀ r = α₀ δ r + β₀ δ² r²` and `φ₀⁻¹ = phi0Inv`. It equals `d_max` when the quotient defining `K` is
a natural number (zero included), see `intermediateDose_eq_dmax`.

Source: Fernández and Fernández, arXiv:2102.08237, (24). -/
noncomputable def intermediateDose (N : ℕ) : ℝ :=
  P.phi0Inv (P.γ - P.minDoseCount N * P.phi0 P.dmin -
    ((N : ℝ) - P.minDoseCount N - 1) * P.phi0 P.dmax)

/-- **Hypofractionated schedule.** The schedule of `N` fractions whose first `K = minDoseCount N`
doses are `d_min`, whose next dose is `d* = intermediateDose N` and whose remaining doses are
`d_max`; when `K ≥ N` every dose is `d_min`. This is the dose vector
`(d_min, …, d_min, d*, d_max, …, d_max)`, with no intermediate dose when `d* = d_max`.

Source: Fernández and Fernández, arXiv:2102.08237, (22)–(23), Theorem 8 ii) and iii). -/
noncomputable def hypoSchedule (N : ℕ) : Fin N → ℝ := fun i =>
  if (i : ℕ) < P.minDoseCount N then P.dmin
  else if (i : ℕ) = P.minDoseCount N then P.intermediateDose N else P.dmax

/-! ### Elementary facts -/

private lemma a_pos : 0 < P.α0 * P.δ := mul_pos P.α0_pos P.δ_pos

private lemma b_pos : 0 < P.β0 * P.δ ^ 2 := by
  have := P.β0_pos; have := P.δ_pos; positivity

private lemma dmax_pos : 0 < P.dmax := P.dmin_pos.trans P.dmin_lt_dmax

private lemma phi0_sub (r s : ℝ) :
    P.phi0 s - P.phi0 r = (s - r) * (P.α0 * P.δ + P.β0 * P.δ ^ 2 * (r + s)) := by
  unfold phi0; ring

private lemma phiT_sub (r s : ℝ) :
    P.phiT s - P.phiT r = (s - r) * (P.αT + P.βT * (r + s)) := by
  unfold phiT; ring

private lemma phi0_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ P.phi0 r := by
  have := P.a_pos; have := P.b_pos; unfold phi0; positivity

private lemma phi0_pos {r : ℝ} (hr : 0 < r) : 0 < P.phi0 r := by
  have := P.a_pos; have := P.b_pos; unfold phi0; positivity

private lemma phiT_pos {r : ℝ} (hr : 0 < r) : 0 < P.phiT r := by
  have := P.αT_pos; have := P.βT_pos; unfold phiT; positivity

private lemma phi0_lt_phi0 {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : P.phi0 r < P.phi0 s := by
  have h := P.phi0_sub r s
  have : 0 < P.α0 * P.δ + P.β0 * P.δ ^ 2 * (r + s) := by
    have := P.a_pos; have := P.b_pos; have : 0 ≤ r + s := by linarith
    positivity
  nlinarith [mul_pos (sub_pos.2 hrs) this]

private lemma phi0_le_phi0 {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : P.phi0 r ≤ P.phi0 s := by
  rcases hrs.lt_or_eq with h | h
  · exact (P.phi0_lt_phi0 hr h).le
  · rw [h]

private lemma le_of_phi0_le {r s : ℝ} (hs : 0 ≤ s) (h : P.phi0 r ≤ P.phi0 s) : r ≤ s :=
  not_lt.1 fun hc => absurd h (not_le.2 (P.phi0_lt_phi0 hs hc))

private lemma phiT_lt_phiT {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : P.phiT r < P.phiT s := by
  have h := P.phiT_sub r s
  have : 0 < P.αT + P.βT * (r + s) := by
    have := P.αT_pos; have := P.βT_pos; have : 0 ≤ r + s := by linarith
    positivity
  nlinarith [mul_pos (sub_pos.2 hrs) this]

private lemma phiT_le_phiT {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : P.phiT r ≤ P.phiT s := by
  rcases hrs.lt_or_eq with h | h
  · exact (P.phiT_lt_phiT hr h).le
  · rw [h]

private lemma sqrt_ge {u : ℝ} (hu : 0 ≤ u) : P.α0 ≤ √(P.α0 ^ 2 + 4 * P.β0 * u) := by
  have := P.β0_pos
  calc P.α0 = √(P.α0 ^ 2) := (Real.sqrt_sq P.α0_pos.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

private lemma phi0Inv_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ P.phi0Inv u := by
  have := P.sqrt_ge hu; have := P.β0_pos; have := P.δ_pos
  unfold phi0Inv; apply div_nonneg <;> [linarith; positivity]

private lemma phi0_phi0Inv {u : ℝ} (hu : 0 ≤ u) : P.phi0 (P.phi0Inv u) = u := by
  have hβ := P.β0_pos; have hδ := P.δ_pos
  have hs := Real.sq_sqrt (show 0 ≤ P.α0 ^ 2 + 4 * P.β0 * u by positivity)
  unfold phi0 phi0Inv
  field_simp
  linear_combination hs

private lemma phi0Inv_phi0 {r : ℝ} (hr : 0 ≤ r) : P.phi0Inv (P.phi0 r) = r := by
  have h1 := P.phi0_phi0Inv (P.phi0_nonneg hr)
  have h2 := P.phi0Inv_nonneg (P.phi0_nonneg hr)
  exact le_antisymm (P.le_of_phi0_le hr h1.le) (P.le_of_phi0_le h2 h1.ge)

private lemma equalDose_eq {N : ℕ} (hN : 1 ≤ N) : P.equalDose N = P.phi0Inv (P.γ / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hβ := P.β0_pos; have hδ := P.δ_pos; have hγ := P.γ_pos
  have hsq : √((P.α0 * N) ^ 2 + 4 * P.β0 * N * P.γ) =
      N * √(P.α0 ^ 2 + 4 * P.β0 * (P.γ / N)) := by
    rw [show (P.α0 * N) ^ 2 + 4 * P.β0 * N * P.γ =
        (N : ℝ) ^ 2 * (P.α0 ^ 2 + 4 * P.β0 * (P.γ / N)) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hN'.le]
  unfold equalDose phi0Inv
  rw [hsq]
  field_simp

/-- **The equal dose exhausts the OAR budget.** For `N ≥ 1` the equal dose
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)` satisfies `N φ₀ (d̄₀ N) = γ_OAR`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, (13) and (28). -/
theorem mul_phi0_equalDose {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * P.phi0 (P.equalDose N) = P.γ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [P.equalDose_eq hN, P.phi0_phi0Inv (div_nonneg P.γ_pos.le hN'.le)]
  field_simp

/-- **The equal dose is nonnegative.** For `N ≥ 1`,
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)` is nonnegative.

Source: Fernández and Fernández, arXiv:2102.08237, (13) and (28). -/
theorem equalDose_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ P.equalDose N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [P.equalDose_eq hN]
  exact P.phi0Inv_nonneg (div_nonneg P.γ_pos.le hN'.le)

private lemma oarEffect_eq_sum (N : ℕ) (d : Fin N → ℝ) :
    P.oarEffect N d = ∑ i, P.phi0 (d i) := by
  simp only [oarEffect, phi0, sum_add_distrib, mul_sum]

private lemma tumorEffect_eq_sum (N : ℕ) (d : Fin N → ℝ) :
    P.tumorEffect N d = ∑ i, P.phiT (d i) := by
  simp only [tumorEffect, phiT, sum_add_distrib, mul_sum]

private lemma sum_const_fin (N : ℕ) (c : ℝ) : ∑ _i : Fin N, c = N * c := by
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Tumor effect through the OAR effect.** For every treatment,
`E_T(N, d) = β_T / (β₀ δ²) · E_OAR(N, d) + β_T ω_δ ∑ dᵢ`, where `ω_δ = α_T / β_T - α₀ / (β₀ δ)`.

Source: Fernández and Fernández, arXiv:2102.08237, (8)–(9). -/
theorem tumorEffect_eq (N : ℕ) (d : Fin N → ℝ) :
    P.tumorEffect N d =
      P.βT / (P.β0 * P.δ ^ 2) * P.oarEffect N d + P.βT * P.omega * ∑ i, d i := by
  have := P.β0_pos.ne'; have := P.δ_pos.ne'; have := P.βT_pos.ne'
  unfold tumorEffect oarEffect omega
  field_simp
  ring

private lemma Feasible.nonneg {P : Params} {N : ℕ} {d : Fin N → ℝ} (h : P.Feasible N d)
    (i : Fin N) : 0 ≤ d i :=
  P.dmin_pos.le.trans (h.2.1 i).1

private lemma Feasible.mul_phi0_dmin_le {P : Params} {N : ℕ} {d : Fin N → ℝ}
    (h : P.Feasible N d) : (N : ℝ) * P.phi0 P.dmin ≤ P.γ := by
  calc (N : ℝ) * P.phi0 P.dmin = ∑ _i : Fin N, P.phi0 P.dmin := (sum_const_fin N _).symm
    _ ≤ ∑ i, P.phi0 (d i) :=
        sum_le_sum fun i _ => P.phi0_le_phi0 P.dmin_pos.le (h.2.1 i).1
    _ = P.oarEffect N d := (P.oarEffect_eq_sum N d).symm
    _ ≤ P.γ := h.2.2

private lemma le_rho0_iff {N : ℕ} : (N : ℝ) ≤ P.rho0 ↔ (N : ℝ) * P.phi0 P.dmin ≤ P.γ := by
  rw [rho0, le_div_iff₀ (P.phi0_pos P.dmin_pos)]

private lemma rho0_nonneg : 0 ≤ P.rho0 :=
  div_nonneg P.γ_pos.le (P.phi0_pos P.dmin_pos).le

private lemma lambda0_nonneg : 0 ≤ P.lambda0 := le_max_of_le_left zero_le_one

private lemma Feasible.le_floor_rho0 {P : Params} {N : ℕ} {d : Fin N → ℝ}
    (h : P.Feasible N d) : N ≤ ⌊P.rho0⌋₊ :=
  Nat.le_floor (P.le_rho0_iff.2 h.mul_phi0_dmin_le)

private lemma Feasible.tumorEffect_le {P : Params} {N : ℕ} {d : Fin N → ℝ}
    (h : P.Feasible N d) : P.tumorEffect N d ≤ N * P.phiT P.dmax := by
  rw [P.tumorEffect_eq_sum, ← sum_const_fin]
  exact sum_le_sum fun i _ => P.phiT_le_phiT (h.nonneg i) (h.2.1 i).2

private lemma one_le_floor_lambda0 : 1 ≤ ⌊P.lambda0⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact le_max_left _ _)

private lemma one_le_ceil_lambda0 : 1 ≤ ⌈P.lambda0⌉₊ := by
  have h : (1 : ℝ) ≤ ⌈P.lambda0⌉₊ := (le_max_left _ _).trans (Nat.le_ceil _)
  exact_mod_cast h

private lemma constMax_feasible {n : ℕ} (hn : 1 ≤ n) (h : (n : ℝ) * P.phi0 P.dmax ≤ P.γ) :
    P.Feasible n (fun _ => P.dmax) :=
  ⟨hn, fun _ => ⟨P.dmin_lt_dmax.le, le_rfl⟩, by rw [P.oarEffect_eq_sum, sum_const_fin]; exact h⟩

private lemma tumorEffect_const (n : ℕ) (c : ℝ) :
    P.tumorEffect n (fun _ => c) = n * P.phiT c := by
  rw [P.tumorEffect_eq_sum, sum_const_fin]

private lemma oarEffect_const (n : ℕ) (c : ℝ) :
    P.oarEffect n (fun _ => c) = n * P.phi0 c := by
  rw [P.oarEffect_eq_sum, sum_const_fin]

private lemma Feasible.eq_constMax_of_le {P : Params} {M N : ℕ} {d : Fin M → ℝ}
    (hf : P.Feasible M d) (hMN : M ≤ N)
    (h : P.tumorEffect N (fun _ => P.dmax) ≤ P.tumorEffect M d) :
    M = N ∧ ∀ i, d i = P.dmax := by
  rw [P.tumorEffect_const] at h
  have hNM := le_of_mul_le_mul_right (h.trans hf.tumorEffect_le) (P.phiT_pos P.dmax_pos)
  obtain rfl := le_antisymm hMN (Nat.cast_le.mp hNM)
  refine ⟨rfl, fun i => ?_⟩
  have hle : ∀ j ∈ (univ : Finset (Fin M)), P.phiT (d j) ≤ P.phiT P.dmax :=
    fun j _ => P.phiT_le_phiT (hf.nonneg j) (hf.2.1 j).2
  have hsum : ∑ j, P.phiT (d j) = ∑ _j : Fin M, P.phiT P.dmax := by
    rw [sum_const_fin, ← P.tumorEffect_eq_sum]
    exact le_antisymm hf.tumorEffect_le h
  have hi := (sum_eq_sum_iff_of_le hle).1 hsum i (mem_univ _)
  exact (hf.2.1 i).2.eq_of_not_lt fun hlt => (P.phiT_lt_phiT (hf.nonneg i) hlt).ne hi

/-! ### Theorem 6: `⌊λ₀⌋ = ⌊ρ₀⌋` -/

/-- **All doses at the maximum when few fractions are feasible.** Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)` and `ρ₀ = γ_OAR / φ₀ d_min`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`ρ₀ ≥ 2` and `⌊λ₀⌋ = ⌊ρ₀⌋`, a treatment `(N, d)` solves the healing problem `(P₁)` (maximize
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`) if and only if `N = ⌊λ₀⌋`
and every dose is `d_max`.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 6. -/
theorem isOptimal_iff_of_floor_eq (hρ : 2 ≤ P.rho0) (hfl : ⌊P.lambda0⌋₊ = ⌊P.rho0⌋₊)
    {N : ℕ} {d : Fin N → ℝ} :
    P.IsOptimal N d ↔ N = ⌊P.lambda0⌋₊ ∧ ∀ i, d i = P.dmax := by
  have hn2 : 2 ≤ ⌊P.lambda0⌋₊ := by rw [hfl]; exact Nat.le_floor (by exact_mod_cast hρ)
  have hnL : (⌊P.lambda0⌋₊ : ℝ) ≤ P.γ / P.phi0 P.dmax := by
    have h1 : (⌊P.lambda0⌋₊ : ℝ) ≤ P.lambda0 := Nat.floor_le P.lambda0_nonneg
    have h2 : (2 : ℝ) ≤ ⌊P.lambda0⌋₊ := by exact_mod_cast hn2
    rcases le_max_iff.1 h1 with h | h
    · linarith
    · exact h
  have hfeas : P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax) :=
    P.constMax_feasible (by omega) ((le_div_iff₀ (P.phi0_pos P.dmax_pos)).1 hnL)
  have hphiT := P.phiT_pos P.dmax_pos
  have hbound : ∀ (M : ℕ) (e : Fin M → ℝ), P.Feasible M e →
      P.tumorEffect M e ≤ P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax) := by
    intro M e h
    rw [P.tumorEffect_const]
    have : (M : ℝ) ≤ ⌊P.lambda0⌋₊ := by exact_mod_cast h.le_floor_rho0.trans hfl.symm.le
    exact h.tumorEffect_le.trans (mul_le_mul_of_nonneg_right this hphiT.le)
  constructor
  · rintro ⟨hf, hopt⟩
    exact hf.eq_constMax_of_le (hf.le_floor_rho0.trans hfl.symm.le) (hopt _ _ hfeas)
  · rintro ⟨rfl, hd⟩
    obtain rfl : d = fun _ => P.dmax := funext hd
    exact ⟨hfeas, hbound⟩

/-! ### Theorem 4: equal doses maximize the total dose under the budget -/

private lemma sum_sq_sub (N : ℕ) (e : Fin N → ℝ) (t : ℝ) :
    ∑ i, (e i - t) ^ 2 = ∑ i, e i ^ 2 - 2 * t * ∑ i, e i + N * t ^ 2 := by
  have h : ∀ i, (e i - t) ^ 2 = e i ^ 2 - 2 * t * e i + t ^ 2 := fun i => by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const_fin]

/-- **Budget bound on the total dose.** For `N ≥ 1` real doses `e` with `E_OAR(N, e) ≤ γ_OAR`, the
total dose satisfies `∑ eᵢ ≤ N d̄₀(N)`, where
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)` is the equal dose with
`N φ₀ (d̄₀ N) = γ_OAR` and `φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 4, (14)–(15). -/
theorem sum_le_mul_equalDose {N : ℕ} (hN : 1 ≤ N) {e : Fin N → ℝ}
    (hoar : P.oarEffect N e ≤ P.γ) : ∑ i, e i ≤ N * P.equalDose N := by
  have ht := P.mul_phi0_equalDose hN
  have ht0 := P.equalDose_nonneg hN
  have hsq := sum_sq_sub N e (P.equalDose N)
  have h0 : 0 ≤ ∑ i, (e i - P.equalDose N) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have ha := P.a_pos; have hb := P.b_pos
  unfold oarEffect at hoar
  unfold phi0 at ht
  by_contra hc
  rw [not_le] at hc
  have hpos : 0 < P.α0 * P.δ + 2 * (P.β0 * P.δ ^ 2) * P.equalDose N := by positivity
  nlinarith [mul_pos (sub_pos.2 hc) hpos]

/-- **Equal doses are the unique maximizers of the total dose.** For `N ≥ 1` real doses `e` with
`E_OAR(N, e) ≤ γ_OAR` and `N d̄₀(N) ≤ ∑ eᵢ`, every dose equals `d̄₀(N)`, where
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)` is the equal dose with
`N φ₀ (d̄₀ N) = γ_OAR` and `φ₀ r = α₀ δ r + β₀ δ² r²`.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 4, (16)–(17). -/
theorem eq_equalDose_of_mul_le_sum {N : ℕ} (hN : 1 ≤ N) {e : Fin N → ℝ}
    (hoar : P.oarEffect N e ≤ P.γ) (hS : N * P.equalDose N ≤ ∑ i, e i) :
    ∀ i, e i = P.equalDose N := by
  have hS' := le_antisymm (P.sum_le_mul_equalDose hN hoar) hS
  have ht := P.mul_phi0_equalDose hN
  have hsq := sum_sq_sub N e (P.equalDose N)
  have hb := P.b_pos
  unfold oarEffect at hoar
  unfold phi0 at ht
  have hQ : ∑ i, e i ^ 2 ≤ N * P.equalDose N ^ 2 := by
    rw [hS'] at hoar
    nlinarith
  have hz : ∑ i, (e i - P.equalDose N) ^ 2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => sq_nonneg _)
    rw [hsq, hS']; nlinarith
  intro i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (e i - P.equalDose N)).1 hz i
    (mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

private lemma equalDose_pos {N : ℕ} (hN : 1 ≤ N) : 0 < P.equalDose N := by
  have ht := P.mul_phi0_equalDose hN
  rcases (P.equalDose_nonneg hN).lt_or_eq with h | h
  · exact h
  · rw [← h] at ht; unfold phi0 at ht; have := P.γ_pos; simp at ht; linarith

private lemma mul_equalDose_lt {M n : ℕ} (hM : 1 ≤ M) (hMn : M < n) :
    M * P.equalDose M < n * P.equalDose n := by
  have hn : 1 ≤ n := hM.trans hMn.le
  have h1 := P.mul_phi0_equalDose hM
  have h2 := P.mul_phi0_equalDose hn
  have hp := P.equalDose_pos hM
  have hq := P.equalDose_pos hn
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMn' : (M : ℝ) + 1 ≤ n := by exact_mod_cast hMn
  have ha := P.a_pos; have hb := P.b_pos
  unfold phi0 at h1 h2
  set p := (M : ℝ) * P.equalDose M with hpdef
  set q := (n : ℝ) * P.equalDose n with hqdef
  have e1 : P.α0 * P.δ * M * p + P.β0 * P.δ ^ 2 * p ^ 2 = P.γ * M := by
    rw [hpdef]; linear_combination (M : ℝ) * h1
  have e2 : P.α0 * P.δ * n * q + P.β0 * P.δ ^ 2 * q ^ 2 = P.γ * n := by
    rw [hqdef]; linear_combination (n : ℝ) * h2
  have hp0 : 0 < p := by positivity
  by_contra hc
  rw [not_lt] at hc
  have hMpos : (0 : ℝ) < M := by linarith
  -- γ n M = a n M q + b M q² = a n M p + b n p², contradiction with q ≤ p, M < n
  have e3 : P.α0 * P.δ * n * M * q + P.β0 * P.δ ^ 2 * M * q ^ 2 =
      P.α0 * P.δ * n * M * p + P.β0 * P.δ ^ 2 * n * p ^ 2 := by
    linear_combination (M : ℝ) * e2 - (n : ℝ) * e1
  have hq0 : 0 < q := by positivity
  have hq2 : q ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hq0.le hc 2
  have k1 : P.α0 * P.δ * n * M * q ≤ P.α0 * P.δ * n * M * p := by
    have : 0 ≤ P.α0 * P.δ * n * M := by positivity
    nlinarith
  have k2 : P.β0 * P.δ ^ 2 * M * q ^ 2 ≤ P.β0 * P.δ ^ 2 * M * p ^ 2 := by
    have : 0 ≤ P.β0 * P.δ ^ 2 * M := by positivity
    nlinarith
  have k3 : P.β0 * P.δ ^ 2 * M * p ^ 2 < P.β0 * P.δ ^ 2 * n * p ^ 2 := by
    have : 0 < P.β0 * P.δ ^ 2 * p ^ 2 := by positivity
    nlinarith
  linarith

private lemma mul_equalDose_le {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) :
    M * P.equalDose M ≤ n * P.equalDose n := by
  rcases hMn.lt_or_eq with h | h
  · exact (P.mul_equalDose_lt hM h).le
  · rw [h]

private lemma equalDose_mem {N : ℕ} (hN : 1 ≤ N) (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) : P.dmin ≤ P.equalDose N ∧ P.equalDose N ≤ P.dmax := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht := P.mul_phi0_equalDose hN
  constructor
  · refine P.le_of_phi0_le (P.equalDose_nonneg hN) ?_
    exact le_of_mul_le_mul_left (h1.trans ht.ge) hN'
  · refine P.le_of_phi0_le P.dmax_pos.le ?_
    exact le_of_mul_le_mul_left (ht.le.trans h2) hN'

private lemma feasible_equalDose {N : ℕ} (hN : 1 ≤ N) (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) :
    P.Feasible N (fun _ => P.equalDose N) ∧ P.oarEffect N (fun _ => P.equalDose N) = P.γ := by
  have heq : P.oarEffect N (fun _ => P.equalDose N) = P.γ := by
    rw [P.oarEffect_const]; exact P.mul_phi0_equalDose hN
  exact ⟨⟨hN, fun _ => P.equalDose_mem hN h1 h2, heq.le⟩, heq⟩

/-- Facts on `n = ⌊ρ₀⌋` when `⌊λ₀⌋ < ⌊ρ₀⌋`: `1 ≤ n`, `n φ₀ d_min ≤ γ_OAR < n φ₀ d_max`. -/
private lemma floor_rho0_facts (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) :
    1 ≤ ⌊P.rho0⌋₊ ∧ (⌊P.rho0⌋₊ : ℝ) * P.phi0 P.dmin ≤ P.γ ∧
      P.γ < ⌊P.rho0⌋₊ * P.phi0 P.dmax := by
  refine ⟨P.one_le_floor_lambda0.trans hfl.le, P.le_rho0_iff.1 (Nat.floor_le P.rho0_nonneg), ?_⟩
  have h1 : P.lambda0 < ⌊P.lambda0⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊P.lambda0⌋₊ + 1 : ℕ) : ℝ) ≤ ⌊P.rho0⌋₊ := by exact_mod_cast hfl
  have h3 : P.γ / P.phi0 P.dmax < ⌊P.rho0⌋₊ := by
    push_cast at h2; exact (le_max_right _ _).trans_lt (h1.trans_le h2)
  exact (div_lt_iff₀ (P.phi0_pos P.dmax_pos)).1 h3

/-! ### Theorem 7: `ω_δ > 0`, hyperfractionation -/

/-- **Hyperfractionation when the tumor `α/β` ratio is large.** Let `λ₀ = max 1 (γ_OAR / φ₀ d_max)`,
`ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ > 0`, a treatment `(N, d)` solves the healing problem `(P₁)` (maximize
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`) if and only if `N = ⌊ρ₀⌋`
and every dose is the equal dose `d̄₀(⌊ρ₀⌋)`, with
`d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)`. The source's hypothesis `ρ₀ ≥ 2`
follows from `⌊λ₀⌋ < ⌊ρ₀⌋`, since `⌊λ₀⌋ ≥ 1`.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 7. -/
theorem isOptimal_iff_of_omega_pos (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) (hω : 0 < P.omega)
    {N : ℕ} {d : Fin N → ℝ} :
    P.IsOptimal N d ↔ N = ⌊P.rho0⌋₊ ∧ ∀ i, d i = P.equalDose ⌊P.rho0⌋₊ := by
  obtain ⟨hn1, h1, h2⟩ := P.floor_rho0_facts hfl
  obtain ⟨hfeas, hoar⟩ := P.feasible_equalDose hn1 h1 h2.le
  have hc : 0 < P.βT / (P.β0 * P.δ ^ 2) := div_pos P.βT_pos P.b_pos
  have hκ : 0 < P.βT * P.omega := mul_pos P.βT_pos hω
  have hval : P.tumorEffect ⌊P.rho0⌋₊ (fun _ => P.equalDose ⌊P.rho0⌋₊) =
      P.βT / (P.β0 * P.δ ^ 2) * P.γ + P.βT * P.omega * (⌊P.rho0⌋₊ * P.equalDose ⌊P.rho0⌋₊) := by
    rw [P.tumorEffect_eq, hoar, sum_const_fin]
  -- upper bound for every feasible treatment
  have hbound : ∀ (M : ℕ) (e : Fin M → ℝ), P.Feasible M e →
      P.tumorEffect M e ≤ P.βT / (P.β0 * P.δ ^ 2) * P.oarEffect M e +
        P.βT * P.omega * (M * P.equalDose M) ∧
      (M : ℝ) * P.equalDose M ≤ ⌊P.rho0⌋₊ * P.equalDose ⌊P.rho0⌋₊ := by
    intro M e h
    refine ⟨?_, P.mul_equalDose_le h.1 h.le_floor_rho0⟩
    rw [P.tumorEffect_eq]
    have := P.sum_le_mul_equalDose h.1 h.2.2
    nlinarith
  have hbound' : ∀ (M : ℕ) (e : Fin M → ℝ), P.Feasible M e →
      P.tumorEffect M e ≤ P.tumorEffect ⌊P.rho0⌋₊ (fun _ => P.equalDose ⌊P.rho0⌋₊) := by
    intro M e h
    obtain ⟨k1, k2⟩ := hbound M e h
    rw [hval]
    have := h.2.2
    nlinarith
  constructor
  · rintro ⟨hf, hopt⟩
    have hge := hopt _ _ hfeas
    obtain ⟨k1, k2⟩ := hbound N d hf
    have hS := P.sum_le_mul_equalDose hf.1 hf.2.2
    rw [hval, P.tumorEffect_eq] at hge
    have hoarle := hf.2.2
    -- the total dose reaches `⌊ρ₀⌋ d̄₀(⌊ρ₀⌋)`
    have hS2 : (⌊P.rho0⌋₊ : ℝ) * P.equalDose ⌊P.rho0⌋₊ ≤ ∑ i, d i := by nlinarith
    have hNeq : N = ⌊P.rho0⌋₊ := by
      by_contra hne
      have := P.mul_equalDose_lt hf.1 (lt_of_le_of_ne hf.le_floor_rho0 hne)
      linarith
    subst hNeq
    exact ⟨rfl, P.eq_equalDose_of_mul_le_sum hf.1 hf.2.2 hS2⟩
  · rintro ⟨rfl, hd⟩
    obtain rfl : d = fun _ => P.equalDose ⌊P.rho0⌋₊ := funext hd
    exact ⟨hfeas, hbound'⟩

/-! ### Proposition 3: `ω_δ = 0` -/

/-- **Exhausting the budget suffices for optimality when `ω_δ = 0`.** Let
`ω_δ = α_T / β_T - α₀ / (β₀ δ)`. If `ω_δ = 0`, every treatment `(N, d)` with `N ≥ 1`,
`d_min ≤ dᵢ ≤ d_max` and `E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² = γ_OAR` solves the healing problem
`(P₁)` (maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`). No condition on `⌊λ₀⌋` and `⌊ρ₀⌋` is needed.

Source: Fernández and Fernández, arXiv:2102.08237, Proposition 3 and (8)–(9). -/
theorem isOptimal_of_omega_eq_zero (hω : P.omega = 0) {N : ℕ} {d : Fin N → ℝ}
    (hf : P.Feasible N d) (heq : P.oarEffect N d = P.γ) : P.IsOptimal N d := by
  have hc : 0 < P.βT / (P.β0 * P.δ ^ 2) := div_pos P.βT_pos P.b_pos
  refine ⟨hf, fun M e h => ?_⟩
  rw [P.tumorEffect_eq, P.tumorEffect_eq, hω, heq]
  simp only [mul_zero, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left h.2.2 hc.le

/-- **Budget-exhausting treatments are optimal when `ω_δ = 0`.** Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)`, `ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`. If `⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ = 0`, a treatment `(N, d)` solves the healing
problem `(P₁)` (maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`) if and only if it is
feasible and `E_OAR(N, d) = γ_OAR`. The source's hypothesis `ρ₀ ≥ 2` follows from `⌊λ₀⌋ < ⌊ρ₀⌋`.

Source: Fernández and Fernández, arXiv:2102.08237, Proposition 3. -/
theorem isOptimal_iff_of_omega_eq_zero (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) (hω : P.omega = 0)
    {N : ℕ} {d : Fin N → ℝ} :
    P.IsOptimal N d ↔ P.Feasible N d ∧ P.oarEffect N d = P.γ := by
  obtain ⟨hn1, h1, h2⟩ := P.floor_rho0_facts hfl
  obtain ⟨hfeas, hoar⟩ := P.feasible_equalDose hn1 h1 h2.le
  have hc : 0 < P.βT / (P.β0 * P.δ ^ 2) := div_pos P.βT_pos P.b_pos
  have hE : ∀ (M : ℕ) (e : Fin M → ℝ),
      P.tumorEffect M e = P.βT / (P.β0 * P.δ ^ 2) * P.oarEffect M e := by
    intro M e; rw [P.tumorEffect_eq, hω]; ring
  constructor
  · rintro ⟨hf, hopt⟩
    refine ⟨hf, le_antisymm hf.2.2 ?_⟩
    have := hopt _ _ hfeas
    rw [hE, hE, hoar] at this
    exact le_of_mul_le_mul_left this hc
  · rintro ⟨hf, heq⟩
    exact P.isOptimal_of_omega_eq_zero hω hf heq

/-- **Equal budget-exhausting schedules are optimal when `ω_δ = 0`.** Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)`, `ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`. If `ω_δ = 0` and `⌈λ₀⌉ ≤ N ≤ ⌊ρ₀⌋`, the treatment of `N` equal fractions
of dose `d̄₀(N) = (-α₀ N + √((α₀ N)² + 4 β₀ N γ_OAR)) / (2 β₀ δ N)` solves the healing problem
`(P₁)` (maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`).

Source: Fernández and Fernández, arXiv:2102.08237, Proposition 3, (28). -/
theorem isOptimal_equalDose_of_omega_eq_zero (hω : P.omega = 0) {N : ℕ}
    (hN1 : ⌈P.lambda0⌉₊ ≤ N) (hN2 : N ≤ ⌊P.rho0⌋₊) :
    P.IsOptimal N (fun _ => P.equalDose N) := by
  have hN : 1 ≤ N := P.one_le_ceil_lambda0.trans hN1
  have h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ :=
    P.le_rho0_iff.1 ((Nat.cast_le.2 hN2).trans (Nat.floor_le P.rho0_nonneg))
  have h2 : P.γ ≤ N * P.phi0 P.dmax := by
    have : P.γ / P.phi0 P.dmax ≤ N :=
      (le_max_right _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hN1))
    exact (div_le_iff₀ (P.phi0_pos P.dmax_pos)).1 this
  obtain ⟨hfeas, hoar⟩ := P.feasible_equalDose hN h1 h2
  exact P.isOptimal_of_omega_eq_zero hω hfeas hoar

/-! ### Theorems 5 and 8: `ω_δ < 0`, hypofractionation -/

/-- The chord slope of the tumor effect against the OAR effect between two doses with sum `s`:
`(α_T + β_T s) / (α₀ δ + β₀ δ² s)`. -/
private noncomputable def slope (s : ℝ) : ℝ :=
  (P.αT + P.βT * s) / (P.α0 * P.δ + P.β0 * P.δ ^ 2 * s)

private lemma denom_pos {s : ℝ} (hs : 0 ≤ s) : 0 < P.α0 * P.δ + P.β0 * P.δ ^ 2 * s := by
  have := P.a_pos; have := P.b_pos; positivity

private lemma phiT_sub_eq_slope {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    P.phiT s - P.phiT r = P.slope (r + s) * (P.phi0 s - P.phi0 r) := by
  have hd := P.denom_pos (add_nonneg hr hs)
  rw [P.phiT_sub, P.phi0_sub, slope, div_mul_eq_mul_div, eq_div_iff hd.ne']
  ring

private lemma cross_of_omega_neg (hω : P.omega < 0) :
    P.αT * (P.β0 * P.δ ^ 2) < P.βT * (P.α0 * P.δ) := by
  have h := sub_neg.1 hω
  rw [div_lt_div_iff₀ P.βT_pos (mul_pos P.β0_pos P.δ_pos)] at h
  nlinarith [mul_lt_mul_of_pos_left h P.δ_pos]

private lemma slope_mono (hκ : P.αT * (P.β0 * P.δ ^ 2) ≤ P.βT * (P.α0 * P.δ)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : P.slope s ≤ P.slope t := by
  unfold slope
  rw [div_le_div_iff₀ (P.denom_pos hs) (P.denom_pos (hs.trans hst))]
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hκ)]

private lemma slope_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ P.slope s := by
  have := P.αT_pos; have := P.βT_pos
  exact div_nonneg (by positivity) (P.denom_pos hs).le

/-- Per-fraction bound by the two chords through `d_min`, `d*` and `d_max`. -/
private lemma phiT_le_chords (hκ : P.αT * (P.β0 * P.δ ^ 2) ≤ P.βT * (P.α0 * P.δ))
    {ds e : ℝ} (hds1 : P.dmin ≤ ds) (hds2 : ds ≤ P.dmax) (he1 : P.dmin ≤ e) (he2 : e ≤ P.dmax) :
    P.phiT e ≤ P.phiT P.dmin + P.slope (P.dmin + ds) * (P.phi0 e - P.phi0 P.dmin) +
      (P.slope (ds + P.dmax) - P.slope (P.dmin + ds)) * max (P.phi0 e - P.phi0 ds) 0 := by
  have hm := P.dmin_pos.le
  have hds0 : 0 ≤ ds := hm.trans hds1
  have he0 : 0 ≤ e := hm.trans he1
  have hθ : 0 ≤ P.slope (ds + P.dmax) - P.slope (P.dmin + ds) :=
    sub_nonneg.2 (P.slope_mono hκ (by positivity) (by linarith))
  rcases le_total e ds with h | h
  · have k1 := P.phiT_sub_eq_slope hm he0
    have k2 : P.slope (P.dmin + e) ≤ P.slope (P.dmin + ds) :=
      P.slope_mono hκ (by positivity) (by linarith)
    have k3 : 0 ≤ P.phi0 e - P.phi0 P.dmin := sub_nonneg.2 (P.phi0_le_phi0 hm he1)
    have k4 := mul_nonneg hθ (le_max_right (P.phi0 e - P.phi0 ds) 0)
    nlinarith [mul_le_mul_of_nonneg_right k2 k3]
  · have k1 := P.phiT_sub_eq_slope hds0 he0
    have k2 := P.phiT_sub_eq_slope hm hds0
    have k3 : P.slope (ds + e) ≤ P.slope (ds + P.dmax) :=
      P.slope_mono hκ (by positivity) (by linarith)
    have k4 : 0 ≤ P.phi0 e - P.phi0 ds := sub_nonneg.2 (P.phi0_le_phi0 hds0 h)
    rw [max_eq_left k4]
    nlinarith [mul_le_mul_of_nonneg_right k3 k4]

/-- Counting bound: at most `N - K - 1` values can exceed `R`, in total by `(N - K - 1)(B - R)`. -/
private lemma sum_max_sub_le {M N K : ℕ} (u : Fin M → ℝ) {A B R : ℝ} (hA : ∀ i, A ≤ u i)
    (hB : ∀ i, u i ≤ B) (hA0 : 0 ≤ A) (hAR : A ≤ R) (hRB : R ≤ B) (hKN : K + 1 ≤ N)
    (hNM : N ≤ M) (hsum : ∑ i, u i ≤ K * A + R + ((N : ℝ) - K - 1) * B) :
    ∑ i, max (u i - R) 0 ≤ ((N : ℝ) - K - 1) * (B - R) := by
  classical
  have hmax : ∑ i, max (u i - R) 0 = ∑ i ∈ univ.filter (fun i => R < u i), (u i - R) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : R < u i
    · simp only [h, ↓reduceIte]; exact max_eq_left (by linarith)
    · simp only [h, ↓reduceIte]; exact max_eq_right (by linarith [not_lt.1 h])
  rw [hmax]
  set J := univ.filter (fun i => R < u i)
  set Jc := univ.filter (fun i => ¬ R < u i)
  have hNK : ((K : ℝ) + 1) ≤ N := by exact_mod_cast hKN
  by_cases hj : J.card + K + 1 ≤ N
  · have hj' : (J.card : ℝ) + K + 1 ≤ N := by exact_mod_cast hj
    calc ∑ i ∈ J, (u i - R) ≤ ∑ _i ∈ J, (B - R) := sum_le_sum fun i _ => by linarith [hB i]
      _ = J.card * (B - R) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) - K - 1) * (B - R) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have hj' : (N : ℝ) ≤ J.card + K := by
      have : N ≤ J.card + K := by omega
      exact_mod_cast this
    have hsplit := sum_filter_add_sum_filter_not univ (fun i => R < u i) u
    have hcompl : (Jc.card : ℝ) * A ≤ ∑ i ∈ Jc, u i := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun i _ => hA i
    have hcard' : (J.card : ℝ) + Jc.card = M := by
      have := sum_filter_add_sum_filter_not univ (fun i => R < u i) (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at this
      exact this
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ J.card + K - N by linarith) (sub_nonneg.2 hAR),
      mul_nonneg (show (0 : ℝ) ≤ M - N by linarith) hA0]

private lemma sum_hypoSchedule (f : ℝ → ℝ) {N : ℕ} (hK : P.minDoseCount N < N) :
    ∑ i, f (P.hypoSchedule N i) = P.minDoseCount N * f P.dmin + f (P.intermediateDose N) +
      ((N : ℝ) - P.minDoseCount N - 1) * f P.dmax := by
  set K := P.minDoseCount N with hKdef
  have h := Fin.sum_univ_eq_sum_range
    (fun k => f (if k < K then P.dmin else if k = K then P.intermediateDose N else P.dmax)) N
  rw [show (∑ i, f (P.hypoSchedule N i)) = ∑ i : Fin N,
      f (if (i : ℕ) < K then P.dmin else if (i : ℕ) = K then P.intermediateDose N else P.dmax)
    from rfl, h, ← sum_range_add_sum_Ico _ (show K + 1 ≤ N by omega), sum_range_succ]
  have hA : ∑ k ∈ range K,
      f (if k < K then P.dmin else if k = K then P.intermediateDose N else P.dmax) =
      ∑ _k ∈ range K, f P.dmin :=
    sum_congr rfl fun k hk => by simp [mem_range.1 hk]
  have hB : ∑ k ∈ Ico (K + 1) N,
      f (if k < K then P.dmin else if k = K then P.intermediateDose N else P.dmax) =
      ∑ _k ∈ Ico (K + 1) N, f P.dmax :=
    sum_congr rfl fun k hk => by
      have := (mem_Ico.1 hk).1
      simp [show ¬ k < K by omega, show k ≠ K by omega]
  rw [hA, hB, sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  simp only [lt_irrefl, ↓reduceIte]
  push_cast
  ring

private lemma sum_hypoSchedule_all (f : ℝ → ℝ) {N : ℕ} (hK : N ≤ P.minDoseCount N) :
    ∑ i, f (P.hypoSchedule N i) = N * f P.dmin := by
  rw [← sum_const_fin]
  refine sum_congr rfl fun i _ => ?_
  have := i.2
  simp [hypoSchedule, show (i : ℕ) < P.minDoseCount N by omega]

private lemma minDoseCount_facts {N : ℕ} (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) :
    (P.minDoseCount N : ℝ) * (P.phi0 P.dmax - P.phi0 P.dmin) ≤ N * P.phi0 P.dmax - P.γ ∧
      (N : ℝ) * P.phi0 P.dmax - P.γ < (P.minDoseCount N + 1) * (P.phi0 P.dmax - P.phi0 P.dmin) ∧
      P.minDoseCount N ≤ N := by
  have hd : 0 < P.phi0 P.dmax - P.phi0 P.dmin :=
    sub_pos.2 (P.phi0_lt_phi0 P.dmin_pos.le P.dmin_lt_dmax)
  have hr0 : 0 ≤ ((N : ℝ) * P.phi0 P.dmax - P.γ) / (P.phi0 P.dmax - P.phi0 P.dmin) :=
    div_nonneg (by linarith) hd.le
  have k1 := Nat.floor_le hr0
  have k2 := Nat.lt_floor_add_one (((N : ℝ) * P.phi0 P.dmax - P.γ) /
    (P.phi0 P.dmax - P.phi0 P.dmin))
  unfold minDoseCount
  refine ⟨(le_div_iff₀ hd).1 k1, (div_lt_iff₀ hd).1 k2, ?_⟩
  have : (⌊((N : ℝ) * P.phi0 P.dmax - P.γ) / (P.phi0 P.dmax - P.phi0 P.dmin)⌋₊ : ℝ) ≤ N :=
    k1.trans ((div_le_iff₀ hd).2 (by nlinarith))
  exact_mod_cast this

/-- Facts on the remainder `R = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` when `K < N`. -/
private lemma remainder_facts {N : ℕ} (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) :
    P.phi0 P.dmin < P.γ - P.minDoseCount N * P.phi0 P.dmin -
        ((N : ℝ) - P.minDoseCount N - 1) * P.phi0 P.dmax ∧
      P.γ - P.minDoseCount N * P.phi0 P.dmin -
        ((N : ℝ) - P.minDoseCount N - 1) * P.phi0 P.dmax ≤ P.phi0 P.dmax := by
  obtain ⟨k1, k2, -⟩ := P.minDoseCount_facts h1 h2
  constructor <;> nlinarith

private lemma intermediateDose_facts {N : ℕ} (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) :
    P.phi0 (P.intermediateDose N) = P.γ - P.minDoseCount N * P.phi0 P.dmin -
        ((N : ℝ) - P.minDoseCount N - 1) * P.phi0 P.dmax ∧
      P.dmin < P.intermediateDose N ∧ P.intermediateDose N ≤ P.dmax := by
  obtain ⟨hRm, hRx⟩ := P.remainder_facts h1 h2
  have hR0 := (P.phi0_pos P.dmin_pos).le.trans hRm.le
  have hds := P.phi0_phi0Inv hR0
  have hds0 := P.phi0Inv_nonneg hR0
  refine ⟨hds, ?_, P.le_of_phi0_le P.dmax_pos.le (by unfold intermediateDose; rw [hds]; exact hRx)⟩
  refine lt_of_le_of_ne (P.le_of_phi0_le hds0 ?_) ?_
  · unfold intermediateDose; rw [hds]; exact hRm.le
  · intro h
    unfold intermediateDose at h
    have h' := congrArg P.phi0 h
    rw [hds] at h'
    linarith

private lemma feasible_hypoSchedule_of {N : ℕ} (hN : 1 ≤ N) (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ)
    (h2 : P.γ ≤ N * P.phi0 P.dmax) :
    P.Feasible N (P.hypoSchedule N) ∧ P.oarEffect N (P.hypoSchedule N) = P.γ := by
  obtain ⟨k1, -, hKN⟩ := P.minDoseCount_facts h1 h2
  rcases hKN.lt_or_eq with hK | hK
  · obtain ⟨hds, hds1, hds2⟩ := P.intermediateDose_facts h1 h2
    have hoar : P.oarEffect N (P.hypoSchedule N) = P.γ := by
      rw [P.oarEffect_eq_sum, P.sum_hypoSchedule _ hK, hds]; ring
    refine ⟨⟨hN, fun i => ?_, hoar.le⟩, hoar⟩
    unfold hypoSchedule
    split_ifs
    · exact ⟨le_rfl, P.dmin_lt_dmax.le⟩
    · exact ⟨hds1.le, hds2⟩
    · exact ⟨P.dmin_lt_dmax.le, le_rfl⟩
  · have hγ : P.γ = N * P.phi0 P.dmin := by rw [hK] at k1; nlinarith
    have hoar : P.oarEffect N (P.hypoSchedule N) = P.γ := by
      rw [P.oarEffect_eq_sum, P.sum_hypoSchedule_all _ hK.ge, hγ]
    refine ⟨⟨hN, fun i => ?_, hoar.le⟩, hoar⟩
    have := i.2
    simp only [hypoSchedule, show (i : ℕ) < P.minDoseCount N by omega, ↓reduceIte]
    exact ⟨le_rfl, P.dmin_lt_dmax.le⟩

/-- **No intermediate dose when the count of minimal doses is exact.** Let
`φ₀ r = α₀ δ r + β₀ δ² r²`. If the quotient `q = (N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)`
equals `K = minDoseCount N = ⌊q⌋`, that is, `q` is a natural number (zero included), then the
intermediate dose `d* = φ₀⁻¹(γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max)` equals `d_max`, so
`hypoSchedule N` has `K` doses `d_min` and `N - K` doses `d_max` (all `d_min` when `K ≥ N`).

Source: Fernández and Fernández, arXiv:2102.08237, (22), (25) and Theorem 8 ii). -/
theorem intermediateDose_eq_dmax {N : ℕ}
    (hK : ((N : ℝ) * P.phi0 P.dmax - P.γ) / (P.phi0 P.dmax - P.phi0 P.dmin) = P.minDoseCount N) :
    P.intermediateDose N = P.dmax := by
  have hd : 0 < P.phi0 P.dmax - P.phi0 P.dmin :=
    sub_pos.2 (P.phi0_lt_phi0 P.dmin_pos.le P.dmin_lt_dmax)
  rw [div_eq_iff hd.ne'] at hK
  have hR : P.γ - P.minDoseCount N * P.phi0 P.dmin -
      ((N : ℝ) - P.minDoseCount N - 1) * P.phi0 P.dmax = P.phi0 P.dmax := by linarith
  rw [intermediateDose, hR, P.phi0Inv_phi0 P.dmax_pos.le]

private lemma hypoSchedule_bound (hω : P.omega < 0) {N : ℕ}
    (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ) (h2 : P.γ ≤ N * P.phi0 P.dmax) {M : ℕ}
    {e : Fin M → ℝ} (he : P.Feasible M e) (hNM : N ≤ M) :
    P.tumorEffect M e ≤ P.tumorEffect N (P.hypoSchedule N) ∧
      (N < M → P.tumorEffect M e < P.tumorEffect N (P.hypoSchedule N)) := by
  have hκ := P.cross_of_omega_neg hω
  have hm := P.dmin_pos.le
  have hMN : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hU : ∑ i, P.phi0 (e i) ≤ P.γ := by rw [← P.oarEffect_eq_sum]; exact he.2.2
  obtain ⟨k1, -, hKN⟩ := P.minDoseCount_facts h1 h2
  rcases hKN.lt_or_eq with hK | hK
  · obtain ⟨hds, hds1, hds2⟩ := P.intermediateDose_facts h1 h2
    obtain ⟨hRm, hRx⟩ := P.remainder_facts h1 h2
    set K := P.minDoseCount N with hKdef
    set ds := P.intermediateDose N with hdsdef
    set R := P.γ - K * P.phi0 P.dmin - ((N : ℝ) - K - 1) * P.phi0 P.dmax with hR
    have hds0 : 0 ≤ ds := hm.trans hds1.le
    set s1 := P.slope (P.dmin + ds) with hs1
    set s2 := P.slope (ds + P.dmax) with hs2
    have hpc : ∀ i, P.phiT (e i) ≤ P.phiT P.dmin + s1 * (P.phi0 (e i) - P.phi0 P.dmin) +
        (s2 - s1) * max (P.phi0 (e i) - R) 0 := fun i => by
      rw [← hds]; exact P.phiT_le_chords hκ.le hds1.le hds2 (he.2.1 i).1 (he.2.1 i).2
    have hsum1 : P.tumorEffect M e ≤ M * P.phiT P.dmin +
        s1 * (∑ i, P.phi0 (e i) - M * P.phi0 P.dmin) +
        (s2 - s1) * ∑ i, max (P.phi0 (e i) - R) 0 := by
      rw [P.tumorEffect_eq_sum]
      refine (sum_le_sum fun i _ => hpc i).trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_add_distrib, sum_const_fin, ← mul_sum, ← mul_sum, sum_sub_distrib,
        sum_const_fin]
    have hcount : ∑ i, max (P.phi0 (e i) - R) 0 ≤ ((N : ℝ) - K - 1) * (P.phi0 P.dmax - R) :=
      sum_max_sub_le (fun i => P.phi0 (e i)) (fun i => P.phi0_le_phi0 hm (he.2.1 i).1)
        (fun i => P.phi0_le_phi0 (he.nonneg i) (he.2.1 i).2) (P.phi0_pos P.dmin_pos).le hRm.le
        hRx (by omega) hNM (by rw [hR]; linarith)
    have hs10 : 0 ≤ s1 := P.slope_nonneg (by positivity)
    have hθ : 0 ≤ s2 - s1 := sub_nonneg.2 (P.slope_mono hκ.le (by positivity) (by linarith))
    -- Each extra fraction contributes the strictly negative intercept of the first chord.
    have hm0 : P.phiT P.dmin - s1 * P.phi0 P.dmin < 0 := by
      have k := P.phiT_sub_eq_slope le_rfl hm
      have k' : P.slope (0 + P.dmin) < s1 := by
        rw [hs1, slope, slope, div_lt_div_iff₀ (P.denom_pos (by positivity))
          (P.denom_pos (by positivity))]
        linarith only [mul_pos (P.dmin_pos.trans hds1) (sub_pos.2 hκ)]
      have hz : P.phiT 0 = 0 ∧ P.phi0 0 = 0 := by simp [phiT, phi0]
      rw [hz.1, hz.2, sub_zero, sub_zero] at k
      rw [k]
      exact sub_neg.2 (mul_lt_mul_of_pos_right k' (P.phi0_pos P.dmin_pos))
    have hk1 := P.phiT_sub_eq_slope hm hds0
    have hk2 := P.phiT_sub_eq_slope hds0 P.dmax_pos.le
    rw [hds] at hk1 hk2
    have hcand : P.tumorEffect N (P.hypoSchedule N) =
        K * P.phiT P.dmin + P.phiT ds + ((N : ℝ) - K - 1) * P.phiT P.dmax := by
      rw [P.tumorEffect_eq_sum]; exact P.sum_hypoSchedule _ hK
    rw [hcand]
    have hpds : P.phiT ds = P.phiT P.dmin + s1 * (R - P.phi0 P.dmin) := by linarith
    have hpx : P.phiT P.dmax =
        P.phiT P.dmin + s1 * (R - P.phi0 P.dmin) + s2 * (P.phi0 P.dmax - R) := by linarith
    have hbound : P.tumorEffect M e ≤
        K * P.phiT P.dmin + P.phiT ds + ((N : ℝ) - K - 1) * P.phiT P.dmax +
          ((M : ℝ) - N) * (P.phiT P.dmin - s1 * P.phi0 P.dmin) := by
      refine hsum1.trans ?_
      rw [hpx, hpds, hR]
      rw [hR] at hcount
      linarith only [mul_le_mul_of_nonneg_left hcount hθ, mul_le_mul_of_nonneg_left hU hs10]
    constructor
    · linarith only [hbound, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hMN) hm0.le]
    · intro hlt
      linarith only [hbound, mul_neg_of_pos_of_neg (sub_pos.2 (Nat.cast_lt.mpr hlt)) hm0]
  · have hγ : P.γ = N * P.phi0 P.dmin := by rw [hK] at k1; nlinarith
    have hpos := P.phi0_pos P.dmin_pos
    have hMle : (M : ℝ) * P.phi0 P.dmin ≤ N * P.phi0 P.dmin := hγ ▸ he.mul_phi0_dmin_le
    have hMeq : (M : ℝ) = N := le_antisymm (le_of_mul_le_mul_right hMle hpos) hMN
    have hle : ∀ i ∈ (univ : Finset (Fin M)), P.phi0 P.dmin ≤ P.phi0 (e i) :=
      fun i _ => P.phi0_le_phi0 hm (he.2.1 i).1
    have hsum : ∑ _i : Fin M, P.phi0 P.dmin = ∑ i, P.phi0 (e i) := by
      refine le_antisymm (sum_le_sum hle) ?_
      rw [sum_const_fin, hMeq, ← hγ]; exact hU
    have heq : ∀ i, e i = P.dmin := fun i => le_antisymm
      (P.le_of_phi0_le hm ((sum_eq_sum_iff_of_le hle).1 hsum i (mem_univ _)).ge) (he.2.1 i).1
    refine ⟨?_, fun hlt => ((Nat.cast_lt.mpr hlt).ne hMeq.symm).elim⟩
    rw [P.tumorEffect_eq_sum, P.tumorEffect_eq_sum, P.sum_hypoSchedule_all _ hK.ge]
    simp only [heq, sum_const_fin, hMeq, le_refl]

/-- **The hypofractionated schedule beats every treatment with at least as many fractions.** Let
`ω_δ = α_T / β_T - α₀ / (β₀ δ)` and `φ₀ r = α₀ δ r + β₀ δ² r²`. If `ω_δ < 0` and `N` satisfies
`N φ₀ d_min ≤ γ_OAR ≤ N φ₀ d_max`, every feasible treatment of `M ≥ N` fractions has tumor effect
`E_T = α_T ∑ dᵢ + β_T ∑ dᵢ²` at most that of `hypoSchedule N`:
`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses `d_min`, one dose `d*`
with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` (`intermediateDose N`) and `N - K - 1`
doses `d_max`, all `d_min` when `K ≥ N`. With `M = N` this bounds every feasible treatment of `N`
fractions; the feasibility of `hypoSchedule N` is not part of this statement
(`feasible_hypoSchedule` proves it for `N = ⌈λ₀⌉`). For `M > N` it is the monotonicity in `N`
behind the hypofractionation theorem.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 5 with Proposition 1 ii), and Appendix 1,
(43). -/
theorem tumorEffect_le_hypoSchedule (hω : P.omega < 0) {N : ℕ}
    (h1 : (N : ℝ) * P.phi0 P.dmin ≤ P.γ) (h2 : P.γ ≤ N * P.phi0 P.dmax) {M : ℕ}
    {e : Fin M → ℝ} (he : P.Feasible M e) (hNM : N ≤ M) :
    P.tumorEffect M e ≤ P.tumorEffect N (P.hypoSchedule N) :=
  (P.hypoSchedule_bound hω h1 h2 he hNM).1

/-- Facts on `N = ⌈λ₀⌉` when `⌊λ₀⌋ < ⌊ρ₀⌋`: `1 ≤ N` and `N φ₀ d_min ≤ γ_OAR ≤ N φ₀ d_max`. -/
private lemma ceil_lambda0_facts (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) :
    1 ≤ ⌈P.lambda0⌉₊ ∧ (⌈P.lambda0⌉₊ : ℝ) * P.phi0 P.dmin ≤ P.γ ∧
      P.γ ≤ ⌈P.lambda0⌉₊ * P.phi0 P.dmax := by
  have hc : ⌈P.lambda0⌉₊ ≤ ⌊P.rho0⌋₊ :=
    (Nat.ceil_le_floor_add_one _).trans (Nat.succ_le_of_lt hfl)
  refine ⟨P.one_le_ceil_lambda0,
    P.le_rho0_iff.1 ((Nat.cast_le.2 hc).trans (Nat.floor_le P.rho0_nonneg)), ?_⟩
  exact (div_le_iff₀ (P.phi0_pos P.dmax_pos)).1 ((le_max_right _ _).trans (Nat.le_ceil _))

/-- **The `⌈λ₀⌉`-fraction hypofractionated schedule is feasible and exhausts the budget.** Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)` and `ρ₀ = γ_OAR / φ₀ d_min`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋`, then with `N = ⌈λ₀⌉` the schedule `hypoSchedule N`, with
`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses `d_min`, one dose `d*`
with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` (`intermediateDose N`) and `N - K - 1`
doses `d_max`, all `d_min` when `K ≥ N`, is feasible and has `E_OAR = γ_OAR`, and its intermediate
dose satisfies `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` and `d_min < d* ≤ d_max`.

Source: Fernández and Fernández, arXiv:2102.08237, (22)–(26) and Theorem 8. -/
theorem feasible_hypoSchedule (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) :
    P.Feasible ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) ∧
      P.oarEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) = P.γ ∧
      P.phi0 (P.intermediateDose ⌈P.lambda0⌉₊) = P.γ -
        P.minDoseCount ⌈P.lambda0⌉₊ * P.phi0 P.dmin -
        ((⌈P.lambda0⌉₊ : ℝ) - P.minDoseCount ⌈P.lambda0⌉₊ - 1) * P.phi0 P.dmax ∧
      P.dmin < P.intermediateDose ⌈P.lambda0⌉₊ ∧ P.intermediateDose ⌈P.lambda0⌉₊ ≤ P.dmax := by
  obtain ⟨hN, h1, h2⟩ := P.ceil_lambda0_facts hfl
  obtain ⟨hf, ho⟩ := P.feasible_hypoSchedule_of hN h1 h2
  exact ⟨hf, ho, P.intermediateDose_facts h1 h2⟩

/-- The two candidates of Theorem 8 bound every feasible treatment. -/
private lemma tumorEffect_le_candidates (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) (hω : P.omega < 0)
    {M : ℕ} {e : Fin M → ℝ} (he : P.Feasible M e) :
    P.tumorEffect M e ≤ P.tumorEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) ∨
      (P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax) ∧
        P.tumorEffect M e ≤ P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax)) := by
  have hpx := P.phi0_pos P.dmax_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast he.1
  by_cases hM : (M : ℝ) * P.phi0 P.dmax ≤ P.γ
  · right
    have hML : (M : ℝ) ≤ P.γ / P.phi0 P.dmax := (le_div_iff₀ hpx).2 hM
    have hlam : P.lambda0 = P.γ / P.phi0 P.dmax := max_eq_right (hM1.trans hML)
    have hMn : M ≤ ⌊P.lambda0⌋₊ := Nat.le_floor (hlam ▸ hML)
    have hn : (⌊P.lambda0⌋₊ : ℝ) * P.phi0 P.dmax ≤ P.γ :=
      (le_div_iff₀ hpx).1 (hlam ▸ Nat.floor_le P.lambda0_nonneg)
    refine ⟨P.constMax_feasible P.one_le_floor_lambda0 hn, ?_⟩
    rw [P.tumorEffect_const]
    exact he.tumorEffect_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMn)
      (P.phiT_pos P.dmax_pos).le)
  · left
    rw [not_le] at hM
    obtain ⟨-, h1, h2⟩ := P.ceil_lambda0_facts hfl
    have hNM : ⌈P.lambda0⌉₊ ≤ M :=
      Nat.ceil_le.2 (max_le hM1 ((div_le_iff₀ hpx).2 hM.le))
    exact P.tumorEffect_le_hypoSchedule hω h1 h2 he hNM

/-- **Hypofractionation with `⌈λ₀⌉` fractions.** Let `λ₀ = max 1 (γ_OAR / φ₀ d_max)`,
`ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋`, `ω_δ < 0` and the treatment of `⌊λ₀⌋` fractions at `d_max`, when feasible, has tumor
effect at most that of `hypoSchedule ⌈λ₀⌉`, then `(⌈λ₀⌉, hypoSchedule ⌈λ₀⌉)` solves the healing
problem `(P₁)` (maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`). With `N = ⌈λ₀⌉`, that
schedule has `K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses `d_min`,
one dose `d*` with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max` (`intermediateDose N`) and
`N - K - 1` doses `d_max`, all `d_min` when `K ≥ N`; it has no intermediate dose (`d* = d_max`) when
the quotient defining `K` is a natural number (zero included).

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 8 ii) and iii) and Table 1. -/
theorem isOptimal_hypoSchedule_of_omega_neg (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊)
    (hω : P.omega < 0)
    (hcmp : P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax) →
      P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax) ≤
        P.tumorEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊)) :
    P.IsOptimal ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) :=
  ⟨(P.feasible_hypoSchedule hfl).1, fun _ _ h =>
    (P.tumorEffect_le_candidates hfl hω h).elim id fun ⟨hf, hle⟩ => hle.trans (hcmp hf)⟩

/-- **Hypofractionation with `⌊λ₀⌋` fractions at maximal dose.** Let
`λ₀ = max 1 (γ_OAR / φ₀ d_max)`, `ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where
`φ₀ r = α₀ δ r + β₀ δ² r²`. If `⌊λ₀⌋ < ⌊ρ₀⌋`, `ω_δ < 0`, the treatment of `⌊λ₀⌋` fractions at
`d_max` is feasible and its tumor effect is at least that of `hypoSchedule ⌈λ₀⌉` (`K` doses `d_min`,
at most one intermediate dose, the rest `d_max`), then it solves the healing problem `(P₁)`
(maximize `E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`).

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 8 i) and Table 1. -/
theorem isOptimal_floor_of_omega_neg (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) (hω : P.omega < 0)
    (hfeas : P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax))
    (hcmp : P.tumorEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) ≤
      P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax)) :
    P.IsOptimal ⌊P.lambda0⌋₊ (fun _ => P.dmax) :=
  ⟨hfeas, fun _ _ h =>
    (P.tumorEffect_le_candidates hfl hω h).elim (fun hle => hle.trans hcmp) fun ⟨_, hle⟩ => hle⟩

/-- **Hypofractionation when the tumor `α/β` ratio is small.** Let `λ₀ = max 1 (γ_OAR / φ₀ d_max)`,
`ρ₀ = γ_OAR / φ₀ d_min` and `ω_δ = α_T / β_T - α₀ / (β₀ δ)`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. If
`⌊λ₀⌋ < ⌊ρ₀⌋` and `ω_δ < 0`, then either `⌊λ₀⌋` fractions at `d_max` or the `⌈λ₀⌉`-fraction
schedule `hypoSchedule ⌈λ₀⌉` solves the healing problem `(P₁)` (maximize
`E_T(N, d) = α_T ∑ dᵢ + β_T ∑ dᵢ²` over `N ≥ 1` and doses `d` with
`E_OAR(N, d) = α₀ δ ∑ dᵢ + β₀ δ² ∑ dᵢ² ≤ γ_OAR` and `d_min ≤ dᵢ ≤ d_max`). With `N = ⌈λ₀⌉`, that
schedule has `K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋` (`minDoseCount N`) doses
`d_min`, one dose `d*` with `φ₀ d* = γ_OAR - K φ₀ d_min - (N - K - 1) φ₀ d_max`
(`intermediateDose N`) and `N - K - 1` doses `d_max`, all `d_min` when `K ≥ N`. The source's
hypothesis `ρ₀ ≥ 2` follows from `⌊λ₀⌋ < ⌊ρ₀⌋`.

Source: Fernández and Fernández, arXiv:2102.08237, Theorem 8. -/
theorem isOptimal_floor_or_hypoSchedule_of_omega_neg (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊)
    (hω : P.omega < 0) :
    P.IsOptimal ⌊P.lambda0⌋₊ (fun _ => P.dmax) ∨
      P.IsOptimal ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊) := by
  by_cases hf : P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax)
  · rcases le_total (P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax))
        (P.tumorEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊)) with h | h
    · exact Or.inr (P.isOptimal_hypoSchedule_of_omega_neg hfl hω fun _ => h)
    · exact Or.inl (P.isOptimal_floor_of_omega_neg hfl hω hf h)
  · exact Or.inr (P.isOptimal_hypoSchedule_of_omega_neg hfl hω fun h => absurd h hf)

/-! ### Corollary 1: dependence of the optimal number of fractions on the data -/

private lemma phi0_le_of {P Q : Params} (hα0 : Q.α0 ≤ P.α0) (hβ0 : Q.β0 ≤ P.β0)
    (hδ : Q.δ ≤ P.δ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : Q.phi0 r ≤ P.phi0 s := by
  have := Q.α0_pos; have := Q.β0_pos; have := Q.δ_pos
  have := P.α0_pos; have := P.β0_pos; have := P.δ_pos
  have h1 : Q.α0 * Q.δ * r ≤ P.α0 * P.δ * s := by gcongr
  have h2 : Q.β0 * Q.δ ^ 2 * r ^ 2 ≤ P.β0 * P.δ ^ 2 * s ^ 2 := by gcongr
  unfold phi0; linarith

/-- **How the hyperfractionated number of fractions depends on the data.** With
`ρ₀ = γ_OAR / φ₀ d_min` and `φ₀ r = α₀ δ r + β₀ δ² r²`, the number of fractions `⌊ρ₀⌋` of the
hyperfractionated solution does not decrease when `γ_OAR` increases or when `α₀`, `β₀`, `δ` or
`d_min` decrease; it does not involve `α_T`, `β_T` or `d_max`.

Source: Fernández and Fernández, arXiv:2102.08237, Corollary 1 a) and Theorem 7. -/
theorem floor_rho0_mono {P Q : Params} (hγ : P.γ ≤ Q.γ) (hα0 : Q.α0 ≤ P.α0)
    (hβ0 : Q.β0 ≤ P.β0) (hδ : Q.δ ≤ P.δ) (hd : Q.dmin ≤ P.dmin) :
    ⌊P.rho0⌋₊ ≤ ⌊Q.rho0⌋₊ :=
  Nat.floor_mono (div_le_div₀ Q.γ_pos.le hγ (Q.phi0_pos Q.dmin_pos)
    (phi0_le_of hα0 hβ0 hδ Q.dmin_pos.le hd))

/-- **How the hypofractionated candidate numbers of fractions depend on the data.** With
`λ₀ = max 1 (γ_OAR / φ₀ d_max)` and `φ₀ r = α₀ δ r + β₀ δ² r²`, the two candidate numbers of
fractions `⌊λ₀⌋` and `⌈λ₀⌉` of the hypofractionated solution do not decrease when `γ_OAR` increases
or when `α₀`, `β₀`, `δ` or `d_max` decrease; they do not involve `α_T`, `β_T` or `d_min`. Which
candidate is optimal is decided by comparing tumor effects.

Source: Fernández and Fernández, arXiv:2102.08237, Corollary 1 b) and Theorem 8. -/
theorem floor_ceil_lambda0_mono {P Q : Params} (hγ : P.γ ≤ Q.γ) (hα0 : Q.α0 ≤ P.α0)
    (hβ0 : Q.β0 ≤ P.β0) (hδ : Q.δ ≤ P.δ) (hd : Q.dmax ≤ P.dmax) :
    ⌊P.lambda0⌋₊ ≤ ⌊Q.lambda0⌋₊ ∧ ⌈P.lambda0⌉₊ ≤ ⌈Q.lambda0⌉₊ := by
  have h : P.lambda0 ≤ Q.lambda0 :=
    max_le_max le_rfl (div_le_div₀ Q.γ_pos.le hγ (Q.phi0_pos Q.dmax_pos)
      (phi0_le_of hα0 hβ0 hδ Q.dmax_pos.le hd))
  exact ⟨Nat.floor_mono h, Nat.ceil_mono h⟩

/-! ### Optimal schedules and their fraction counts -/

/-- Permuting the fractions of an optimal treatment preserves optimality. -/
private lemma IsOptimal.perm {P : Params} {N : ℕ} {d : Fin N → ℝ} (h : P.IsOptimal N d)
    (σ : Equiv.Perm (Fin N)) : P.IsOptimal N (d ∘ σ) := by
  refine ⟨⟨h.1.1, fun i => h.1.2.1 (σ i), ?_⟩, fun M e he => ?_⟩
  · simpa only [oarEffect_eq_sum, Function.comp_apply, Equiv.sum_comp σ (fun i => P.phi0 (d i))]
      using h.1.2.2
  · simpa only [tumorEffect_eq_sum, Function.comp_apply, Equiv.sum_comp σ (fun i => P.phiT (d i))]
      using h.2 M e he

private lemma feasible_floor (h : 1 ≤ P.γ / P.phi0 P.dmax) :
    P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax) := by
  apply P.constMax_feasible P.one_le_floor_lambda0
  rw [← le_div_iff₀ (P.phi0_pos P.dmax_pos), ← show P.lambda0 = _ from max_eq_right h]
  exact Nat.floor_le P.lambda0_nonneg

private lemma optimal_candidates (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊) (hω : P.omega < 0)
    {M : ℕ} {d : Fin M → ℝ} (h : P.IsOptimal M d) :
    (M = ⌊P.lambda0⌋₊ ∧ P.IsOptimal ⌊P.lambda0⌋₊ (fun _ => P.dmax)) ∨
    (M = ⌈P.lambda0⌉₊ ∧ P.IsOptimal ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊)) := by
  rcases lt_or_ge M ⌈P.lambda0⌉₊ with hM | hM
  · have hm : (1 : ℝ) ≤ M := by exact_mod_cast h.1.1
    have hlt := Nat.lt_ceil.mp hM
    have hf := P.feasible_floor (hm.trans (lt_max_iff.mp hlt |>.resolve_left hm.not_gt).le)
    obtain ⟨rfl, hd⟩ := h.1.eq_constMax_of_le (Nat.le_floor hlt.le) (h.2 _ _ hf)
    exact Or.inl ⟨rfl, (show d = fun _ => P.dmax from funext hd) ▸ h⟩
  · obtain ⟨-, hmin, hmax⟩ := P.ceil_lambda0_facts hfl
    obtain ⟨hle, hlt⟩ := P.hypoSchedule_bound hω hmin hmax h.1 hM
    have hc := (P.feasible_hypoSchedule hfl).1
    have heq := hM.eq_of_not_lt fun hlt' => (hlt hlt').not_ge (h.2 _ _ hc)
    exact Or.inr ⟨heq.symm, hc, fun n e he => (h.2 n e he).trans hle⟩

private lemma floor_feasible_of_tie (hfl : ⌊P.lambda0⌋₊ < ⌊P.rho0⌋₊)
    (ht : P.tumorEffect ⌊P.lambda0⌋₊ (fun _ => P.dmax) =
      P.tumorEffect ⌈P.lambda0⌉₊ (P.hypoSchedule ⌈P.lambda0⌉₊)) :
    P.Feasible ⌊P.lambda0⌋₊ (fun _ => P.dmax) := by
  rcases le_total 1 (P.γ / P.phi0 P.dmax) with h | h
  · exact P.feasible_floor h
  have hc := (P.feasible_hypoSchedule hfl).1
  have hl : P.lambda0 = 1 := max_eq_left h
  rw [hl, Nat.floor_one, Nat.ceil_one] at ht
  rw [hl, Nat.ceil_one] at hc
  have he : P.hypoSchedule 1 = fun _ => P.dmax :=
    funext (hc.eq_constMax_of_le le_rfl ht.le).2
  rwa [hl, Nat.floor_one, ← he]

/-- **Optimal fractionation under dose bounds.** For positive radiosensitivities, sparing factor
`0 < δ ≤ 1`, bounds `0 < d_min < d_max` and `ρ₀ = γ / φ₀(d_min) ≥ 2`, two minimal doses fit the
OAR budget and a tumor-effect maximizer exists. Put `L = ⌊λ₀⌋`, `C = ⌈λ₀⌉`, `R = ⌊ρ₀⌋`, where
`λ₀ = max 1 (γ / φ₀(d_max))`. The proof only needs the lower bound on `δ`.

* For `L = R` the unique maximizer uses `L` maximal doses. For `L < R` and `ω > 0` it uses
  `R` equal doses exhausting the budget, again uniquely.
* For `L < R` and `ω < 0`, compare `L` maximal doses (only if feasible) with the budget-exhausting
  `C`-fraction schedule: `K = ⌊(C φ₀(d_max) - γ) / (φ₀(d_max) - φ₀(d_min))⌋` minimal doses,
  at most one residual dose `d*` and the rest maximal. A permutation of this schedule is optimal
  exactly when the maximal doses are infeasible or score no higher. Both win on a tie.
* At `ω = 0` every feasible treatment exhausting the budget is optimal.
* For `ω > 0` every optimal count is `R`, nondecreasing in `γ` and nonincreasing in `α₀`, `β₀`,
  `δ` and `d_min`, independently of `α_T`, `β_T` and `d_max`. For `ω < 0` every optimal count
  belongs to a winning candidate, `L` or `C`. Which wins can depend on the tumor parameters.

The strict exclusion of other counts and permutation invariance are derived here.

Source: L. A. Fernández and L. Fernández, *Analytical solution to the radiotherapy fractionation
problem including dose bound constraints*, Operations Research Forum 3 (2022), 40,
arXiv:2102.08237, Section 2, Theorems 4–8, Proposition 3 and Corollary 1 (not read; unverified). -/
theorem optimal_fractionation (_hδ : P.δ ≤ 1) (hρ : 2 ≤ P.rho0) :
    let L := ⌊P.lambda0⌋₊
    let C := ⌈P.lambda0⌉₊
    let R := ⌊P.rho0⌋₊
    let f : Fin L → ℝ := fun _ => P.dmax
    let s := P.hypoSchedule C
    P.Feasible 2 (fun _ => P.dmin) ∧ (∃ N d, P.IsOptimal N d) ∧
    (L = R → ∀ {N d}, P.IsOptimal N d ↔ N = L ∧ ∀ i, d i = P.dmax) ∧
    (L < R → 0 < P.omega → P.oarEffect R (fun _ => P.equalDose R) = P.γ ∧
      ∀ {N d}, P.IsOptimal N d ↔ N = R ∧ ∀ i, d i = P.equalDose R) ∧
    (L < R → P.omega < 0 →
      P.Feasible C s ∧ P.oarEffect C s = P.γ ∧ P.minDoseCount C ≤ C ∧
      P.phi0 (P.intermediateDose C) = P.γ - P.minDoseCount C * P.phi0 P.dmin -
        ((C : ℝ) - P.minDoseCount C - 1) * P.phi0 P.dmax ∧
      P.dmin < P.intermediateDose C ∧ P.intermediateDose C ≤ P.dmax ∧
      (P.IsOptimal L f ↔ P.Feasible L f ∧ P.tumorEffect C s ≤ P.tumorEffect L f) ∧
      (∀ σ : Equiv.Perm (Fin C), P.IsOptimal C (s ∘ σ) ↔
        (P.Feasible L f → P.tumorEffect L f ≤ P.tumorEffect C s)) ∧
      (P.tumorEffect L f = P.tumorEffect C s → P.IsOptimal L f ∧ P.IsOptimal C s)) ∧
    (P.omega = 0 → ∀ {N d}, P.Feasible N d → P.oarEffect N d = P.γ → P.IsOptimal N d) ∧
    (0 < P.omega → (∀ {N d}, P.IsOptimal N d → N = R) ∧
      ∀ Q : Params, P.γ ≤ Q.γ → Q.α0 ≤ P.α0 → Q.β0 ≤ P.β0 → Q.δ ≤ P.δ → Q.dmin ≤ P.dmin →
        R ≤ ⌊Q.rho0⌋₊) ∧
    (P.omega < 0 → ∀ {N d}, P.IsOptimal N d →
      (N = L ∧ P.IsOptimal L f) ∨ (N = C ∧ P.IsOptimal C s)) := by
  have hle : ⌊P.lambda0⌋₊ ≤ ⌊P.rho0⌋₊ := by
    apply Nat.floor_mono
    exact max_le (by linarith) (div_le_div_of_nonneg_left P.γ_pos.le
      (P.phi0_pos P.dmin_pos) (P.phi0_le_phi0 P.dmin_pos.le P.dmin_lt_dmax.le))
  refine ⟨⟨by decide, fun _ => ⟨le_rfl, P.dmin_lt_dmax.le⟩, ?_⟩, ?_,
    fun hfl _ _ => P.isOptimal_iff_of_floor_eq hρ hfl,
    fun hfl hω => ⟨(P.oarEffect_const _ _).trans (P.mul_phi0_equalDose (P.floor_rho0_facts hfl).1),
      fun {N d} => P.isOptimal_iff_of_omega_pos hfl hω⟩, ?_,
    fun hω _ _ => P.isOptimal_of_omega_eq_zero hω, ?_, ?_⟩
  · rw [P.oarEffect_const]
    exact P.le_rho0_iff.mp (by exact_mod_cast hρ)
  · rcases hle.eq_or_lt with hfl | hfl
    · exact ⟨_, _, (P.isOptimal_iff_of_floor_eq hρ hfl).2 ⟨rfl, fun _ => rfl⟩⟩
    rcases lt_trichotomy P.omega 0 with hω | hω | hω
    · rcases P.isOptimal_floor_or_hypoSchedule_of_omega_neg hfl hω with h | h <;> exact ⟨_, _, h⟩
    · exact ⟨_, _, P.isOptimal_equalDose_of_omega_eq_zero hω
        ((Nat.ceil_le_floor_add_one _).trans hfl) le_rfl⟩
    · exact ⟨_, _, (P.isOptimal_iff_of_omega_pos hfl hω).2 ⟨rfl, fun _ => rfl⟩⟩
  · intro hfl hω
    obtain ⟨hc, he, hd, hmin, hmax⟩ := P.feasible_hypoSchedule hfl
    obtain ⟨-, h₁, h₂⟩ := P.ceil_lambda0_facts hfl
    refine ⟨hc, he, (P.minDoseCount_facts h₁ h₂).2.2, hd, hmin, hmax,
      ⟨fun h => ⟨h.1, h.2 _ _ hc⟩, fun h => P.isOptimal_floor_of_omega_neg hfl hω h.1 h.2⟩,
      fun σ => ⟨fun h hf => ?_, fun h => (P.isOptimal_hypoSchedule_of_omega_neg hfl hω h).perm σ⟩,
      fun ht => ⟨P.isOptimal_floor_of_omega_neg hfl hω (P.floor_feasible_of_tie hfl ht) ht.ge,
        P.isOptimal_hypoSchedule_of_omega_neg hfl hω fun _ => ht.le⟩⟩
    simpa [Function.comp_def] using (h.perm σ.symm).2 _ _ hf
  · intro hω
    refine ⟨fun {N d} h => ?_, fun _ => floor_rho0_mono⟩
    rcases hle.eq_or_lt with hfl | hfl
    · exact ((P.isOptimal_iff_of_floor_eq hρ hfl).mp h).1.trans hfl
    · exact ((P.isOptimal_iff_of_omega_pos hfl hω).mp h).1
  · intro hω N d h
    rcases hle.eq_or_lt with hfl | hfl
    · exact Or.inl ⟨((P.isOptimal_iff_of_floor_eq hρ hfl).mp h).1,
        (P.isOptimal_iff_of_floor_eq hρ hfl).mpr ⟨rfl, fun _ => rfl⟩⟩
    · exact P.optimal_candidates hfl hω h

end Params

end Domains.Biology.CancerGenomics.RadiotherapyFractionation
