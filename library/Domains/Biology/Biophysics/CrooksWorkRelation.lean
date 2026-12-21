/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums

/-!
# Crooks's nonequilibrium work relation

For microscopically reversible finite-state dynamics with canonical initial laws, `work_relation`
gives `ω_F[x] = β (W[x] - ΔF)` on every path and `⟨exp (-β W)⟩_F = exp (-β ΔF)`.

## References

* [G. E. Crooks, *Entropy production fluctuation theorem and the nonequilibrium work relation
  for free energy differences* (Eqs. (3), (5), (6), (9), and (10))][crooks1999entropy].
-/

namespace WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

@[expose] public section

/-- A path of `n` steps: the states `x_0, …, x_n`. -/
abbrev Path (σ : Type*) (n : ℕ) : Type _ := Fin (n + 1) → σ

/-- The time reversal `x̄(-t)` of a path: `(x̄_n, …, x̄_0)` for the involution `bar` of states. -/
def reversePath (bar : σ → σ) (x : Path σ n) : Path σ n :=
  fun j => bar (x (Fin.rev j))

/-- The path weight `∏_i M_i(x_i, x_{i+1})` of the path `x` under the matrices `M_0, …, M_{n-1}`
of a protocol, for arbitrary real entries. When every `M_i` is stochastic (nonnegative entries,
each row summing to `1`), it is the conditional probability of following `x` from `x_0`. -/
def condPathProb (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ∏ i : Fin n, M i (x i.castSucc) (x i.succ)

/-- The path weight `ρ(x_0) ∏_i M_i(x_i, x_{i+1})` of the path `x` for the initial weights `ρ`
and the matrices `M`, for arbitrary real entries. When `ρ` is a probability vector and every `M_i`
is stochastic, it is the probability of `x` for the process with initial law `ρ` and transition
matrices `M`. -/
def pathProb (ρ : σ → ℝ) (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ρ (x 0) * condPathProb M x

/-- The path functional `ω[x] = ln ρ(x_0) - ln ρ'(x̄_n) - β Q[x]` of a path of the process with
initial density `ρ` and heat functional `Q` (that of its own protocol), where `ρ'` is the initial
density of the other process; `ρ` and `ρ'` are arbitrary positive laws. Under microscopic
reversibility (`MicroReversible`), it agrees with the log-ratio `ln (P[x] / P'[x̄(-t)])` of the
probability of `x` under this process and that of its time reversal under the other on their
common positive support (the two probabilities vanish together), and extends it to the paths
where both vanish and the ratio is undefined: transitions need only be nonnegative, and with
identity transitions every path that changes state is such a path. It is Crooks's entropy
production (Eq. (6)) when `ρ'` is the time reversal of the final density of this process. -/
noncomputable def entropyProduction (bar : σ → σ) (ρ ρ' : σ → ℝ) (β : ℝ) (Q : Path σ n → ℝ)
    (x : Path σ n) : ℝ :=
  Real.log (ρ (x 0)) - Real.log (ρ' (bar (x (Fin.last n)))) - β * Q x

/-- The setting of Crooks (1999): `bar` is an involution of the states; the initial densities
`ρ_F` and `ρ_R` are positive probability vectors; the transition matrices `M` (forward
protocol) and `MR` (time-reversed protocol) are stochastic; the heats `QF` (forward protocol)
and `QR` (time-reversed protocol) satisfy `QR[x̄(-t)] = -QF[x]` for every path `x`; and the
dynamics are microscopically reversible:
`∏_i M_i(x_i, x_{i+1}) = e^{-β QF[x]} ∏_i MR_i(x̄_{n-i}, x̄_{n-i-1})` for every path `x`. -/
structure MicroReversible (bar : σ → σ) (β : ℝ) (ρF ρR : σ → ℝ) (M MR : Fin n → σ → σ → ℝ)
    (QF QR : Path σ n → ℝ) : Prop where
  bar_bar : ∀ s, bar (bar s) = s
  ρF_pos : ∀ s, 0 < ρF s
  ρR_pos : ∀ s, 0 < ρR s
  sum_ρF : ∑ s, ρF s = 1
  sum_ρR : ∑ s, ρR s = 1
  M_nonneg : ∀ i s s', 0 ≤ M i s s'
  MR_nonneg : ∀ i s s', 0 ≤ MR i s s'
  sum_M : ∀ i s, ∑ s', M i s s' = 1
  sum_MR : ∀ i s, ∑ s', MR i s s' = 1
  heat_reverse : ∀ x, QR (reversePath bar x) = -QF x
  micro_rev : ∀ x,
    condPathProb M x = Real.exp (-β * QF x) * condPathProb MR (reversePath bar x)

end

omit [DecidableEq σ]

-- Sum the forward vector after each row-normalized transition, up to the given horizon.
open MathlibExt.Probability.InhomogeneousPathSums in
private lemma sum_pathProb (ρ : σ → ℝ) (M : Fin n → σ → σ → ℝ)
    (hρ : ∑ s, ρ s = 1) (hM : ∀ i s, ∑ t, M i s t = 1) :
    ∑ x : Path σ n, pathProb ρ M x = 1 := by
  let K (i : ℕ) := if hi : i < n then M ⟨i, hi⟩ else 0
  have mass (j : ℕ) (hj : j ≤ n) : ∑ s, forwardVec ρ K j s = 1 := by
    induction j with
    | zero => exact hρ
    | succ j ih =>
      simp only [forwardVec]
      rw [sum_comm]
      simpa only [← mul_sum, K, dite_eq_left (Nat.lt_of_succ_le hj), hM, mul_one] using
        ih (Nat.le_of_succ_le hj)
  calc
    _ = ∑ s, forwardVec ρ K n s := by
      simpa [pathWeight, K, pathProb, condPathProb] using
        sum_pathWeight_mul ρ K n (fun _ => 1)
    _ = 1 := mass n le_rfl

-- Use only the positive initial densities as divisors, not the potentially zero path weights.
private lemma pathProb_eq_exp_mul {bar : σ → σ} {β : ℝ} {ρF ρR : σ → ℝ}
    {M MR : Fin n → σ → σ → ℝ} {QF QR : Path σ n → ℝ}
    (h : MicroReversible bar β ρF ρR M MR QF QR) (x : Path σ n) :
    pathProb ρF M x = Real.exp (entropyProduction bar ρF ρR β QF x) *
      pathProb ρR MR (reversePath bar x) := by
  rw [entropyProduction, sub_eq_add_neg (_ - _) _, ← neg_mul, Real.exp_add, Real.exp_sub,
    Real.exp_log (h.ρF_pos _), Real.exp_log (h.ρR_pos _), pathProb, pathProb, h.micro_rev x]
  simp only [reversePath, Fin.rev_zero]
  field_simp [(h.ρR_pos _).ne']

/-- **Nonequilibrium work relation.** Assume the setting `MicroReversible` with `β > 0` and
canonical initial densities: `ρ_F(s) = e^{-β E_0(s)} / Z_0` and
`ρ_R(bar s) = e^{-β E_1(s)} / Z_1` for all `s`, with `Z_0 = ∑_s e^{-β E_0(s)}` and
`Z_1 = ∑_s e^{-β E_1(s)}`. Let the work be `W[x] = E_1(x_n) - E_0(x_0) - QF[x]` and
`ΔF = -β⁻¹ ln Z_1 + β⁻¹ ln Z_0`. Then the forward path functional
`ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β QF[x]` (`entropyProduction` with the forward heat `QF`,
which agrees with the forward path log-ratio where that is defined) is `β (W[x] - ΔF)` for every
path (Crooks 1999, Eq. (10)), and `∑_x P_F[x] e^{-β W[x]} = e^{-β ΔF}` (Eq. (3)). Canonical
initial densities do not make the final density of the forward process that of `E_1` (identity
transitions keep `ρ_F`), so `ω_F` is the entropy production of Eq. (6) only when the forward
process ends in the equilibrium of `E_1`, as in the source, where the system relaxes to it after
the driving; the work relation holds without this.

Source: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (10) and (3)
(arXiv:cond-mat/9901352). -/
public theorem work_relation (bar : σ → σ) (β : ℝ) (hβ : 0 < β) (ρF ρR : σ → ℝ)
    (M MR : Fin n → σ → σ → ℝ) (QF QR : Path σ n → ℝ)
    (h : MicroReversible bar β ρF ρR M MR QF QR) (E₀ E₁ : σ → ℝ)
    (hρF : ∀ s, ρF s = Real.exp (-β * E₀ s) / ∑ s', Real.exp (-β * E₀ s'))
    (hρR : ∀ s, ρR (bar s) = Real.exp (-β * E₁ s) / ∑ s', Real.exp (-β * E₁ s')) :
    (∀ x : Path σ n, entropyProduction bar ρF ρR β QF x =
      β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) -
        (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s'))))) ∧
      ∑ x : Path σ n, pathProb ρF M x * Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
        Real.exp (-β * (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s')))) := by
  let W (x : Path σ n) := E₁ (x (Fin.last n)) - E₀ (x 0) - QF x
  let ΔF := -β⁻¹ * Real.log (∑ s, Real.exp (-β * E₁ s)) +
    β⁻¹ * Real.log (∑ s, Real.exp (-β * E₀ s))
  have hω (x : Path σ n) : entropyProduction bar ρF ρR β QF x = β * (W x - ΔF) := by
    have hZ (E : σ → ℝ) : 0 < ∑ s, Real.exp (-β * E s) :=
      sum_pos (fun s _ => Real.exp_pos _) ⟨x 0, mem_univ _⟩
    rw [entropyProduction, hρF, hρR, Real.log_div (Real.exp_ne_zero _) (hZ E₀).ne',
      Real.log_div (Real.exp_ne_zero _) (hZ E₁).ne', Real.log_exp, Real.log_exp]
    dsimp only [W, ΔF]
    field_simp [hβ.ne']
    ring
  refine ⟨hω, ?_⟩
  have hrev : Function.Involutive (reversePath (n := n) bar) := by
    intro x
    funext j
    simp only [reversePath, Fin.rev_rev, h.bar_bar]
  calc
    ∑ x : Path σ n, pathProb ρF M x * Real.exp (-β * W x) =
        ∑ x, pathProb ρR MR (reversePath bar x) * Real.exp (-β * ΔF) := by
      apply sum_congr rfl
      intro x _
      rw [pathProb_eq_exp_mul h x, hω, mul_comm (Real.exp _) (pathProb _ _ _), mul_assoc,
        ← Real.exp_add]
      congr 2
      ring
    _ = Real.exp (-β * ΔF) := by
      rw [← sum_mul, hrev.bijective.sum_comp, sum_pathProb ρR MR h.sum_ρR h.sum_MR, one_mul]

end WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted
