/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.SpecificLimits.PowerSeriesCoeffEqOfAgreeOnReciprocals

/-!
# The linear birth–death process with killing

Every individual independently gives birth at rate `b`, dies at rate `d` and, at rate `κ`,
sends the whole process to a cemetery state `Δ` (`b, d, κ ≥ 0`, rates per individual and per unit
time). The number of individuals is a continuous-time Markov chain on `ℕ ∪ {Δ}` that jumps from
`k` to `k + 1` at rate `b k`, to `k - 1` at rate `d k` and to `Δ` at rate `κ k`; the states `0`
and `Δ` are absorbing. Its one-dimensional laws enter through the Kolmogorov forward equations
(`IsForwardSolution`): `p t m` is the probability of `m` individuals at time `t`, for `m ∈ ℕ`,
and the cemetery carries the remaining mass `1 - ∑ m, p t m`.

With the convention `z ^ Δ = 0`, the generating function of the process is a power of the
solution of a Riccati equation: from `n` individuals, `∑ m, p t m z ^ m = φ(t) ^ n`, where `φ`
solves `φ' = b φ² - (b + d + κ) φ + d` with `φ(0) = z ∈ [0, 1]` (`IsForwardSolution.hasSum_pow`).
This is the duality between the process and the Riccati equation, with duality function
`(z, m) ↦ z ^ m`.

## Main definitions

* `riccati b d κ z = b z² - (b + d + κ) z + d`: the field of the Riccati equation.
* `forwardRHS b d κ u m`: the right-hand side of the forward equation at the state `m`.
* `IsForwardSolution b d κ n p`: `p` solves the forward equations from `n` individuals, with
  values in `[0, 1]`.

## Main results

* `exists_isIntegralCurveOn_riccati`: for `d, κ ≥ 0`, from every `z ∈ [0, 1]` the Riccati
  equation has a solution on `[0, ∞)`, with values in `[0, 1]`.
* `IsForwardSolution.hasSum_pow`: **the duality** `∑ m, p t m z ^ m = φ(t) ^ n`, for
  `b, d, κ ≥ 0`.
* `exists_isForwardSolution`, `IsForwardSolution.eq`: for `b, d, κ ≥ 0`, the forward equations have
  a solution from every `n`, and two solutions from the same `n` agree at every time `t ≥ 0`.

## Implementation notes

The process itself is not constructed; it is described by the forward equations of its laws, as
in `MathlibExt.Probability.LinearBirthDeath`. The duality is proved along the characteristic of
the generating-function equation through `(t, z)`: `ψ(r) = φ(t - r)` solves `ψ' = -riccati ψ`, and
for a solution `p` of the forward equations the derivative of `r ↦ ∑_{m ≤ N} p r m ψ(r) ^ m`
telescopes to `d (N + 1) p_(N+1) ψ^N - b N p_N ψ^(N+1)`, which tends to `0` uniformly on `(0, t)`
as `N → ∞` when `ψ` stays below some `ρ < 1`, that is when `z < 1`; the case `z = 1` follows by
letting `z → 1`, as the solution depends continuously on its initial value. A solution from one
individual is `p t 0 = A t` and `p t (m + 1) = B t C t ^ m`, where `C` solves the Riccati equation
with `b` and `d` exchanged from `C 0 = 0`, `B t = exp (∫₀ᵗ (2 d C - (b + d + κ)))` and
`A t = ∫₀ᵗ d B`; from `n` individuals it is the `n`-th convolution power of that law, as the
forward equations act on a convolution one factor at a time (`forwardRHS_conv`). Uniqueness
follows from the duality, as a power series is determined by its values at `1 / 2, 1 / 3, …`
(`coeff_eq_of_tsum_eq_on_inv_nat_add_two`).

## References

* E. Baake, F. Cordero and S. Hummel, *A probabilistic view on the deterministic
  mutation–selection equation: dynamics, equilibria, and ancestry via individual lines of descent*,
  J. Math. Biol. 77 (2018), 795–820, doi:10.1007/s00285-018-1228-8, Theorem 2 (numbered as in
  arXiv:1710.04573v2).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), ch. III.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.SpecificLimits

namespace MathlibExt.Probability.KilledLinearBirthDeath

/-- The field `riccati b d κ z = b z² - (b + d + κ) z + d` of the Riccati equation
`φ' = b φ² - (b + d + κ) φ + d` of the linear birth–death process with killing, with birth rate
`b`, death rate `d` and killing rate `κ` per individual. -/
def riccati (b d κ z : ℝ) : ℝ := b * z ^ 2 - (b + d + κ) * z + d

/-- The right-hand side of the Kolmogorov forward equation at the state `m` of the linear
birth–death process with killing, with birth rate `b`, death rate `d` and killing rate `κ` per
individual, for weights `u` on the states `ℕ`: `d u(1)` at `m = 0`, and
`b m u(m) - (b + d + κ) (m + 1) u(m + 1) + d (m + 2) u(m + 2)` at the state `m + 1`. -/
def forwardRHS (b d κ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => d * u 1
  | m + 1 => b * m * u m - (b + d + κ) * (m + 1) * u (m + 1) + d * (m + 2) * u (m + 2)

/-- **Forward equations of the linear birth–death process with killing.** For a birth rate `b`, a
death rate `d` and a killing rate `κ` per individual and an initial number `n` of individuals,
`p t m` (for `t ≥ 0` the probability that the process has `m` individuals at time `t`) solves the
Kolmogorov forward equations from `n` individuals: `p 0` is the point mass at `n`, every value
`p t m` with `t ≥ 0` lies in `[0, 1]`, each `t ↦ p t m` is continuous on `[0, ∞)`, and for
`t > 0` it has the derivative `forwardRHS b d κ (p t) m`. The process jumps from `k` to `k + 1` at
rate `b k`, to `k - 1` at rate `d k` and to the cemetery at rate `κ k`; the cemetery carries the
mass `1 - ∑ m, p t m`. -/
structure IsForwardSolution (b d κ : ℝ) (n : ℕ) (p : ℝ → ℕ → ℝ) : Prop where
  /-- The process starts with `n` individuals. -/
  initial : ∀ m, p 0 m = if m = n then 1 else 0
  /-- The weights are nonnegative. -/
  nonneg : ∀ t, 0 ≤ t → ∀ m, 0 ≤ p t m
  /-- The weights are at most `1`. -/
  le_one : ∀ t, 0 ≤ t → ∀ m, p t m ≤ 1
  /-- Each weight is continuous on `[0, ∞)`. -/
  continuousOn : ∀ m, ContinuousOn (fun t ↦ p t m) (Ici 0)
  /-- The forward equations hold at every time `t > 0`. -/
  hasDerivAt : ∀ t, 0 < t → ∀ m, HasDerivAt (fun τ ↦ p τ m) (forwardRHS b d κ (p t) m) t

variable {b d κ : ℝ}

/-! ### The Riccati equation -/

theorem riccati_zero (b d κ : ℝ) : riccati b d κ 0 = d := by simp [riccati]

theorem riccati_one (b d κ : ℝ) : riccati b d κ 1 = -κ := by simp [riccati]; ring

theorem locallyLipschitz_riccati (b d κ : ℝ) : LocallyLipschitz (riccati b d κ) := by
  have h : ContDiff ℝ 1 (riccati b d κ) := by
    unfold riccati
    fun_prop
  exact h.locallyLipschitz

-- From every `z₀ ∈ [0, 1]` there is a solution on `[0, ∞)` with values in `[0, 1]`
-- (`d, κ ≥ 0`).
theorem exists_isIntegralCurveOn_riccati (hd : 0 ≤ d) (hκ : 0 ≤ κ) {z₀ : ℝ}
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) :
    ∃ φ, IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0) ∧ φ 0 = z₀ ∧
      ∀ t ∈ Ici (0 : ℝ), φ t ∈ Icc 0 1 := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    ((locallyLipschitz_riccati b d κ).locallyLipschitzOn (s := Icc 0 1))
  obtain ⟨φ, hφ0, hφbox, hφ⟩ := MathlibExt.Analysis.ODE.exists_forall_hasDerivAt_mem_Icc
    zero_le_one hK (by rw [riccati_zero]; exact hd) (by rw [riccati_one]; linarith) 0 hz₀
  exact ⟨φ, fun t ht ↦ (hφ t ht).hasDerivWithinAt, hφ0, hφbox⟩

-- A solution started in `[0, 1]` stays in `[0, 1]` (`d, κ ≥ 0`).
theorem mem_Icc_of_isIntegralCurveOn (hd : 0 ≤ d) (hκ : 0 ≤ κ) {φ : ℝ → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0)) (hφ0 : φ 0 ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : φ t ∈ Icc 0 1 := by
  obtain ⟨ψ, hψ, hψ0, hψbox⟩ := exists_isIntegralCurveOn_riccati (b := b) hd hκ hφ0
  rw [MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn (locallyLipschitz_riccati b d κ)
    hφ hψ hψ0.symm ht]
  exact hψbox t ht

-- A solution started in `[0, 1)` stays in `[0, 1)` (`b, d, κ ≥ 0`): `exp (c t) (1 - φ t)` does
-- not decrease, with `c = b + d + κ`.
theorem lt_one_of_isIntegralCurveOn (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {φ : ℝ → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0)) (hφ0 : φ 0 ∈ Ico (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : φ t < 1 := by
  set c := b + d + κ
  have hbox : ∀ τ, 0 ≤ τ → φ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ ↦
    mem_Icc_of_isIntegralCurveOn hd hκ hφ (Ico_subset_Icc_self hφ0) hτ
  set h : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * (1 - φ τ)
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun τ ↦ Real.exp (c * τ) * (c * (1 - φ τ) - riccati b d κ (φ τ))) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (continuousOn_const.sub hφ.continuousOn)
    · intro τ hτ
      rw [interior_Ici] at hτ
      have hd' : HasDerivAt φ (riccati b d κ (φ τ)) τ :=
        (hφ τ (le_of_lt hτ)).hasDerivAt (Ici_mem_nhds hτ)
      have he : HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * τ) * c) τ := by
        have := ((hasDerivAt_id τ).const_mul c).exp
        simpa using this
      refine ((he.mul (hd'.const_sub 1)).congr_deriv ?_).hasDerivWithinAt
      ring
    · intro τ hτ
      rw [interior_Ici] at hτ
      obtain ⟨h0, h1⟩ := hbox τ (le_of_lt hτ)
      refine mul_nonneg (Real.exp_pos _).le ?_
      simp only [riccati, c]
      nlinarith [mul_nonneg hb (mul_nonneg (sub_nonneg.2 h1) (add_nonneg zero_le_one h0))]
  have h0 : h 0 ≤ h t := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hpos : 0 < h 0 := by simp [h]; linarith [hφ0.2]
  have : 0 < 1 - φ t := by
    have := lt_of_lt_of_le hpos h0
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  linarith


/-! ### The duality

Fix a time `T > 0` and a solution `φ` of the Riccati equation with `φ 0 ∈ [0, 1)`. The
characteristic `ψ(r) = φ(T - r)` solves `ψ' = -riccati ψ` on `(0, T)`, with `ψ 0 = φ T` and
`ψ T = φ 0`, and stays below some `ρ < 1`. For a solution `p` of the forward equations on
`[0, T]`, bounded by `M`, the derivative of `r ↦ ∑_{m ≤ N} p r m ψ(r) ^ m` telescopes to
`d (N + 1) p_(N+1) ψ^N - b N p_N ψ^(N+1)` (`sum_forwardRHS`), which is at most
`(b + d) M (N + 1) ρ ^ N`; so the sum takes at `T` the value `φ(T) ^ n` that it takes at `0`, up
to an error that tends to `0` as `N → ∞`. -/

-- The telescoping identity: along `ψ' = -riccati ψ`, the derivative of `∑_{m ≤ N} u_m ψ^m`
-- with `u' = forwardRHS u` is `d (N + 1) u_(N+1) ψ^N - b N u_N ψ^(N+1)`.
private lemma sum_forwardRHS (b d κ : ℝ) (u : ℕ → ℝ) (z : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (forwardRHS b d κ u m * z ^ m
      + u m * (m * z ^ (m - 1) * -riccati b d κ z))
    = d * (N + 1) * u (N + 1) * z ^ N - b * N * u N * z ^ (N + 1) := by
  induction N with
  | zero => simp [forwardRHS]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [forwardRHS, Nat.add_sub_cancel, riccati]
    push_cast
    ring

-- The duality at a time `T > 0` from `φ 0 ∈ [0, 1)`, for a solution of the forward equations on
-- `[0, T]` bounded by `M`.
private lemma hasSum_pow_of_lt_one (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n : ℕ}
    {p : ℝ → ℕ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hinit : ∀ m, p 0 m = if m = n then 1 else 0)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ m, 0 ≤ p t m) (hbound : ∀ t ∈ Icc 0 T, ∀ m, p t m ≤ M)
    (hcont : ∀ m, ContinuousOn (fun t ↦ p t m) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ m, HasDerivAt (fun τ ↦ p τ m) (forwardRHS b d κ (p t) m) t)
    {φ : ℝ → ℝ} (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0))
    (hφ0 : φ 0 ∈ Ico (0 : ℝ) 1) :
    HasSum (fun m ↦ p T m * φ 0 ^ m) (φ T ^ n) := by
  set ψ : ℝ → ℝ := fun r ↦ φ (T - r) with hψdef
  have hψc : ContinuousOn ψ (Icc 0 T) := by
    refine hφ.continuousOn.comp (continuousOn_const.sub continuousOn_id) ?_
    intro r hr
    simp only [mem_Ici]
    linarith [hr.2]
  have hψd : ∀ r ∈ Ioo 0 T, HasDerivAt ψ (-riccati b d κ (ψ r)) r := by
    intro r hr
    have hpos : 0 < T - r := by linarith [hr.2]
    have h1 : HasDerivAt φ (riccati b d κ (φ (T - r))) (T - r) :=
      (hφ (T - r) hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    have h2 : HasDerivAt (fun r ↦ T - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub T
    have := h1.comp r h2
    rw [mul_neg_one] at this
    exact this
  have hψbox : ∀ r ∈ Icc 0 T, 0 ≤ ψ r ∧ ψ r < 1 := by
    intro r hr
    have hr' : 0 ≤ T - r := by linarith [hr.2]
    exact ⟨(mem_Icc_of_isIntegralCurveOn hd hκ hφ (Ico_subset_Icc_self hφ0) hr').1,
      lt_one_of_isIntegralCurveOn hb hd hκ hφ hφ0 hr'⟩
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le) hψc
  set ρ := ψ r₀
  have hρ0 : 0 ≤ ρ := (hψbox r₀ hr₀).1
  have hρ1 : ρ < 1 := (hψbox r₀ hr₀).2
  have hψρ : ∀ r ∈ Icc 0 T, ψ r ≤ ρ := fun r hr ↦ hmax hr
  have hM : 0 ≤ M := (hnonneg 0 ⟨le_rfl, hT.le⟩ 0).trans (hbound 0 ⟨le_rfl, hT.le⟩ 0)
  -- the truncated generating functions along the characteristic
  set G : ℕ → ℝ → ℝ := fun N r ↦ ∑ m ∈ Finset.range (N + 1), p r m * ψ r ^ m
  have hGT : ∀ N, G N T = ∑ m ∈ Finset.range (N + 1), p T m * φ 0 ^ m := by
    intro N
    simp [G, ψ]
  have hG0 : ∀ N, n ≤ N → G N 0 = φ T ^ n := by
    intro N hN
    simp only [G, hinit]
    rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm])
      (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)]
    simp [ψ]
  have hGd : ∀ N, ∀ r ∈ Ioo 0 T, HasDerivAt (G N)
      (d * (N + 1) * p r (N + 1) * ψ r ^ N - b * N * p r N * ψ r ^ (N + 1)) r := by
    intro N r hr
    have := HasDerivAt.fun_sum (u := Finset.range (N + 1))
      (A := fun m τ ↦ p τ m * ψ τ ^ m) (x := r)
      (fun m _ ↦ (hderiv r hr m).mul ((hψd r hr).pow m))
    convert this using 1
    rw [← sum_forwardRHS b d κ (p r) (ψ r) N]
  have hGc : ∀ N, ContinuousOn (G N) (Icc 0 T) := fun N ↦
    continuousOn_finsetSum _ fun m _ ↦ (hcont m).mul (hψc.pow m)
  -- the error bound
  have herr : ∀ N, n ≤ N → |∑ m ∈ Finset.range (N + 1), p T m * φ 0 ^ m - φ T ^ n| ≤
      T * ((b + d) * M * ((N + 1) * ρ ^ N)) := by
    intro N hN
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (G N) _ hT (hGc N) (hGd N)
    rw [hGT, hG0 N hN, sub_zero] at hslope
    have hcI : c ∈ Icc 0 T := Ioo_subset_Icc_self hc
    obtain ⟨hψ0c, -⟩ := hψbox c hcI
    have hψc' := hψρ c hcI
    have hp1 := hnonneg c hcI (N + 1)
    have hp2 := hnonneg c hcI N
    have hq1 := hbound c hcI (N + 1)
    have hq2 := hbound c hcI N
    have hpowN : ψ c ^ N ≤ ρ ^ N := pow_le_pow_left₀ hψ0c hψc' N
    have hpowN1 : ψ c ^ (N + 1) ≤ ρ ^ N := by
      calc ψ c ^ (N + 1) = ψ c ^ N * ψ c := pow_succ _ _
        _ ≤ ρ ^ N * 1 := mul_le_mul hpowN (hψc'.trans hρ1.le) hψ0c (pow_nonneg hρ0 _)
        _ = ρ ^ N := mul_one _
    have hderivbound : |d * (N + 1) * p c (N + 1) * ψ c ^ N - b * N * p c N * ψ c ^ (N + 1)| ≤
        (b + d) * M * ((N + 1) * ρ ^ N) := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have e1 : 0 ≤ d * (N + 1) * p c (N + 1) * ψ c ^ N := by positivity
      have e2 : 0 ≤ b * N * p c N * ψ c ^ (N + 1) := by positivity
      have e3 : d * (N + 1) * p c (N + 1) * ψ c ^ N ≤ d * M * ((N + 1) * ρ ^ N) := by
        calc d * (N + 1) * p c (N + 1) * ψ c ^ N ≤ d * (N + 1) * M * ρ ^ N := by gcongr
          _ = d * M * ((N + 1) * ρ ^ N) := by ring
      have e4 : b * N * p c N * ψ c ^ (N + 1) ≤ b * M * ((N + 1) * ρ ^ N) := by
        calc b * N * p c N * ψ c ^ (N + 1) ≤ b * (N + 1) * M * ρ ^ N := by
              gcongr
              linarith
          _ = b * M * ((N + 1) * ρ ^ N) := by ring
      rw [abs_le]
      constructor <;> nlinarith
    rw [eq_div_iff hT.ne'] at hslope
    rw [← hslope, abs_mul, abs_of_pos hT, mul_comm]
    exact mul_le_mul_of_nonneg_left hderivbound hT.le
  -- the error tends to `0`
  have hlim0 : Tendsto (fun N : ℕ ↦ T * ((b + d) * M * ((N + 1) * ρ ^ N))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * ρ ^ N + ρ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_self_mul_const_pow_of_abs_lt_one
        (by rwa [abs_of_nonneg hρ0])).add (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    have h2 := h1.const_mul (T * ((b + d) * M))
    rw [mul_zero] at h2
    refine h2.congr fun N ↦ ?_
    ring
  have hlim : Tendsto (fun N ↦ ∑ m ∈ Finset.range (N + 1), p T m * φ 0 ^ m) atTop
      (𝓝 (φ T ^ n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hlim0
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [Real.norm_eq_abs]
    exact herr N hN
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ mul_nonneg
    (hnonneg T ⟨hT.le, le_rfl⟩ m) (pow_nonneg hφ0.1 m)) _).2 ?_
  exact (tendsto_add_atTop_iff_nat 1).1 hlim

-- Solutions depend continuously on their initial value in `[0, 1]`: if `ψ k 0 → φ 0`, then
-- `ψ k t → φ t` for every `t ≥ 0` (Grönwall).
private lemma tendsto_of_tendsto_initial (hd : 0 ≤ d) (hκ : 0 ≤ κ) {φ : ℝ → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0)) (hφ0 : φ 0 ∈ Icc (0 : ℝ) 1)
    {ψ : ℕ → ℝ → ℝ} (hψ : ∀ k, IsIntegralCurveOn (ψ k) (fun _ ↦ riccati b d κ) (Ici 0))
    (hψ0 : ∀ k, ψ k 0 ∈ Icc (0 : ℝ) 1) (hlim : Tendsto (fun k ↦ ψ k 0) atTop (𝓝 (φ 0)))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun k ↦ ψ k t) atTop (𝓝 (φ t)) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    ((locallyLipschitz_riccati b d κ).locallyLipschitzOn (s := Icc 0 1))
  have hderiv : ∀ {x : ℝ → ℝ}, IsIntegralCurveOn x (fun _ ↦ riccati b d κ) (Ici 0) →
      ∀ τ ∈ Ico 0 t, HasDerivWithinAt x (riccati b d κ (x τ)) (Ici τ) τ := fun hx τ hτ ↦
    (hx τ hτ.1).mono (Ici_subset_Ici.2 hτ.1)
  have hdist : ∀ k, dist (ψ k t) (φ t) ≤ dist (ψ k 0) (φ 0) * Real.exp (K * (t - 0)) := by
    intro k
    exact dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ riccati b d κ) (s := fun _ ↦ Icc 0 1)
      (fun _ _ ↦ hK) ((hψ k).continuousOn.mono Icc_subset_Ici_self) (hderiv (hψ k))
      (fun τ hτ ↦ mem_Icc_of_isIntegralCurveOn hd hκ (hψ k) (hψ0 k) hτ.1)
      (hφ.continuousOn.mono Icc_subset_Ici_self) (hderiv hφ)
      (fun τ hτ ↦ mem_Icc_of_isIntegralCurveOn hd hκ hφ hφ0 hτ.1) le_rfl t ⟨ht, le_rfl⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun k ↦ dist_nonneg) hdist ?_
  have := ((tendsto_iff_dist_tendsto_zero.1 hlim).mul_const (Real.exp (K * (t - 0))))
  rwa [zero_mul] at this

-- The duality at a time `T > 0` from `φ 0 ∈ [0, 1]`, for a solution of the forward equations on
-- `[0, T]` bounded by `M`.
private lemma hasSum_pow_of_local (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n : ℕ}
    {p : ℝ → ℕ → ℝ} {T M : ℝ} (hT : 0 < T)
    (hinit : ∀ m, p 0 m = if m = n then 1 else 0)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ m, 0 ≤ p t m) (hbound : ∀ t ∈ Icc 0 T, ∀ m, p t m ≤ M)
    (hcont : ∀ m, ContinuousOn (fun t ↦ p t m) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ m, HasDerivAt (fun τ ↦ p τ m) (forwardRHS b d κ (p t) m) t)
    {φ : ℝ → ℝ} (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0))
    (hφ0 : φ 0 ∈ Icc (0 : ℝ) 1) :
    HasSum (fun m ↦ p T m * φ 0 ^ m) (φ T ^ n) := by
  rcases eq_or_lt_of_le hφ0.2 with h1 | hlt
  swap
  · exact hasSum_pow_of_lt_one hb hd hκ hT hinit hnonneg hbound hcont hderiv hφ ⟨hφ0.1, hlt⟩
  -- `φ 0 = 1`: approximate the initial value from below
  set z : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2) with hzdef
  have hz : ∀ k, z k ∈ Ico (0 : ℝ) 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ⟨by simp only [z]; linarith, by simp only [z]; linarith [one_div_pos.2 hk]⟩
  have hzlim : Tendsto z atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at this
    exact this
  choose ψ hψ hψ0 _ using fun k ↦
    exists_isIntegralCurveOn_riccati (b := b) hd hκ (Ico_subset_Icc_self (hz k))
  have hS : ∀ k, HasSum (fun m ↦ p T m * z k ^ m) (ψ k T ^ n) := by
    intro k
    have := hasSum_pow_of_lt_one hb hd hκ hT hinit hnonneg hbound hcont hderiv (hψ k)
      (by rw [hψ0 k]; exact hz k)
    rwa [hψ0 k] at this
  have hψlim : Tendsto (fun k ↦ ψ k T) atTop (𝓝 (φ T)) :=
    tendsto_of_tendsto_initial hd hκ hφ hφ0 hψ
      (fun k ↦ by rw [hψ0 k]; exact Ico_subset_Icc_self (hz k))
      (by simpa only [hψ0, h1] using hzlim) hT.le
  have hpT : ∀ m, 0 ≤ p T m := hnonneg T ⟨hT.le, le_rfl⟩
  -- the generating functions are at most `1`
  have hψle : ∀ k, ψ k T ^ n ≤ 1 := fun k ↦
    pow_le_one₀ (mem_Icc_of_isIntegralCurveOn hd hκ (hψ k)
      (by rw [hψ0 k]; exact Ico_subset_Icc_self (hz k)) hT.le).1
      (mem_Icc_of_isIntegralCurveOn hd hκ (hψ k)
        (by rw [hψ0 k]; exact Ico_subset_Icc_self (hz k)) hT.le).2
  -- so the weights at time `T` are summable
  have hsum : Summable (p T) := by
    refine summable_of_sum_range_le hpT (c := 1) fun K ↦ ?_
    have hfin : Tendsto (fun k ↦ ∑ m ∈ Finset.range K, p T m * z k ^ m) atTop
        (𝓝 (∑ m ∈ Finset.range K, p T m * 1 ^ m)) :=
      tendsto_finsetSum _ fun m _ ↦ (hzlim.pow m).const_mul (p T m)
    simp only [one_pow, mul_one] at hfin
    refine le_of_tendsto' hfin fun k ↦ ?_
    exact (sum_le_hasSum _ (fun m _ ↦ mul_nonneg (hpT m) (pow_nonneg (hz k).1 m)) (hS k)).trans
      (hψle k)
  -- dominated convergence
  have hlimS : Tendsto (fun k ↦ ∑' m, p T m * z k ^ m) atTop (𝓝 (∑' m, p T m)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := p T) hsum
      (fun m ↦ by simpa using (hzlim.pow m).const_mul (p T m)) (Eventually.of_forall ?_)
    intro k m
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpT m) (pow_nonneg (hz k).1 m))]
    exact mul_le_of_le_one_right (hpT m) (pow_le_one₀ (hz k).1 (hz k).2.le)
  have heq : ∑' m, p T m = φ T ^ n := by
    refine tendsto_nhds_unique hlimS ?_
    simp only [fun k ↦ (hS k).tsum_eq]
    exact hψlim.pow n
  rw [h1]
  simpa [heq] using hsum.hasSum

/-- **Duality of the linear birth–death process with killing and the Riccati equation.** Let the
birth, death and killing rates `b`, `d`, `κ` be nonnegative, let `p` solve the forward equations
from `n` individuals (`IsForwardSolution b d κ n p`), and let `φ` solve
`φ' = b φ² - (b + d + κ) φ + d` on `[0, ∞)` (`riccati`) with `φ 0 ∈ [0, 1]`. Then at every time
`t ≥ 0` the generating function of the weights at `φ 0` is `φ(t) ^ n`:
`∑ m, p t m (φ 0) ^ m = φ(t) ^ n`. With `z ^ Δ = 0` at the cemetery, this is
`E[z ^ {R t} | R 0 = n] = φ(t) ^ n` for `z = φ 0`. -/
theorem IsForwardSolution.hasSum_pow (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n : ℕ}
    {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d κ n p) {φ : ℝ → ℝ}
    (hφ : IsIntegralCurveOn φ (fun _ ↦ riccati b d κ) (Ici 0)) (hφ0 : φ 0 ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : HasSum (fun m ↦ p t m * φ 0 ^ m) (φ t ^ n) := by
  rcases ht.eq_or_lt with rfl | ht
  · have : (fun m ↦ p 0 m * φ 0 ^ m) = fun m ↦ if m = n then φ 0 ^ n else 0 := by
      funext m
      rw [hp.initial]
      split_ifs with h <;> simp [h]
    rw [this]
    exact hasSum_ite_eq n (φ 0 ^ n)
  · exact hasSum_pow_of_local hb hd hκ ht hp.initial (fun τ hτ ↦ hp.nonneg τ hτ.1)
      (fun τ hτ ↦ hp.le_one τ hτ.1) (fun m ↦ (hp.continuousOn m).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hp.hasDerivAt τ hτ.1) hφ hφ0

-- The weights at a time `t ≥ 0` sum to at most `1` (`b, d, κ ≥ 0`).
theorem IsForwardSolution.exists_hasSum_le_one (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n : ℕ}
    {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d κ n p) {t : ℝ} (ht : 0 ≤ t) :
    ∃ σ : ℝ, σ ≤ 1 ∧ HasSum (p t) σ := by
  obtain ⟨φ, hφ, hφ0, hφbox⟩ := exists_isIntegralCurveOn_riccati (b := b) hd hκ
    (z₀ := 1) ⟨zero_le_one, le_rfl⟩
  have h := hp.hasSum_pow hb hd hκ hφ (by rw [hφ0]; exact ⟨zero_le_one, le_rfl⟩) ht
  simp only [hφ0, one_pow, mul_one] at h
  exact ⟨_, pow_le_one₀ (hφbox t ht).1 (hφbox t ht).2, h⟩

/-! ### Existence and uniqueness of the solution -/

-- The point mass at `0`, held constant, solves the forward equations from `0` individuals.
private lemma isForwardSolution_zero (b d κ : ℝ) :
    IsForwardSolution b d κ 0 (fun _ m ↦ if m = 0 then 1 else 0) where
  initial m := rfl
  nonneg _ _ m := by split_ifs <;> norm_num
  le_one _ _ m := by split_ifs <;> norm_num
  continuousOn _ := continuousOn_const
  hasDerivAt t _ m := by
    have h : forwardRHS b d κ (fun m ↦ if m = 0 then (1 : ℝ) else 0) m = 0 := by
      rcases m with _ | m
      · simp [forwardRHS]
      · rcases m with _ | m <;> simp [forwardRHS]
    rw [h]
    exact hasDerivAt_const t _

-- A solution from one individual: `p t 0 = A t` and `p t (m + 1) = B t C t ^ m`, where `C`
-- solves `C' = riccati d b κ C` from `C 0 = 0`, `B t = exp (∫₀ᵗ (2 d C - (b + d + κ)))` and
-- `A t = ∫₀ᵗ d B` (`b, d, κ ≥ 0`).
private lemma exists_isForwardSolution_one (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) :
    ∃ p, IsForwardSolution b d κ 1 p := by
  obtain ⟨C₀, hC₀, hC₀0, hC₀box⟩ := exists_isIntegralCurveOn_riccati (b := d) (d := b) (κ := κ)
    hb hκ (z₀ := 0) ⟨le_rfl, zero_le_one⟩
  set c := b + d + κ with hc
  -- extend `C₀` continuously to all of `ℝ`
  set C : ℝ → ℝ := fun τ ↦ C₀ (max τ 0) with hCdef
  have hCc : Continuous C := hC₀.continuousOn.comp_continuous
    (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  have hCbox : ∀ τ, C τ ∈ Icc (0 : ℝ) 1 := fun τ ↦ hC₀box _ (le_max_right _ _)
  have hC0 : C 0 = 0 := by simp [C, hC₀0]
  have hCd : ∀ t, 0 < t → HasDerivAt C (riccati d b κ (C t)) t := by
    intro t ht
    have heq : C =ᶠ[𝓝 t] C₀ := by
      filter_upwards [lt_mem_nhds ht] with τ hτ
      simp [C, max_eq_left hτ.le]
    have hCt : C t = C₀ t := by simp [C, max_eq_left ht.le]
    rw [hCt]
    exact ((hC₀ t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq heq
  set g : ℝ → ℝ := fun τ ↦ 2 * d * C τ - c with hgdef
  have hgc : Continuous g := (continuous_const.mul hCc).sub continuous_const
  set I : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ with hIdef
  have hId : ∀ t, HasDerivAt I (g t) t := fun t ↦ (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set B : ℝ → ℝ := fun t ↦ Real.exp (I t) with hBdef
  have hBd : ∀ t, HasDerivAt B (B t * g t) t := fun t ↦ (hId t).exp
  have hBc : Continuous B := Real.continuous_exp.comp
    (continuous_iff_continuousAt.2 fun t ↦ (hId t).continuousAt)
  have hBpos : ∀ t, 0 < B t := fun t ↦ Real.exp_pos _
  set A : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, d * B τ with hAdef
  have hAd : ∀ t, HasDerivAt A (d * B t) t := fun t ↦
    ((continuous_const.mul hBc).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t ↦ (hAd t).continuousAt
  set p : ℝ → ℕ → ℝ := fun t m ↦ match m with
    | 0 => A t
    | m + 1 => B t * C t ^ m with hpdef
  have hinit : ∀ m, p 0 m = if m = 1 then 1 else 0 := by
    intro m
    rcases m with _ | m
    · simp [p, A]
    · rcases m with _ | m
      · simp [p, B, I]
      · simp [p, hC0]
  have hnonneg : ∀ t, 0 ≤ t → ∀ m, 0 ≤ p t m := by
    intro t ht m
    rcases m with _ | m
    · exact intervalIntegral.integral_nonneg ht fun τ _ ↦ mul_nonneg hd (hBpos τ).le
    · exact mul_nonneg (hBpos t).le (pow_nonneg (hCbox t).1 m)
  have hcont : ∀ m, Continuous fun t ↦ p t m := by
    intro m
    rcases m with _ | m
    · exact hAc
    · exact hBc.mul (hCc.pow m)
  have hderiv : ∀ t, 0 < t → ∀ m, HasDerivAt (fun τ ↦ p τ m) (forwardRHS b d κ (p t) m) t := by
    intro t ht m
    rcases m with _ | m
    · simpa [p, forwardRHS] using hAd t
    · have h := (hBd t).mul ((hCd t ht).pow m)
      convert h using 1
      rcases m with _ | m
      · simp only [forwardRHS, p, riccati, g, hc, Pi.pow_apply, pow_zero, pow_one]
        push_cast
        ring
      · simp only [forwardRHS, p, riccati, g, hc, Pi.pow_apply, Nat.add_sub_cancel]
        push_cast
        ring
  -- bounds on `[0, T]`
  have hbound : ∀ T, 0 < T → ∀ t ∈ Icc 0 T, ∀ m, p t m ≤ (1 + d * T) * Real.exp (2 * d * T) := by
    intro T hT t ht m
    have hIle : ∀ τ ∈ Icc 0 T, I τ ≤ 2 * d * T := by
      intro τ hτ
      have h1 : I τ ≤ ∫ _ in (0 : ℝ)..τ, 2 * d :=
        intervalIntegral.integral_mono_on hτ.1 (hgc.intervalIntegrable _ _)
          intervalIntegrable_const fun x _ ↦ by
            have := (hCbox x).2
            simp only [g, c]
            nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      nlinarith [hτ.2]
    have hBle : ∀ τ ∈ Icc 0 T, B τ ≤ Real.exp (2 * d * T) := fun τ hτ ↦
      Real.exp_le_exp.2 (hIle τ hτ)
    have hE : 1 ≤ Real.exp (2 * d * T) := Real.one_le_exp (by positivity)
    rcases m with _ | m
    · have h1 : A t ≤ ∫ _ in (0 : ℝ)..t, d * Real.exp (2 * d * T) :=
        intervalIntegral.integral_mono_on ht.1 ((continuous_const.mul hBc).intervalIntegrable _ _)
          intervalIntegrable_const fun x hx ↦
            mul_le_mul_of_nonneg_left (hBle x ⟨hx.1, hx.2.trans ht.2⟩) hd
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      change A t ≤ _
      nlinarith [ht.1, ht.2, Real.exp_pos (2 * d * T), mul_le_mul_of_nonneg_left ht.2 hd]
    · change B t * C t ^ m ≤ _
      have hCm : C t ^ m ≤ 1 := pow_le_one₀ (hCbox t).1 (hCbox t).2
      calc B t * C t ^ m ≤ B t * 1 := mul_le_mul_of_nonneg_left hCm (hBpos t).le
        _ ≤ Real.exp (2 * d * T) := by rw [mul_one]; exact hBle t ht
        _ ≤ (1 + d * T) * Real.exp (2 * d * T) := by
          nlinarith [mul_nonneg hd hT.le, Real.exp_pos (2 * d * T)]
  -- the weights are at most `1`: their sum at `t` is the solution from `1` at `t`
  have hle : ∀ t, 0 ≤ t → ∀ m, p t m ≤ 1 := by
    intro t ht m
    rcases ht.eq_or_lt with rfl | ht
    · rw [hinit]
      split_ifs <;> norm_num
    obtain ⟨φ, hφ, hφ0, hφbox⟩ := exists_isIntegralCurveOn_riccati (b := b) hd hκ
      (z₀ := 1) ⟨zero_le_one, le_rfl⟩
    have h := hasSum_pow_of_local hb hd hκ ht hinit (fun τ hτ ↦ hnonneg τ hτ.1)
      (hbound t ht) (fun m ↦ (hcont m).continuousOn) (fun τ hτ ↦ hderiv τ hτ.1) hφ
      (by rw [hφ0]; exact ⟨zero_le_one, le_rfl⟩)
    simp only [hφ0, one_pow, mul_one, pow_one] at h
    exact (le_hasSum h m fun j _ ↦ hnonneg t ht.le j).trans (hφbox t ht.le).2
  exact ⟨p, hinit, hnonneg, hle, fun m ↦ (hcont m).continuousOn, hderiv⟩

/-! The forward equations act on a convolution one factor at a time. -/

-- The convolution `(u ⋆ v) m = ∑_{i + j = m} u i v j` of two sequences.
private noncomputable def conv (u v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ Finset.antidiagonal m, u x.1 * v x.2

-- The birth, death and exit parts of the right-hand side of the forward equations.
private def birthPart (b : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => b * m * u m

private def deathPart (d : ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ := d * (m + 1) * u (m + 1)

private def exitPart (c : ℝ) (u : ℕ → ℝ) (m : ℕ) : ℝ := c * m * u m

private lemma forwardRHS_eq (b d κ : ℝ) (u : ℕ → ℝ) (m : ℕ) :
    forwardRHS b d κ u m = birthPart b u m + deathPart d u m - exitPart (b + d + κ) u m := by
  rcases m with _ | m
  · simp [forwardRHS, birthPart, deathPart, exitPart]
  · simp only [forwardRHS, birthPart, deathPart, exitPart]
    push_cast
    ring

private lemma exitPart_conv (c : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    exitPart c (conv u v) m = conv (exitPart c u) v m + conv u (exitPart c v) m := by
  simp only [exitPart, conv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [← hx]
  push_cast
  ring

private lemma deathPart_conv (d : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    deathPart d (conv u v) m = conv (deathPart d u) v m + conv u (deathPart d v) m := by
  have hsplit : deathPart d (conv u v) m =
      (∑ x ∈ Finset.antidiagonal (m + 1), d * x.1 * u x.1 * v x.2) +
        ∑ x ∈ Finset.antidiagonal (m + 1), u x.1 * (d * x.2 * v x.2) := by
    simp only [deathPart, conv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have : (m : ℝ) + 1 = x.1 + x.2 := by exact_mod_cast hx.symm
    rw [this]
    ring
  rw [hsplit, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [conv, deathPart]
  push_cast
  simp

private lemma birthPart_conv (b : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    birthPart b (conv u v) m = conv (birthPart b u) v m + conv u (birthPart b v) m := by
  rcases m with _ | m
  · simp [birthPart, conv]
  · have hsplit : birthPart b (conv u v) (m + 1) =
        (∑ x ∈ Finset.antidiagonal m, b * x.1 * u x.1 * v x.2) +
          ∑ x ∈ Finset.antidiagonal m, u x.1 * (b * x.2 * v x.2) := by
      simp only [birthPart, conv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have : (m : ℝ) = x.1 + x.2 := by exact_mod_cast hx.symm
      rw [this]
      ring
    rw [hsplit]
    simp only [conv]
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp [birthPart]

private lemma forwardRHS_conv (b d κ : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    forwardRHS b d κ (conv u v) m =
      conv (forwardRHS b d κ u) v m + conv u (forwardRHS b d κ v) m := by
  have hl : ∀ w : ℕ → ℝ, conv (forwardRHS b d κ w) v m =
      conv (birthPart b w) v m + conv (deathPart d w) v m - conv (exitPart (b + d + κ) w) v m :=
    fun w ↦ by
      simp only [conv, forwardRHS_eq, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
  have hr : ∀ w : ℕ → ℝ, conv u (forwardRHS b d κ w) m =
      conv u (birthPart b w) m + conv u (deathPart d w) m - conv u (exitPart (b + d + κ) w) m :=
    fun w ↦ by
      simp only [conv, forwardRHS_eq, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
  rw [forwardRHS_eq, birthPart_conv, deathPart_conv, exitPart_conv, hl, hr]
  ring

-- The convolution of a solution from `n₁` and one from `n₂` is a solution from `n₁ + n₂`
-- (`b, d, κ ≥ 0`).
private lemma isForwardSolution_conv (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n₁ n₂ : ℕ}
    {p q : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d κ n₁ p) (hq : IsForwardSolution b d κ n₂ q) :
    IsForwardSolution b d κ (n₁ + n₂) (fun t ↦ conv (p t) (q t)) where
  initial m := by
    simp only [conv, hp.initial, hq.initial, ite_mul, one_mul, zero_mul]
    split_ifs with hm
    · rw [Finset.sum_eq_single (n₁, n₂)]
      · simp
      · intro x _ hx
        by_cases h1 : x.1 = n₁
        · have h2 : x.2 ≠ n₂ := fun h2 ↦ hx (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      · intro h
        exact absurd (Finset.mem_antidiagonal.2 hm.symm) h
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 = n₁
      · have h2 : x.2 ≠ n₂ := fun h2 ↦ hm (by rw [← hx, h1, h2])
        simp [h1, h2]
      · simp [h1]
  nonneg t ht m := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg t ht _) (hq.nonneg t ht _)
  le_one t ht m := by
    obtain ⟨σ, hσ, hsum⟩ := hp.exists_hasSum_le_one hb hd hκ ht
    calc conv (p t) (q t) m ≤ ∑ x ∈ Finset.antidiagonal m, p t x.1 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hp.nonneg t ht _) (hq.le_one t ht _)
      _ = ∑ k ∈ Finset.range m.succ, p t k :=
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ p t i) m
      _ ≤ σ := sum_le_hasSum _ (fun k _ ↦ hp.nonneg t ht k) hsum
      _ ≤ 1 := hσ
  continuousOn m := continuousOn_finsetSum _ fun x _ ↦
    (hp.continuousOn x.1).mul (hq.continuousOn x.2)
  hasDerivAt t ht m := by
    have h := HasDerivAt.fun_sum (u := Finset.antidiagonal m)
      (A := fun x τ ↦ p τ x.1 * q τ x.2) (x := t)
      (fun x _ ↦ (hp.hasDerivAt t ht x.1).mul (hq.hasDerivAt t ht x.2))
    rw [forwardRHS_conv]
    simp only [conv, ← Finset.sum_add_distrib]
    exact h

/-- **Existence of the law of the linear birth–death process with killing.** For nonnegative
birth, death and killing rates `b`, `d`, `κ` and every initial number `n` of individuals, the
forward equations have a solution with values in `[0, 1]` (`IsForwardSolution b d κ n p`). -/
theorem exists_isForwardSolution (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ p, IsForwardSolution b d κ n p := by
  induction n with
  | zero => exact ⟨_, isForwardSolution_zero b d κ⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := exists_isForwardSolution_one hb hd hκ
    exact ⟨_, isForwardSolution_conv hb hd hκ hp hq⟩

/-- **Uniqueness of the law of the linear birth–death process with killing.** For nonnegative
birth, death and killing rates `b`, `d`, `κ`, two solutions `p`, `q` of the forward equations from
the same number `n` of individuals agree at every time `t ≥ 0`. -/
theorem IsForwardSolution.eq (hb : 0 ≤ b) (hd : 0 ≤ d) (hκ : 0 ≤ κ) {n : ℕ}
    {p q : ℝ → ℕ → ℝ} (hp : IsForwardSolution b d κ n p) (hq : IsForwardSolution b d κ n q)
    {t : ℝ} (ht : 0 ≤ t) : p t = q t := by
  have hsum : ∀ {r : ℝ → ℕ → ℝ}, IsForwardSolution b d κ n r → ∀ x : ℝ, |x| < 1 →
      Summable fun k ↦ r t k * x ^ k := by
    intro r hr x hx
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun k ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hr.nonneg t ht k)]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) k) (hr.le_one t ht k)
  funext m
  refine PowerSeriesCoeffEqOfAgreeOnReciprocalsWanted.coeff_eq_of_tsum_eq_on_inv_nat_add_two
    (p t) (q t) (hsum hp) (hsum hq) (fun k ↦ ?_) m
  have hk : (1 : ℝ) / (k + 2) ∈ Icc (0 : ℝ) 1 := by
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨(one_div_pos.2 hk2).le, ?_⟩
    rw [div_le_one hk2]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_isIntegralCurveOn_riccati (b := b) hd hκ hk
  have h1 := hp.hasSum_pow hb hd hκ hφ (by rw [hφ0]; exact hk) ht
  have h2 := hq.hasSum_pow hb hd hκ hφ (by rw [hφ0]; exact hk) ht
  rw [hφ0] at h1 h2
  rw [h1.tsum_eq, h2.tsum_eq]

end MathlibExt.Probability.KilledLinearBirthDeath
