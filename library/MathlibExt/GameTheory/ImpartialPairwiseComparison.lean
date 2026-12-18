/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryDynamicsModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Topology.MetricSpace.Lipschitz.BoundedProduct
import Mathlib.Tactic

/-!
# Impartial pairwise comparison protocols

Under an **impartial pairwise comparison** (IPC) protocol, an agent playing strategy `i` switches
to `j` at the rate `T x p i j = φ j [p j - p i]₊`, which depends only on `j` and on the payoff
advantage of `j` over `i`. Smith's protocol, with `φ j ν = min (λ ν) T̄`, is the main example.

For `n` strategies and switching rates `φ j` with `φ j 0 = 0`, `φ j > 0` on `(0, ∞)`, values in
`[0, T̄]`, non-decreasing on `[0, ∞)` and Lipschitz (`IsIPCRates`), this file shows that the
protocol is Nash stationary and `δ`-passive with the storage and dissipation functions (11a)–(11b)
of the source, which are those of M. J. Fox and J. S. Shamma, building on J. Hofbauer and
W. H. Sandholm, and that the dissipation function does not decrease when the payoff is scaled by a
factor `α ≥ 1`. The dissipation function is Lipschitz only on bounded sets of payoffs. The source's
Assumption 2 asks for it to be Lipschitz on all of `𝕏 × ℝⁿ`, and its Remark 6 claims this for
these protocols; it fails as soon as there are two strategies, since at `p = (0, ν)` the
dissipation function equals `x₁ φ₂(ν) ∫₀^ν φ₂`.

The potential `ipcPotential φ j d = ∫₀^d φ j [s]₊ ds` equals `∫₀^{[d]₊} φ j` when `φ j 0 = 0`;
writing it with `[s]₊` inside the integral makes it differentiable everywhere for continuous rates,
with derivative `φ j [d]₊`.

## Main definitions

* `ipcProtocol φ`: the impartial pairwise comparison protocol of the switching rates `φ`.
* `IsIPCRates φ T̄`: the conditions on the switching rates.
* `ipcPotential`, `ipcStorage`, `ipcDissipation`: the potential of a switching rate and the
  storage and dissipation functions (11a)–(11b) of the source.
* `smithRate λ T̄`: the switching rate `ν ↦ min (λ ν) T̄` of Smith's protocol.

## Main results

* `isNashStationary_ipcProtocol`: the protocol is Nash stationary.
* `ipcDissipation_eq`: the dissipation function as a sum of nonnegative pairwise terms.
* `hasFDerivAt_ipcStorage`, `ipcStorage_passivity`: the storage function is differentiable, and
  the `δ`-passivity inequality (10a) holds with equality.
* `lipschitzOnWith_ipcDissipation`: the dissipation function is Lipschitz on bounded sets of
  payoffs.
* `ipcDissipation_le_smul`: condition (10d).
* `ipcProtocol_conditions`: the protocol takes values in `[0, T̄]`, is Nash stationary and
  `δ`-passive, and satisfies (10d).
* `isIPCRates_smith`: for `λ > 0` and `T̄ > 0`, the rates of Smith's protocol are admissible.

## References

* N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*,
  Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1 (Definition 1), Section 3.3
  (Definition 5, Assumption 2 and Remark 4) and Remark 6.
* M. J. Fox and J. S. Shamma, *Population games, stable games, and passivity*, Games 4 (2013),
  561–583 (the storage and dissipation functions).
* J. Hofbauer and W. H. Sandholm, *Stable games and their dynamics*, J. Econom. Theory 144 (2009),
  1665–1693 (the Lyapunov function of pairwise comparison dynamics).
* W. H. Sandholm, *Pairwise comparison dynamics and evolutionary foundations for Nash equilibrium*,
  Games 1 (2010), 3–17.
* W. H. Sandholm, *Population games and deterministic evolutionary dynamics*, in Handbook of Game
  Theory with Economic Applications, vol. 4, North Holland (2015), Chapter 13, 703–775.
-/

@[expose] public section

open Set Finset
open scoped NNReal

namespace MathlibExt.GameTheory.ImpartialPairwiseComparison

open MathlibExt.Analysis.Convex.ConstrainedOptimization
open MathlibExt.GameTheory.EvolutionaryDynamicsModel

variable {ι : Type*}

/-- **Impartial pairwise comparison protocol.** For switching-rate functions `φ : ι → ℝ → ℝ`, the
revision protocol under which an agent playing `i` switches to `j` at the rate
`T x p i j = φ j [p j - p i]₊`, which depends only on `j` and on the payoff advantage of `j`
over `i`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, Definition 1 and (4),
after W. H. Sandholm, *Pairwise comparison dynamics and evolutionary foundations for Nash
equilibrium*, Games 1 (2010). -/
def ipcProtocol (φ : ι → ℝ → ℝ) : (ι → ℝ) → (ι → ℝ) → ι → ι → ℝ :=
  fun _ p i j => φ j (max (p j - p i) 0)

/-- **Admissible switching rates of an impartial pairwise comparison protocol.** Functions
`φ : ι → ℝ → ℝ` with `φ j 0 = 0`, `φ j ν > 0` for `ν > 0`, `φ j ν ≤ T̄` for `ν ≥ 0`, each `φ j`
non-decreasing on `[0, ∞)`, and all `φ j` Lipschitz with a common constant.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, Definition 1 (the maps
`φ j : ℝ≥0 → [0, T̄]` with `φ j 0 = 0` and `φ j ν > 0` for `ν > 0`, in a Lipschitz protocol) and
Remark 4 (non-decreasing `φ j`). Asking for Lipschitz functions on `ℝ` is not stated in the cited
source. -/
structure IsIPCRates (φ : ι → ℝ → ℝ) (Tbar : ℝ) : Prop where
  /-- No switching without a payoff advantage. -/
  map_zero : ∀ j, φ j 0 = 0
  /-- Switching at a positive rate when there is a payoff advantage. -/
  pos : ∀ j ν, 0 < ν → 0 < φ j ν
  /-- The rates are at most `T̄`. -/
  le_bound : ∀ j ν, 0 ≤ ν → φ j ν ≤ Tbar
  /-- The rates do not decrease with the payoff advantage. -/
  monotoneOn : ∀ j, MonotoneOn (φ j) (Ici 0)
  /-- The rates are Lipschitz. -/
  lipschitzWith : ∃ K, ∀ j, LipschitzWith K (φ j)

/-- **Potential of a switching rate.** For switching-rate functions `φ`, a strategy `j` and
`d : ℝ`, the integral `∫₀^d φ j [s]₊ ds`. The integral is zero if its integrand is not integrable.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4 (the integrals
`∫₀^{[p̃ᵢⱼ]₊} φⱼ(ν) dν` in (11a)–(11b)), after M. J. Fox and J. S. Shamma (2013), building on
J. Hofbauer and W. H. Sandholm (2009). -/
noncomputable def ipcPotential (φ : ι → ℝ → ℝ) (j : ι) (d : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..d, φ j (max s 0)

/-- **Storage function of an impartial pairwise comparison protocol.** For switching-rate
functions `φ`, the function `𝒮(x, p) = ∑ᵢ xᵢ ∑ⱼ ∫₀^{p j - p i} φ j [s]₊ ds` of pairs `(x, p)`.
Each integral is zero if its integrand is not integrable.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4, (11a), written
there with the integrals `∫₀^{[p j - p i]₊} φ j`, after M. J. Fox and J. S. Shamma (2013), building
on J. Hofbauer and W. H. Sandholm (2009). -/
noncomputable def ipcStorage [Fintype ι] (φ : ι → ℝ → ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ i, z.1 i * ∑ j, ipcPotential φ j (z.2 j - z.2 i)

/-- **Dissipation function of an impartial pairwise comparison protocol.** For `n` strategies and
switching-rate functions `φ`, the function `𝒫(x, p) = -∑ᵢ Vᵢ(x, p) ∑ⱼ ∫₀^{p j - p i} φ j [s]₊ ds`
of pairs `(x, p)`, where `V` is the mean dynamic of `ipcProtocol φ`. Each integral is zero if its
integrand is not integrable.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4, (11b), written
there with the integrals `∫₀^{[p j - p i]₊} φ j`, after M. J. Fox and J. S. Shamma (2013), building
on J. Hofbauer and W. H. Sandholm (2009). -/
noncomputable def ipcDissipation {n : ℕ} (φ : Fin n → ℝ → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  -∑ i, meanDynamic (ipcProtocol φ) z.1 z.2 i * ∑ j, ipcPotential φ j (z.2 j - z.2 i)

/-- **Switching rate of Smith's protocol.** For `λ` and `T̄`, the function `ν ↦ min (λ ν) T̄`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, after Definition 1
(Smith's protocol `φ j ν = min (λ ν) T̄`), after M. J. Smith (1984). -/
noncomputable def smithRate (lam Tbar ν : ℝ) : ℝ := min (lam * ν) Tbar

/-! ### The potential of a switching rate -/

section Potential

variable {φ : ι → ℝ → ℝ} {Tbar : ℝ} (hφ : IsIPCRates φ Tbar)
include hφ

/-- **Admissible switching rates are nonnegative.** For admissible switching rates `φ`, a strategy
`j` and `ν ≥ 0`, `φ j ν ≥ 0`.

Source: derived here. -/
theorem IsIPCRates.nonneg (j : ι) {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ φ j ν := by
  rcases hν.eq_or_lt with h | h
  · rw [← h, hφ.map_zero]
  · exact (hφ.pos j ν h).le

/-- **The bound on admissible switching rates is nonnegative.** If `φ` are admissible switching
rates with bound `T̄` and some strategy `j` exists, then `T̄ ≥ 0`.

Source: derived here. -/
theorem IsIPCRates.bound_nonneg (j : ι) : 0 ≤ Tbar := by
  have := hφ.le_bound j 0 le_rfl
  rwa [hφ.map_zero] at this

/-- **Admissible switching rates at a positive part are continuous.** For admissible switching
rates `φ` and a strategy `j`, `s ↦ φ j [s]₊` is continuous.

Source: derived here. -/
theorem IsIPCRates.continuous_rate (j : ι) : Continuous fun s => φ j (max s 0) := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith
  exact (hK j).continuous.comp (continuous_id.max continuous_const)

/-- **Derivative of the potential of a switching rate.** For admissible switching rates `φ`, a
strategy `j` and `d : ℝ`, `ipcPotential φ j` has derivative `φ j [d]₊` at `d`.

Source: derived here (the fundamental theorem of calculus). -/
theorem hasDerivAt_ipcPotential (j : ι) (d : ℝ) :
    HasDerivAt (ipcPotential φ j) (φ j (max d 0)) d :=
  ((hφ.continuous_rate j).integral_hasStrictDerivAt 0 d).hasDerivAt

/-- **The potential of a switching rate vanishes at nonpositive arguments.** For admissible
switching rates `φ`, a strategy `j` and `d ≤ 0`, `ipcPotential φ j d = 0`.

Source: derived here. -/
theorem ipcPotential_eq_zero {j : ι} {d : ℝ} (hd : d ≤ 0) : ipcPotential φ j d = 0 := by
  rw [ipcPotential, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge hd] at hs
  simp only [max_eq_right hs.2, hφ.map_zero]

/-- **The potential of a switching rate is positive at positive arguments.** For admissible
switching rates `φ`, a strategy `j` and `d > 0`, `ipcPotential φ j d > 0`.

Source: derived here. -/
theorem ipcPotential_pos {j : ι} {d : ℝ} (hd : 0 < d) : 0 < ipcPotential φ j d :=
  intervalIntegral.intervalIntegral_pos_of_pos_on ((hφ.continuous_rate j).intervalIntegrable 0 d)
    (fun s hs => by rw [max_eq_left hs.1.le]; exact hφ.pos j s hs.1) hd

/-- **The potential of a switching rate is non-decreasing.** For admissible switching rates `φ`
and a strategy `j`, `ipcPotential φ j` is monotone.

Source: derived here. -/
theorem monotone_ipcPotential (j : ι) : Monotone (ipcPotential φ j) :=
  monotone_of_deriv_nonneg (fun d => (hasDerivAt_ipcPotential hφ j d).differentiableAt)
    fun d => by
      rw [(hasDerivAt_ipcPotential hφ j d).deriv]
      exact hφ.nonneg j (le_max_right _ _)

/-- **The potential of a switching rate is nonnegative.** For admissible switching rates `φ`, a
strategy `j` and `d : ℝ`, `ipcPotential φ j d ≥ 0`.

Source: derived here. -/
theorem ipcPotential_nonneg (j : ι) (d : ℝ) : 0 ≤ ipcPotential φ j d := by
  rcases le_total d 0 with h | h
  · rw [ipcPotential_eq_zero hφ h]
  · rw [← ipcPotential_eq_zero hφ (j := j) le_rfl]
    exact monotone_ipcPotential hφ j h

/-- **The potential of a switching rate is Lipschitz.** For admissible switching rates `φ` with
bound `T̄` and a strategy `j`, `ipcPotential φ j` is Lipschitz with constant `T̄`.

Source: derived here. -/
theorem lipschitzWith_ipcPotential (j : ι) : LipschitzWith Tbar.toNNReal (ipcPotential φ j) :=
  lipschitzWith_of_nnNorm_deriv_le (fun d => (hasDerivAt_ipcPotential hφ j d).differentiableAt)
    fun d => by
      rw [(hasDerivAt_ipcPotential hφ j d).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
        Real.norm_eq_abs, abs_of_nonneg (hφ.nonneg j (le_max_right _ _)), Real.coe_toNNReal']
      exact (hφ.le_bound j _ (le_max_right _ _)).trans (le_max_left _ _)

/-- **Bound on the potential of a switching rate.** For admissible switching rates `φ` with bound
`T̄`, a strategy `j` and `d : ℝ`, `|ipcPotential φ j d| ≤ T̄ |d|`.

Source: derived here. -/
theorem abs_ipcPotential_le (j : ι) (d : ℝ) :
    |ipcPotential φ j d| ≤ Tbar.toNNReal * |d| := by
  have := (lipschitzWith_ipcPotential hφ j).dist_le_mul d 0
  rwa [ipcPotential_eq_zero hφ le_rfl, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at this

/-- **Increments of the potential grow under scaling.** For admissible switching rates `φ`, a
strategy `j`, `a ≤ b` and `α ≥ 1`,
`ipcPotential φ j b - ipcPotential φ j a ≤ ipcPotential φ j (α b) - ipcPotential φ j (α a)`.

Source: derived here; the cited source refers to it as a small modification of the argument of
J. Hofbauer and W. H. Sandholm (2009) (Remark 4). -/
theorem ipcPotential_sub_le_mul {j : ι} {a b α : ℝ} (hab : a ≤ b) (hα : 1 ≤ α) :
    ipcPotential φ j b - ipcPotential φ j a ≤
      ipcPotential φ j (α * b) - ipcPotential φ j (α * a) := by
  have hc := hφ.continuous_rate j
  have hα0 : 0 < α := one_pos.trans_le hα
  set f : ℝ → ℝ := fun s => φ j (max s 0) with hf
  have hcα : Continuous fun t => f (α * t) := hc.comp (continuous_const.mul continuous_id)
  have e1 : ipcPotential φ j b - ipcPotential φ j a = ∫ s in a..b, f s :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have e2 : ipcPotential φ j (α * b) - ipcPotential φ j (α * a) = ∫ s in α * a..α * b, f s :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have e3 : ∫ s in α * a..α * b, f s = α * ∫ t in a..b, f (α * t) := by
    rw [intervalIntegral.integral_comp_mul_left (f := f) hα0.ne', smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hα0.ne', one_mul]
  have hmono : ∫ t in a..b, f t ≤ ∫ t in a..b, f (α * t) := by
    refine intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
      (hcα.intervalIntegrable _ _) fun t _ => hφ.monotoneOn j (le_max_right _ _)
        (le_max_right _ _) ?_
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_left (by positivity)]
      nlinarith
    · rw [max_eq_right ht]
      exact le_max_right _ _
  have hnn : 0 ≤ ∫ t in a..b, f (α * t) :=
    intervalIntegral.integral_nonneg hab fun t _ => hφ.nonneg j (le_max_right _ _)
  rw [e1, e2, e3]
  nlinarith

end Potential

/-! ### The storage function -/

section Storage

variable [Fintype ι] {φ : ι → ℝ → ℝ} {Tbar : ℝ}

/-- **The storage function of an impartial pairwise comparison protocol is nonnegative.** For
admissible switching rates `φ`, `x ≥ 0` and `p`, `𝒮(x, p) ≥ 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4. -/
theorem ipcStorage_nonneg (hφ : IsIPCRates φ Tbar) {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    (p : ι → ℝ) : 0 ≤ ipcStorage φ (x, p) :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => ipcPotential_nonneg hφ j _)

/-- **Derivative of the storage function of an impartial pairwise comparison protocol.** For
admissible switching rates `φ` and `x p : ι → ℝ`, the storage function has a Fréchet derivative
`D` at `(x, p)` with
`D (v, u) = ∑ᵢ vᵢ ∑ⱼ ∫₀^{pⱼ - pᵢ} φⱼ [s]₊ ds + ∑ᵢ xᵢ ∑ⱼ φⱼ [pⱼ - pᵢ]₊ (uⱼ - uᵢ)`.

Source: derived here. -/
theorem hasFDerivAt_ipcStorage (hφ : IsIPCRates φ Tbar) (x p : ι → ℝ) :
    ∃ D : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ, HasFDerivAt (ipcStorage φ) D (x, p) ∧
      ∀ v u : ι → ℝ, D (v, u) = ∑ i, v i * ∑ j, ipcPotential φ j (p j - p i) +
        ∑ i, x i * ∑ j, φ j (max (p j - p i) 0) * (u j - u i) := by
  let ℓ : ι → ι → (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ := fun i j =>
    ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
  let c : ι → (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))
  have hterm : ∀ i, HasFDerivAt
      (fun z : (ι → ℝ) × (ι → ℝ) => z.1 i * ∑ j, ipcPotential φ j (z.2 j - z.2 i))
      (c i (x, p) • ∑ j, φ j (max (p j - p i) 0) • ℓ i j +
        (∑ j, ipcPotential φ j (p j - p i)) • c i) (x, p) := by
    intro i
    have hj : ∀ j, HasFDerivAt
        (fun z : (ι → ℝ) × (ι → ℝ) => ipcPotential φ j (z.2 j - z.2 i))
        (φ j (max (p j - p i) 0) • ℓ i j) (x, p) := fun j =>
      (hasDerivAt_ipcPotential hφ j ((ℓ i j) (x, p))).comp_hasFDerivAt (x, p)
        (ℓ i j).hasFDerivAt
    have hsum : HasFDerivAt
        (fun z : (ι → ℝ) × (ι → ℝ) => ∑ j, ipcPotential φ j (z.2 j - z.2 i))
        (∑ j, φ j (max (p j - p i) 0) • ℓ i j) (x, p) :=
      HasFDerivAt.fun_sum fun j _ => hj j
    exact (c i).hasFDerivAt.mul hsum
  refine ⟨∑ i, (c i (x, p) • ∑ j, φ j (max (p j - p i) 0) • ℓ i j +
      (∑ j, ipcPotential φ j (p j - p i)) • c i), HasFDerivAt.fun_sum fun i _ => hterm i,
    fun v u => ?_⟩
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ℓ, c,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    sub_apply, ContinuousLinearMap.proj_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Storage

/-! ### Rest points, the storage function and the dissipation function -/

section Dynamics

variable {n : ℕ} {φ : Fin n → ℝ → ℝ} {Tbar : ℝ}

/-- **The dissipation function as a sum of pairwise terms.** For switching-rate functions `φ` and
`x p : Fin n → ℝ`, `𝒫(x, p) = ∑ₖ ∑ᵢ xₖ φᵢ [pᵢ - pₖ]₊ (Aₖ - Aᵢ)` with
`Aᵢ = ∑ⱼ ∫₀^{pⱼ - pᵢ} φⱼ [s]₊ ds`.

Source: derived here, after J. Hofbauer and W. H. Sandholm, *Stable games and their dynamics*,
J. Econom. Theory 144 (2009), the computation of `Ψ̇` for pairwise comparison dynamics. -/
theorem ipcDissipation_eq (x p : Fin n → ℝ) :
    ipcDissipation φ (x, p) = ∑ k, ∑ i, x k * φ i (max (p i - p k) 0) *
      (∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i)) := by
  have key : ∀ (A : Fin n → ℝ) (T : Fin n → Fin n → ℝ),
      -∑ i, (∑ k, x k * T k i - x i * ∑ k, T i k) * A i =
        ∑ k, ∑ i, x k * T k i * (A k - A i) := by
    intro A T
    have h1 : ∀ i, (∑ k, x k * T k i - x i * ∑ k, T i k) * A i =
        ∑ k, x k * T k i * A i - ∑ k, x i * T i k * A i := fun i => by
      rw [sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    have h2 : ∀ k, ∑ i, x k * T k i * (A k - A i) =
        ∑ i, x k * T k i * A k - ∑ i, x k * T k i * A i := fun k => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h1, h2, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i k => x k * T k i * A i)]
    ring
  simp only [ipcDissipation, meanDynamic_eq, ipcProtocol]
  exact key (fun i => ∑ j, ipcPotential φ j (p j - p i)) (fun k i => φ i (max (p i - p k) 0))

/-- **Pairwise terms of the dissipation function are nonnegative.** For admissible switching rates
`φ`, `x ≥ 0`, `p` and strategies `k`, `i`, the term `xₖ φᵢ [pᵢ - pₖ]₊ (Aₖ - Aᵢ)` of
`ipcDissipation_eq` is nonnegative.

Source: derived here, after J. Hofbauer and W. H. Sandholm (2009). -/
theorem ipcDissipation_term_nonneg (hφ : IsIPCRates φ Tbar) {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    (p : Fin n → ℝ) (k i : Fin n) :
    0 ≤ x k * φ i (max (p i - p k) 0) *
      (∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i)) := by
  rcases le_or_gt (p i) (p k) with h | h
  · rw [max_eq_right (by linarith), hφ.map_zero, mul_zero, zero_mul]
  · refine mul_nonneg (mul_nonneg (hx k) (hφ.nonneg i (le_max_right _ _))) ?_
    rw [sub_nonneg]
    exact Finset.sum_le_sum fun j _ => monotone_ipcPotential hφ j (by linarith)

/-- **A vanishing dissipation function forces best responses.** For admissible switching rates
`φ`, `x ≥ 0` and `p` with `𝒫(x, p) = 0`, every strategy `k` with `xₖ > 0` has `pᵢ ≤ pₖ` for every
`i`.

Source: derived here, after J. Hofbauer and W. H. Sandholm (2009). -/
theorem le_of_ipcDissipation_eq_zero (hφ : IsIPCRates φ Tbar) {x p : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    (h0 : ipcDissipation φ (x, p) = 0) {k : Fin n} (hk : 0 < x k) (i : Fin n) : p i ≤ p k := by
  by_contra hlt
  push Not at hlt
  rw [ipcDissipation_eq] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    ipcDissipation_term_nonneg hφ hx p k i).1 h0 k (Finset.mem_univ k)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    ipcDissipation_term_nonneg hφ hx p k i).1 h1 i (Finset.mem_univ i)
  have hA : 0 < ∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i) := by
    rw [← Finset.sum_sub_distrib]
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ ipcPotential φ j (p j - p k) - ipcPotential φ j (p j - p i) :=
      fun j _ => sub_nonneg.2 (monotone_ipcPotential hφ j (by linarith))
    calc 0 < ipcPotential φ i (p i - p k) - ipcPotential φ i (p i - p i) := by
          rw [sub_self, ipcPotential_eq_zero hφ le_rfl, sub_zero]
          exact ipcPotential_pos hφ (by linarith)
      _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_univ i)
  have hpos : 0 < x k * φ i (max (p i - p k) 0) *
      (∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i)) := by
    refine mul_pos (mul_pos hk ?_) hA
    rw [max_eq_left (by linarith)]
    exact hφ.pos i _ (by linarith)
  linarith

/-- **States supported on best responses are rest points.** For admissible switching rates `φ`,
`x ≥ 0` and `p` such that every strategy `k` with `xₖ > 0` has `pᵢ ≤ pₖ` for every `i`, the mean
dynamic of `ipcProtocol φ` vanishes at `(x, p)`.

Source: derived here (standard). -/
theorem meanDynamic_ipcProtocol_eq_zero (hφ : IsIPCRates φ Tbar) {x p : Fin n → ℝ}
    (hx : ∀ k, 0 ≤ x k) (h : ∀ k, 0 < x k → ∀ i, p i ≤ p k) :
    meanDynamic (ipcProtocol φ) x p = 0 := by
  ext i
  rw [meanDynamic_eq, Pi.zero_apply]
  simp only [ipcProtocol]
  have h1 : ∀ k, x k * φ i (max (p i - p k) 0) = 0 := fun k => by
    rcases (hx k).eq_or_lt with hk | hk
    · rw [← hk, zero_mul]
    · rw [max_eq_right (by linarith [h k hk i]), hφ.map_zero, mul_zero]
  have h2 : x i * ∑ k, φ k (max (p k - p i) 0) = 0 := by
    rcases (hx i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [Finset.sum_eq_zero fun k _ => by rw [max_eq_right (by linarith [h i hi k]),
        hφ.map_zero], mul_zero]
  simp only [h1, h2, Finset.sum_const_zero, sub_zero]

/-- **Impartial pairwise comparison protocols are Nash stationary.** For admissible switching
rates `φ`, at every state `x` in the simplex and payoff `p`, the mean dynamic of `ipcProtocol φ`
vanishes exactly when `x` is a best response to `p`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, after Definition 5, citing
W. H. Sandholm, *Population games and deterministic evolutionary dynamics*, Handbook of Game Theory
with Economic Applications, vol. 4 (2015), Chapter 13, Section 13.5.3; the proof here goes through
the dissipation function. -/
theorem isNashStationary_ipcProtocol (hφ : IsIPCRates φ Tbar) :
    IsNashStationary (ipcProtocol φ) := by
  intro x hx p
  constructor
  · intro hV
    have h0 : ipcDissipation φ (x, p) = 0 := by simp [ipcDissipation, hV]
    exact mem_bestResponses_iff.2 ⟨hx, fun k hk i => le_of_ipcDissipation_eq_zero hφ hx.1 h0 hk i⟩
  · intro hb
    exact meanDynamic_ipcProtocol_eq_zero hφ hx.1 (mem_bestResponses_iff.1 hb).2

/-- **Storage functions of impartial pairwise comparison protocols vanish at rest points.** For
admissible switching rates `φ`, a state `x` in the simplex and a payoff `p`,
`𝒮(x, p) = 0` exactly when the mean dynamic of `ipcProtocol φ` vanishes at `(x, p)`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4 (condition (10b)),
citing J. Hofbauer and W. H. Sandholm (2009). -/
theorem ipcStorage_eq_zero_iff (hφ : IsIPCRates φ Tbar) {x : Fin n → ℝ} (hx : x ∈ simplex n)
    (p : Fin n → ℝ) : ipcStorage φ (x, p) = 0 ↔ meanDynamic (ipcProtocol φ) x p = 0 := by
  rw [isNashStationary_ipcProtocol hφ x hx p, mem_bestResponses_iff]
  simp only [ipcStorage]
  constructor
  · intro h0
    refine ⟨hx, fun k hk i => ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hx.1 i)
      (Finset.sum_nonneg fun j _ => ipcPotential_nonneg hφ j _)).1 h0 k (Finset.mem_univ k)
    have hA : ∑ j, ipcPotential φ j (p j - p k) = 0 := (mul_eq_zero.1 h1).resolve_left hk.ne'
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ipcPotential_nonneg hφ j _).1 hA i
      (Finset.mem_univ i)
    by_contra hlt
    push Not at hlt
    exact (ipcPotential_pos hφ (by linarith : 0 < p i - p k)).ne' h2
  · rintro ⟨-, h⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases (hx.1 i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [Finset.sum_eq_zero fun j _ => ipcPotential_eq_zero hφ (by linarith [h i hi j]),
        mul_zero]

/-- **The dissipation function of an impartial pairwise comparison protocol is nonnegative.** For
admissible switching rates `φ`, `x ≥ 0` and `p`, `𝒫(x, p) ≥ 0`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4, citing
J. Hofbauer and W. H. Sandholm (2009). -/
theorem ipcDissipation_nonneg (hφ : IsIPCRates φ Tbar) {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    (p : Fin n → ℝ) : 0 ≤ ipcDissipation φ (x, p) := by
  rw [ipcDissipation_eq]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    ipcDissipation_term_nonneg hφ hx p k i

/-- **Dissipation functions of impartial pairwise comparison protocols vanish at rest points.** For
admissible switching rates `φ`, a state `x` in the simplex and a payoff `p`,
`𝒫(x, p) = 0` exactly when the mean dynamic of `ipcProtocol φ` vanishes at `(x, p)`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4 (condition (10c)),
citing J. Hofbauer and W. H. Sandholm (2009). -/
theorem ipcDissipation_eq_zero_iff (hφ : IsIPCRates φ Tbar) {x : Fin n → ℝ} (hx : x ∈ simplex n)
    (p : Fin n → ℝ) : ipcDissipation φ (x, p) = 0 ↔ meanDynamic (ipcProtocol φ) x p = 0 := by
  constructor
  · intro h0
    exact meanDynamic_ipcProtocol_eq_zero hφ hx.1 fun k hk i =>
      le_of_ipcDissipation_eq_zero hφ hx.1 h0 hk i
  · intro hV
    simp [ipcDissipation, hV]

/-- **Dissipation functions of impartial pairwise comparison protocols grow under payoff scaling.**
For admissible switching rates `φ` (non-decreasing on `[0, ∞)`), `x ≥ 0`, `p`
and `α ≥ 1`, `𝒫(x, p) ≤ 𝒫(x, α p)`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4 (condition (10d),
"a small modification of the same argument"); the proof is derived here. -/
theorem ipcDissipation_le_smul (hφ : IsIPCRates φ Tbar) {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k)
    (p : Fin n → ℝ) {α : ℝ} (hα : 1 ≤ α) :
    ipcDissipation φ (x, p) ≤ ipcDissipation φ (x, α • p) := by
  rw [ipcDissipation_eq, ipcDissipation_eq]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
  have hα0 : 0 < α := one_pos.trans_le hα
  rcases le_or_gt (p i) (p k) with h | h
  · rw [max_eq_right (by linarith : p i - p k ≤ 0), hφ.map_zero, mul_zero, zero_mul]
    exact ipcDissipation_term_nonneg hφ hx (α • p) k i
  · have hd : 0 < p i - p k := by linarith
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [max_eq_left hd.le, show α * p i - α * p k = α * (p i - p k) by ring,
      max_eq_left (mul_pos hα0 hd).le]
    have hT : φ i (p i - p k) ≤ φ i (α * (p i - p k)) :=
      hφ.monotoneOn i hd.le (mul_pos hα0 hd).le (by nlinarith)
    have hΔ : ∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i) ≤
        ∑ j, ipcPotential φ j (α * p j - α * p k) -
          ∑ j, ipcPotential φ j (α * p j - α * p i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show α * p j - α * p k = α * (p j - p k) by ring,
        show α * p j - α * p i = α * (p j - p i) by ring]
      exact ipcPotential_sub_le_mul hφ (by linarith) hα
    have hΔ0 : 0 ≤ ∑ j, ipcPotential φ j (p j - p k) - ∑ j, ipcPotential φ j (p j - p i) := by
      rw [sub_nonneg]
      exact Finset.sum_le_sum fun j _ => monotone_ipcPotential hφ j (by linarith)
    have hT0 : 0 ≤ φ i (p i - p k) := hφ.nonneg i hd.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hT (hx k)) hΔ hΔ0
      (mul_nonneg (hx k) (hT0.trans hT))

end Dynamics

/-! ### The `δ`-passivity inequality -/

section Passivity

variable {n : ℕ} {φ : Fin n → ℝ → ℝ} {Tbar : ℝ}

/-- **The `δ`-passivity identity of an impartial pairwise comparison protocol.** For switching-rate
functions `φ` and `x p u : Fin n → ℝ`, with `V` the mean dynamic of `ipcProtocol φ` at `(x, p)`,
`∑ᵢ Vᵢ ∑ⱼ ∫₀^{pⱼ - pᵢ} φⱼ [s]₊ ds + ∑ᵢ xᵢ ∑ⱼ φⱼ [pⱼ - pᵢ]₊ (uⱼ - uᵢ) = -𝒫(x, p) + u ⬝ᵥ V`.

Source: derived here, after J. Hofbauer and W. H. Sandholm (2009); the cited source states the
inequality (10a) for this pair in Remark 4. -/
theorem ipcStorage_passivity (x p u : Fin n → ℝ) :
    ∑ i, meanDynamic (ipcProtocol φ) x p i * ∑ j, ipcPotential φ j (p j - p i) +
      ∑ i, x i * ∑ j, φ j (max (p j - p i) 0) * (u j - u i) =
      -ipcDissipation φ (x, p) + u ⬝ᵥ meanDynamic (ipcProtocol φ) x p := by
  have key : ∀ T : Fin n → Fin n → ℝ, ∑ i, x i * ∑ j, T i j * (u j - u i) =
      ∑ k, u k * (∑ j, x j * T j k - x k * ∑ j, T k j) := by
    intro T
    have e1 : ∑ i, x i * ∑ j, T i j * (u j - u i) =
        ∑ i, ∑ j, x i * T i j * u j - ∑ i, ∑ j, x i * T i j * u i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ k, u k * (∑ j, x j * T j k - x k * ∑ j, T k j) =
        ∑ k, ∑ j, x j * T j k * u k - ∑ k, ∑ j, x k * T k j * u k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, Finset.sum_comm (f := fun k j => x j * T j k * u k)]
  rw [key fun i j => φ j (max (p j - p i) 0)]
  simp only [ipcDissipation, neg_neg, dotProduct, meanDynamic_eq, ipcProtocol]

/-! ### Lipschitz bounds -/

/-- **Lipschitz bound for the dissipation of impartial pairwise comparison protocols.** For
admissible switching rates `φ` and `r : ℝ`, the dissipation function `𝒫` is Lipschitz on
`simplex n ×ˢ closedBall 0 r`, that is, on bounded sets of payoffs.

Source: derived here. In the cited source (N. C. Martins, J. Certório and R. J. La, *Epidemic
population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529),
Assumption 2 asks for `𝒫` Lipschitz on all of `𝕏 × ℝⁿ`, which Remark 6 claims for these
protocols; that fails for every such protocol with at least two strategies. -/
theorem lipschitzOnWith_ipcDissipation (hφ : IsIPCRates φ Tbar) (r : ℝ) :
    ∃ K, LipschitzOnWith K (ipcDissipation φ) (simplex n ×ˢ Metric.closedBall 0 r) := by
  set B := simplex n ×ˢ Metric.closedBall (0 : Fin n → ℝ) r with hB
  obtain ⟨Kφ, hKφ⟩ := hφ.lipschitzWith
  -- `LB f`: `f` is Lipschitz and bounded on `B`
  let LB : ((Fin n → ℝ) × (Fin n → ℝ) → ℝ) → Prop := fun f =>
    (∃ K, LipschitzOnWith K f B) ∧ ∃ M : ℝ≥0, ∀ z ∈ B, |f z| ≤ M
  have LB_mul : ∀ f g, LB f → LB g → LB fun z => f z * g z := by
    rintro f g ⟨⟨Kf, hf⟩, Mf, hMf⟩ ⟨⟨Kg, hg⟩, Mg, hMg⟩
    refine ⟨⟨_, hf.mul_of_abs_le hg hMf hMg⟩, Mf * Mg, fun z hz => ?_⟩
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hMf z hz) (hMg z hz) (abs_nonneg _) Mf.2
  have LB_sub : ∀ f g, LB f → LB g → LB fun z => f z - g z := by
    rintro f g ⟨⟨Kf, hf⟩, Mf, hMf⟩ ⟨⟨Kg, hg⟩, Mg, hMg⟩
    refine ⟨⟨_, hf.sub hg⟩, Mf + Mg, fun z hz => ?_⟩
    rw [NNReal.coe_add]
    exact (abs_sub _ _).trans (add_le_add (hMf z hz) (hMg z hz))
  have LB_neg : ∀ f, LB f → LB fun z => -f z := by
    rintro f ⟨⟨Kf, hf⟩, Mf, hMf⟩
    exact ⟨⟨_, hf.neg⟩, Mf, fun z hz => by rw [abs_neg]; exact hMf z hz⟩
  have LB_sum : ∀ g : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ, (∀ i, LB (g i)) →
      LB fun z => ∑ i, g i z := by
    intro g hg
    choose K hK using fun i => (hg i).1
    choose M hM using fun i => (hg i).2
    refine ⟨⟨_, LipschitzOnWith.sum Finset.univ fun i _ => hK i⟩, ∑ i, M i,
      fun z hz => ?_⟩
    rw [NNReal.coe_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hM i z hz)
  have hfst : ∀ k, LipschitzWith 1 fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.1 k := fun k => by
    have h := (LipschitzWith.eval (α := fun _ : Fin n => ℝ) k).comp
      (LipschitzWith.prod_fst (α := Fin n → ℝ) (β := Fin n → ℝ))
    rw [mul_one] at h
    exact h
  have hsnd : ∀ k, LipschitzWith 1 fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 k := fun k => by
    have h := (LipschitzWith.eval (α := fun _ : Fin n => ℝ) k).comp
      (LipschitzWith.prod_snd (α := Fin n → ℝ) (β := Fin n → ℝ))
    rw [mul_one] at h
    exact h
  have LB_x : ∀ k, LB fun z => z.1 k := fun k => ⟨⟨1, (hfst k).lipschitzOnWith⟩, 1, fun z hz => by
    rw [abs_of_nonneg (hz.1.1 k), NNReal.coe_one, ← hz.1.2]
    exact Finset.single_le_sum (fun j _ => hz.1.1 j) (Finset.mem_univ k)⟩
  have LB_T : ∀ k i, LB fun z => φ i (max (z.2 i - z.2 k) 0) := fun k i =>
    ⟨⟨_, ((hKφ i).comp (((hsnd i).sub (hsnd k)).max_const 0)).lipschitzOnWith⟩, Tbar.toNNReal,
      fun z _ => by
        rw [abs_of_nonneg (hφ.nonneg i (le_max_right _ _))]
        exact (hφ.le_bound i _ (le_max_right _ _)).trans (Real.le_coe_toNNReal _)⟩
  have LB_ψ : ∀ i j, LB fun z => ipcPotential φ j (z.2 j - z.2 i) := fun i j =>
    ⟨⟨_, ((lipschitzWith_ipcPotential hφ j).comp ((hsnd j).sub (hsnd i))).lipschitzOnWith⟩,
      Tbar.toNNReal * (2 * r.toNNReal), fun z hz => by
        have hr : ∀ k, |z.2 k| ≤ r := fun k => by
          have h1 := norm_le_pi_norm z.2 k
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (mem_closedBall_zero_iff.1 hz.2)
        refine (abs_ipcPotential_le hφ j _).trans ?_
        rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        calc |z.2 j - z.2 i| ≤ |z.2 j| + |z.2 i| := abs_sub _ _
          _ ≤ r + r := add_le_add (hr j) (hr i)
          _ ≤ 2 * r.toNNReal := by
              have := Real.le_coe_toNNReal r
              linarith⟩
  have hP : ipcDissipation φ = fun z : (Fin n → ℝ) × (Fin n → ℝ) => -∑ i,
      (∑ k, z.1 k * φ i (max (z.2 i - z.2 k) 0) - z.1 i * ∑ k, φ k (max (z.2 k - z.2 i) 0)) *
        ∑ j, ipcPotential φ j (z.2 j - z.2 i) := by
    funext z
    simp only [ipcDissipation, meanDynamic_eq, ipcProtocol]
  rw [hP]
  refine (LB_neg _ (LB_sum _ fun i => LB_mul _ _ (LB_sub _ _
    (LB_sum (fun k z => z.1 k * φ i (max (z.2 i - z.2 k) 0)) fun k =>
      LB_mul _ _ (LB_x k) (LB_T k i))
    (LB_mul _ _ (LB_x i) (LB_sum (fun k z => φ k (max (z.2 k - z.2 i) 0)) fun k => LB_T i k)))
    (LB_sum (fun j z => ipcPotential φ j (z.2 j - z.2 i)) fun j => LB_ψ i j))).1

/-! ### Remark 4: impartial pairwise comparison protocols satisfy the assumptions -/

/-- **Impartial pairwise comparison protocols satisfy the conditions of the stability theorem.**
For admissible switching rates `φ` with bound `T̄` (with `φ j 0 = 0`, `φ j > 0` on `(0, ∞)`,
values in `[0, T̄]`, non-decreasing on `[0, ∞)` and Lipschitz), the protocol `ipcProtocol φ` takes
values in `[0, T̄]`, is Nash stationary, is `δ`-passive with storage function `ipcStorage φ` and
dissipation function `ipcDissipation φ` (`IsDeltaPassive`: (10a)–(10c), with `𝒫` Lipschitz on
bounded sets of payoffs), and satisfies (10d): `𝒫(x, p) ≤ 𝒫(x, α p)` for `x` in the simplex and
`α ≥ 1`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 3.3, Remark 4 (with
(11a)–(11b)) and Remark 6, citing J. Hofbauer and W. H. Sandholm (2009). The source states that
these functions satisfy Assumption 2, which asks for `𝒫` Lipschitz on all of `𝕏 × ℝⁿ`; asking
only for `𝒫` Lipschitz on bounded sets of payoffs, and for Lipschitz rates `φ j`, is not stated in
the cited source. -/
theorem ipcProtocol_conditions (hφ : IsIPCRates φ Tbar) :
    (∀ y ∈ simplex n, ∀ p i j, 0 ≤ ipcProtocol φ y p i j ∧ ipcProtocol φ y p i j ≤ Tbar) ∧
      IsNashStationary (ipcProtocol φ) ∧
      IsDeltaPassive (ipcProtocol φ) (ipcStorage φ) (ipcDissipation φ) ∧
      ∀ y ∈ simplex n, ∀ p, ∀ α : ℝ, 1 ≤ α →
        ipcDissipation φ (y, p) ≤ ipcDissipation φ (y, α • p) := by
  refine ⟨fun y _ p i j => ⟨hφ.nonneg j (le_max_right _ _), hφ.le_bound j _ (le_max_right _ _)⟩,
    isNashStationary_ipcProtocol hφ, ?_, fun y hy p α hα => ipcDissipation_le_smul hφ hy.1 p hα⟩
  exact {
    storage_nonneg := fun x hx p => ipcStorage_nonneg hφ hx.1 p
    dissipation_nonneg := fun x hx p => ipcDissipation_nonneg hφ hx.1 p
    exists_hasFDerivWithinAt := fun x _ p => by
      obtain ⟨D, hD, hDapp⟩ := hasFDerivAt_ipcStorage hφ x p
      exact ⟨D, hD.hasFDerivWithinAt, fun u => by rw [hDapp, ipcStorage_passivity]⟩
    lipschitzOnWith := lipschitzOnWith_ipcDissipation hφ
    storage_eq_zero_iff := fun x hx p => ipcStorage_eq_zero_iff hφ hx p
    dissipation_eq_zero_iff := fun x hx p => ipcDissipation_eq_zero_iff hφ hx p }

end Passivity

/-! ### Smith's protocol -/

/-- **The rates of Smith's protocol are admissible.** For `λ > 0` and `T̄ > 0`, the switching rates
`ν ↦ min (λ ν) T̄` (the same for every strategy) satisfy `IsIPCRates` with bound `T̄`.

Source: N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary
dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Section 1.1, after Definition 1, and
Remark 4 (Smith's protocol is an impartial pairwise comparison protocol with non-decreasing
rates); the verification is derived here. -/
theorem isIPCRates_smith {lam Tbar : ℝ} (hl : 0 < lam) (hT : 0 < Tbar) :
    IsIPCRates (fun _ : ι => smithRate lam Tbar) Tbar where
  map_zero _ := by simp [smithRate, hT.le]
  pos _ ν hν := lt_min (mul_pos hl hν) hT
  le_bound _ _ _ := min_le_right _ _
  monotoneOn _ _ _ _ _ hab := min_le_min_right _ (mul_le_mul_of_nonneg_left hab hl.le)
  lipschitzWith := ⟨lam.toNNReal, fun _ => LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hl.le]
    calc |smithRate lam Tbar a - smithRate lam Tbar b|
        ≤ max |lam * a - lam * b| |Tbar - Tbar| := abs_min_sub_min_le_max _ _ _ _
      _ = lam * |a - b| := by
          rw [sub_self, abs_zero, ← mul_sub, abs_mul, abs_of_pos hl,
            max_eq_left (by positivity)]⟩

end MathlibExt.GameTheory.ImpartialPairwiseComparison
