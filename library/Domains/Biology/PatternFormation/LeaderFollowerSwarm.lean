/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The hyperbolic leader–follower swarm model

The model is defined by the following declarations:

- `WantedExt.Biology.LeaderFollowerSwarmWanted.Direction`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.Direction.opposite`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.Direction.sign`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.Parameters`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.Densities`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.totalDensity`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.densityContrast`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.repulsion`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.attraction`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.followerContrast`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.followerAlignment`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.leaderAlignment`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.followerSignal`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.leaderSignal`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.turningRate`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.followerRate`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.leaderRate`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.Admissible`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.IsClassicalDensity`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.IsSolution`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.followerMass`
- `WantedExt.Biology.LeaderFollowerSwarmWanted.leaderMass`

## Main results

`WantedExt.Biology.LeaderFollowerSwarmWanted.leaderFollower_model_conservation`
proves separate conservation of follower and leader mass, monotonicity of the turning
response and equal follower and leader alignment weights when both conspicuousness
weights equal one.

Source: S. Bernardi, R. Eftimie, K. J. Painter, "Leadership through influence: what mechanisms
allow leaders to steer a swarm?", Bulletin of Mathematical Biology (2021), Sect. 2
(turning response), Sect. 2.1 (equal conspicuousness weights), Sect. 2.4 (conservation),
Eqs. (1)–(6), (9)–(10) and Table 1. https://doi.org/10.1007/s11538-021-00901-8
-/

@[expose] public section

namespace WantedExt.Biology.LeaderFollowerSwarmWanted

open MeasureTheory

inductive Direction where
  | plus
  | minus

def Direction.opposite : Direction → Direction
  | .plus => .minus
  | .minus => .plus

noncomputable def Direction.sign : Direction → ℝ
  | .plus => 1
  | .minus => -1

structure Parameters where
  gamma : ℝ
  lambda1 : ℝ
  lambda2 : ℝ
  y0 : ℝ
  qr : ℝ
  qa : ℝ
  ql : ℝ
  epsilon : ℝ
  beta : Direction → ℝ
  alpha : Direction → ℝ
  Kr : ℝ → ℝ
  Ka : ℝ → ℝ
  Kl : ℝ → ℝ

/-- Follower and leader densities of the swarm: the real-valued functions `u σ x t` and
`v σ x t` are the densities of followers and of leaders moving in direction `σ` (positive
or negative) at position `x` and time `t`, as in Bernardi, Eftimie and Painter (2021),
Sect. 2, who take `x` in a domain of the real line and `t ≥ 0`. The functions are defined
for all real positions and times; the solution predicate restricts the time interval. -/
structure Densities where
  u : Direction → ℝ → ℝ → ℝ
  v : Direction → ℝ → ℝ → ℝ

noncomputable def totalDensity (d : Densities) (x t : ℝ) : ℝ :=
  d.u .plus x t + d.u .minus x t + d.v .plus x t + d.v .minus x t

noncomputable def densityContrast (d : Densities) (σ : Direction) (x t s : ℝ) : ℝ :=
  totalDensity d (x + σ.sign * s) t - totalDensity d (x - σ.sign * s) t

noncomputable def repulsion (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  p.qr * ∫ s in Set.Ioi (0 : ℝ), p.Kr s * densityContrast d σ x t s

noncomputable def attraction (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  -p.qa * ∫ s in Set.Ioi (0 : ℝ), p.Ka s * densityContrast d σ x t s

noncomputable def followerContrast (p : Parameters) (d : Densities) (σ : Direction)
    (x t s : ℝ) : ℝ :=
  d.u σ.opposite (x + σ.sign * s) t +
    p.alpha σ.opposite * d.v σ.opposite (x + σ.sign * s) t -
    d.u σ (x - σ.sign * s) t - p.alpha σ * d.v σ (x - σ.sign * s) t

noncomputable def followerAlignment (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  p.ql * ∫ s in Set.Ioi (0 : ℝ), p.Kl s * followerContrast p d σ x t s

noncomputable def leaderAlignment (p : Parameters) (σ : Direction) : ℝ :=
  -2 * σ.sign * p.ql * p.epsilon * ∫ s in Set.Ioi (0 : ℝ), p.Kl s

noncomputable def followerSignal (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  repulsion p d σ x t + attraction p d σ x t + followerAlignment p d σ x t

noncomputable def leaderSignal (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  repulsion p d σ x t + attraction p d σ x t + leaderAlignment p σ

noncomputable def turningRate (p : Parameters) (y : ℝ) : ℝ :=
  p.lambda1 + p.lambda2 * (1 / 2 + 1 / 2 * Real.tanh (y - p.y0))

noncomputable def followerRate (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  turningRate p (followerSignal p d σ x t)

noncomputable def leaderRate (p : Parameters) (d : Densities) (σ : Direction)
    (x t : ℝ) : ℝ :=
  turningRate p (leaderSignal p d σ x t)

/-- Admissible parameters: the speeds `γ` and `β σ`, the turning parameters `λ₁` and `λ₂`,
the interaction strengths `q_r`, `q_a`, `q_l`, the orientation bias `ε` and the conspicuousness
weights `α σ` are nonnegative. Each kernel `K_r`, `K_a`, `K_l` is nonnegative and integrable
on `(0, ∞)`. The threshold `y₀` is unrestricted. No normalization of the kernels is required,
and no inequality between the two speeds `β σ` or between the two weights `α σ`. -/
structure Admissible (p : Parameters) : Prop where
  speeds : 0 ≤ p.gamma ∧ ∀ σ, 0 ≤ p.beta σ
  rates : 0 ≤ p.lambda1 ∧ 0 ≤ p.lambda2
  strengths : 0 ≤ p.qr ∧ 0 ≤ p.qa ∧ 0 ≤ p.ql
  orientation : 0 ≤ p.epsilon
  conspicuousness : ∀ σ, 0 ≤ p.alpha σ
  kernels : ∀ K ∈ [p.Kr, p.Ka, p.Kl],
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ K s) ∧ IntegrableOn K (Set.Ioi (0 : ℝ))

/-- Classical density on a ring of length `L` over the time interval `[0,T]`: for every
`t ∈ [0,T]`, `w x t` is nonnegative and `L`-periodic in `x`. `w` is jointly continuous on
`ℝ × [0,T]` and differentiable in `x` at every time `t ∈ (0,T)`. Its time derivative
(taken as `0` where `w` is not differentiable in `t`) is jointly continuous on `ℝ × (0,T)`.
Time differentiability itself is supplied by the transport equations in `IsSolution`. -/
structure IsClassicalDensity (L T : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ x t, t ∈ Set.Icc 0 T → 0 ≤ w x t
  periodic : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x => w x t) L
  continuous : ContinuousOn (fun z : ℝ × ℝ => w z.1 z.2)
    (Set.univ ×ˢ Set.Icc 0 T)
  differentiable_space : ∀ x t, t ∈ Set.Ioo 0 T →
    DifferentiableAt ℝ (fun ξ => w ξ t) x
  continuous_dt : ContinuousOn (fun z : ℝ × ℝ => deriv (w z.1) z.2)
    (Set.univ ×ˢ Set.Ioo 0 T)

/-- `d` solves the leader–follower model with nonlocal turning of Bernardi, Eftimie and
Painter (2021), Eq. (1), on a ring of length `L` over the time interval `[0,T]`. Each of
`u₊, u₋, v₊, v₋` is a classical density (`IsClassicalDensity L T`). The repulsion,
attraction and follower-alignment integrands are integrable on `(0, ∞)` at every position
for `t ∈ [0,T]`. At every position, for `0 < t < T`, the transport equations are
`∂ₜu₊ + γ ∂ₓu₊ = −λ^{u₊} u₊ + λ^{u₋} u₋`,
`∂ₜu₋ − γ ∂ₓu₋ = λ^{u₊} u₊ − λ^{u₋} u₋`,
`∂ₜv₊ + β₊ ∂ₓv₊ = −λ^{v₊} v₊ + λ^{v₋} v₋` and
`∂ₜv₋ − β₋ ∂ₓv₋ = λ^{v₊} v₊ − λ^{v₋} v₋`.
Each turning rate is `λ₁ + λ₂ (1/2 + 1/2 tanh(y − y₀))` of a signal `y`, the sum of
a repulsion, an attraction and an alignment term. Repulsion is
`q_r ∫₀^∞ K_r(s) (N(x ± s) − N(x ∓ s)) ds` and attraction is
`−q_a ∫₀^∞ K_a(s) (N(x ± s) − N(x ∓ s)) ds`, where
`N = u₊ + u₋ + v₊ + v₋` is the total density. Follower alignment is
`q_l ∫₀^∞ K_l(s) (u∓(x ± s) + α∓ v∓(x ± s) − u±(x ∓ s) − α± v±(x ∓ s)) ds`,
and leader alignment is the constant `∓ 2 q_l ε ∫₀^∞ K_l(s) ds`.
The orientation bias `ε` enters leader alignment, the direction-dependent speeds `β±`
enter leader transport, and the conspicuousness weights `α±` enter follower alignment.
No initial condition, continuity law or mass conservation is assumed. The source's kernels
are translated Gaussians (Eq. (8)); this predicate permits general kernels subject to its
integrability conditions, with sign and kernel-integrability conditions in `Admissible`. -/
structure IsSolution (p : Parameters) (d : Densities) (L T : ℝ) : Prop where
  regularity : ∀ σ, IsClassicalDensity L T (d.u σ) ∧ IsClassicalDensity L T (d.v σ)
  integrable_signals : ∀ σ x t, t ∈ Set.Icc 0 T →
    IntegrableOn (fun s => p.Kr s * densityContrast d σ x t s) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun s => p.Ka s * densityContrast d σ x t s) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun s => p.Kl s * followerContrast p d σ x t s) (Set.Ioi (0 : ℝ))
  follower_plus : ∀ x t, t ∈ Set.Ioo 0 T →
    HasDerivAt (d.u .plus x)
      (-followerRate p d .plus x t * d.u .plus x t +
        followerRate p d .minus x t * d.u .minus x t -
        p.gamma * deriv (fun ξ => d.u .plus ξ t) x) t
  follower_minus : ∀ x t, t ∈ Set.Ioo 0 T →
    HasDerivAt (d.u .minus x)
      (followerRate p d .plus x t * d.u .plus x t -
        followerRate p d .minus x t * d.u .minus x t +
        p.gamma * deriv (fun ξ => d.u .minus ξ t) x) t
  leader_plus : ∀ x t, t ∈ Set.Ioo 0 T →
    HasDerivAt (d.v .plus x)
      (-leaderRate p d .plus x t * d.v .plus x t +
        leaderRate p d .minus x t * d.v .minus x t -
        p.beta .plus * deriv (fun ξ => d.v .plus ξ t) x) t
  leader_minus : ∀ x t, t ∈ Set.Ioo 0 T →
    HasDerivAt (d.v .minus x)
      (leaderRate p d .plus x t * d.v .plus x t -
        leaderRate p d .minus x t * d.v .minus x t +
        p.beta .minus * deriv (fun ξ => d.v .minus ξ t) x) t

noncomputable def followerMass (d : Densities) (L t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, d.u .plus x t + d.u .minus x t

noncomputable def leaderMass (d : Densities) (L t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, d.v .plus x t + d.v .minus x t

private lemma turningRate_monotone (p : Parameters) (hp : Admissible p) :
    Monotone (turningRate p) := by
  intro x y hxy
  have ht : Real.tanh (x - p.y0) ≤ Real.tanh (y - p.y0) := by
    apply (Real.artanh_le_artanh_iff
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mp
    simpa only [Real.artanh_tanh] using sub_le_sub_right hxy p.y0
  unfold turningRate
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 1 / 2)) _)
      hp.rates.2) _

private lemma mass_continuous (ρ : ℝ → ℝ → ℝ) (L T : ℝ)
    (hρ : ContinuousOn (fun z : ℝ × ℝ => ρ z.1 z.2)
      (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, ρ x t) (Set.Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hρ.comp_continuous
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    (fun z => ⟨Set.mem_univ _, z.1.property⟩)

private lemma mass_derivative (ρ g : ℝ → ℝ → ℝ) (L T t : ℝ)
    (ht : t ∈ Set.Ioo 0 T)
    (hρ : ContinuousOn (fun z : ℝ × ℝ => ρ z.1 z.2)
      (Set.univ ×ˢ Set.Icc 0 T))
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2)
      (Set.univ ×ˢ Set.Ioo 0 T))
    (hd : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (ρ x) (g x t) t) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, ρ x t)
      (∫ x in (0 : ℝ)..L, g x t) t := by
  have hswap : Continuous (fun z : ℝ × ℝ => (z.2, z.1)) :=
    continuous_snd.prodMk continuous_fst
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => ρ z.2 z.1)
      (Set.Ioo 0 T ×ˢ Set.uIcc 0 L) :=
    hρ.comp hswap.continuousOn (fun z hz => ⟨Set.mem_univ _, hz.1.1.le, hz.1.2.le⟩)
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => g z.2 z.1)
      (Set.Ioo 0 T ×ˢ Set.uIcc 0 L) :=
    hg.comp hswap.continuousOn (fun z hz => ⟨Set.mem_univ _, hz.1⟩)
  have h₃ : ContinuousOn (fun z : ℝ × ℝ => fderiv ℝ (ρ z.2) z.1)
      (Set.Ioo 0 T ×ˢ Set.uIcc 0 L) := by
    have hc := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
    apply (hc.comp_continuousOn h₂).congr
    intro z hz
    exact (hd z.2 z.1 hz.1).hasFDerivAt.fderiv
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) (f := fun t x => ρ x t) (isOpen_Ioo.mem_nhds ht)
    h₁ (fun x _ t ht => (hd x t ht).differentiableAt.differentiableWithinAt) h₃
  have hi : IntervalIntegrable (fun x => fderiv ℝ (ρ x) t) volume 0 L :=
    (h₃.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨ht, hx⟩)).intervalIntegrable
  have hdt : ∀ x, deriv (ρ x) t = g x t := fun x => (hd x t ht).deriv
  simpa only [ContinuousLinearMap.intervalIntegral_apply hi, fderiv_apply_one_eq_deriv,
    hdt] using h.hasDerivAt

private lemma periodic_conservation (ρ J g : ℝ → ℝ → ℝ) (L T : ℝ)
    (hL : 0 < L)
    (hρ : ContinuousOn (fun z : ℝ × ℝ => ρ z.1 z.2)
      (Set.univ ×ˢ Set.Icc 0 T))
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2)
      (Set.univ ×ˢ Set.Ioo 0 T))
    (hd : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (ρ x) (g x t) t)
    (hJ : ∀ t ∈ Set.Ioo 0 T, Continuous (fun x => J x t))
    (hJd : ∀ x t, t ∈ Set.Ioo 0 T → HasDerivAt (fun x => J x t) (-g x t) x)
    (hperiod : ∀ t ∈ Set.Ioo 0 T, J L t = J 0 t)
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (∫ x in (0 : ℝ)..L, ρ x t) = ∫ x in (0 : ℝ)..L, ρ x s := by
  have hzero : ∀ r ∈ Set.Ioo 0 T,
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, ρ x t) 0 r := by
    intro r hr
    have hc : Continuous (fun x => g x r) :=
      hg.comp_continuous (continuous_id.prodMk continuous_const)
        (fun x => ⟨Set.mem_univ x, hr⟩)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      (hJ r hr).continuousOn (fun x _ => hJd x r hr)
      (hc.neg.intervalIntegrable 0 L)
    rw [intervalIntegral.integral_neg, hperiod r hr, sub_self] at hi
    have hz : (∫ x in (0 : ℝ)..L, g x r) = 0 := neg_eq_zero.mp hi
    simpa only [hz] using mass_derivative ρ g L T r hr hρ hg hd
  have hc := mass_continuous ρ L T hρ
  wlog hst : s ≤ t generalizing s t
  · exact (this t ht s hs (le_of_not_ge hst)).symm
  rcases hst.eq_or_lt with hst | hst
  · rw [hst]
  obtain ⟨c, _, heq⟩ := exists_hasDerivAt_eq_slope
    (fun t => ∫ x in (0 : ℝ)..L, ρ x t) (fun _ => (0 : ℝ)) hst
    (hc.mono (Set.Icc_subset_Icc hs.1 ht.2))
    (fun r hr => hzero r ⟨lt_of_le_of_lt hs.1 hr.1, lt_of_lt_of_le hr.2 ht.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff).mp heq.symm |>.resolve_right (sub_ne_zero.mpr hst.ne'))

private lemma pair_mass_conservation (w₁ w₂ : ℝ → ℝ → ℝ) (a b L T : ℝ)
    (hL : 0 < L) (h₁ : IsClassicalDensity L T w₁) (h₂ : IsClassicalDensity L T w₂)
    (hd₁ : ∀ x t, t ∈ Set.Ioo 0 T → DifferentiableAt ℝ (w₁ x) t)
    (hd₂ : ∀ x t, t ∈ Set.Ioo 0 T → DifferentiableAt ℝ (w₂ x) t)
    (hbalance : ∀ x t, t ∈ Set.Ioo 0 T →
      deriv (w₁ x) t + deriv (w₂ x) t =
        -(a * deriv (fun x => w₁ x t) x - b * deriv (fun x => w₂ x t) x))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (∫ x in (0 : ℝ)..L, w₁ x t + w₂ x t) =
      ∫ x in (0 : ℝ)..L, w₁ x s + w₂ x s := by
  apply periodic_conservation (fun x t => w₁ x t + w₂ x t)
    (fun x t => a * w₁ x t - b * w₂ x t)
    (fun x t => deriv (w₁ x) t + deriv (w₂ x) t) L T hL
    (h₁.continuous.add h₂.continuous) (h₁.continuous_dt.add h₂.continuous_dt)
    (fun x t ht => (hd₁ x t ht).hasDerivAt.add (hd₂ x t ht).hasDerivAt)
    ?_ ?_ ?_ s hs t ht
  · intro t ht
    have hc₁ : Continuous (fun x => w₁ x t) :=
      h₁.continuous.comp_continuous (continuous_id.prodMk continuous_const)
        (fun x => ⟨Set.mem_univ x, ht.1.le, ht.2.le⟩)
    have hc₂ : Continuous (fun x => w₂ x t) :=
      h₂.continuous.comp_continuous (continuous_id.prodMk continuous_const)
        (fun x => ⟨Set.mem_univ x, ht.1.le, ht.2.le⟩)
    exact (hc₁.const_mul a).sub (hc₂.const_mul b)
  · intro x t ht
    convert ((h₁.differentiable_space x t ht).hasDerivAt.const_mul a).sub
      ((h₂.differentiable_space x t ht).hasDerivAt.const_mul b) using 1
    rw [hbalance x t ht, neg_neg]
  · intro t ht
    have hp₁ := h₁.periodic t ⟨ht.1.le, ht.2.le⟩ 0
    have hp₂ := h₂.periodic t ⟨ht.1.le, ht.2.le⟩ 0
    simpa only [zero_add] using congrArg₂ (fun u v => a * u - b * v) hp₁ hp₂

/-- **Mass conservation in the hyperbolic leader–follower swarm model.**
Let `p` be admissible parameters (`Admissible p`) and let `d` solve the hyperbolic
leader–follower model on a ring of length `L > 0` over `[0, T]` for any real `T`
(vacuous for `T < 0` and trivial at `T = 0`)
(`IsSolution p d L T`). Then the follower mass `∫₀ᴸ (u₊ + u₋) dx` and the leader mass
`∫₀ᴸ (v₊ + v₋) dx` are separately constant on `[0,T]`. The turning rate
`λ₁ + λ₂ (1/2 + 1/2 tanh(y − y₀))` is monotone in `y`. When `α₊ = α₋ = 1`,
follower alignment weights followers and leaders equally at every position and time
in `[0,T]`, for each direction.

The statement uses a classical solution class with nonnegative periodic densities,
joint continuity on the closed time interval, spatial differentiability and jointly
continuous time derivatives in its interior, and explicit integrability of the nonlocal
integrands and kernels. These analytic conditions are supplied for the periodic
conservation formulation; no existence or uniqueness result is asserted. The kernels
are allowed to be general nonnegative integrable kernels rather than only the source's
translated Gaussians.

Source: S. Bernardi, R. Eftimie, K. J. Painter, "Leadership through influence: what mechanisms
allow leaders to steer a swarm?", Bulletin of Mathematical Biology (2021), Sect. 2
(turning response), Sect. 2.1 (equal conspicuousness weights), Sect. 2.4 (conservation),
Eqs. (1)–(6), (9)–(10) and Table 1. https://doi.org/10.1007/s11538-021-00901-8 -/
public theorem leaderFollower_model_conservation (p : Parameters) (d : Densities) (L T : ℝ)
    (hL : 0 < L) (hp : Admissible p) (hsolution : IsSolution p d L T) :
    (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      followerMass d L t = followerMass d L s ∧ leaderMass d L t = leaderMass d L s) ∧
    Monotone (turningRate p) ∧
    (p.alpha .plus = 1 → p.alpha .minus = 1 → ∀ σ x t, t ∈ Set.Icc 0 T →
      followerAlignment p d σ x t =
        p.ql * ∫ s in Set.Ioi (0 : ℝ), p.Kl s *
          ((d.u σ.opposite (x + σ.sign * s) t + d.v σ.opposite (x + σ.sign * s) t) -
            (d.u σ (x - σ.sign * s) t + d.v σ (x - σ.sign * s) t)))
    := by
  refine ⟨?_, turningRate_monotone p hp, ?_⟩
  · intro s hs t ht
    constructor
    · apply pair_mass_conservation (d.u .plus) (d.u .minus) p.gamma p.gamma L T hL
        (hsolution.regularity .plus).1 (hsolution.regularity .minus).1
        (fun x t ht => (hsolution.follower_plus x t ht).differentiableAt)
        (fun x t ht => (hsolution.follower_minus x t ht).differentiableAt) ?_ s hs t ht
      intro x t ht
      rw [(hsolution.follower_plus x t ht).deriv, (hsolution.follower_minus x t ht).deriv]
      ring
    · apply pair_mass_conservation (d.v .plus) (d.v .minus) (p.beta .plus) (p.beta .minus)
        L T hL (hsolution.regularity .plus).2 (hsolution.regularity .minus).2
        (fun x t ht => (hsolution.leader_plus x t ht).differentiableAt)
        (fun x t ht => (hsolution.leader_minus x t ht).differentiableAt) ?_ s hs t ht
      intro x t ht
      rw [(hsolution.leader_plus x t ht).deriv, (hsolution.leader_minus x t ht).deriv]
      ring
  · intro hplus hminus σ x t _
    cases σ <;>
      simp only [followerAlignment, followerContrast, Direction.opposite, hplus, hminus,
        one_mul, sub_sub]

end WantedExt.Biology.LeaderFollowerSwarmWanted
