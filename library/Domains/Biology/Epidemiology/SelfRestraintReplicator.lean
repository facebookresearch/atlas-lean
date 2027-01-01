/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.ReplicatorStability
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.ScalarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Sign.Basic

/-!
# Replicator dynamics of self-restraint under infection risk and stigma

A constant population chooses between going out and staying home, and `x` is the share going
out. Going out pays `π_G(x) = u_out - γ(x) c - (1 + ρ ι) σ s(x)`, with `γ(x) = η x` (which the
source calls the subjective probability of infection), infection cost `c`, relative stigma weight
`σ` and stigma cost `s(x) = ζ₀ - ζ₁ x`; staying home pays `π_S = u_home`. The indicator
`ι ∈ {0, 1}` (an element of `Fin 2`) marks a non-binding state of emergency that multiplies
stigma by `1 + ρ`. Write `Δ = u_out - u_home` and `σ_ι = (1 + ρ ι) σ`. All parameters are
arbitrary real numbers, and each result states the signs it uses.

Since `π_G` is affine in `x`, this is a symmetric two-strategy matrix game (`payoffMatrix`): going
out earns `π_G(1)` against going out and `π_G(0)` against staying home, and staying home earns
`u_home` against both. The share evolves by the replicator dynamics of this game at the states
`(x, 1 - x)`: `field P ι x` is the going-out coordinate of the replicator field
`WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.replicatorField` of `payoffMatrix P ι` at
the state `(x, 1 - x)`, and `IsSolution P ι p` says that `p` solves `ẋ = field P ι x` for all
`t ≥ 0`. `restPoint P ι` is `x̂_ι = (Δ - σ_ι ζ₀) / (η c - σ_ι ζ₁)`.

## Main definitions

* `Params`: the parameters `u_out`, `u_home`, `η`, `c`, `σ`, `ζ₀`, `ζ₁` and `ρ`.
* `IsSolution`: forward solutions of `ẋ = field P ι x`, where `field` is the going-out coordinate
  of the replicator field of the game's payoff matrix `payoffMatrix` at `(x, 1 - x)` (both
  undocumented).
* `restPoint`: the rest point `x̂_ι`.

## Main results

* `replicator_dynamics_of_self_restraint`: for all real parameters, the replicator equation
  `ẋ = x (1 - x) (π_G - π_S) = x (1 - x) (Δ - η c x - σ_ι (ζ₀ - ζ₁ x))`; forward solutions from
  every share in `[0, 1]`, which stay in `[0, 1]`; the rest points (`0`, `1` and `x̂_ι` when
  `η c ≠ σ_ι ζ₁`); in each of the regimes `η c > σ_ι ζ₁` and `η c < σ_ι ζ₁`, the condition for
  `x̂_ι ∈ (0, 1)` and, when it holds, the stability of `0`, `1` and `x̂_ι`; for `σ, ρ, ζ₁ > 0`,
  the effect of the declaration when `x̂_0` and `x̂_1` are interior rest points of the regimes
  `η c > σ_0 ζ₁` and `η c > σ_1 ζ₁`; for `η, c, σ, ρ, ζ₁ > 0`, the comparative statics of an
  interior rest point `x̂_ι` of the regime `η c > σ_ι ζ₁`; and, for `ζ₀ > ζ₁ > 0`, the source's
  form of the last two: at such rest points `Δ < (ζ₀ / ζ₁) η c`, so that for `σ, ρ > 0` the
  declaration lowers the share and the share decreases with `σ` and `ρ`.

## Implementation notes

Stability is relative to the state space `[0, 1]` of the share, which the dynamics leave
invariant, and uses the notions of `MathlibExt.Dynamics.EquilibriumStability`: a rest point `a`
is asymptotically stable when it is Lyapunov stable for the solutions starting in `[0, 1]` and,
for some `δ > 0`, attracts every solution starting in `[0, 1]` within `δ` of `a`; it is unstable
when it is not Lyapunov stable for the solutions starting in `[0, 1]`.

Forward solutions exist by the global existence theorem for matrix replicator dynamics,
`MathlibExt.Biology.Dynamics.Replicator.exists_isSolution_mulVec`, and stay in `[0, 1]` by the
invariance of the simplex, `MathlibExt.Biology.Dynamics.Replicator.IsSolution.mem_simplex`. The
stability of a rest point with negative derivative of the field is Lyapunov's indirect method in
dimension one, `MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt`. The
instability of a rest point with positive derivative is proved here, by the growth of the squared
distance to the rest point along solutions that stay near it, starting from the solutions given
by the existence theorem.

## References

* K. Kurita and S. Managi, "COVID-19 and stigma: evolution of self-restraint behavior", Dynamic
  Games and Applications 12 (2022) 168–182, Eqs. (1)–(14), Lemmas 1–2, Propositions 1–4 and
  Appendix A.1–A.6, <https://doi.org/10.1007/s13235-022-00426-2>.
-/

@[expose] public section

open Set Filter Topology Real
open MathlibExt.Dynamics.EquilibriumStability
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (replicatorField IsReplicatorSolution
  isReplicatorSolution_iff_isSolution_mulVec)

namespace Domains.Biology.Epidemiology.SelfRestraintReplicator

/-! ### Scalar linearization -/

-- Proof-only: if every member of `Sol` solves `ẋ = f(x)` at every `t ≥ 0`, `f a = 0` and `f` has
-- a negative derivative at `a`, then, for any set `D`, `a` is Lyapunov stable for the members of
-- `Sol` starting in `D` and, for some `δ > 0`, attracts those starting in `D` within `δ` of `a`.
private theorem stable_of_hasDerivAt_neg {Sol : (ℝ → ℝ) → Prop} {f : ℝ → ℝ} {a f' : ℝ}
    (hSol : ∀ p, Sol p → ∀ t, 0 ≤ t → HasDerivAt p (f (p t)) t) (hfa : f a = 0)
    (hf : HasDerivAt f f' a) (hf' : f' < 0) (D : Set ℝ) :
    IsLyapunovStable Sol a D ∧ ∃ δ > 0, IsGloballyAttracting Sol a (D ∩ Metric.ball a δ) := by
  obtain ⟨δ, C, α, hδ, hC, hα, h⟩ :=
    MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt hfa hf hf'
  refine ⟨fun ε hε => ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun p hp _ hp0 t ht => ?_⟩,
    δ, hδ, fun p hp hp0 => ?_⟩
  · have h1 := h p (hSol p hp) (hp0.trans_le (min_le_left _ _)) t ht
    have hexp : exp (-(α * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have h2 : C * exp (-(α * t)) * |p 0 - a| ≤ C * |p 0 - a| := by
      have := mul_le_mul_of_nonneg_left hexp hC.le
      nlinarith [abs_nonneg (p 0 - a)]
    have h3 : C * |p 0 - a| < ε := by
      have := hp0.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hC, mul_comm] at this
    linarith
  · have hp0' : |p 0 - a| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hp0.2
    have hbound := h p (hSol p hp) hp0'
    have hlim : Tendsto (fun t => C * exp (-(α * t)) * |p 0 - a|) atTop (𝓝 0) := by
      have he : Tendsto (fun t => exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (he.const_mul C).mul_const |p 0 - a|
    have hsub : Tendsto (fun t => p t - a) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs]
      exact hbound t ht
    simpa using hsub.add_const a

-- Proof-only: if every member of `Sol` solves `ẋ = f(x)` at every `t ≥ 0`, `f a = 0`, `f` has a
-- positive derivative at `a`, and for every `δ > 0` some member of `Sol` starts in `D` within `δ`
-- of `a` but not at `a`, then `a` is not Lyapunov stable for the members of `Sol` starting in
-- `D`. Along a solution that stays within the radius `r` of the linear bound, the squared
-- distance `V` to `a` satisfies `V' ≥ f' V`, so it grows exponentially.
private theorem not_isLyapunovStable_of_hasDerivAt_pos {Sol : (ℝ → ℝ) → Prop} {f : ℝ → ℝ}
    {a f' : ℝ} {D : Set ℝ} (hSol : ∀ p, Sol p → ∀ t, 0 ≤ t → HasDerivAt p (f (p t)) t)
    (hfa : f a = 0) (hf : HasDerivAt f f' a) (hf' : 0 < f')
    (hex : ∀ δ > 0, ∃ p, Sol p ∧ p 0 ∈ D ∧ p 0 ≠ a ∧ |p 0 - a| < δ) :
    ¬ IsLyapunovStable Sol a D := by
  intro hstab
  obtain ⟨r, hr, hlin⟩ : ∃ r > 0, ∀ x, |x - a| < r → f' / 2 * (x - a) ^ 2 ≤ (x - a) * f x := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hf.isLittleO.def (half_pos hf'))
    refine ⟨r, hr, fun x hx => ?_⟩
    have hx' := hball (show dist x a < r by rwa [Real.dist_eq])
    rw [hfa, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hx'
    have h1 : |(x - a) * (f x - (x - a) * f')| ≤ f' / 2 * (x - a) ^ 2 := by
      rw [abs_mul, ← sq_abs (x - a), sq]
      nlinarith [abs_nonneg (x - a)]
    have h2 := neg_abs_le ((x - a) * (f x - (x - a) * f'))
    nlinarith
  obtain ⟨δ, hδ, hδε⟩ := hstab r hr
  obtain ⟨p, hp, hpD, hpa, hpδ⟩ := hex δ hδ
  have hin : ∀ t, 0 ≤ t → |p t - a| < r := hδε p hp hpD hpδ
  set V : ℝ → ℝ := fun t => (p t - a) ^ 2 with hVdef
  have hV : ∀ t, 0 ≤ t → HasDerivAt V (2 * (p t - a) * f (p t)) t := fun t ht => by
    have := ((hSol p hp t ht).sub_const a).pow 2
    convert this using 1
    ring
  have hgr : ∀ t, 0 ≤ t → exp (f' * t) * V 0 ≤ V t := by
    intro t ht
    have := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => -V s)
      (u' := fun s => -(2 * (p s - a) * f (p s))) (a := -f')
      (fun s hs => (hV s hs).neg.hasDerivWithinAt)
      (fun s hs => by
        have := hlin (p s) (hin s hs)
        simp only [hVdef]
        nlinarith) ht
    simp only [neg_neg, mul_neg] at this
    linarith
  have hV0 : 0 < V 0 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hpa)))
  set T := r ^ 2 / (f' * V 0) with hTdef
  have hT : 0 ≤ T := by positivity
  have h1 := hgr T hT
  have h2 : V T < r ^ 2 := by
    have := hin T hT
    simp only [hVdef]
    rw [← sq_abs]
    exact pow_lt_pow_left₀ this (abs_nonneg _) two_ne_zero
  have h3 : (1 + f' * T) * V 0 ≤ exp (f' * T) * V 0 :=
    mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (f' * T)]) hV0.le
  have h4 : (1 + f' * T) * V 0 = V 0 + r ^ 2 := by
    rw [hTdef]
    field_simp
  linarith

/-! ### The model -/

/-- **Parameters of the self-restraint replicator model.** The utility `u_out` of going out and
`u_home` of staying home, the slope `η` of the term `γ(x) = η x` in the share `x` going out (the
term the source calls the subjective probability of infection), the infection cost `c`, the
relative stigma weight `σ`, the fixed stigma cost `ζ₀` and its slope `ζ₁` in the stigma cost
`s(x) = ζ₀ - ζ₁ x`, and the amplification `ρ` of stigma under a state of emergency. The fields are
arbitrary real numbers, so `γ(x)` is any real here.

Source: K. Kurita and S. Managi, Dynamic Games and Applications 12 (2022) 168–182, Eqs. (1)–(4)
and (10). -/
structure Params where
  /-- utility `u_out` of going out -/
  uOut : ℝ
  /-- utility `u_home` of staying home -/
  uHome : ℝ
  /-- slope `η` of the term `γ(x) = η x`, which the source calls the subjective probability of
  infection; any real here -/
  η : ℝ
  /-- infection cost `c` -/
  c : ℝ
  /-- relative stigma weight `σ` -/
  σ : ℝ
  /-- fixed stigma cost `ζ₀` -/
  ζ₀ : ℝ
  /-- slope `ζ₁` of the stigma cost `s(x) = ζ₀ - ζ₁ x` -/
  ζ₁ : ℝ
  /-- amplification `ρ` of stigma under a state of emergency -/
  ρ : ℝ

/-- **The utility difference $\Delta$.** In the self-restraint game,
$\Delta = u_{\mathrm{out}} - u_{\mathrm{home}}$: the utility $u_{\mathrm{out}}$ of going out minus
the utility $u_{\mathrm{home}}$ of staying home.

Source: as defined on the repository page
`replicator-dynamics-of-self-restraint-under-infection-risk-and-stigma.md` in the folder
`behavioral-replicator-dynamics-of-self-restraint/` of
`graph/roadmap/Biology/epidemiology/epidemic-games/`, which credits [K. Kurita, S. Managi,
*COVID-19 and stigma: evolution of self-restraint behavior*][kurita2022covid] (Eqs. 1-14,
Lemmas 1-2 and Propositions 1-4) (not read; unverified). -/
def gain (P : Params) : ℝ := P.uOut - P.uHome

/-- **The weight $\sigma_\iota$ of the stigma cost.** In the self-restraint game, with relative
stigma weight $\sigma$, amplification $\rho$ and the indicator $\iota \in \{0, 1\}$ of a
non-binding state of emergency, $\sigma_\iota = (1 + \rho\iota)\sigma$.

Allowing real $\sigma$ and $\rho$ of any sign is introduced here; the page's $\sigma > 0$ and
$\rho > 0$ are the intended ones.

Source: as defined on the repository page
`replicator-dynamics-of-self-restraint-under-infection-risk-and-stigma.md` in the folder
`behavioral-replicator-dynamics-of-self-restraint/` of
`graph/roadmap/Biology/epidemiology/epidemic-games/`, which credits [K. Kurita, S. Managi,
*COVID-19 and stigma: evolution of self-restraint behavior*][kurita2022covid] (Eqs. 1-14,
Lemmas 1-2 and Propositions 1-4) (not read; unverified). -/
def stigmaWeight (P : Params) (ι : Fin 2) : ℝ := (1 + P.ρ * ((ι : ℕ) : ℝ)) * P.σ

/-- **The payoff $\pi_G$ of going out.** In the self-restraint game, with the indicator
$\iota \in \{0, 1\}$ of a non-binding state of emergency, the payoff of going out when the share
going out is $x$:
$\pi_G(x) = u_{\mathrm{out}} - \gamma(x)\, c - \sigma_\iota\, s(x)
= u_{\mathrm{out}} - \eta x c - \sigma_\iota(\zeta_0 - \zeta_1 x)$, with $\gamma(x) = \eta x$,
infection cost $c$, stigma cost $s(x) = \zeta_0 - \zeta_1 x$ and
$\sigma_\iota = (1 + \rho\iota)\sigma$.

Allowing real parameters of any sign and any real $x$ is introduced here; the page's $\eta > 0$,
$c > 0$, $\sigma > 0$, $\zeta_0 > \zeta_1 > 0$, $\rho > 0$ and shares $x \in [0, 1]$ are the
intended ones.

Source: as defined on the repository page
`replicator-dynamics-of-self-restraint-under-infection-risk-and-stigma.md` in the folder
`behavioral-replicator-dynamics-of-self-restraint/` of
`graph/roadmap/Biology/epidemiology/epidemic-games/`, which credits [K. Kurita, S. Managi,
*COVID-19 and stigma: evolution of self-restraint behavior*][kurita2022covid] (Eqs. 1-14,
Lemmas 1-2 and Propositions 1-4) (not read; unverified). -/
def payoffOut (P : Params) (ι : Fin 2) (x : ℝ) : ℝ :=
  P.uOut - P.η * x * P.c - stigmaWeight P ι * (P.ζ₀ - P.ζ₁ * x)

-- The payoff matrix of the game, with strategy `0` going out and strategy `1` staying home:
-- going out earns `π_G(1)` against going out and `π_G(0)` against staying home, and staying home
-- earns `u_home` against both.
def payoffMatrix (P : Params) (ι : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![payoffOut P ι 1, payoffOut P ι 0; P.uHome, P.uHome]

-- The rate of change of the share `x` going out: the going-out coordinate of the replicator
-- field of `payoffMatrix P ι` at the population state `(x, 1 - x)`.
def field (P : Params) (ι : Fin 2) (x : ℝ) : ℝ :=
  replicatorField (payoffMatrix P ι) ![x, 1 - x] 0

/-- **Forward solutions of the self-restraint replicator dynamics.** The share `p t` going out
solves the replicator dynamics of the self-restraint game at every time `t ≥ 0`: `p` has, at
each such `t`, a two-sided derivative equal to `field P ι (p t)`, the going-out coordinate of the
replicator field `WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.replicatorField` of the
payoff matrix `payoffMatrix P ι` at the population state `(p t, 1 - p t)`. That matrix has rows
and columns going out and staying home: going out earns `π_G(1) = u_out - η c - σ_ι (ζ₀ - ζ₁)`
against going out and `π_G(0) = u_out - σ_ι ζ₀` against staying home, and staying home earns
`u_home` against both, where `σ_ι = (1 + ρ ι) σ`.

Source: K. Kurita and S. Managi, Dynamic Games and Applications 12 (2022) 168–182, Eqs. (1)–(5)
and (10) give the payoffs `π_G(x) = u_out - η x c - (1 + ρ ι) σ (ζ₀ - ζ₁ x)` and `π_S = u_home`
and the replicator dynamics of the share going out. Standard; not stated in the cited source:
the payoff matrix, whose entries are the payoffs at the pure states, and the notion of forward
solution. -/
def IsSolution (P : Params) (ι : Fin 2) (p : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt p (field P ι (p t)) t

/-- **Formula for the rest point `x̂_ι` of the self-restraint replicator dynamics.**
`x̂_ι = (Δ - σ_ι ζ₀) / (η c - σ_ι ζ₁)`, where `Δ = u_out - u_home` and `σ_ι = (1 + ρ ι) σ`.
Division by zero gives `0`, so `x̂_ι = 0` when `η c = σ_ι ζ₁`.

Source: K. Kurita and S. Managi, Dynamic Games and Applications 12 (2022) 168–182, Eqs. (8),
(12) and (14). -/
noncomputable def restPoint (P : Params) (ι : Fin 2) : ℝ :=
  (gain P - stigmaWeight P ι * P.ζ₀) / (P.η * P.c - stigmaWeight P ι * P.ζ₁)

variable (P : Params) (ι : Fin 2)

/-! ### The field -/

-- For every real `x`, the field is `x (1 - x) (π_G(x) - π_S)`: the replicator equation of the
-- game on the share going out.
theorem field_eq (x : ℝ) : field P ι x = x * (1 - x) * (payoffOut P ι x - P.uHome) := by
  simp only [field, replicatorField, payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [payoffOut]
  ring

-- For every real `x`, the field is `x (1 - x) (A - B x)` with `A = Δ - σ_ι ζ₀` and
-- `B = η c - σ_ι ζ₁`.
theorem field_eq_mul (x : ℝ) : field P ι x =
    x * (1 - x) * ((gain P - stigmaWeight P ι * P.ζ₀) -
      (P.η * P.c - stigmaWeight P ι * P.ζ₁) * x) := by
  rw [field_eq]
  simp only [payoffOut, gain]
  ring

-- At the state `(x, 1 - x)`, for every real `x`, the staying-home coordinate of the replicator
-- field is the opposite of the going-out one.
theorem replicatorField_one (x : ℝ) :
    replicatorField (payoffMatrix P ι) ![x, 1 - x] 1 = -field P ι x := by
  rw [field_eq]
  simp only [replicatorField, payoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [payoffOut]
  ring

-- The derivative of the field at every real `x`.
theorem hasDerivAt_field (x : ℝ) :
    HasDerivAt (field P ι)
      ((1 - 2 * x) * ((gain P - stigmaWeight P ι * P.ζ₀) -
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) * x) -
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) * (x * (1 - x))) x := by
  set A := gain P - stigmaWeight P ι * P.ζ₀
  set B := P.η * P.c - stigmaWeight P ι * P.ζ₁
  have hfun : field P ι = fun y => y * (1 - y) * (A - B * y) := funext (field_eq_mul P ι)
  rw [hfun]
  have h := ((hasDerivAt_id' x).fun_mul
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))).fun_mul
    ((hasDerivAt_const x A).fun_sub ((hasDerivAt_id' x).const_mul B))
  convert h using 1
  ring

/-! ### Solutions -/

-- Forward solutions exist from every share in `[0, 1]`.
theorem exists_isSolution {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ∃ p : ℝ → ℝ, p 0 = x₀ ∧ IsSolution P ι p := by
  have h0 : (∀ i, 0 ≤ (![x₀, 1 - x₀] : Fin 2 → ℝ) i) ∧
      ∑ i, (![x₀, 1 - x₀] : Fin 2 → ℝ) i = 1 := by
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · simpa using hx₀.1
    · simpa using hx₀.2
  obtain ⟨y, hy0, hy⟩ :=
    MathlibExt.Biology.Dynamics.Replicator.exists_isSolution_mulVec (payoffMatrix P ι) h0
  have hf := MathlibExt.Biology.Dynamics.Replicator.continuous_mulVec_fitness (payoffMatrix P ι)
  have hrep := isReplicatorSolution_iff_isSolution_mulVec.mpr hy
  refine ⟨fun t => y t 0, by simp [hy0], fun t ht => ?_⟩
  have hsum := hy.sum_eq_one hf (by rw [hy0]; exact h0.2) ht
  have hyt : y t = ![y t 0, 1 - y t 0] := by
    ext i
    fin_cases i
    · simp
    · simp only [Fin.sum_univ_two] at hsum
      simp
      linarith
  have h := hrep 0 t ht
  rw [hyt] at h
  exact h

-- A real function `p` is a forward solution exactly when `t ↦ (p t, 1 - p t)`, a curve on the
-- line `x₀ + x₁ = 1`, is a forward solution of the replicator dynamics of the game
-- (`IsReplicatorSolution`).
theorem isSolution_iff {p : ℝ → ℝ} :
    IsSolution P ι p ↔ IsReplicatorSolution (payoffMatrix P ι) fun t => ![p t, 1 - p t] := by
  refine ⟨fun hp i s hs => ?_, fun h t ht => h 0 t ht⟩
  fin_cases i
  · exact hp s hs
  · have h := (hp s hs).const_sub 1
    rw [← replicatorField_one] at h
    exact h

-- Forward solutions starting in `[0, 1]` stay in `[0, 1]`.
theorem IsSolution.mem_Icc {P : Params} {ι : Fin 2} {p : ℝ → ℝ} (hp : IsSolution P ι p)
    (hp0 : p 0 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) : p t ∈ Icc (0 : ℝ) 1 := by
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp ((isSolution_iff P ι).1 hp)
  have hf := MathlibExt.Biology.Dynamics.Replicator.continuous_mulVec_fitness (payoffMatrix P ι)
  have h := hsol.mem_simplex hf (fun i => by
    fin_cases i
    · simpa using hp0.1
    · simpa using hp0.2) (by simp [Fin.sum_univ_two]) ht
  refine ⟨by simpa using h.1 0, ?_⟩
  have := h.1 1
  simp at this
  linarith

/-! ### Rest points -/

-- When `η c ≠ σ_ι ζ₁`, the zeros of the field are `0`, `1` and `x̂_ι`.
theorem field_eq_zero_iff (hB : P.η * P.c ≠ stigmaWeight P ι * P.ζ₁) (x : ℝ) :
    field P ι x = 0 ↔ x = 0 ∨ x = 1 ∨ x = restPoint P ι := by
  have hB' : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0 := sub_ne_zero.2 hB
  rw [field_eq_mul, restPoint, eq_div_iff hB']
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · simp [h]
    · simp [h]
    · rw [mul_comm] at h
      rw [h, sub_self, mul_zero]

-- When `η c = σ_ι ζ₁`, the zeros of the field are `0` and `1`, and every `x` if `Δ = σ_ι ζ₀`.
theorem field_eq_zero_iff_of_eq (hB : P.η * P.c = stigmaWeight P ι * P.ζ₁) (x : ℝ) :
    field P ι x = 0 ↔ x = 0 ∨ x = 1 ∨ gain P = stigmaWeight P ι * P.ζ₀ := by
  rw [field_eq_mul, hB, sub_self, zero_mul, sub_zero]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h | h | h)
    · simp [h]
    · simp [h]
    · rw [h, sub_self, mul_zero]

-- If `η c > σ_ι ζ₁`, then `x̂_ι ∈ (0, 1)` if and only if `σ_ι ζ₀ < Δ < η c + σ_ι (ζ₀ - ζ₁)`.
theorem restPoint_mem_Ioo_iff_of_lt (hB : stigmaWeight P ι * P.ζ₁ < P.η * P.c) :
    restPoint P ι ∈ Ioo 0 1 ↔ stigmaWeight P ι * P.ζ₀ < gain P ∧
      gain P < P.η * P.c + stigmaWeight P ι * (P.ζ₀ - P.ζ₁) := by
  have hB' : 0 < P.η * P.c - stigmaWeight P ι * P.ζ₁ := sub_pos.2 hB
  rw [restPoint, mem_Ioo, div_pos_iff, div_lt_one hB']
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · constructor <;> linarith [h1.1]
    · linarith [h1.2]
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨by linarith, hB'⟩, by linarith⟩

-- If `η c < σ_ι ζ₁`, then `x̂_ι ∈ (0, 1)` if and only if `η c + σ_ι (ζ₀ - ζ₁) < Δ < σ_ι ζ₀`.
theorem restPoint_mem_Ioo_iff_of_gt (hB : P.η * P.c < stigmaWeight P ι * P.ζ₁) :
    restPoint P ι ∈ Ioo 0 1 ↔ P.η * P.c + stigmaWeight P ι * (P.ζ₀ - P.ζ₁) < gain P ∧
      gain P < stigmaWeight P ι * P.ζ₀ := by
  have hB' : P.η * P.c - stigmaWeight P ι * P.ζ₁ < 0 := sub_neg.2 hB
  rw [restPoint, mem_Ioo, div_pos_iff, div_lt_one_of_neg hB']
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · linarith [h1.2]
    · constructor <;> linarith [h1.1]
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr ⟨by linarith, hB'⟩, by linarith⟩

/-! ### Stability -/

private theorem field_zero : field P ι 0 = 0 := by
  simp [field_eq_mul]

private theorem field_one : field P ι 1 = 0 := by
  simp [field_eq_mul]

private theorem field_restPoint (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    field P ι (restPoint P ι) = 0 := by
  rw [field_eq_mul, restPoint, mul_div_cancel₀ _ hB, sub_self, mul_zero]

private theorem hasDerivAt_field_zero :
    HasDerivAt (field P ι) (gain P - stigmaWeight P ι * P.ζ₀) 0 := by
  convert hasDerivAt_field P ι 0 using 1
  ring

private theorem hasDerivAt_field_one :
    HasDerivAt (field P ι)
      ((P.η * P.c - stigmaWeight P ι * P.ζ₁) - (gain P - stigmaWeight P ι * P.ζ₀)) 1 := by
  convert hasDerivAt_field P ι 1 using 1
  ring

private theorem hasDerivAt_field_restPoint (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    HasDerivAt (field P ι) (-(P.η * P.c - stigmaWeight P ι * P.ζ₁) *
      (restPoint P ι * (1 - restPoint P ι))) (restPoint P ι) := by
  convert hasDerivAt_field P ι (restPoint P ι) using 1
  rw [restPoint, mul_div_cancel₀ _ hB, sub_self, mul_zero, zero_sub, neg_mul]

-- Proof-only: for every `a ∈ [0, 1]` and `δ > 0`, some forward solution starts in `[0, 1]` within
-- `δ` of `a` but not at `a`.
private theorem exists_isSolution_near {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∀ δ > 0, ∃ p, IsSolution P ι p ∧ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 0 ≠ a ∧ |p 0 - a| < δ := by
  intro δ hδ
  set e := min δ (1 / 2) / 2 with he_def
  have he : 0 < e := by positivity
  have heδ : e < δ := by
    have := min_le_left δ (1 / 2)
    linarith
  have he2 : e ≤ 1 / 4 := by
    have := min_le_right δ (1 / 2)
    linarith
  obtain ⟨x₀, hx₀, hx₀a, hx₀δ⟩ : ∃ x₀ ∈ Icc (0 : ℝ) 1, x₀ ≠ a ∧ |x₀ - a| < δ := by
    by_cases h : a ≤ 1 / 2
    · refine ⟨a + e, ⟨by linarith [ha.1], by linarith⟩, by linarith, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos he]
      exact heδ
    · refine ⟨a - e, ⟨by linarith, by linarith [ha.2]⟩, by linarith, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos he]
      exact heδ
  obtain ⟨p, hp0, hp⟩ := exists_isSolution P ι hx₀
  exact ⟨p, hp, hp0 ▸ hx₀, hp0 ▸ hx₀a, hp0 ▸ hx₀δ⟩

-- If `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then `x̂_ι` is asymptotically stable relative to
-- `[0, 1]`, and `0` and `1` are unstable relative to `[0, 1]`.
theorem stability_of_lt (hB : stigmaWeight P ι * P.ζ₁ < P.η * P.c)
    (hx : restPoint P ι ∈ Ioo 0 1) :
    (IsLyapunovStable (IsSolution P ι) (restPoint P ι) (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) (restPoint P ι)
        (Icc 0 1 ∩ Metric.ball (restPoint P ι) δ)) ∧
    ¬ IsLyapunovStable (IsSolution P ι) 0 (Icc 0 1) ∧
    ¬ IsLyapunovStable (IsSolution P ι) 1 (Icc 0 1) := by
  have hB' : 0 < P.η * P.c - stigmaWeight P ι * P.ζ₁ := sub_pos.2 hB
  obtain ⟨h1, h2⟩ := (restPoint_mem_Ioo_iff_of_lt P ι hB).1 hx
  have hSol : ∀ p, IsSolution P ι p → ∀ t, 0 ≤ t → HasDerivAt p (field P ι (p t)) t :=
    fun _ hp => hp
  refine ⟨stable_of_hasDerivAt_neg hSol (field_restPoint P ι hB'.ne')
      (hasDerivAt_field_restPoint P ι hB'.ne') ?_ _,
    not_isLyapunovStable_of_hasDerivAt_pos hSol (field_zero P ι) (hasDerivAt_field_zero P ι)
      (by linarith) (exists_isSolution_near P ι ⟨le_rfl, zero_le_one⟩),
    not_isLyapunovStable_of_hasDerivAt_pos hSol (field_one P ι) (hasDerivAt_field_one P ι)
      (by linarith) (exists_isSolution_near P ι ⟨zero_le_one, le_rfl⟩)⟩
  have := mul_pos hx.1 (sub_pos.2 hx.2)
  nlinarith

-- If `η c < σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then `x̂_ι` is unstable relative to `[0, 1]`, and `0`
-- and `1` are asymptotically stable relative to `[0, 1]`.
theorem stability_of_gt (hB : P.η * P.c < stigmaWeight P ι * P.ζ₁)
    (hx : restPoint P ι ∈ Ioo 0 1) :
    ¬ IsLyapunovStable (IsSolution P ι) (restPoint P ι) (Icc 0 1) ∧
    (IsLyapunovStable (IsSolution P ι) 0 (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) 0 (Icc 0 1 ∩ Metric.ball 0 δ)) ∧
    (IsLyapunovStable (IsSolution P ι) 1 (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) 1 (Icc 0 1 ∩ Metric.ball 1 δ)) := by
  have hB' : P.η * P.c - stigmaWeight P ι * P.ζ₁ < 0 := sub_neg.2 hB
  obtain ⟨h1, h2⟩ := (restPoint_mem_Ioo_iff_of_gt P ι hB).1 hx
  have hSol : ∀ p, IsSolution P ι p → ∀ t, 0 ≤ t → HasDerivAt p (field P ι (p t)) t :=
    fun _ hp => hp
  refine ⟨not_isLyapunovStable_of_hasDerivAt_pos hSol (field_restPoint P ι hB'.ne)
      (hasDerivAt_field_restPoint P ι hB'.ne) ?_
      (exists_isSolution_near P ι ⟨hx.1.le, hx.2.le⟩),
    stable_of_hasDerivAt_neg hSol (field_zero P ι) (hasDerivAt_field_zero P ι)
      (by linarith) _,
    stable_of_hasDerivAt_neg hSol (field_one P ι) (hasDerivAt_field_one P ι)
      (by linarith) _⟩
  have := mul_pos hx.1 (sub_pos.2 hx.2)
  nlinarith

/-! ### The declaration -/

-- `σ_0 = σ` and `σ_1 = (1 + ρ) σ`.
theorem stigmaWeight_zero : stigmaWeight P 0 = P.σ := by
  simp [stigmaWeight]

theorem stigmaWeight_one : stigmaWeight P 1 = (1 + P.ρ) * P.σ := by
  simp [stigmaWeight]

-- The effect of the declaration: if `σ, ρ, ζ₁ > 0` and `η c > σ_1 ζ₁` (which then implies
-- `η c > σ_0 ζ₁`), then `x̂_1 < x̂_0` if and only if `Δ < (ζ₀ / ζ₁) η c`.
theorem restPoint_one_lt_restPoint_zero_iff (hσ : 0 < P.σ) (hρ : 0 < P.ρ) (hζ₁ : 0 < P.ζ₁)
    (hB : stigmaWeight P 1 * P.ζ₁ < P.η * P.c) :
    restPoint P 1 < restPoint P 0 ↔ gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) := by
  rw [stigmaWeight_one] at hB
  have hD1 : 0 < P.η * P.c - (1 + P.ρ) * P.σ * P.ζ₁ := sub_pos.2 hB
  have hD0 : 0 < P.η * P.c - P.σ * P.ζ₁ := by nlinarith [mul_pos (mul_pos hρ hσ) hζ₁]
  have hρσ : 0 < P.ρ * P.σ := mul_pos hρ hσ
  rw [restPoint, restPoint, stigmaWeight_zero, stigmaWeight_one, div_lt_div_iff₀ hD1 hD0,
    div_mul_eq_mul_div, lt_div_iff₀ hζ₁]
  have key : (gain P - (1 + P.ρ) * P.σ * P.ζ₀) * (P.η * P.c - P.σ * P.ζ₁) -
      (gain P - P.σ * P.ζ₀) * (P.η * P.c - (1 + P.ρ) * P.σ * P.ζ₁) =
      P.ρ * P.σ * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) := by ring
  constructor
  · intro h
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hρσ.le (sub_nonneg.2 hge)]
  · intro h
    nlinarith [mul_pos hρσ (sub_pos.2 h)]

-- If `ζ₀ > ζ₁ > 0`, `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then `Δ < (ζ₀ / ζ₁) η c`.
theorem gain_lt_of_mem_Ioo (hζ₁ : 0 < P.ζ₁) (hζ : P.ζ₁ < P.ζ₀)
    (hB : stigmaWeight P ι * P.ζ₁ < P.η * P.c) (hx : restPoint P ι ∈ Ioo 0 1) :
    gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) := by
  obtain ⟨-, h2⟩ := (restPoint_mem_Ioo_iff_of_lt P ι hB).1 hx
  rw [div_mul_eq_mul_div, lt_div_iff₀ hζ₁]
  nlinarith [mul_pos (sub_pos.2 hζ) (sub_pos.2 hB), mul_lt_mul_of_pos_right h2 hζ₁]

/-! ### Comparative statics -/

-- The derivatives of `x̂_ι` in each parameter, the others fixed. Those in `u_out`, `u_home` and
-- `ζ₀` hold for all parameters (with `x / 0 = 0`); those in `η`, `c`, `ζ₁` and `σ` need
-- `η c ≠ σ_ι ζ₁`, and the one in `ρ`, for `ι = 1`, needs `η c ≠ σ_1 ζ₁`.
theorem hasDerivAt_restPoint_uOut :
    HasDerivAt (fun v => restPoint { P with uOut := v } ι)
      (1 / (P.η * P.c - stigmaWeight P ι * P.ζ₁)) P.uOut :=
  (((hasDerivAt_id' P.uOut).sub_const P.uHome).sub_const
    (stigmaWeight P ι * P.ζ₀)).div_const (P.η * P.c - stigmaWeight P ι * P.ζ₁)

theorem hasDerivAt_restPoint_uHome :
    HasDerivAt (fun v => restPoint { P with uHome := v } ι)
      (-1 / (P.η * P.c - stigmaWeight P ι * P.ζ₁)) P.uHome :=
  (((hasDerivAt_id' P.uHome).const_sub P.uOut).sub_const
    (stigmaWeight P ι * P.ζ₀)).div_const (P.η * P.c - stigmaWeight P ι * P.ζ₁)

theorem hasDerivAt_restPoint_ζ₀ :
    HasDerivAt (fun v => restPoint { P with ζ₀ := v } ι)
      (-stigmaWeight P ι / (P.η * P.c - stigmaWeight P ι * P.ζ₁)) P.ζ₀ := by
  change HasDerivAt (fun v => (gain P - stigmaWeight P ι * v) /
    (P.η * P.c - stigmaWeight P ι * P.ζ₁)) _ P.ζ₀
  convert (((hasDerivAt_id' P.ζ₀).const_mul (stigmaWeight P ι)).const_sub
    (gain P)).div_const (P.η * P.c - stigmaWeight P ι * P.ζ₁) using 1
  ring

theorem hasDerivAt_restPoint_η (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    HasDerivAt (fun v => restPoint { P with η := v } ι)
      (-(P.c * (gain P - stigmaWeight P ι * P.ζ₀)) /
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) ^ 2) P.η := by
  change HasDerivAt (fun v => (gain P - stigmaWeight P ι * P.ζ₀) /
    (v * P.c - stigmaWeight P ι * P.ζ₁)) _ P.η
  convert (hasDerivAt_const P.η (gain P - stigmaWeight P ι * P.ζ₀)).fun_div
    (((hasDerivAt_id' P.η).mul_const P.c).sub_const (stigmaWeight P ι * P.ζ₁)) hB using 1
  ring

theorem hasDerivAt_restPoint_c (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    HasDerivAt (fun v => restPoint { P with c := v } ι)
      (-(P.η * (gain P - stigmaWeight P ι * P.ζ₀)) /
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) ^ 2) P.c := by
  change HasDerivAt (fun v => (gain P - stigmaWeight P ι * P.ζ₀) /
    (P.η * v - stigmaWeight P ι * P.ζ₁)) _ P.c
  convert (hasDerivAt_const P.c (gain P - stigmaWeight P ι * P.ζ₀)).fun_div
    (((hasDerivAt_id' P.c).const_mul P.η).sub_const (stigmaWeight P ι * P.ζ₁)) hB using 1
  ring

theorem hasDerivAt_restPoint_ζ₁ (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    HasDerivAt (fun v => restPoint { P with ζ₁ := v } ι)
      (stigmaWeight P ι * (gain P - stigmaWeight P ι * P.ζ₀) /
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) ^ 2) P.ζ₁ := by
  change HasDerivAt (fun v => (gain P - stigmaWeight P ι * P.ζ₀) /
    (P.η * P.c - stigmaWeight P ι * v)) _ P.ζ₁
  convert (hasDerivAt_const P.ζ₁ (gain P - stigmaWeight P ι * P.ζ₀)).fun_div
    (((hasDerivAt_id' P.ζ₁).const_mul (stigmaWeight P ι)).const_sub (P.η * P.c)) hB using 1
  ring

theorem hasDerivAt_restPoint_σ (hB : P.η * P.c - stigmaWeight P ι * P.ζ₁ ≠ 0) :
    HasDerivAt (fun v => restPoint { P with σ := v } ι)
      ((1 + P.ρ * ((ι : ℕ) : ℝ)) * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) /
        (P.η * P.c - stigmaWeight P ι * P.ζ₁) ^ 2) P.σ := by
  have hw : stigmaWeight P ι = (1 + P.ρ * ((ι : ℕ) : ℝ)) * P.σ := rfl
  rw [hw] at hB ⊢
  change HasDerivAt (fun v => (gain P - (1 + P.ρ * ((ι : ℕ) : ℝ)) * v * P.ζ₀) /
    (P.η * P.c - (1 + P.ρ * ((ι : ℕ) : ℝ)) * v * P.ζ₁)) _ P.σ
  convert ((((hasDerivAt_id' P.σ).const_mul (1 + P.ρ * ((ι : ℕ) : ℝ))).mul_const
    P.ζ₀).const_sub (gain P)).fun_div ((((hasDerivAt_id' P.σ).const_mul
      (1 + P.ρ * ((ι : ℕ) : ℝ))).mul_const P.ζ₁).const_sub (P.η * P.c)) hB using 1
  ring

theorem hasDerivAt_restPoint_ρ (hB : P.η * P.c - stigmaWeight P 1 * P.ζ₁ ≠ 0) :
    HasDerivAt (fun v => restPoint { P with ρ := v } 1)
      (P.σ * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) /
        (P.η * P.c - stigmaWeight P 1 * P.ζ₁) ^ 2) P.ρ := by
  have hw : ∀ v : ℝ, stigmaWeight { P with ρ := v } 1 = (1 + v) * P.σ := fun v => by
    simp [stigmaWeight]
  have hfun : (fun v => restPoint { P with ρ := v } 1) =
      fun v => (gain P - (1 + v) * P.σ * P.ζ₀) / (P.η * P.c - (1 + v) * P.σ * P.ζ₁) := by
    funext v
    rw [restPoint, hw]
    rfl
  rw [hfun]
  rw [stigmaWeight_one] at hB ⊢
  convert (((((hasDerivAt_id' P.ρ).const_add 1).mul_const P.σ).mul_const
    P.ζ₀).const_sub (gain P)).fun_div (((((hasDerivAt_id' P.ρ).const_add 1).mul_const
      P.σ).mul_const P.ζ₁).const_sub (P.η * P.c)) hB using 1
  ring

-- Proof-only: if `k > 0`, `D ≠ 0` and `ζ₁ > 0`, then `k X / D ^ 2`, for `X = ζ₁ Δ - ζ₀ η c`, has
-- the sign of `X`: it is negative when `Δ < (ζ₀ / ζ₁) η c` and positive when
-- `Δ > (ζ₀ / ζ₁) η c`.
private theorem sign_cases {k D : ℝ} (hk : 0 < k) (hD : D ≠ 0) (hζ₁ : 0 < P.ζ₁) :
    SignType.sign (k * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) / D ^ 2) =
        SignType.sign (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) ∧
      (gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) →
        k * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) / D ^ 2 < 0) ∧
      (P.ζ₀ / P.ζ₁ * (P.η * P.c) < gain P →
        0 < k * (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) / D ^ 2) := by
  have hD2 : 0 < D ^ 2 := lt_of_le_of_ne (sq_nonneg D) (Ne.symm (pow_ne_zero 2 hD))
  refine ⟨by rw [mul_div_right_comm, sign_mul, sign_pos (div_pos hk hD2), one_mul],
    fun h => ?_, fun h => ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hζ₁] at h
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith)) hD2
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hζ₁] at h
    exact div_pos (mul_pos hk (by linarith)) hD2

-- The comparative statics: if `η, c, σ, ρ, ζ₁ > 0`, `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then
-- `x̂_ι` has a positive derivative in `u_out` and `ζ₁`, a negative one in `u_home`, `η`, `c` and
-- `ζ₀`, and derivatives in `σ` and, for `ι = 1`, in `ρ` with the sign of `ζ₁ Δ - ζ₀ η c`.
theorem comparative_statics (hη : 0 < P.η) (hc : 0 < P.c) (hσ : 0 < P.σ) (hρ : 0 < P.ρ)
    (hζ₁ : 0 < P.ζ₁) (hB : stigmaWeight P ι * P.ζ₁ < P.η * P.c)
    (hx : restPoint P ι ∈ Ioo 0 1) :
    (∃ d, HasDerivAt (fun v => restPoint { P with uOut := v } ι) d P.uOut ∧ 0 < d) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with ζ₁ := v } ι) d P.ζ₁ ∧ 0 < d) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with uHome := v } ι) d P.uHome ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with η := v } ι) d P.η ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with c := v } ι) d P.c ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with ζ₀ := v } ι) d P.ζ₀ ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun v => restPoint { P with σ := v } ι) d P.σ ∧
      SignType.sign d = SignType.sign (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) ∧
      (gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) → d < 0) ∧
      (P.ζ₀ / P.ζ₁ * (P.η * P.c) < gain P → 0 < d)) ∧
    (ι = 1 → ∃ d, HasDerivAt (fun v => restPoint { P with ρ := v } 1) d P.ρ ∧
      SignType.sign d = SignType.sign (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) ∧
      (gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) → d < 0) ∧
      (P.ζ₀ / P.ζ₁ * (P.η * P.c) < gain P → 0 < d)) := by
  have hD : 0 < P.η * P.c - stigmaWeight P ι * P.ζ₁ := sub_pos.2 hB
  have hD2 : 0 < (P.η * P.c - stigmaWeight P ι * P.ζ₁) ^ 2 := pow_pos hD 2
  have hN : 0 < gain P - stigmaWeight P ι * P.ζ₀ :=
    sub_pos.2 ((restPoint_mem_Ioo_iff_of_lt P ι hB).1 hx).1
  have hk : 0 < 1 + P.ρ * ((ι : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((ι : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hσι : 0 < stigmaWeight P ι := mul_pos hk hσ
  refine ⟨⟨_, hasDerivAt_restPoint_uOut P ι, one_div_pos.2 hD⟩,
    ⟨_, hasDerivAt_restPoint_ζ₁ P ι hD.ne', div_pos (mul_pos hσι hN) hD2⟩,
    ⟨_, hasDerivAt_restPoint_uHome P ι, div_neg_of_neg_of_pos (by norm_num) hD⟩,
    ⟨_, hasDerivAt_restPoint_η P ι hD.ne',
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc hN)) hD2⟩,
    ⟨_, hasDerivAt_restPoint_c P ι hD.ne',
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hη hN)) hD2⟩,
    ⟨_, hasDerivAt_restPoint_ζ₀ P ι, div_neg_of_neg_of_pos (neg_neg_of_pos hσι) hD⟩,
    ⟨_, hasDerivAt_restPoint_σ P ι hD.ne', sign_cases P hk hD.ne' hζ₁⟩, ?_⟩
  rintro rfl
  exact ⟨_, hasDerivAt_restPoint_ρ P hD.ne', sign_cases P hσ hD.ne' hζ₁⟩

-- The source's form of the effect of the declaration and of the comparative statics in `σ` and
-- `ρ`: if `ζ₀ > ζ₁ > 0`, then `Δ < (ζ₀ / ζ₁) η c` whenever `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`. If
-- moreover `σ, ρ > 0`, then `x̂_1 < x̂_0` when this holds for both `ι = 0` and `ι = 1`, and the
-- derivative of `x̂_ι` in `σ`, and for `ι = 1` in `ρ`, is negative when it holds for `ι`.
theorem effects_of_ζ₁_lt_ζ₀ (hζ₁ : 0 < P.ζ₁) (hζ : P.ζ₁ < P.ζ₀) :
    (∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c → restPoint P ι ∈ Ioo 0 1 →
      gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c)) ∧
    (0 < P.σ → 0 < P.ρ →
      ((∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c ∧ restPoint P ι ∈ Ioo 0 1) →
        restPoint P 1 < restPoint P 0) ∧
      ∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c → restPoint P ι ∈ Ioo 0 1 →
        (∃ d, HasDerivAt (fun v => restPoint { P with σ := v } ι) d P.σ ∧ d < 0) ∧
        (ι = 1 → ∃ d, HasDerivAt (fun v => restPoint { P with ρ := v } 1) d P.ρ ∧ d < 0)) := by
  refine ⟨fun ι hB hx => gain_lt_of_mem_Ioo P ι hζ₁ hζ hB hx, fun hσ hρ => ⟨fun h => ?_, ?_⟩⟩
  · exact (restPoint_one_lt_restPoint_zero_iff P hσ hρ hζ₁ (h 1).1).2
      (gain_lt_of_mem_Ioo P 1 hζ₁ hζ (h 1).1 (h 1).2)
  · intro ι hB hx
    have hD : 0 < P.η * P.c - stigmaWeight P ι * P.ζ₁ := sub_pos.2 hB
    have hg := gain_lt_of_mem_Ioo P ι hζ₁ hζ hB hx
    have hk : 0 < 1 + P.ρ * ((ι : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((ι : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine ⟨⟨_, hasDerivAt_restPoint_σ P ι hD.ne', (sign_cases P hk hD.ne' hζ₁).2.1 hg⟩, ?_⟩
    rintro rfl
    exact ⟨_, hasDerivAt_restPoint_ρ P hD.ne', (sign_cases P hσ hD.ne' hζ₁).2.1 hg⟩

/-! ### The page -/

/-- **Replicator dynamics of self-restraint under infection risk and stigma.** For parameters
`P` (`Params`) and `ι ∈ {0, 1}` (no declared state of emergency, or one), write
`Δ = u_out - u_home`, `σ_ι = (1 + ρ ι) σ`, `π_G(x) = u_out - η x c - σ_ι (ζ₀ - ζ₁ x)`,
`π_S = u_home` and `x̂_ι = (Δ - σ_ι ζ₀) / (η c - σ_ι ζ₁)` (`restPoint`). The share `x` going out
evolves by `ẋ = field P ι x`, the going-out coordinate of the replicator field (`replicatorField`)
at the population state `(x, 1 - x)` of the game in which going out earns `π_G(1)` against going
out and `π_G(0)` against staying home, and staying home earns `u_home` against both; a forward
solution (`IsSolution`) solves it at every time `t ≥ 0`. Stability is relative to the shares in
`[0, 1]`: a rest point `a` is asymptotically stable when it is Lyapunov stable for the forward
solutions starting in `[0, 1]` (`IsLyapunovStable`) and, for some `δ > 0`, attracts every
forward solution starting in `[0, 1] ∩ (a - δ, a + δ)` (`IsGloballyAttracting`); it is unstable
when it is not Lyapunov stable for the forward solutions starting in `[0, 1]`. For all real
parameters:

1. `field P ι x = x (1 - x) (π_G(x) - π_S) = x (1 - x) (Δ - η c x - σ_ι (ζ₀ - ζ₁ x))` for every
   real `x`.
2. Every `x₀ ∈ [0, 1]` is the initial value of a forward solution, and every forward solution
   starting in `[0, 1]` stays in `[0, 1]`.
3. If `η c ≠ σ_ι ζ₁`, the zeros of the field are exactly `0`, `1` and `x̂_ι`. If
   `η c = σ_ι ζ₁`, they are `0` and `1`, and every real `x` if moreover `Δ = σ_ι ζ₀`.
4. If `η c > σ_ι ζ₁`, then `x̂_ι ∈ (0, 1)` if and only if
   `σ_ι ζ₀ < Δ < η c + σ_ι (ζ₀ - ζ₁)`, and then `x̂_ι` is asymptotically stable while `0` and
   `1` are unstable.
5. If `η c < σ_ι ζ₁`, then `x̂_ι ∈ (0, 1)` if and only if
   `η c + σ_ι (ζ₀ - ζ₁) < Δ < σ_ι ζ₀`, and then `x̂_ι` is unstable while `0` and `1` are
   asymptotically stable.
6. Effect of the declaration: if `σ, ρ, ζ₁ > 0` and, for both `ι = 0` and `ι = 1`,
   `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then `x̂_1 < x̂_0` if and only if `Δ < (ζ₀ / ζ₁) η c`.
7. Comparative statics: if `η, c, σ, ρ, ζ₁ > 0`, `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, then
   `x̂_ι`, as a function of one parameter with the others fixed, has a derivative at the given
   value of that parameter: a positive one in `u_out` and in `ζ₁`, and a negative one in
   `u_home`, `η`, `c` and `ζ₀`. Its derivative in `σ`, and for `ι = 1` its derivative in `ρ`,
   has the sign of `ζ₁ Δ - ζ₀ η c`: it is negative when `Δ < (ζ₀ / ζ₁) η c` and positive when
   `Δ > (ζ₀ / ζ₁) η c`.
8. Under the source's assumption `ζ₀ > ζ₁ > 0`: `Δ < (ζ₀ / ζ₁) η c` whenever `η c > σ_ι ζ₁` and
   `x̂_ι ∈ (0, 1)`. If moreover `σ, ρ > 0`, then the declaration lowers the share, `x̂_1 < x̂_0`,
   whenever `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)` for both `ι = 0` and `ι = 1`; and whenever
   `η c > σ_ι ζ₁` and `x̂_ι ∈ (0, 1)`, the derivative of `x̂_ι` in `σ`, and for `ι = 1` its
   derivative in `ρ`, is negative.

Source: K. Kurita and S. Managi, "COVID-19 and stigma: evolution of self-restraint behavior",
Dynamic Games and Applications 12 (2022) 168–182. The payoffs and the replicator equation are its
Eqs. (1)–(6) and (10), and the rest points `0`, `x̂_ι` and `1` are Eqs. (7)–(8) and (11)–(14).
Item 4 is Lemmas 1–2 (Eqs. (9) and (15)), which as printed omit the hypothesis `η c > σ_ι ζ₁` that
their proofs in Appendix A.1 and A.3 use, and Propositions 1–2 (conditions (C.1) and (C.2)), proved
by linearization in Appendix A.2 and A.4 (Appendix A.1 and A.3 prove the lemmas algebraically). The
derivative of the field is given at `0` by Eqs. (20) and (27), at `x̂_ι` by Eqs. (21) and (28), and
at `1` by Eqs. (22) and (29); item 5 uses them, and the conditions for `0` and `1` to be
asymptotically stable that Appendix A.2 states for `ι = 0` and Appendix A.4 for `ι = 1`, where the
condition at `1` is misprinted as `Δ > (1 + ρ) η c + σ (ζ₀ - ζ₁)` (Eq. (29) gives
`Δ > η c + (1 + ρ) σ (ζ₀ - ζ₁)`). Item 6 is Proposition 3 (condition (C.3)), which states only that
`Δ < (ζ₀ / ζ₁) η c` implies `x̂_1 < x̂_0`, with Appendix A.5. The derivatives of item 7 are
Eqs. (32)–(47) of Appendix A.6, and Proposition 4 states their signs, those in `σ` and `ρ` as
negative. Item 8 gives that sign and the conclusion of Proposition 3 under the source's assumptions
`ζ₁ > 0` and `s(1) = ζ₀ - ζ₁ > 0` (after its Eq. (4)), together with `σ, ρ > 0`. Standard; not
stated in the cited source: the
payoff matrix of the game, whose entries are the payoffs at the pure states, and the notions of
forward solution and of stability. Not stated in the cited source either: item 2, the case
`η c = σ_ι ζ₁` of item 3, the interior condition and the instability of `x̂_ι` in item 5, the sign
of the derivatives in `σ` and `ρ` in terms of `ζ₁ Δ - ζ₀ η c`, and the inequality
`Δ < (ζ₀ / ζ₁) η c` of item 8, which follows in the regime `η c > σ_ι ζ₁` from the upper bounds
of Lemmas 1–2 (for `ι = 0` and `ι = 1`) and from `ζ₀ > ζ₁`. -/
theorem replicator_dynamics_of_self_restraint (P : Params) :
    (∀ ι x, field P ι x = x * (1 - x) * (payoffOut P ι x - P.uHome) ∧
      field P ι x =
        x * (1 - x) * (gain P - P.η * P.c * x - stigmaWeight P ι * (P.ζ₀ - P.ζ₁ * x))) ∧
    (∀ ι, ∀ x₀ ∈ Icc (0 : ℝ) 1, ∃ p : ℝ → ℝ, p 0 = x₀ ∧ IsSolution P ι p) ∧
    (∀ ι (p : ℝ → ℝ), IsSolution P ι p → p 0 ∈ Icc (0 : ℝ) 1 →
      ∀ t, 0 ≤ t → p t ∈ Icc (0 : ℝ) 1) ∧
    (∀ ι, P.η * P.c ≠ stigmaWeight P ι * P.ζ₁ →
      ∀ x, field P ι x = 0 ↔ x = 0 ∨ x = 1 ∨ x = restPoint P ι) ∧
    (∀ ι, P.η * P.c = stigmaWeight P ι * P.ζ₁ →
      ∀ x, field P ι x = 0 ↔ x = 0 ∨ x = 1 ∨ gain P = stigmaWeight P ι * P.ζ₀) ∧
    (∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c →
      (restPoint P ι ∈ Ioo 0 1 ↔ stigmaWeight P ι * P.ζ₀ < gain P ∧
        gain P < P.η * P.c + stigmaWeight P ι * (P.ζ₀ - P.ζ₁)) ∧
      (restPoint P ι ∈ Ioo 0 1 →
        (IsLyapunovStable (IsSolution P ι) (restPoint P ι) (Icc 0 1) ∧
          ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) (restPoint P ι)
            (Icc 0 1 ∩ Metric.ball (restPoint P ι) δ)) ∧
        ¬ IsLyapunovStable (IsSolution P ι) 0 (Icc 0 1) ∧
        ¬ IsLyapunovStable (IsSolution P ι) 1 (Icc 0 1))) ∧
    (∀ ι, P.η * P.c < stigmaWeight P ι * P.ζ₁ →
      (restPoint P ι ∈ Ioo 0 1 ↔ P.η * P.c + stigmaWeight P ι * (P.ζ₀ - P.ζ₁) < gain P ∧
        gain P < stigmaWeight P ι * P.ζ₀) ∧
      (restPoint P ι ∈ Ioo 0 1 →
        ¬ IsLyapunovStable (IsSolution P ι) (restPoint P ι) (Icc 0 1) ∧
        (IsLyapunovStable (IsSolution P ι) 0 (Icc 0 1) ∧
          ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) 0 (Icc 0 1 ∩ Metric.ball 0 δ)) ∧
        (IsLyapunovStable (IsSolution P ι) 1 (Icc 0 1) ∧
          ∃ δ > 0, IsGloballyAttracting (IsSolution P ι) 1 (Icc 0 1 ∩ Metric.ball 1 δ)))) ∧
    (0 < P.σ → 0 < P.ρ → 0 < P.ζ₁ →
      (∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c ∧ restPoint P ι ∈ Ioo 0 1) →
      (restPoint P 1 < restPoint P 0 ↔ gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c))) ∧
    (0 < P.η → 0 < P.c → 0 < P.σ → 0 < P.ρ → 0 < P.ζ₁ → ∀ ι,
      stigmaWeight P ι * P.ζ₁ < P.η * P.c → restPoint P ι ∈ Ioo 0 1 →
      (∃ d, HasDerivAt (fun v => restPoint { P with uOut := v } ι) d P.uOut ∧ 0 < d) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with ζ₁ := v } ι) d P.ζ₁ ∧ 0 < d) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with uHome := v } ι) d P.uHome ∧ d < 0) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with η := v } ι) d P.η ∧ d < 0) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with c := v } ι) d P.c ∧ d < 0) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with ζ₀ := v } ι) d P.ζ₀ ∧ d < 0) ∧
      (∃ d, HasDerivAt (fun v => restPoint { P with σ := v } ι) d P.σ ∧
        SignType.sign d = SignType.sign (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) ∧
        (gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) → d < 0) ∧
        (P.ζ₀ / P.ζ₁ * (P.η * P.c) < gain P → 0 < d)) ∧
      (ι = 1 → ∃ d, HasDerivAt (fun v => restPoint { P with ρ := v } 1) d P.ρ ∧
        SignType.sign d = SignType.sign (P.ζ₁ * gain P - P.ζ₀ * (P.η * P.c)) ∧
        (gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) → d < 0) ∧
        (P.ζ₀ / P.ζ₁ * (P.η * P.c) < gain P → 0 < d))) ∧
    (0 < P.ζ₁ → P.ζ₁ < P.ζ₀ →
      (∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c → restPoint P ι ∈ Ioo 0 1 →
        gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c)) ∧
      (0 < P.σ → 0 < P.ρ →
        ((∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c ∧ restPoint P ι ∈ Ioo 0 1) →
          restPoint P 1 < restPoint P 0) ∧
        ∀ ι, stigmaWeight P ι * P.ζ₁ < P.η * P.c → restPoint P ι ∈ Ioo 0 1 →
          (∃ d, HasDerivAt (fun v => restPoint { P with σ := v } ι) d P.σ ∧ d < 0) ∧
          (ι = 1 → ∃ d, HasDerivAt (fun v => restPoint { P with ρ := v } 1) d P.ρ ∧ d < 0))) :=
  ⟨fun ι x => ⟨field_eq P ι x, by rw [field_eq]; simp only [payoffOut, gain]; ring⟩,
    fun ι _ hx₀ => exists_isSolution P ι hx₀, fun _ _ hp hp0 _ ht => hp.mem_Icc hp0 ht,
    fun ι hB => field_eq_zero_iff P ι hB, fun ι hB => field_eq_zero_iff_of_eq P ι hB,
    fun ι hB => ⟨restPoint_mem_Ioo_iff_of_lt P ι hB, stability_of_lt P ι hB⟩,
    fun ι hB => ⟨restPoint_mem_Ioo_iff_of_gt P ι hB, stability_of_gt P ι hB⟩,
    fun hσ hρ hζ₁ h => restPoint_one_lt_restPoint_zero_iff P hσ hρ hζ₁ (h 1).1,
    fun hη hc hσ hρ hζ₁ ι hB hx => comparative_statics P ι hη hc hσ hρ hζ₁ hB hx,
    fun hζ₁ hζ => effects_of_ζ₁_lt_ζ₀ P hζ₁ hζ⟩

end Domains.Biology.Epidemiology.SelfRestraintReplicator
