/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infection concentrates at the highest-risk points of the diffusive SIS model

On `(0, L)` with homogeneous Neumann boundary conditions, the mass-action SIS
reaction-diffusion system `S_t - dS S_xx = -β S I + γ I`,
`I_t - dI I_xx = β S I - γ I` has positive constants `dS, dI` and positive
Hölder continuous `β, γ` on `[0, L]`. The total population
`N = ∫₀ᴸ (S + I)` is conserved. An endemic equilibrium is a positive solution
of the steady-state system with `∫₀ᴸ (S + I) = N`. Write `k = γ / β` for the
risk function, `k_min` for its minimum on `[0, L]` and `Θ_k` for the set of
points of `[0, L]` where `k = k_min`.

`endemic_concentration_at_highest_risk` proves that if `k` is non-constant and
`k_min < N / L`, then as `dI → 0` the susceptibles of every family of endemic
equilibria satisfy `S → k_min` uniformly on `[0, L]`. The infection mass
`N - L k_min` concentrates on `Θ_k`. When `Θ_k = {x₀}`, `I` converges weakly
to a Dirac mass at `x₀` and locally uniformly to `0` away from `x₀`. When
`Θ_k = [ρ₁, ρ₂]` with `0 < ρ₁ < ρ₂ < L`, `I` converges uniformly to `0`
outside `(ρ₁, ρ₂)` and uniformly on `[ρ₁, ρ₂]` to the unique positive solution
of a Dirichlet logistic problem.

The proof first uses a maximum principle for `I` to bound `S` below by `k_min`,
and a comparison with a quartic bump to bound it above. It then shows that the
mass and a weighted gap integral converge, which gives the Dirac limit and the
decay away from `Θ_k`. In the plateau case, Arzelà–Ascoli along subsequences
gives a limit profile. A Wronskian comparison orders the profiles by the
constant `â`, and the shared mass then forces any two profiles to agree, so the
whole family converges.

Source: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, "Novel spatial profiles of
some diffusive SIS epidemic models", J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4, Theorem 2.1.
-/

@[expose] public section

namespace WantedExt.Biology.DiffusiveSISConcentrationWanted

open MeasureTheory Filter Topology
open scoped NNReal

/-- The risk function `k = γ / β` of Peng–Wang–Zhang–Zhou (2023). -/
noncomputable def riskFun (β γ : ℝ → ℝ) : ℝ → ℝ := fun x => γ x / β x

/-- The minimum risk value `k_min = inf {k(x) : x ∈ [0, L]}`, the infimum of the risk function
`k = γ / β` over `[0, L]`. -/
noncomputable def riskMin (β γ : ℝ → ℝ) (L : ℝ) : ℝ :=
  sInf (riskFun β γ '' Set.Icc 0 L)

/-- The set `Θ_k` of highest-risk points: the `x ∈ [0, L]` where the risk
function attains its minimum. -/
def highestRiskSet (β γ : ℝ → ℝ) (L : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 L ∧ riskFun β γ x = riskMin β γ L}

/-- An endemic equilibrium (EE) of the diffusive SIS model with conserved
population: `S, I` are `C²` and strictly positive on `[0, L]`, satisfy
homogeneous Neumann boundary conditions (one-sided derivatives `0` at both
endpoints), solve the steady-state system `dS S_xx = β S I - γ I`,
`dI I_xx = γ I - β S I` on `(0, L)`, and have total mass
`∫₀ᴸ (S + I) = N`. -/
def IsEndemicEquilibrium (L dS dI N : ℝ) (β γ S I : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 S (Set.Icc 0 L) ∧
  ContDiffOn ℝ 2 I (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < S x) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < I x) ∧
  HasDerivWithinAt S 0 (Set.Icc 0 L) 0 ∧
  HasDerivWithinAt S 0 (Set.Icc 0 L) L ∧
  HasDerivWithinAt I 0 (Set.Icc 0 L) 0 ∧
  HasDerivWithinAt I 0 (Set.Icc 0 L) L ∧
  (∀ x ∈ Set.Ioo 0 L,
    dS * deriv (deriv S) x = β x * S x * I x - γ x * I x ∧
    dI * deriv (deriv I) x = γ x * I x - β x * S x * I x) ∧
  (∫ x in (0 : ℝ)..L, (S x + I x)) = N

/-- The Dirichlet logistic limit profile on `[ρ₁, ρ₂]`: `Î` is `C²`, strictly
positive inside, vanishes at both endpoints, solves
`-Î_xx = (β / dS) (â - Î) Î` on `(ρ₁, ρ₂)` for a constant `â > 0`, and has
total mass `∫ Î = mass`. -/
def IsLimitProfile (β : ℝ → ℝ) (dS ρ₁ ρ₂ â : ℝ) (Î : ℝ → ℝ) (mass : ℝ) : Prop :=
  0 < â ∧
  ContDiffOn ℝ 2 Î (Set.Icc ρ₁ ρ₂) ∧
  (∀ x ∈ Set.Ioo ρ₁ ρ₂, 0 < Î x) ∧
  Î ρ₁ = 0 ∧ Î ρ₂ = 0 ∧
  (∀ x ∈ Set.Ioo ρ₁ ρ₂,
    -(deriv (deriv Î) x) = β x / dS * (â - Î x) * Î x) ∧
  (∫ x in ρ₁..ρ₂, Î x) = mass

section Helpers

open Set

private lemma risk_min_attained {L : ℝ} {β γ : ℝ → ℝ} (hL : 0 < L)
    (hβpos : ∀ x ∈ Icc 0 L, 0 < β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L)) :
    ∃ x ∈ Icc 0 L, riskFun β γ x = riskMin β γ L ∧
      ∀ y ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ y := by
  have hk : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL.le) hk
  have hleast : IsLeast (riskFun β γ '' Icc 0 L) (riskFun β γ x) := by
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    intro z hz
    obtain ⟨y, hy, hzy⟩ := hz
    rw [← hzy]
    exact hmin hy
  have heq : riskMin β γ L = riskFun β γ x := hleast.csInf_eq
  exact ⟨x, hx, heq.symm, fun y hy => heq.trans_le (hmin hy)⟩

private lemma eqOn_Icc_of_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (heq : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  have hclosed : IsClosed {x : Icc a b | f x = g x} :=
    isClosed_eq hf.domRestrict hg.domRestrict
  intro x hx
  have hpre : IsClosed (Icc a b ∩ {x | f x = g x}) := by
    have himage : ((↑) : Icc a b → ℝ) '' {x : Icc a b | f x = g x} =
        Icc a b ∩ {x | f x = g x} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
      · rintro ⟨hy, he⟩
        exact ⟨⟨y, hy⟩, he, rfl⟩
    rw [← himage]
    exact isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed
  have hs : Ioo a b ⊆ Icc a b ∩ {x | f x = g x} :=
    fun _ hy => ⟨Ioo_subset_Icc_self hy, heq hy⟩
  have hsub := closure_minimal hs hpre
  rw [closure_Ioo hab.ne] at hsub
  exact (hsub hx).2

private lemma hasDerivWithinAt_Icc_of_contDiffOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (derivWithin f (Icc a b) x) (Icc a b) x :=
  fun x hx => (hf.differentiableOn (by decide) x hx).hasDerivWithinAt

private lemma second_deriv_Icc {a b : ℝ} {f q : ℝ → ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (heq : EqOn (deriv (deriv f)) q (Ioo a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (derivWithin f (Icc a b)) (q x) (Icc a b) x := by
  have hu := uniqueDiffOn_Icc hab
  have hd := hf.derivWithin hu (m := 1) (by decide)
  have hsecond : EqOn (derivWithin (derivWithin f (Icc a b)) (Icc a b)) q (Icc a b) := by
    apply eqOn_Icc_of_Ioo hab (hd.continuousOn_derivWithin hu le_rfl) hq
    intro x hx
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    have hlocal : derivWithin f (Icc a b) =ᶠ[𝓝 x] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    exact hlocal.deriv_eq.trans (heq hx)
  intro x hx
  rw [← hsecond hx]
  exact (hd.differentiableOn (by decide) x hx).hasDerivWithinAt

private lemma sub_eq_mul_of_mvt {a b x y : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    ∃ z ∈ Ioo x y, f y - f x = g z * (y - x) := by
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun t ht => (hd t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => (hd t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩).hasDerivAt
      (Icc_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2)))
  exact ⟨z, hz, ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp heq).symm⟩

private lemma stationary_max_second_nonpos {a b x : ℝ} {f g q : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (q x) (Icc a b) x)
    (hq : ContinuousOn q (Icc a b)) (hx : x ∈ Icc a b)
    (hmax : IsMaxOn f (Icc a b) x) (hz : g x = 0) : q x ≤ 0 := by
  by_contra! hpos
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp (hq x hx) (q x) hpos
  have hqp (t : ℝ) (ht : t ∈ Icc a b) (htd : |t - x| < δ) : 0 < q t := by
    have h := hnear ht (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at h
    linarith
  rcases lt_or_ge x b with hxb | hbx
  · let y := x + min (δ / 2) ((b - x) / 2)
    have hxy : x < y := lt_add_of_pos_right _ (lt_min (by positivity) (by positivity))
    have hy : y ∈ Icc a b := ⟨hx.1.trans hxy.le, by
      have := min_le_right (δ / 2) ((b - x) / 2)
      dsimp [y]
      linarith⟩
    obtain ⟨z, hzm, he⟩ := sub_eq_mul_of_mvt hf hx hy hxy
    have hzc : z ∈ Icc a b := ⟨hx.1.trans hzm.1.le, hzm.2.le.trans hy.2⟩
    obtain ⟨t, htm, ht⟩ := sub_eq_mul_of_mvt hg hx hzc hzm.1
    have hqpos : 0 < q t := hqp t ⟨hx.1.trans htm.1.le, htm.2.le.trans hzc.2⟩ (by
      rw [abs_of_pos (sub_pos.mpr htm.1)]
      have := min_le_left (δ / 2) ((b - x) / 2)
      dsimp [y] at hzm
      linarith [htm.2, hzm.2])
    have hgz : 0 < g z := by
      rw [hz, sub_zero] at ht
      rw [ht]
      exact mul_pos hqpos (sub_pos.mpr hzm.1)
    have := (show f y ≤ f x from hmax hy)
    linarith [mul_pos hgz (sub_pos.mpr hxy)]
  · have hax : a < x := hab.trans_le hbx
    let y := x - min (δ / 2) ((x - a) / 2)
    have hyx : y < x := sub_lt_self _ (lt_min (by positivity) (by positivity))
    have hy : y ∈ Icc a b := ⟨by
      have := min_le_right (δ / 2) ((x - a) / 2)
      dsimp [y]
      linarith, hyx.le.trans hx.2⟩
    obtain ⟨z, hzm, he⟩ := sub_eq_mul_of_mvt hf hy hx hyx
    have hzc : z ∈ Icc a b := ⟨hy.1.trans hzm.1.le, hzm.2.le.trans hx.2⟩
    obtain ⟨t, htm, ht⟩ := sub_eq_mul_of_mvt hg hzc hx hzm.2
    have hqpos : 0 < q t := hqp t ⟨hzc.1.trans htm.1.le, htm.2.le.trans hx.2⟩ (by
      rw [abs_of_neg (sub_neg.mpr htm.2)]
      have := min_le_left (δ / 2) ((x - a) / 2)
      dsimp [y] at hzm
      linarith [htm.1, hzm.1])
    have hgz : g z < 0 := by
      rw [hz] at ht
      linarith [mul_pos hqpos (sub_pos.mpr hzm.2)]
    have := (show f y ≤ f x from hmax hy)
    linarith [mul_neg_of_neg_of_pos hgz (sub_pos.mpr hyx)]

private lemma conserved_flux {L dS dI N : ℝ} {β γ S I : ℝ → ℝ}
    (hL : 0 < L) (he : IsEndemicEquilibrium L dS dI N β γ S I) :
    ∀ x ∈ Icc 0 L, dS * S x + dI * I x = dS * S 0 + dI * I 0 := by
  rcases he with ⟨hS, hI, -, -, hS0, -, hI0, -, hode, -⟩
  let f : ℝ → ℝ := fun x => dS * S x + dI * I x
  let g : ℝ → ℝ := derivWithin f (Icc 0 L)
  have hf : ContDiffOn ℝ 2 f (Icc 0 L) :=
    (contDiffOn_const.mul hS).add (contDiffOn_const.mul hI)
  have hg : ∀ x ∈ Icc 0 L, HasDerivWithinAt g 0 (Icc 0 L) x := by
    apply second_deriv_Icc hL hf continuousOn_const
    intro x hx
    have hs : deriv f =ᶠ[𝓝 x] fun t => dS * deriv S t + dI * deriv I t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have hst := (hasDerivWithinAt_Icc_of_contDiffOn hS t
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hit := (hasDerivWithinAt_Icc_of_contDiffOn hI t
        (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact ((hst.const_mul dS).add (hit.const_mul dI)).deriv.trans
        (by rw [← hst.deriv, ← hit.deriv])
    have hS' := (hS.derivWithin (uniqueDiffOn_Icc hL) (m := 1) (by decide))
    have hI' := (hI.derivWithin (uniqueDiffOn_Icc hL) (m := 1) (by decide))
    have hi : (Icc 0 L : Set ℝ) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hSd : DifferentiableAt ℝ (deriv S) x :=
      (hS'.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).differentiableAt hi
        |>.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm)
    have hId : DifferentiableAt ℝ (deriv I) x :=
      (hI'.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).differentiableAt hi
        |>.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact (derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)).symm)
    have hderiv : HasDerivAt (fun t => dS * deriv S t + dI * deriv I t)
        (dS * deriv (deriv S) x + dI * deriv (deriv I) x) x :=
      (hSd.hasDerivAt.const_mul dS).add (hId.hasDerivAt.const_mul dI)
    rw [hs.deriv_eq, hderiv.deriv, (hode x hx).1, (hode x hx).2]
    ring
  have hz : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hg0 : g 0 = 0 := by
    have h : HasDerivWithinAt f (dS * 0 + dI * 0) (Icc 0 L) 0 :=
      (hS0.const_mul dS).add (hI0.const_mul dI)
    simpa only [g, mul_zero, add_zero] using h.derivWithin (uniqueDiffOn_Icc hL 0 hz)
  have hgz (x : ℝ) (hx : x ∈ Icc 0 L) : g x = 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact hg0
    obtain ⟨_, _, heq⟩ := sub_eq_mul_of_mvt hg hz hx hpos
    linarith
  intro x hx
  change f x = f 0
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · rfl
  obtain ⟨c, hc, heq⟩ :=
    sub_eq_mul_of_mvt (hasDerivWithinAt_Icc_of_contDiffOn hf) hz hx hpos
  change f x - f 0 = g c * (x - 0) at heq
  rw [hgz c ⟨hc.1.le, hc.2.le.trans hx.2⟩, zero_mul] at heq
  exact sub_eq_zero.mp heq

private lemma infected_second_deriv {L dS e N : ℝ} {β γ S I : ℝ → ℝ}
    (hL : 0 < L) (he₀ : 0 < e) (hβpos : ∀ x ∈ Icc 0 L, 0 < β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (he : IsEndemicEquilibrium L dS e N β γ S I) :
    ∀ x ∈ Icc 0 L,
      HasDerivWithinAt (derivWithin I (Icc 0 L))
        (β x / e * (riskFun β γ x - S x) * I x) (Icc 0 L) x := by
  have hk : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  apply second_deriv_Icc hL he.2.1
    (((hβ.div_const e).mul (hk.sub he.1.continuousOn)).mul he.2.1.continuousOn)
  intro x hx
  have hβx := hβpos x (Ioo_subset_Icc_self hx)
  have heq := (he.2.2.2.2.2.2.2.2.1 x hx).2
  change deriv (deriv I) x = β x / e * (γ x / β x - S x) * I x
  field_simp [he₀.ne', hβx.ne']
  linarith

private lemma infected_mass_le {L dS e N : ℝ} {β γ S I : ℝ → ℝ} (hL : 0 < L)
    (he : IsEndemicEquilibrium L dS e N β γ S I) :
    (∫ x in (0 : ℝ)..L, I x) ≤ N := by
  rcases he with ⟨hS, hI, hSp, -, -, -, -, -, -, hm⟩
  rw [intervalIntegral.integral_add (hS.continuousOn.intervalIntegrable_of_Icc hL.le)
    (hI.continuousOn.intervalIntegrable_of_Icc hL.le)] at hm
  linarith [intervalIntegral.integral_nonneg (μ := volume) hL.le (fun x hx => (hSp x hx).le)]

private lemma susceptible_lower {L dS e N : ℝ} {β γ S I : ℝ → ℝ} (hL : 0 < L)
    (hdS : 0 < dS) (he₀ : 0 < e) (hβpos : ∀ x ∈ Icc 0 L, 0 < β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (he : IsEndemicEquilibrium L dS e N β γ S I)
    (hk : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x) :
    ∀ x ∈ Icc 0 L, riskMin β γ L ≤ S x := by
  obtain ⟨m, hm, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hL.le) he.2.1.continuousOn
  let g := derivWithin I (Icc 0 L)
  let q := fun x => β x / e * (riskFun β γ x - S x) * I x
  have hjet := infected_second_deriv hL he₀ hβpos hβ hγ he
  have hfirst := hasDerivWithinAt_Icc_of_contDiffOn he.2.1
  have hgm : g m = 0 := by
    rcases eq_or_lt_of_le hm.1 with h | hleft
    · subst m
      exact he.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL _ hm)
    rcases lt_or_eq_of_le hm.2 with hright | h
    · exact (hmax.isLocalMax (Icc_mem_nhds hleft hright)).hasDerivAt_eq_zero
        ((hfirst m hm).hasDerivAt (Icc_mem_nhds hleft hright))
    · subst m
      exact he.2.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL _ hm)
  have hkcont : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  have hq : ContinuousOn q (Icc 0 L) :=
    ((hβ.div_const e).mul (hkcont.sub he.1.continuousOn)).mul he.2.1.continuousOn
  have hqm := stationary_max_second_nonpos hL hfirst hjet hq hm hmax hgm
  have hSm : riskFun β γ m ≤ S m := by
    by_contra! h
    exact (not_lt_of_ge hqm) (mul_pos (mul_pos (div_pos (hβpos m hm) he₀) (sub_pos.mpr h))
      (he.2.2.2.1 m hm))
  intro x hx
  have hflux := (conserved_flux hL he x hx).trans (conserved_flux hL he m hm).symm
  have hSle : S m ≤ S x := by
    have hmle : I x ≤ I m := hmax hx
    nlinarith [mul_nonneg he₀.le (sub_nonneg.mpr hmle)]
  exact (hk m hm).trans (hSm.trans hSle)

private lemma integral_mono_subinterval {L a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (hf : ContinuousOn f (Icc 0 L))
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in (0 : ℝ)..L, f x := by
  apply intervalIntegral.integral_mono_interval ha hab hb _
    (hf.intervalIntegrable_of_Icc (ha.trans (hab.trans hb)))
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x hx => hn x (Ioc_subset_Icc_self hx))

private lemma quartic_comparison {L dS e N B c r K : ℝ} {β γ S I : ℝ → ℝ} (hL : 0 < L)
    (hdS : 0 < dS) (he₀ : 0 < e) (hB : 0 < B) (hr : 0 < r) (ha : 0 ≤ c - r)
    (hb : c + r ≤ L) (hβlow : ∀ x ∈ Icc 0 L, B ≤ β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (he : IsEndemicEquilibrium L dS e N β γ S I)
    (hk : ∀ x ∈ Icc (c - r) (c + r), riskFun β γ x ≤ K) :
    ∃ D > 0, D = N * r ^ 4 / (∫ x in (c - r)..(c + r), (r ^ 2 - (x - c) ^ 2) ^ 2) +
      dS * (4 / r ^ 2) / B ∧ dS * S 0 + e * I 0 ≤ dS * K + e * D := by
  let a := c - r
  let b := c + r
  have hab : a < b := by dsimp [a, b]; linarith
  have hcc : c ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha hb
  let t : ℝ → ℝ := fun x => (r ^ 2 - (x - c) ^ 2) ^ 2
  let t' : ℝ → ℝ := fun x => -4 * (x - c) * (r ^ 2 - (x - c) ^ 2)
  let t'' : ℝ → ℝ := fun x => 12 * (x - c) ^ 2 - 4 * r ^ 2
  let rate := 4 / r ^ 2
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have htc : Continuous t := by dsimp [t]; fun_prop
  have ht''c : Continuous t'' := by dsimp [t'']; fun_prop
  have htd (x : ℝ) : HasDerivAt t (t' x) x := by
    dsimp [t, t']
    convert ((((hasDerivAt_id x).sub_const c).pow 2).const_sub (r ^ 2)).pow 2 using 1
    · funext y
      rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
  have ht'd (x : ℝ) : HasDerivAt t' (t'' x) x := by
    dsimp [t', t'']
    have hx := (hasDerivAt_id x).sub_const c
    convert (hx.const_mul (-4)).mul ((hx.pow 2).const_sub (r ^ 2)) using 1
    · funext y
      rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
  have htpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < t x := by
    have hl : 0 < r - (x - c) := by dsimp [b] at hx; linarith [hx.2]
    have hu : 0 < r + (x - c) := by dsimp [a] at hx; linarith [hx.1]
    have h := mul_pos hl hu
    have : 0 < r ^ 2 - (x - c) ^ 2 := by nlinarith
    exact sq_pos_of_pos this
  have htupper (x : ℝ) (hx : x ∈ Icc a b) : t x ≤ r ^ 4 := by
    have hl : 0 ≤ r - (x - c) := by dsimp [b] at hx; linarith [hx.2]
    have hu : 0 ≤ r + (x - c) := by dsimp [a] at hx; linarith [hx.1]
    have hs : 0 ≤ r ^ 2 - (x - c) ^ 2 := by nlinarith [mul_nonneg hl hu]
    dsimp [t]
    nlinarith [mul_nonneg hs (sq_nonneg (x - c)), sq_nonneg ((x - c) ^ 2)]
  have htsecond (x : ℝ) : -rate * t x ≤ t'' x := by
    have h : 0 ≤ (r ^ 2) * (x - c) ^ 2 + (x - c) ^ 4 := by positivity
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).1
    dsimp [rate, t, t'']
    have heq : (-(4 / r ^ 2) * (r ^ 2 - (x - c) ^ 2) ^ 2) * r ^ 2 =
        -4 * (r ^ 2 - (x - c) ^ 2) ^ 2 := by
      field_simp
    rw [heq]
    nlinarith
  have hta : t a = 0 := by dsimp [t, a]; ring
  have htb : t b = 0 := by dsimp [t, b]; ring
  rcases he with ⟨hS, hI, hSp, hIp, hS0, hSL, hI0, hIL, hode, hm⟩
  have he : IsEndemicEquilibrium L dS e N β γ S I :=
    ⟨hS, hI, hSp, hIp, hS0, hSL, hI0, hIL, hode, hm⟩
  have hIc := hI.continuousOn.mono hsub
  obtain ⟨m, hm, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
      (htc.continuousOn.div hIc fun x hx => (hIp x (hsub hx)).ne')
  have hratio : 0 < t m / I m :=
    lt_of_lt_of_le (div_pos (htpos c ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩)
      (hIp c (hsub hcc))) (hmax hcc)
  have hmint : m ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · rintro rfl
      simp [hta] at hratio
    · rintro rfl
      simp [htb] at hratio
  let u := I m / t m
  have hu : 0 < u := div_pos (hIp m (hsub hm)) (htpos m hmint)
  have hcmp (x : ℝ) (hx : x ∈ Icc a b) : u * t x ≤ I x := by
    have h : t x / I x ≤ t m / I m := hmax hx
    rw [div_le_div_iff₀ (hIp x (hsub hx)) (hIp m (hsub hm))] at h
    dsimp [u]
    rw [div_mul_eq_mul_div, div_le_iff₀ (htpos m hmint)]
    simpa only [mul_comm] using h
  have hum : u * t m = I m := div_mul_cancel₀ _ (htpos m hmint).ne'
  let f : ℝ → ℝ := fun x => u * t x - I x
  let g : ℝ → ℝ := fun x => u * t' x - derivWithin I (Icc 0 L) x
  let q := fun x => β x / e * (riskFun β γ x - S x) * I x
  have hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := fun x hx =>
    ((htd x).const_mul u).hasDerivWithinAt.sub
      ((hasDerivWithinAt_Icc_of_contDiffOn hI x (hsub hx)).mono hsub)
  have hβpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < β x := hB.trans_le (hβlow x hx)
  have hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (u * t'' x - q x) (Icc a b) x := fun x hx =>
    ((ht'd x).const_mul u).hasDerivWithinAt.sub
      ((infected_second_deriv hL he₀ hβpos hβ hγ he x (hsub hx)).mono hsub)
  have hkc : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  have hqc : ContinuousOn q (Icc 0 L) :=
    ((hβ.div_const e).mul (hkc.sub hS.continuousOn)).mul hI.continuousOn
  have hfm : IsMaxOn f (Icc a b) m := fun x hx => by
    change u * t x - I x ≤ u * t m - I m
    rw [hum, sub_self]
    exact sub_nonpos.mpr (hcmp x hx)
  have hgm : g m = 0 := (hfm.isLocalMax (Icc_mem_nhds hmint.1 hmint.2)).hasDerivAt_eq_zero
    ((hf m hm).hasDerivAt (Icc_mem_nhds hmint.1 hmint.2))
  have hqm := stationary_max_second_nonpos hab hf hg
    ((continuousOn_const.mul ht''c.continuousOn).sub (hqc.mono hsub)) hm hfm hgm
  have hineq : -rate * I m ≤ q m := calc
    -rate * I m = u * (-rate * t m) := by rw [← hum]; ring
    _ ≤ u * t'' m := mul_le_mul_of_nonneg_left (htsecond m) hu.le
    _ ≤ q m := sub_nonpos.mp hqm
  have hSm : S m ≤ K + e * rate / B := by
    have h1 : -rate ≤ β m / e * (riskFun β γ m - S m) :=
      (mul_le_mul_iff_left₀ (hIp m (hsub hm))).mp hineq
    have h2 : S m ≤ riskFun β γ m + e * rate / β m := by
      apply (mul_le_mul_iff_left₀ (hβpos m (hsub hm))).mp
      rw [add_mul, div_mul_cancel₀ _ (hβpos m (hsub hm)).ne']
      have h3 := mul_le_mul_of_nonneg_right h1 he₀.le
      rw [mul_assoc _ _ e, mul_comm (riskFun β γ m - S m) e, ← mul_assoc,
        div_mul_cancel₀ _ he₀.ne'] at h3
      nlinarith
    exact h2.trans (add_le_add (hk m hm)
      (div_le_div_of_nonneg_left (mul_nonneg he₀.le hrate.le) hB (hβlow m (hsub hm))))
  have htint : 0 < ∫ x in a..b, t x :=
    intervalIntegral.integral_pos hab htc.continuousOn (fun x _ => sq_nonneg (r ^ 2 - (x - c) ^ 2))
      ⟨c, hcc, htpos c ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩⟩
  have huN : u ≤ N / (∫ x in a..b, t x) := by
    apply (le_div_iff₀ htint).2
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul htc).intervalIntegrable _ _)
      (hIc.intervalIntegrable_of_Icc hab.le) hcmp).trans
      ((integral_mono_subinterval ha hab.le hb hI.continuousOn
        (fun x hx => (hIp x hx).le)).trans (infected_mass_le hL he))
  have hIm : I m ≤ N * r ^ 4 / (∫ x in a..b, t x) := calc
    I m = u * t m := hum.symm
    _ ≤ u * r ^ 4 := mul_le_mul_of_nonneg_left (htupper m hm) hu.le
    _ ≤ N / (∫ x in a..b, t x) * r ^ 4 := mul_le_mul_of_nonneg_right huN (by positivity)
    _ = _ := by ring
  have hN : 0 < N := by
    have := (le_div_iff₀ htint).1 huN
    exact (mul_pos hu htint).trans_le this
  refine ⟨N * r ^ 4 / (∫ x in a..b, t x) + dS * rate / B, by positivity, rfl, ?_⟩
  rw [← conserved_flux hL he m (hsub hm)]
  calc
    _ ≤ dS * (K + e * rate / B) + e * (N * r ^ 4 / (∫ x in a..b, t x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hSm hdS.le) (mul_le_mul_of_nonneg_left hIm he₀.le)
    _ = _ := by ring

private lemma exists_interval_near_min {L x k₀ ε : ℝ} {k : ℝ → ℝ}
    (hL : 0 < L) (hx : x ∈ Icc 0 L) (hk : ContinuousOn k (Icc 0 L))
    (hmin : k x = k₀) (hε : 0 < ε) :
    ∃ c r : ℝ, 0 < r ∧ 0 ≤ c - r ∧ c + r ≤ L ∧
      ∀ y ∈ Icc (c - r) (c + r), k y ≤ k₀ + ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hk x hx) ε hε
  have hx' : x ∈ closure (Ioo 0 L) := by rwa [closure_Ioo hL.ne]
  obtain ⟨c, hc, hcx⟩ := Metric.mem_closure_iff.mp hx' (δ / 2) (by positivity)
  have hcx' : |c - x| < δ / 2 := by rwa [dist_comm, Real.dist_eq] at hcx
  let r := min (δ / 2) (min c (L - c))
  have hr : 0 < r := lt_min (by positivity) (lt_min hc.1 (sub_pos.mpr hc.2))
  have hrδ : r ≤ δ / 2 := min_le_left _ _
  have hr₀ : r ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have hrL : r ≤ L - c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, r, hr, by linarith, by linarith, fun y hy => ?_⟩
  have hyc : |y - c| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hyx : dist y x < δ := by
    rw [Real.dist_eq]
    calc
      |y - x| = |(y - c) + (c - x)| := by congr 1; ring
      _ ≤ |y - c| + |c - x| := abs_add_le _ _
      _ < δ := by linarith
  have h := hclose (Icc_subset_Icc (by linarith) (by linarith) hy) hyx
  rw [Real.dist_eq, hmin, abs_lt] at h
  linarith

private lemma eventual_lt_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < δ := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)]
    with e he hlt
  exact ⟨he, hlt⟩

private lemma susceptible_uniform {L dS N B : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (hB : 0 < B) (hβlow : ∀ x ∈ Icc 0 L, B ≤ β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e)) :
    TendstoUniformlyOn S (fun _ => riskMin β γ L) (𝓝[>] (0 : ℝ)) (Icc 0 L) := by
  have hβpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < β x := hB.trans_le (hβlow x hx)
  obtain ⟨x, hx, hmin, hk⟩ := risk_min_attained hL hβpos hβ hγ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hkcont : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun y hy => (hβpos y hy).ne'
  obtain ⟨c, r, hr, ha, hb, hc⟩ :=
    exists_interval_near_min hL hx hkcont hmin (show 0 < ε / 2 by positivity)
  let D := N * r ^ 4 / (∫ x in (c - r)..(c + r), (r ^ 2 - (x - c) ^ 2) ^ 2) +
    dS * (4 / r ^ 2) / B
  have hδ : 0 < dS * ε / 2 / (|D| + 1) := by positivity
  filter_upwards [hEE, eventual_lt_of_pos hδ] with e he hsmall y hy
  obtain ⟨he₀, heδ⟩ := hsmall
  obtain ⟨_, _, rfl, hflux⟩ :=
    quartic_comparison hL hdS he₀ hB hr ha hb hβlow hβ hγ he hc
  have hlow := susceptible_lower hL hdS he₀ hβpos hβ hγ he hk y hy
  have hI : 0 < I e y := he.2.2.2.1 y hy
  have heq := conserved_flux hL he y hy
  have heD : e * D < dS * ε / 2 := by
    have hbnd := (lt_div_iff₀ (show 0 < |D| + 1 by positivity)).mp heδ
    exact (mul_le_mul_of_nonneg_left (show D ≤ |D| + 1 by linarith [le_abs_self D])
      he₀.le).trans_lt hbnd
  have hupper : S e y < riskMin β γ L + ε := by
    change dS * S e 0 + e * I e 0 ≤ dS * (riskMin β γ L + ε / 2) + e * D at hflux
    apply (mul_lt_mul_iff_right₀ hdS).mp
    nlinarith [mul_pos he₀ hI]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlow)]
  linarith

private lemma integral_tendsto_of_uniform {ι : Type*} {p : Filter ι} {a b : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ᶠ i in p, ContinuousOn (f i) (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : TendstoUniformlyOn f g p (Icc a b)) :
    Tendsto (fun i => ∫ x in a..b, f i x) p (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp h _ hδ] with i hfi hui
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hfi.intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab), ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (b - a + 1)) ?_).trans_lt
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc
      _ < ε / (b - a + 1) * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ _ (by linarith)
  · intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [dist_comm (g x) (f i x), dist_eq_norm] using
      (hui x (Ioc_subset_Icc_self hx)).le

private lemma infected_mass_tendsto {L dS N : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e))
    (hS : TendstoUniformlyOn S (fun _ => riskMin β γ L) (𝓝[>] (0 : ℝ)) (Icc 0 L)) :
    Tendsto (fun e => ∫ x in (0 : ℝ)..L, I e x) (𝓝[>] (0 : ℝ))
      (𝓝 (N - L * riskMin β γ L)) := by
  have h := integral_tendsto_of_uniform hL.le (hEE.mono fun _ he => he.1.continuousOn)
    continuousOn_const hS
  have h' : Tendsto (fun e => N - ∫ x in (0 : ℝ)..L, S e x) (𝓝[>] (0 : ℝ))
      (𝓝 (N - L * riskMin β γ L)) := by
    simpa using tendsto_const_nhds.sub h
  apply h'.congr' (hEE.mono fun e he => ?_)
  rcases he with ⟨hSc, hIc, -, -, -, -, -, -, -, hm⟩
  rw [intervalIntegral.integral_add (hSc.continuousOn.intervalIntegrable_of_Icc hL.le)
    (hIc.continuousOn.intervalIntegrable_of_Icc hL.le)] at hm
  linarith

private lemma weighted_gap_tendsto {L dS N B : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hN : 0 < N) (hB : 0 < B) (hβlow : ∀ x ∈ Icc 0 L, B ≤ β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hk : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e))
    (hS : TendstoUniformlyOn S (fun _ => riskMin β γ L) (𝓝[>] (0 : ℝ)) (Icc 0 L)) :
    Tendsto (fun e => ∫ x in (0 : ℝ)..L, (riskFun β γ x - riskMin β γ L) * I e x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hβpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < β x := hB.trans_le (hβlow x hx)
  have hkc : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  obtain ⟨m, hm, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hL.le) hβ
  let M := β m
  have hMpos : 0 < M := hβpos m hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := B * ε / (2 * M * N)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hEE, self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hS δ hδ]
    with e he (he₀ : 0 < e) hel
  let q := fun x => β x / e * (riskFun β γ x - S e x) * I e x
  have hq : ContinuousOn q (Icc 0 L) :=
    ((hβ.div_const e).mul (hkc.sub he.1.continuousOn)).mul he.2.1.continuousOn
  have hq0 : (∫ x in (0 : ℝ)..L, q x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le
      (he.2.1.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by decide))
      (fun x hx => (infected_second_deriv hL he₀ hβpos hβ hγ he x
        (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (hq.intervalIntegrable_of_Icc hL.le)]
    rw [he.2.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL L ⟨hL.le, le_rfl⟩),
      he.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩), sub_self]
  let w := fun x => (riskFun β γ x - riskMin β γ L) * I e x
  have hw : ContinuousOn w (Icc 0 L) :=
    (hkc.sub continuousOn_const).mul he.2.1.continuousOn
  have hwn (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ w x :=
    mul_nonneg (sub_nonneg.mpr (hk x hx)) (he.2.2.2.1 x hx).le
  have hupper : B * (∫ x in (0 : ℝ)..L, w x) ≤ M * δ * N := by
    calc
      _ = ∫ x in (0 : ℝ)..L, B * w x := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ x in (0 : ℝ)..L, e * q x + M * δ * I e x := by
        refine intervalIntegral.integral_mono_on hL.le
          ((hw.const_mul B).intervalIntegrable_of_Icc hL.le)
          ((hq.const_mul e).add (he.2.1.continuousOn.const_mul (M * δ))
            |>.intervalIntegrable_of_Icc hL.le) ?_
        intro x hx
        have hSx : S e x - riskMin β γ L ≤ δ := by
          have hh := hel x hx
          rw [Real.dist_eq, abs_lt] at hh
          linarith
        have hh : β x * (S e x - riskMin β γ L) ≤ M * δ :=
          (mul_le_mul_of_nonneg_left hSx (hβpos x hx).le).trans
            (mul_le_mul_of_nonneg_right (hM hx) hδ.le)
        calc
          B * w x ≤ β x * w x := mul_le_mul_of_nonneg_right (hβlow x hx) (hwn x hx)
          _ = e * q x + (β x * (S e x - riskMin β γ L)) * I e x := by
            dsimp [w, q]
            rw [div_eq_mul_inv]
            field_simp
            ring
          _ ≤ e * q x + M * δ * I e x :=
            add_le_add_right (mul_le_mul_of_nonneg_right hh (he.2.2.2.1 x hx).le) _
      _ = M * δ * (∫ x in (0 : ℝ)..L, I e x) := by
        rw [intervalIntegral.integral_add ((hq.const_mul e).intervalIntegrable_of_Icc hL.le)
          ((he.2.1.continuousOn.const_mul (M * δ)).intervalIntegrable_of_Icc hL.le),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hq0,
          mul_zero, zero_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (infected_mass_le hL he) (mul_nonneg hMpos.le hδ.le)
  change dist (∫ x in (0 : ℝ)..L, w x) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hL.le hwn)]
  apply (mul_lt_mul_iff_right₀ hB).mp
  refine hupper.trans_lt ?_
  have heq : M * δ * N = B * ε / 2 := by dsimp [δ]; field_simp
  rw [heq]
  nlinarith

private lemma singleton_test_bound {L x₀ k₀ ε : ℝ} {k ζ : ℝ → ℝ}
    (hL : 0 < L) (hx₀ : x₀ ∈ Icc 0 L) (hε : 0 < ε)
    (hfar : ∃ y ∈ Icc 0 L, y ≠ x₀)
    (hk : ContinuousOn k (Icc 0 L)) (hζ : ContinuousOn ζ (Icc 0 L))
    (hmin : ∀ x ∈ Icc 0 L, k₀ ≤ k x)
    (hstrict : ∀ x ∈ Icc 0 L, x ≠ x₀ → k₀ < k x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 L, |ζ x - ζ x₀| ≤ ε + C * (k x - k₀) := by
  obtain ⟨w, hw, hw₀⟩ := hfar
  obtain ⟨r, hr, hclose⟩ := Metric.continuousWithinAt_iff.mp (hζ x₀ hx₀) ε hε
  let δ := min r (dist w x₀)
  have hδ : 0 < δ := lt_min hr (dist_pos.mpr hw₀)
  let K := Icc 0 L ∩ {x | δ ≤ dist x x₀}
  have hnonempty : K.Nonempty :=
    ⟨w, hw, show δ ≤ dist w x₀ from min_le_right r (dist w x₀)⟩
  have hKs : K ⊆ Icc 0 L := inter_subset_left
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hnear (x : ℝ) (hx : x ∈ Icc 0 L) (hxd : dist x x₀ < δ) : |ζ x - ζ x₀| ≤ ε :=
    le_of_lt (by simpa only [Real.dist_eq] using hclose hx (hxd.trans_le (min_le_left _ _)))
  obtain ⟨m, hm, hmmin⟩ := hK.exists_isMinOn hnonempty (hk.mono hKs)
  have hmd : m ≠ x₀ := by
    intro he
    have h : δ ≤ dist m x₀ := hm.2
    rw [he, dist_self] at h
    linarith
  have hmp := hstrict m (hKs hm) hmd
  have hζc : ContinuousOn (fun x => |ζ x - ζ x₀|) (Icc 0 L) :=
    (hζ.sub continuousOn_const).abs
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hL.le) hζc
  let C := |ζ y - ζ x₀| / (k m - k₀)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x hx => ?_⟩
  rcases lt_or_ge (dist x x₀) δ with hxd | hxd
  · exact (hnear x hx hxd).trans (le_add_of_nonneg_right
      (mul_nonneg hC (sub_nonneg.mpr (hmin x hx))))
  · have hkm : k m ≤ k x := hmmin (show x ∈ K from ⟨hx, hxd⟩)
    have hbound : |ζ y - ζ x₀| ≤ C * (k x - k₀) := calc
      _ = C * (k m - k₀) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hmp.ne')).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hkm _) hC
    linarith [show |ζ x - ζ x₀| ≤ |ζ y - ζ x₀| from hymax hx]

private lemma singleton_weak {L dS N x₀ : ℝ} {β γ ζ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hN : 0 < N) (hx₀ : x₀ ∈ Icc 0 L)
    (hfar : ∃ y ∈ Icc 0 L, y ≠ x₀)
    (hk : ContinuousOn (riskFun β γ) (Icc 0 L)) (hζ : ContinuousOn ζ (Icc 0 L))
    (hmin : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x)
    (hstrict : ∀ x ∈ Icc 0 L, x ≠ x₀ → riskMin β γ L < riskFun β γ x)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e))
    (hmass : Tendsto (fun e => ∫ x in (0 : ℝ)..L, I e x) (𝓝[>] (0 : ℝ))
      (𝓝 (N - L * riskMin β γ L)))
    (hgap : Tendsto (fun e => ∫ x in (0 : ℝ)..L, (riskFun β γ x - riskMin β γ L) * I e x)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun e => ∫ x in (0 : ℝ)..L, I e x * ζ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((N - L * riskMin β γ L) * ζ x₀)) := by
  let P : ℝ → ℝ → ℝ := fun e x => I e x * (ζ x - ζ x₀)
  have hP : Tendsto (fun e => ∫ x in (0 : ℝ)..L, P e x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2 * N)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨C, hC, hbound⟩ := singleton_test_bound hL hx₀ hη hfar hk hζ hmin hstrict
    have hδ : 0 < ε / (2 * (C + 1)) := by positivity
    filter_upwards [hEE, (Metric.tendsto_nhds.mp hgap) _ hδ] with e he hsmall
    let w := fun x => (riskFun β γ x - riskMin β γ L) * I e x
    have hw : ContinuousOn w (Icc 0 L) := (hk.sub continuousOn_const).mul he.2.1.continuousOn
    have hPc : ContinuousOn (P e) (Icc 0 L) :=
      he.2.1.continuousOn.mul (hζ.sub continuousOn_const)
    have hR : ContinuousOn (fun x => η * I e x + C * w x) (Icc 0 L) :=
      (he.2.1.continuousOn.const_mul η).add (hw.const_mul C)
    have hw₀ : 0 ≤ (∫ x in (0 : ℝ)..L, w x) :=
      intervalIntegral.integral_nonneg hL.le fun x hx =>
        mul_nonneg (sub_nonneg.mpr (hmin x hx)) (he.2.2.2.1 x hx).le
    have heq : η * N = ε / 2 := by dsimp [η]; field_simp
    have hsmall' : C * (∫ x in (0 : ℝ)..L, w x) < ε / 2 := by
      change dist (∫ x in (0 : ℝ)..L, w x) 0 < _ at hsmall
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hw₀] at hsmall
      have hh := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp hsmall
      nlinarith
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ ∫ x in (0 : ℝ)..L, |P e x| := intervalIntegral.abs_integral_le_integral_abs hL.le
      _ ≤ ∫ x in (0 : ℝ)..L, η * I e x + C * w x := by
        apply intervalIntegral.integral_mono_on hL.le
          (hPc.abs.intervalIntegrable_of_Icc hL.le) (hR.intervalIntegrable_of_Icc hL.le)
        intro x hx
        dsimp [P, w]
        rw [abs_mul, abs_of_pos (he.2.2.2.1 x hx)]
        calc
          _ ≤ I e x * (η + C * (riskFun β γ x - riskMin β γ L)) :=
            mul_le_mul_of_nonneg_left (hbound x hx) (he.2.2.2.1 x hx).le
          _ = _ := by ring
      _ = η * (∫ x in (0 : ℝ)..L, I e x) + C * (∫ x in (0 : ℝ)..L, w x) := by
        have hηI := (he.2.1.continuousOn.const_mul η).intervalIntegrable_of_Icc (μ := volume) hL.le
        rw [intervalIntegral.integral_add hηI ((hw.const_mul C).intervalIntegrable_of_Icc hL.le),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ < ε := by
        linarith [mul_le_mul_of_nonneg_left (infected_mass_le hL he) hη.le]
  have hlim := hP.add (hmass.mul_const (ζ x₀))
  simp only [zero_add] at hlim
  apply hlim.congr' (hEE.mono fun e he => ?_)
  have hI := he.2.1.continuousOn
  have hIζ : IntervalIntegrable (fun x => I e x * ζ x) volume 0 L :=
    (hI.mul hζ).intervalIntegrable_of_Icc hL.le
  have hIc := (hI.mul_const (ζ x₀)).intervalIntegrable_of_Icc (μ := volume) hL.le
  have heq : P e = fun x => I e x * ζ x - I e x * ζ x₀ := by
    funext x
    dsimp [P]
    ring
  change (∫ x in (0 : ℝ)..L, P e x) + (∫ x in (0 : ℝ)..L, I e x) * ζ x₀ =
    ∫ x in (0 : ℝ)..L, I e x * ζ x
  rw [show (∫ x in (0 : ℝ)..L, P e x) =
      ∫ x in (0 : ℝ)..L, I e x * ζ x - I e x * ζ x₀ by simp only [heq],
    intervalIntegral.integral_sub hIζ hIc, intervalIntegral.integral_mul_const]
  ring

private lemma derivative_monotone_on_subinterval {a b l u : ℝ} {f q : ℝ → ℝ}
    (hl : a ≤ l) (hu : u ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (q x) (Icc a b) x)
    (hq : ∀ x ∈ Icc l u, 0 ≤ q x) : MonotoneOn f (Icc l u) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  obtain ⟨z, hz, heq⟩ :=
    sub_eq_mul_of_mvt hd (Icc_subset_Icc hl hu hx) (Icc_subset_Icc hl hu hy) hlt
  have hqz := hq z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  exact sub_nonneg.mp (heq ▸ mul_nonneg hqz (sub_nonneg.mpr hxy))

private lemma infected_locally_zero {L dS N : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hβpos : ∀ x ∈ Icc 0 L, 0 < β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hmin : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e))
    (hS : TendstoUniformlyOn S (fun _ => riskMin β γ L) (𝓝[>] (0 : ℝ)) (Icc 0 L))
    (hgap : Tendsto (fun e => ∫ x in (0 : ℝ)..L, (riskFun β γ x - riskMin β γ L) * I e x)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    TendstoLocallyUniformlyOn I 0 (𝓝[>] (0 : ℝ))
      (Icc 0 L \ highestRiskSet β γ L) := by
  have hk : ContinuousOn (riskFun β γ) (Icc 0 L) :=
    hγ.div hβ fun x hx => (hβpos x hx).ne'
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  have hstrict : riskMin β γ L < riskFun β γ x := by
    apply lt_of_le_of_ne (hmin x hx.1)
    exact fun heq => hx.2 ⟨hx.1, heq.symm⟩
  let η := (riskFun β γ x - riskMin β γ L) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hk x hx.1) η hη
  let r := min (δ / 4) (L / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ / 4 := min_le_left _ _
  have hrL : r ≤ L / 4 := min_le_right _ _
  let l := max 0 (x - 2 * r)
  let u := min L (x + 2 * r)
  have hl : 0 ≤ l := le_max_left _ _
  have hu : u ≤ L := min_le_left _ _
  have hsub : Icc l u ⊆ Icc 0 L := Icc_subset_Icc hl hu
  have hkη (y : ℝ) (hy : y ∈ Icc l u) : η ≤ riskFun β γ y - riskMin β γ L := by
    have ht : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlow := (le_max_right (0 : ℝ) (x - 2 * r)).trans hy.1
      have hhigh := hy.2.trans (min_le_right L (x + 2 * r))
      constructor <;> linarith
    have h := hnear (hsub hy) ht
    rw [Real.dist_eq, abs_lt] at h
    dsimp [η] at *
    linarith
  let J := Metric.ball x r ∩ Icc 0 L
  have hJ : J ∈ 𝓝[Icc 0 L \ highestRiskSet β γ L] x :=
    Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, fun _ hy => ⟨hy.1, hy.2.1⟩⟩
  refine ⟨J, hJ, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hsmall : 0 < η * r * ε := by positivity
  filter_upwards [hEE, self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp hS η hη,
    Metric.tendsto_nhds.mp hgap _ hsmall] with e he (he₀ : 0 < e) hSε hwsmall y hy
  have hyd : |y - x| < r := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hy.1
  have hyn := abs_lt.mp hyd
  have hy' : y ∈ Icc l u := ⟨max_le hy.2.1 (by linarith [hyn.1]),
    le_min hy.2.2 (by linarith [hyn.2])⟩
  let g := derivWithin (I e) (Icc 0 L)
  let q := fun z => β z / e * (riskFun β γ z - S e z) * I e z
  have hq (z : ℝ) (hz : z ∈ Icc l u) : 0 ≤ q z := by
    have hh := hSε z (hsub hz)
    rw [Real.dist_eq, abs_lt] at hh
    exact mul_nonneg (mul_nonneg (div_nonneg (hβpos z (hsub hz)).le he₀.le)
      (by linarith [hkη z hz])) (he.2.2.2.1 z (hsub hz)).le
  have hg : MonotoneOn g (Icc l u) :=
    derivative_monotone_on_subinterval hl hu (infected_second_deriv hL he₀ hβpos hβ hγ he) hq
  have hz0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hzL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hg0 : g 0 = 0 := he.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL 0 hz0)
  have hgL : g L = 0 := he.2.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL L hzL)
  have hside : (l ≤ y - r ∧ g y ≤ 0) ∨ (y + r ≤ u ∧ 0 ≤ g y) := by
    by_cases hleft : l ≤ y - r
    · by_cases hright : y + r ≤ u
      · exact (le_total (g y) 0).imp (fun h => ⟨hleft, h⟩) (fun h => ⟨hright, h⟩)
      · have huy : u = L := min_eq_left (by
          have ht : y + r ≤ x + 2 * r := by linarith [hyn.2]
          by_contra! hh
          exact hright (by rwa [show u = x + 2 * r from min_eq_right hh.le]))
        exact Or.inl ⟨hleft, hgL ▸ hg hy' ⟨by linarith [hy'.1, hy.2.2], huy.ge⟩ hy.2.2⟩
    · have hly : l = 0 := max_eq_left (by
        have ht : x - 2 * r ≤ y - r := by linarith [hyn.1]
        by_contra! hh
        exact hleft (by rwa [show l = x - 2 * r from max_eq_right hh.le]))
      have hright : y + r ≤ u := by
        apply le_min
        · have hh : y < r := by rw [hly] at hleft; linarith [lt_of_not_ge hleft]
          linarith
        · linarith [hyn.2]
      exact Or.inr ⟨hright, hg0 ▸ hg ⟨hly.le, by linarith [hy'.2, hy.2.1]⟩ hy' hy.2.1⟩
  let w := fun z => (riskFun β γ z - riskMin β γ L) * I e z
  have hW : ContinuousOn w (Icc 0 L) := (hk.sub continuousOn_const).mul he.2.1.continuousOn
  have hw₀ (z : ℝ) (hz : z ∈ Icc 0 L) : 0 ≤ w z :=
    mul_nonneg (sub_nonneg.mpr (hmin z hz)) (he.2.2.2.1 z hz).le
  have hwlt : (∫ x in (0 : ℝ)..L, w x) < η * r * ε := by
    change dist (∫ x in (0 : ℝ)..L, w x) 0 < _ at hwsmall
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hL.le hw₀)]
      at hwsmall
    exact hwsmall
  have hIbound (a b : ℝ) (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u)
      (hdefine : b - a = r) (hmono : ∀ z ∈ Icc a b, I e y ≤ I e z) : I e y < ε := by
    have hinterval : Icc a b ⊆ Icc l u := Icc_subset_Icc ha hb
    have hcompare : η * I e y * r ≤ ∫ z in a..b, w z := by
      have h := intervalIntegral.integral_mono_on hab
        (continuous_const.intervalIntegrable (μ := volume) a b)
        ((hW.mono (hinterval.trans hsub)).intervalIntegrable_of_Icc hab)
        (f := fun _ => η * I e y) (fun z hz => by
          exact (mul_le_mul_of_nonneg_left (hmono z hz) hη.le).trans
            (mul_le_mul_of_nonneg_right (hkη z (hinterval hz))
              (he.2.2.2.1 z (hsub (hinterval hz))).le))
      simpa only [intervalIntegral.integral_const, smul_eq_mul, hdefine, mul_comm r] using h
    have hfull := integral_mono_subinterval (hl.trans ha) hab (hb.trans hu) hW hw₀
    have hprod := (hcompare.trans hfull).trans_lt hwlt
    have hh : (η * r) * I e y < (η * r) * ε := by
      rwa [show η * r * I e y = η * I e y * r by ring]
    exact lt_of_mul_lt_mul_left hh (mul_nonneg hη.le hr.le)
  have hval : I e y < ε := by
    rcases hside with ⟨hlab, hgy⟩ | ⟨hub, hgy⟩
    · apply hIbound (y - r) y hlab (by linarith) hy'.2 (by ring)
      intro z hz
      rcases eq_or_lt_of_le hz.2 with rfl | hzy
      · exact le_rfl
      have hz' : z ∈ Icc l u := Icc_subset_Icc hlab hy'.2 hz
      obtain ⟨t, ht, heq⟩ := sub_eq_mul_of_mvt
        (hasDerivWithinAt_Icc_of_contDiffOn he.2.1) (hsub hz') (hsub hy') hzy
      have ht' : t ∈ Icc l u := ⟨hz'.1.trans ht.1.le, ht.2.le.trans hy'.2⟩
      have hgt : g t ≤ 0 := (hg ht' hy' ht.2.le).trans hgy
      exact sub_nonpos.mp (heq ▸ mul_nonpos_of_nonpos_of_nonneg hgt (sub_nonneg.mpr hzy.le))
    · apply hIbound y (y + r) hy'.1 (by linarith) hub (by ring)
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hyz
      · exact le_rfl
      have hz' : z ∈ Icc l u := Icc_subset_Icc hy'.1 hub hz
      obtain ⟨t, ht, heq⟩ := sub_eq_mul_of_mvt
        (hasDerivWithinAt_Icc_of_contDiffOn he.2.1) (hsub hy') (hsub hz') hyz
      have ht' : t ∈ Icc l u := ⟨hy'.1.trans ht.1.le, ht.2.le.trans hz'.2⟩
      have hgt : 0 ≤ g t := hgy.trans (hg hy' ht' ht.1.le)
      exact sub_nonneg.mp (heq ▸ mul_nonneg hgt (sub_nonneg.mpr hyz.le))
  simpa [Real.dist_eq, abs_of_pos (he.2.2.2.1 y hy.2)] using hval

private lemma continuous_clamp {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun x => f (max a (min b x))) :=
  continuousOn_univ.mp
    (hf.comp (continuous_const.max (continuous_const.min continuous_id)).continuousOn
      (fun _ _ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩))

private lemma clamp_eq {a b x : ℝ} (hx : x ∈ Icc a b) : max a (min b x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma leOn_Icc_of_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ x ∈ Ioo a b, f x ≤ g x) : ∀ x ∈ Icc a b, f x ≤ g x := by
  have hc : IsClosed {x | f (max a (min b x)) ≤ g (max a (min b x))} :=
    isClosed_le (continuous_clamp hab.le hf) (continuous_clamp hab.le hg)
  have hsub : Ioo a b ⊆ {x | f (max a (min b x)) ≤ g (max a (min b x))} := by
    intro x hx
    change f (max a (min b x)) ≤ g (max a (min b x))
    rw [clamp_eq (Ioo_subset_Icc_self hx)]
    exact hle x hx
  have hcl := closure_minimal hsub hc
  rw [closure_Ioo hab.ne] at hcl
  intro x hx
  have h : f (max a (min b x)) ≤ g (max a (min b x)) := hcl hx
  simpa only [clamp_eq hx] using h

private lemma profile_le_of_parameter_le {a b c d dS mass : ℝ} {β p q : ℝ → ℝ}
    (hab : a < b) (hdS : 0 < dS) (hβ : ContinuousOn β (Icc a b))
    (hβpos : ∀ x ∈ Icc a b, 0 < β x) (hcd : c ≤ d)
    (hp : IsLimitProfile β dS a b c p mass) (hq : IsLimitProfile β dS a b d q mass) :
    ∀ x ∈ Icc a b, p x ≤ q x := by
  rcases hp with ⟨-, hp, hpPos, hpa, hpb, hpOde, -⟩
  rcases hq with ⟨-, hq, hqPos, hqa, hqb, hqOde, -⟩
  intro x hx
  by_contra! hpx
  let K := Icc a b ∩ {y | p y ≤ q y}
  have hclosed : IsClosed K := by
    have hK : K = Icc a b ∩
        {y | p (max a (min b y)) ≤ q (max a (min b y))} := by
      ext y
      constructor <;> intro h
      · exact ⟨h.1, by simpa only [mem_ofPred_eq, clamp_eq h.1] using h.2⟩
      · exact ⟨h.1, by simpa only [mem_ofPred_eq, clamp_eq h.1] using h.2⟩
    rw [hK]
    exact isClosed_Icc.inter (isClosed_le (continuous_clamp hab.le hp.continuousOn)
      (continuous_clamp hab.le hq.continuousOn))
  have hKa : a ∈ K := ⟨⟨le_rfl, hab.le⟩, by simp [hpa, hqa]⟩
  have hKb : b ∈ K := ⟨⟨hab.le, le_rfl⟩, by simp [hpb, hqb]⟩
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨l, hl, hlmax⟩ := (hK.inter_right isClosed_Iic).exists_isMaxOn
    ⟨a, hKa, hx.1⟩ continuous_id.continuousOn
  obtain ⟨r, hr, hrmin⟩ := (hK.inter_right isClosed_Ici).exists_isMinOn
    ⟨b, hKb, hx.2⟩ continuous_id.continuousOn
  have hlx : l < x := lt_of_le_of_ne hl.2 (fun heq => (not_le_of_gt hpx) (heq ▸ hl.1.2))
  have hxr : x < r := lt_of_le_of_ne hr.2 (fun heq => (not_le_of_gt hpx) (heq.symm ▸ hr.1.2))
  have hlr := hlx.trans hxr
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1.1.1 hr.1.1.2
  have hgap (y : ℝ) (hy : y ∈ Ioo l r) : q y < p y := by
    by_contra! h
    have hyK : y ∈ K := ⟨hsub (Ioo_subset_Icc_self hy), h⟩
    rcases le_total y x with hleft | hright
    · exact (not_le_of_gt hy.1) (hlmax ⟨hyK, hleft⟩)
    · exact (not_le_of_gt hy.2) (hrmin ⟨hyK, hright⟩)
  have hle := leOn_Icc_of_Ioo hlr (hq.continuousOn.mono hsub)
    (hp.continuousOn.mono hsub) (fun y hy => (hgap y hy).le)
  have hlmem : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have hrmem : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  have hlval : p l = q l := le_antisymm hl.1.2 (hle l hlmem)
  have hrval : p r = q r := le_antisymm hr.1.2 (hle r hrmem)
  let P := derivWithin p (Icc a b)
  let Q := derivWithin q (Icc a b)
  have hPa := hasDerivWithinAt_Icc_of_contDiffOn hp
  have hQa := hasDerivWithinAt_Icc_of_contDiffOn hq
  have hP₂ : ∀ y ∈ Icc a b,
      HasDerivWithinAt P (β y / dS * (p y - c) * p y) (Icc a b) y := by
    apply second_deriv_Icc hab hp
      (((hβ.div_const dS).mul (hp.continuousOn.sub continuousOn_const)).mul hp.continuousOn)
    intro y hy
    have h := hpOde y hy
    change deriv (deriv p) y = β y / dS * (p y - c) * p y
    linarith only [h, show β y / dS * (c - p y) * p y =
      -(β y / dS * (p y - c) * p y) by ring]
  have hQ₂ : ∀ y ∈ Icc a b,
      HasDerivWithinAt Q (β y / dS * (q y - d) * q y) (Icc a b) y := by
    apply second_deriv_Icc hab hq
      (((hβ.div_const dS).mul (hq.continuousOn.sub continuousOn_const)).mul hq.continuousOn)
    intro y hy
    have h := hqOde y hy
    change deriv (deriv q) y = β y / dS * (q y - d) * q y
    linarith only [h, show β y / dS * (d - q y) * q y =
      -(β y / dS * (q y - d) * q y) by ring]
  have hlmin : IsMinOn (fun y => p y - q y) (Icc l r) l := by
    intro y hy
    change p l - q l ≤ p y - q y
    rw [hlval, sub_self]
    exact sub_nonneg.mpr (hle y hy)
  have hrmin' : IsMinOn (fun y => p y - q y) (Icc l r) r := by
    intro y hy
    change p r - q r ≤ p y - q y
    rw [hrval, sub_self]
    exact sub_nonneg.mpr (hle y hy)
  have hdl : 0 ≤ P l - Q l := by
    have h := ((hPa l (hsub hlmem)).sub (hQa l (hsub hlmem))).mono hsub
    have ht := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc l r).segment_subset hlmem hrmem)
    have hh := hlmin.isLocalMinOn.hasFDerivWithinAt_nonneg h.hasFDerivWithinAt ht
    have hprod : 0 ≤ (r - l) * (P l - Q l) := by simpa using hh
    exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlr)
  have hdr : P r - Q r ≤ 0 := by
    have h := ((hPa r (hsub hrmem)).sub (hQa r (hsub hrmem))).mono hsub
    have ht := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc l r).segment_subset hrmem hlmem)
    have hh := hrmin'.isLocalMinOn.hasFDerivWithinAt_nonneg h.hasFDerivWithinAt ht
    have hprod : 0 ≤ (l - r) * (P r - Q r) := by simpa using hh
    exact nonpos_of_mul_nonneg_right hprod (sub_neg.mpr hlr)
  have hnonneg (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ q y := by
    rcases eq_or_lt_of_le hy.1 with h | ha
    · rw [← h, hqa]
    rcases lt_or_eq_of_le hy.2 with hb | h
    · exact (hqPos y ⟨ha, hb⟩).le
    · rw [h, hqb]
  let W := fun y => P y * q y - p y * Q y
  let H := fun y => β y / dS * p y * q y * ((p y - q y) + (d - c))
  have hW (y : ℝ) (hy : y ∈ Icc a b) : HasDerivWithinAt W (H y) (Icc a b) y := by
    have h := ((hP₂ y hy).mul (hQa y hy)).sub ((hPa y hy).mul (hQ₂ y hy))
    convert h using 1
    dsimp [H]
    ring
  have hWL : 0 ≤ W l := by
    dsimp [W]
    rw [hlval, show P l * q l - q l * Q l = (P l - Q l) * q l by ring]
    exact mul_nonneg hdl (hnonneg l (hsub hlmem))
  have hWR : W r ≤ 0 := by
    dsimp [W]
    rw [hrval, show P r * q r - q r * Q r = (P r - Q r) * q r by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hdr (hnonneg r (hsub hrmem))
  obtain ⟨y, hy, heq⟩ := sub_eq_mul_of_mvt hW (hsub hlmem) (hsub hrmem) hlr
  have hyab : y ∈ Ioo a b := ⟨hl.1.1.1.trans_lt hy.1, hy.2.trans_le hr.1.1.2⟩
  have hpos : 0 < H y :=
    mul_pos (mul_pos (mul_pos (div_pos (hβpos y (Ioo_subset_Icc_self hyab)) hdS) (hpPos y hyab))
      (hqPos y hyab)) (add_pos_of_pos_of_nonneg (sub_pos.mpr (hgap y hy)) (sub_nonneg.mpr hcd))
  linarith [mul_pos hpos (sub_pos.mpr hlr)]

private lemma profile_unique {a b c d dS mass : ℝ} {β p q : ℝ → ℝ}
    (hab : a < b) (hdS : 0 < dS) (hβ : ContinuousOn β (Icc a b))
    (hβpos : ∀ x ∈ Icc a b, 0 < β x)
    (hp : IsLimitProfile β dS a b c p mass) (hq : IsLimitProfile β dS a b d q mass) :
    EqOn p q (Icc a b) ∧ c = d := by
  have hmass : (∫ x in a..b, p x) = ∫ x in a..b, q x :=
    hp.2.2.2.2.2.2.trans hq.2.2.2.2.2.2.symm
  have heq : EqOn p q (Icc a b) := by
    intro x hx
    rcases le_total c d with hcd | hdc
    · have hle := profile_le_of_parameter_le hab hdS hβ hβpos hcd hp hq
      apply le_antisymm (hle x hx)
      by_contra! h
      have ht := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hab hp.2.1.continuousOn hq.2.1.continuousOn
        (fun y hy => hle y (Ioc_subset_Icc_self hy)) ⟨x, hx, h⟩
      linarith
    · have hle := profile_le_of_parameter_le hab hdS hβ hβpos hdc hq hp
      apply (le_antisymm (hle x hx) ?_).symm
      by_contra! h
      have ht := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hab hq.2.1.continuousOn hp.2.1.continuousOn
        (fun y hy => hle y (Ioc_subset_Icc_self hy)) ⟨x, hx, h⟩
      linarith
  refine ⟨heq, ?_⟩
  let x := (a + b) / 2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hd2 : deriv (deriv p) x = deriv (deriv q) x :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact heq (Ioo_subset_Icc_self hz)))
  have hpode := hp.2.2.2.2.2.1 x hx
  have hqode := hq.2.2.2.2.2.1 x hx
  rw [hd2, heq (Ioo_subset_Icc_self hx)] at hpode
  have he : (β x / dS * q x) * c = (β x / dS * q x) * d := by
    nlinarith only [hpode, hqode]
  exact mul_left_cancel₀ (mul_pos (div_pos (hβpos x (Ioo_subset_Icc_self hx)) hdS)
    (hq.2.2.1 x hx)).ne' he

private noncomputable def scaledFlux (dS e k₀ : ℝ) (S I : ℝ → ℝ) : ℝ :=
  (dS * S 0 + e * I 0 - dS * k₀) / e

private lemma scaled_flux_formula {L dS e N : ℝ} {β γ S I : ℝ → ℝ}
    (hL : 0 < L) (he₀ : 0 < e) (he : IsEndemicEquilibrium L dS e N β γ S I)
    (x : ℝ) (hx : x ∈ Icc 0 L) :
    e * (scaledFlux dS e (riskMin β γ L) S I - I x) =
      dS * (S x - riskMin β γ L) := by
  unfold scaledFlux
  have h := conserved_flux hL he x hx
  rw [← h]
  field_simp
  ring

private lemma plateau_bounds {L dS N a b B : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (hB : 0 < B) (hβlow : ∀ x ∈ Icc 0 L, B ≤ β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hmin : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x)
    (hflat : ∀ x ∈ Icc a b, riskFun β γ x = riskMin β γ L)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e)) :
    ∃ D H : ℝ, 0 < D ∧ 0 < H ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∀ x ∈ Icc 0 L, 0 ≤ I e x ∧ I e x ≤ scaledFlux dS e (riskMin β γ L) (S e) (I e)) ∧
      scaledFlux dS e (riskMin β γ L) (S e) (I e) ≤ D ∧
      ∀ x ∈ Icc 0 L, ‖derivWithin (I e) (Icc 0 L) x‖ ≤ H := by
  have hβpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < β x := hB.trans_le (hβlow x hx)
  obtain ⟨m, hm, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hL.le) hβ
  let M := β m
  have hMpos : 0 < M := hβpos m hm
  let c := (a + b) / 2
  let r := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hca : c - r = a := by dsimp [c, r]; ring
  have hcb : c + r = b := by dsimp [c, r]; ring
  have hflat' : ∀ x ∈ Icc (c - r) (c + r), riskFun β γ x ≤ riskMin β γ L := by
    simpa only [hca, hcb] using fun x hx => (hflat x hx).le
  let D := |N * r ^ 4 / (∫ x in (c - r)..(c + r), (r ^ 2 - (x - c) ^ 2) ^ 2) +
    dS * (4 / r ^ 2) / B| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let C := M / dS * D ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨D, C * L, hD, mul_pos hC hL, ?_⟩
  filter_upwards [hEE, self_mem_nhdsWithin] with e he (he₀ : 0 < e)
  let A := scaledFlux dS e (riskMin β γ L) (S e) (I e)
  obtain ⟨_, _, rfl, hflux⟩ := quartic_comparison hL hdS he₀ hB hr
    (by rw [hca]; exact ha.le) (by rw [hcb]; exact hb.le) hβlow hβ hγ he hflat'
  have hAD : A ≤ D := by
    apply (div_le_iff₀ he₀).2
    have h := le_abs_self
      (N * r ^ 4 / (∫ x in (c - r)..(c + r), (r ^ 2 - (x - c) ^ 2) ^ 2) +
        dS * (4 / r ^ 2) / B)
    have h' := mul_le_mul_of_nonneg_left h he₀.le
    dsimp [D]
    nlinarith
  have hIA (x : ℝ) (hx : x ∈ Icc 0 L) : 0 ≤ I e x ∧ I e x ≤ A := by
    refine ⟨(he.2.2.2.1 x hx).le, ?_⟩
    have hs := susceptible_lower hL hdS he₀ hβpos hβ hγ he hmin x hx
    have h := scaled_flux_formula hL he₀ he x hx
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (h ▸ mul_nonneg hdS.le (sub_nonneg.mpr hs)) he₀)
  refine ⟨hIA, hAD, fun x hx => ?_⟩
  let g := derivWithin (I e) (Icc 0 L)
  let q := fun y => β y / e * (riskFun β γ y - S e y) * I e y
  have hq (y : ℝ) (hy : y ∈ Icc 0 L) : -C ≤ q y := by
    have hs : S e y - riskMin β γ L ≤ e * D / dS := by
      rw [le_div_iff₀ hdS, mul_comm _ dS, ← scaled_flux_formula hL he₀ he y hy]
      exact mul_le_mul_of_nonneg_left (by linarith [(hIA y hy).1]) he₀.le
    have hk : -(e * D / dS) ≤ riskFun β γ y - S e y := by linarith [hmin y hy]
    have hi := (hIA y hy).2.trans hAD
    have hβy := (hβpos y hy).le
    have hMy : β y ≤ M := hM hy
    calc
      -C = -(M / dS * D) * D := by dsimp [C]; ring
      _ ≤ -(β y / dS * D) * D := by
        gcongr
      _ ≤ -(β y / dS * D) * I e y :=
        mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr (by positivity))
      _ = (β y / e) * (-(e * D / dS)) * I e y := by
        field_simp
      _ ≤ q y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk (div_nonneg hβy he₀.le)) (hIA y hy).1
  have hdg := infected_second_deriv hL he₀ hβpos hβ hγ he
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hg₀ : g 0 = 0 := he.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL _ h0)
  have hgL : g L = 0 := he.2.2.2.2.2.2.2.1.derivWithin (uniqueDiffOn_Icc hL _ hLmem)
  change ‖g x‖ ≤ C * L
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rcases eq_or_lt_of_le hx.1 with heq | hlt
    · rw [← heq, hg₀]
      exact neg_nonpos.mpr (mul_nonneg hC.le hL.le)
    obtain ⟨t, ht, ht'⟩ := sub_eq_mul_of_mvt hdg h0 hx hlt
    have hqC := hq t ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have h1 := mul_le_mul_of_nonneg_right hqC hx.1
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hC.le]
  · rcases lt_or_eq_of_le hx.2 with hlt | heq
    · obtain ⟨t, ht, ht'⟩ := sub_eq_mul_of_mvt hdg hx hLmem hlt
      have hqC := hq t ⟨hx.1.trans ht.1.le, ht.2.le⟩
      have h1 := mul_le_mul_of_nonneg_right hqC (sub_nonneg.mpr hx.2)
      nlinarith [mul_nonneg hC.le hx.1]
    · rw [heq, hgL]
      positivity

private lemma plateau_second_deriv {L dS e N a b : ℝ} {β γ S I : ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (he₀ : 0 < e) (hsub : Icc a b ⊆ Icc 0 L)
    (hβpos : ∀ x ∈ Icc 0 L, 0 < β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hflat : ∀ x ∈ Icc a b, riskFun β γ x = riskMin β γ L)
    (he : IsEndemicEquilibrium L dS e N β γ S I) (x : ℝ) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin I (Icc 0 L))
      (β x / dS * (I x - scaledFlux dS e (riskMin β γ L) S I) * I x) (Icc a b) x := by
  have h := (infected_second_deriv hL he₀ hβpos hβ hγ he x (hsub hx)).mono hsub
  convert h using 1
  rw [hflat x hx]
  have hf := scaled_flux_formula hL he₀ he x (hsub hx)
  field_simp
  nlinarith only [congrArg (fun y => β x * I x * y) hf]

private lemma primitive_uniform {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {u : ℕ → ℝ} {v : ℝ} (hab : a ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfg : TendstoUniformlyOn f g atTop (Icc a b)) (huv : Tendsto u atTop (𝓝 v)) :
    TendstoUniformlyOn (fun n y => u n + ∫ x in a..y, f n x)
      (fun y => v + ∫ x in a..y, g x) atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : 0 < ε / (2 * (b - a + 1)) := div_pos hε (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp huv (ε / 2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hfg _ hsmall] with n hn huni y hy
  have hs : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  have hfi := ((hf n).mono hs).intervalIntegrable_of_Icc (μ := volume) hy.1
  have hgi := (hg.mono hs).intervalIntegrable_of_Icc (μ := volume) hy.1
  have hI : dist (∫ x in a..y, g x) (∫ x in a..y, f n x) < ε / 2 := by
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hgi hfi]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε / (2 * (b - a + 1))) ?_).trans_lt ?_
    · intro x hx
      rw [uIoc_of_le hy.1] at hx
      exact (dist_eq_norm (g x) (f n x) ▸ (huni x (hs (Ioc_subset_Icc_self hx)))).le
    · rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      calc
        _ < ε / (2 * (b - a + 1)) * (b - a + 1) :=
          mul_lt_mul_of_pos_left (by linarith [hy.2]) hsmall
        _ = ε / 2 := by field_simp
  rw [dist_comm] at hn
  have htriangle : dist (v + ∫ x in a..y, g x) (u n + ∫ x in a..y, f n x) ≤
      dist v (u n) + dist (∫ x in a..y, g x) (∫ x in a..y, f n x) := by
    simp only [dist_eq_norm]
    rw [show v + (∫ x in a..y, g x) - (u n + ∫ x in a..y, f n x) =
      (v - u n) + ((∫ x in a..y, g x) - ∫ x in a..y, f n x) by ring]
    exact norm_add_le _ _
  exact htriangle.trans_lt (by linarith)

private lemma logistic_rhs_uniform {a b dS D : ℝ} {β p : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    {u : ℕ → ℝ} {v : ℝ}
    (hab : a < b) (hdS : 0 < dS) (hD : 0 < D)
    (hβ : ContinuousOn β (Icc a b)) (hβpos : ∀ x ∈ Icc a b, 0 < β x)
    (hf : ∀ n x, x ∈ Icc a b → 0 ≤ f n x ∧ f n x ≤ D)
    (hp : ∀ x ∈ Icc a b, 0 ≤ p x ∧ p x ≤ D)
    (hu : ∀ n, 0 ≤ u n ∧ u n ≤ D)
    (hfg : TendstoUniformlyOn f p atTop (Icc a b)) (huv : Tendsto u atTop (𝓝 v)) :
    TendstoUniformlyOn (fun n x => β x / dS * (f n x - u n) * f n x)
      (fun x => β x / dS * (p x - v) * p x) atTop (Icc a b) := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hβ
  let M := β m / dS
  have hM : 0 < M := div_pos (hβpos m hm) hdS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (3 * M * D + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfg δ hδ,
    Metric.tendsto_nhds.mp huv δ hδ] with n hn hu' x hx
  rw [Real.dist_eq] at hu'
  have hδ₁ : |f n x - p x| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hn x hx
  have hcoef : 0 ≤ β x / dS := (div_pos (hβpos x hx) hdS).le
  have hcoefM : β x / dS ≤ M := div_le_div_of_nonneg_right (hmax hx) hdS.le
  have hdiff : |f n x - u n| ≤ D := abs_le.mpr ⟨by linarith [(hf n x hx).1, (hu n).2],
    by linarith [(hf n x hx).2, (hu n).1]⟩
  have hprod : |(f n x - u n) * f n x - (p x - v) * p x| ≤ 3 * D * δ := by
    rw [show (f n x - u n) * f n x - (p x - v) * p x =
      (f n x - u n) * (f n x - p x) + p x * ((f n x - p x) - (u n - v)) by ring]
    have hdiff' : |(f n x - p x) - (u n - v)| ≤ 2 * δ := by
      have ht := abs_sub_le (f n x - p x) (0 : ℝ) (u n - v)
      rw [sub_zero, zero_sub, abs_neg] at ht
      exact ht.trans (by linarith)
    calc
      _ ≤ |(f n x - u n) * (f n x - p x)| + |p x * ((f n x - p x) - (u n - v))| :=
        abs_add_le _ _
      _ ≤ D * δ + D * (2 * δ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hp x hx).1]
        exact add_le_add (mul_le_mul hdiff hδ₁.le (abs_nonneg _) hD.le)
          (mul_le_mul (hp x hx).2 hdiff' (abs_nonneg _) hD.le)
      _ = _ := by ring
  rw [dist_comm, Real.dist_eq, mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ M * (3 * D * δ) := mul_le_mul hcoefM hprod (abs_nonneg _) hM.le
    _ < ε := by
      have hd := div_mul_cancel₀ ε (show (3 * M * D + 1) ≠ 0 by positivity)
      change δ * (3 * M * D + 1) = ε at hd
      nlinarith only [hd, hδ]

private lemma integral_primitive_deriv {q : ℝ → ℝ} (hq : Continuous q) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, q t) (q x) x :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

private lemma strictly_positive_of_concave {a b mass : ℝ} {p : ℝ → ℝ}
    (hab : a < b) (hmass : 0 < mass) (hp : ConcaveOn ℝ (Icc a b) p)
    (hpc : ContinuousOn p (Icc a b)) (hpa : p a = 0) (hpb : p b = 0)
    (hint : (∫ x in a..b, p x) = mass) : ∀ x ∈ Ioo a b, 0 < p x := by
  have hex : ∃ y ∈ Ioo a b, 0 < p y := by
    by_contra! hn
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (hpc.intervalIntegrable_of_Icc hab.le)
      (continuous_const.intervalIntegrable (μ := volume) a b) hn
    simp [hint, hmass.not_ge] at h
  obtain ⟨y, hy, hpy⟩ := hex
  intro x hx
  rcases le_total x y with hxy | hyx
  · let t := (x - a) / (y - a)
    have ht : 0 < t := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hy.1)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hy.1)).2 (by linarith)
    have heq : (1 - t) * a + t * y = x := by
      have hh : t * (y - a) = x - a := div_mul_cancel₀ _ (sub_ne_zero.mpr hy.1.ne')
      nlinarith only [hh]
    have h := hp.2 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) (Ioo_subset_Icc_self hy)
      (sub_nonneg.mpr ht') ht.le (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, heq, hpa, mul_zero, zero_add] at h
    exact (mul_pos ht hpy).trans_le h
  · let t := (b - x) / (b - y)
    have ht : 0 < t := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hy.2)).2 (by linarith)
    have heq : t * y + (1 - t) * b = x := by
      have hh : t * (b - y) = b - x := div_mul_cancel₀ _ (sub_ne_zero.mpr hy.2.ne')
      nlinarith only [hh]
    have h := hp.2 (Ioo_subset_Icc_self hy) (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
      ht.le (sub_nonneg.mpr ht') (show t + (1 - t) = 1 by ring)
    simp only [smul_eq_mul, heq, hpb, mul_zero, add_zero] at h
    exact (mul_pos ht hpy).trans_le h

private lemma profile_from_uniform_jets {a b dS D c slope mass : ℝ} {β p : ℝ → ℝ}
    {f g : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hab : a < b) (hdS : 0 < dS) (hD : 0 < D)
    (hmass : 0 < mass) (hβ : ContinuousOn β (Icc a b))
    (hβpos : ∀ x ∈ Icc a b, 0 < β x)
    (hf : ∀ n x, x ∈ Icc a b → HasDerivWithinAt (f n) (g n x) (Icc a b) x)
    (hg : ∀ n x, x ∈ Icc a b →
      HasDerivWithinAt (g n) (β x / dS * (f n x - u n) * f n x) (Icc a b) x)
    (hfbd : ∀ n x, x ∈ Icc a b → 0 ≤ f n x ∧ f n x ≤ u n)
    (hubd : ∀ n, u n ≤ D)
    (hlim : TendstoUniformlyOn f p atTop (Icc a b)) (hu : Tendsto u atTop (𝓝 c))
    (hsl : Tendsto (fun n => g n a) atTop (𝓝 slope))
    (hpa : p a = 0) (hpb : p b = 0) (hint : (∫ x in a..b, p x) = mass) :
    IsLimitProfile β dS a b c p mass := by
  have hfc (n : ℕ) : ContinuousOn (f n) (Icc a b) := fun x hx =>
    (hf n x hx).continuousWithinAt
  have hgc (n : ℕ) : ContinuousOn (g n) (Icc a b) := fun x hx =>
    (hg n x hx).continuousWithinAt
  have hpc : ContinuousOn p (Icc a b) := hlim.continuousOn (Frequently.of_forall hfc)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hple (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ p x ∧ p x ≤ c := by
    have ht := hlim.tendsto_at hx
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht (.of_forall fun n => (hfbd n x hx).1),
      le_of_tendsto_of_tendsto ht hu (.of_forall fun n => (hfbd n x hx).2)⟩
  have hcD : c ≤ D := le_of_tendsto_of_tendsto hu tendsto_const_nhds (.of_forall hubd)
  let Q := fun n x => β x / dS * (f n x - u n) * f n x
  let R := fun x => β x / dS * (p x - c) * p x
  have hQc (n : ℕ) : ContinuousOn (Q n) (Icc a b) :=
    ((hβ.div_const dS).mul ((hfc n).sub continuousOn_const)).mul (hfc n)
  have hRc : ContinuousOn R (Icc a b) :=
    ((hβ.div_const dS).mul (hpc.sub continuousOn_const)).mul hpc
  have hQ : TendstoUniformlyOn Q R atTop (Icc a b) :=
    logistic_rhs_uniform hab hdS hD hβ hβpos
      (fun n x hx => ⟨(hfbd n x hx).1, (hfbd n x hx).2.trans (hubd n)⟩)
      (fun x hx => ⟨(hple x hx).1, (hple x hx).2.trans hcD⟩)
      (fun n => ⟨(hfbd n a ha).1.trans (hfbd n a ha).2, hubd n⟩) hlim hu
  let R₀ := fun x => R (max a (min b x))
  have hR₀ : Continuous R₀ := continuous_clamp hab.le hRc
  let G := fun x => slope + ∫ y in a..x, R₀ y
  have hG (x : ℝ) : HasDerivAt G (R₀ x) x :=
    (integral_primitive_deriv hR₀ a x).const_add slope
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hg_lim : TendstoUniformlyOn g G atTop (Icc a b) := by
    have h₀ := primitive_uniform hab.le hQc hRc hQ hsl
    refine (h₀.congr (F' := g) ?_).congr_right ?_
    · apply Eventually.of_forall
      intro n x hx
      have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hgc n).mono hs)
        (fun y hy => (hg n y (hs (Ioo_subset_Icc_self hy))).hasDerivAt
          (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)))
        (((hQc n).mono hs).intervalIntegrable_of_Icc hx.1)
      change g n a + (∫ y in a..x, Q n y) = g n x
      linarith
    · intro x hx
      change slope + (∫ y in a..x, R y) = slope + ∫ y in a..x, R₀ y
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      intro y hy
      change R y = R (max a (min b y))
      rw [clamp_eq (Icc_subset_Icc le_rfl hx.2 hy)]
  let F := fun x => p a + ∫ y in a..x, G y
  have hF (x : ℝ) : HasDerivAt F (G x) x :=
    (integral_primitive_deriv hGc a x).const_add (p a)
  have hFlim : TendstoUniformlyOn f F atTop (Icc a b) := by
    apply (primitive_uniform hab.le hgc hGc.continuousOn hg_lim (hlim.tendsto_at ha)).congr
    apply Eventually.of_forall
    intro n x hx
    have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hfc n).mono hs)
      (fun y hy => (hf n y (hs (Ioo_subset_Icc_self hy))).hasDerivAt
        (Icc_mem_nhds hy.1 (hy.2.trans_le hx.2)))
      (((hgc n).mono hs).intervalIntegrable_of_Icc hx.1)
    change f n a + (∫ y in a..x, g n y) = f n x
    linarith
  have hFp : EqOn F p (Icc a b) := fun x hx =>
    tendsto_nhds_unique (hFlim.tendsto_at hx) (hlim.tendsto_at hx)
  have hGcd : ContDiff ℝ 1 G := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun x => (hG x).differentiableAt, by simpa only [funext fun x => (hG x).deriv] using hR₀⟩
  have hFcd : ContDiff ℝ 2 F := by
    change ContDiff ℝ (1 + 1) F
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun x => (hF x).differentiableAt, by simp,
      by simpa only [funext fun x => (hF x).deriv] using hGcd⟩
  have hconcF : ConcaveOn ℝ (Icc a b) F := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hFcd.continuous.continuousOn
      (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => (hG x).hasDerivWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    change R (max a (min b x)) ≤ 0
    rw [clamp_eq hx']
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hβpos x hx').le hdS.le)
        (sub_nonpos.mpr (hple x hx').2)) (hple x hx').1
  have hconc : ConcaveOn ℝ (Icc a b) p := hconcF.congr hFp
  have hpos := strictly_positive_of_concave hab hmass hconc hpc hpa hpb hint
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨(hpos _ hm).trans_le (hple _ (Ioo_subset_Icc_self hm)).2,
    hFcd.contDiffOn.congr (fun _ hx => (hFp hx).symm), hpos, hpa, hpb, ?_, hint⟩
  intro x hx
  have hd : deriv (deriv F) x = deriv (deriv p) x :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hFp (Ioo_subset_Icc_self hz)))
  rw [← hd, show deriv F = G from funext fun y => (hF y).deriv, (hG x).deriv]
  change -R (max a (min b x)) = _
  rw [clamp_eq (Ioo_subset_Icc_self hx)]
  dsimp [R]
  ring

private lemma plateau_limit {L dS N a b B : ℝ} {β γ : ℝ → ℝ} {S I : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (ha : 0 < a) (hab : a < b) (hb : b < L)
    (hB : 0 < B) (hβlow : ∀ x ∈ Icc 0 L, B ≤ β x)
    (hβ : ContinuousOn β (Icc 0 L)) (hγ : ContinuousOn γ (Icc 0 L))
    (hmin : ∀ x ∈ Icc 0 L, riskMin β γ L ≤ riskFun β γ x)
    (hflat : highestRiskSet β γ L = Icc a b) (hmp : 0 < N - L * riskMin β γ L)
    (hEE : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS e N β γ (S e) (I e))
    (hmass : Tendsto (fun e => ∫ x in (0 : ℝ)..L, I e x) (𝓝[>] (0 : ℝ))
      (𝓝 (N - L * riskMin β γ L)))
    (hloc : TendstoLocallyUniformlyOn I 0 (𝓝[>] (0 : ℝ))
      (Icc 0 L \ highestRiskSet β γ L)) :
    ∃ p c, IsLimitProfile β dS a b c p (N - L * riskMin β γ L) ∧
      TendstoUniformlyOn I p (𝓝[>] (0 : ℝ)) (Icc 0 L) ∧
      EqOn p 0 (Icc 0 a ∪ Icc b L) := by
  have hβpos (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < β x := hB.trans_le (hβlow x hx)
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha.le hb.le
  have hflat' (x : ℝ) (hx : x ∈ Icc a b) : riskFun β γ x = riskMin β γ L :=
    (show x ∈ highestRiskSet β γ L from hflat.symm ▸ hx).2
  obtain ⟨D, H, hD, hH, hbounded⟩ :=
    plateau_bounds hL hdS ha hab hb hB hβlow hβ hγ hmin hflat' hEE
  let A := fun e => scaledFlux dS e (riskMin β γ L) (S e) (I e)
  let G := fun e => derivWithin (I e) (Icc 0 L)
  let mass := N - L * riskMin β γ L
  have ha₀ : a ∈ Icc 0 L := ⟨ha.le, hab.le.trans hb.le⟩
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hleft : Icc 0 a ⊆ Icc 0 L := Icc_subset_Icc le_rfl (hab.le.trans hb.le)
  have hright : Icc b L ⊆ Icc 0 L := Icc_subset_Icc (ha.le.trans hab.le) le_rfl
  have hcluster (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝[>] (0 : ℝ))) :
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ p c, IsLimitProfile β dS a b c p mass ∧
        TendstoUniformlyOn (fun n => I (e (j n))) p atTop (Icc 0 L) ∧
        EqOn p 0 (Icc 0 a ∪ Icc b L) := by
    have hgood := (he.eventually self_mem_nhdsWithin).and
      ((he.eventually hEE).and (he.eventually hbounded))
    obtain ⟨i, hi, hall⟩ := extraction_of_eventually_atTop hgood
    have hfirst (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 L) :
        HasDerivWithinAt (I (e (i n))) (G (e (i n)) x) (Icc 0 L) x :=
      hasDerivWithinAt_Icc_of_contDiffOn (hall n).2.1.2.1 x hx
    obtain ⟨j, hj, p, hp⟩ :=
      MathlibExt.ArzelaAscoliSequences.exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt
        (fun n => I (e (i n))) (fun n => G (e (i n))) hfirst
        ⟨H, fun n x hx => (hall n).2.2.2.2 x hx⟩ 0 h0
        ⟨D, fun n => by
          have hh := (hall n).2.2
          rw [Real.norm_eq_abs, abs_of_nonneg (hh.1 0 h0).1]
          exact (hh.1 0 h0).2.trans hh.2.1⟩
    let pair : ℕ → ℝ × ℝ := fun n => (A (e (i (j n))), G (e (i (j n))) a)
    obtain ⟨v, _, k, hk, hpair⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := D) |>.prod
        (isCompact_Icc (a := -H) (b := H))).tendsto_subseq (x := pair) (fun n => by
          have hh := (hall (j n)).2.2
          have hga := hh.2.2 a ha₀
          rw [Real.norm_eq_abs, abs_le] at hga
          exact ⟨⟨(hh.1 0 h0).1.trans (hh.1 0 h0).2, hh.2.1⟩, hga⟩)
    let t := i ∘ j ∘ k
    have ht : StrictMono t := hi.comp (hj.comp hk)
    have het : Tendsto (fun n => e (t n)) atTop (𝓝[>] (0 : ℝ)) :=
      he.comp ht.tendsto_atTop
    have hup : TendstoUniformlyOn (fun n => I (e (t n))) p atTop (Icc 0 L) :=
      hp.seq_tendstoUniformlyOn k hk.tendsto_atTop
    have hpc : ContinuousOn p (Icc 0 L) := hup.continuousOn
      (Frequently.of_forall fun n x hx => (hfirst (j (k n)) x hx).continuousWithinAt)
    have hzero (x : ℝ) (hx : x ∈ Icc 0 L) (hxr : x ∉ Icc a b) : p x = 0 := by
      have hm : x ∈ Icc 0 L \ highestRiskSet β γ L := ⟨hx, by rwa [hflat]⟩
      exact tendsto_nhds_unique (hup.tendsto_at hx) ((hloc.tendsto_at hm).comp het)
    have hleft₀ : EqOn p 0 (Icc 0 a) := by
      apply eqOn_Icc_of_Ioo ha (hpc.mono hleft) continuousOn_const
      intro x hx
      exact hzero x (hleft (Ioo_subset_Icc_self hx)) (fun h => (not_le_of_gt hx.2) h.1)
    have hright₀ : EqOn p 0 (Icc b L) := by
      apply eqOn_Icc_of_Ioo hb (hpc.mono hright) continuousOn_const
      intro x hx
      exact hzero x (hright (Ioo_subset_Icc_self hx)) (fun h => (not_le_of_gt hx.1) h.2)
    have hpa : p a = 0 := hleft₀ ⟨ha.le, le_rfl⟩
    have hpb : p b = 0 := hright₀ ⟨le_rfl, hb.le⟩
    have hupmass := integral_tendsto_of_uniform hL.le
      (.of_forall fun n x hx => (hfirst (j (k n)) x hx).continuousWithinAt) hpc hup
    have hfullmass : (∫ x in (0 : ℝ)..L, p x) = mass :=
      tendsto_nhds_unique hupmass (hmass.comp het)
    have hpmass : (∫ x in a..b, p x) = mass := by
      have h1 := (hpc.mono hleft).intervalIntegrable_of_Icc (μ := volume) ha.le
      have h2 := (hpc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab.le
      have h3 := (hpc.mono hright).intervalIntegrable_of_Icc (μ := volume) hb.le
      have hL₀ : (∫ x in (0 : ℝ)..a, p x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0)
          (by
            rw [uIcc_of_le ha.le]
            exact fun _ hx => hleft₀ hx)]
        simp
      have hR₀ : (∫ x in b..L, p x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0)
          (by
            rw [uIcc_of_le hb.le]
            exact fun _ hx => hright₀ hx)]
        simp
      have heq := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hL₀, hR₀, zero_add,
        add_zero, hfullmass] at heq
      exact heq
    have hpProf : IsLimitProfile β dS a b v.1 p mass := by
      apply profile_from_uniform_jets hab hdS hD hmp (hβ.mono hsub)
        (fun x hx => hβpos x (hsub hx)) (f := fun n => I (e (t n)))
        (g := fun n => G (e (t n))) (u := fun n => A (e (t n))) (slope := v.2)
      · exact fun n x hx => (hfirst (j (k n)) x (hsub hx)).mono hsub
      · exact fun n => plateau_second_deriv hL hdS (hall (j (k n))).1 hsub hβpos hβ hγ
          hflat' (hall (j (k n))).2.1
      · exact fun n x hx => (hall (j (k n))).2.2.1 x (hsub hx)
      · exact fun n => (hall (j (k n))).2.2.2.1
      · exact hup.mono hsub
      · exact continuous_fst.continuousAt.tendsto.comp hpair
      · exact continuous_snd.continuousAt.tendsto.comp hpair
      · exact hpa
      · exact hpb
      · exact hpmass
    exact ⟨t, ht, p, v.1, hpProf, hup,
      fun _ hx => hx.elim (fun hl => hleft₀ hl) (fun hr => hright₀ hr)⟩
  obtain ⟨e, he⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  obtain ⟨_, _, p, c, hprof, _, hpzero⟩ := hcluster e he
  refine ⟨p, c, hprof, ?_, hpzero⟩
  apply tendstoUniformlyOn_of_seq_tendstoUniformlyOn
  intro f hf
  by_contra hbad
  rw [Metric.tendstoUniformlyOn_iff] at hbad
  push Not at hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨k, hk, q, d, hqprof, hqlim, hqzero⟩ := hcluster (f ∘ j)
    (hf.comp hj.tendsto_atTop)
  have hqp := (profile_unique hab hdS (hβ.mono hsub)
    (fun x hx => hβpos x (hsub hx)) hqprof hprof).1
  have hqpfull : EqOn q p (Icc 0 L) := by
    intro x hx
    by_cases hi : x ∈ Icc a b
    · exact hqp hi
    · have hout : x ∈ Icc 0 a ∪ Icc b L := by
        rcases le_total x a with hxa | hax
        · exact Or.inl ⟨hx.1, hxa⟩
        · exact Or.inr ⟨le_of_not_ge (fun hxb => hi ⟨hax, hxb⟩), hx.2⟩
      exact (hqzero hout).trans (hpzero hout).symm
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hqlim.congr_right hqpfull) ε hε).exists
  obtain ⟨x, hx, hnx⟩ := hbad (k n)
  exact (not_lt_of_ge hnx) (hn x hx)

end Helpers

/-- **Infection concentrates at the highest-risk points.** Peng–Wang–Zhang–Zhou
(2023), Theorem 2.1: let `L, dS, N > 0` and let `β, γ` be positive and Hölder
continuous on `[0, L]`. Assume the risk function `k = γ / β` is non-constant
and `k_min < N / L`. For every family of endemic equilibria indexed by the
infected diffusion rate `dI > 0`, as `dI → 0` the susceptibles `S` converge to
the constant `k_min` uniformly on `[0, L]`. Moreover, if
`Θ_k = {x₀}` then `I → (N - L k_min) δ_{x₀}` weakly (tested against every
`ζ` continuous on `[0, L]`) and `I → 0` locally uniformly on
`[0, L] \ {x₀}`; if `Θ_k = [ρ₁, ρ₂]` with `0 < ρ₁ < ρ₂ < L` then `I → 0`
uniformly on `[0, ρ₁] ∪ [ρ₂, L]` and `I → Î` uniformly on `[ρ₁, ρ₂]`, where
`Î` is the positive solution, unique on `[ρ₁, ρ₂]`, of the Dirichlet logistic
problem with mass `N - L k_min`, and the constant `â > 0` is thereby
determined. Uniqueness is agreement on `[ρ₁, ρ₂]` (`Set.EqOn`), since the
profile conditions constrain `Î` only there. The `C²`-up-to-the-boundary
regularity of the equilibria and the continuity of the test functions supply
the integrability of every integral stated.

Source: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, "Novel spatial profiles of
some diffusive SIS epidemic models", J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4, Theorem 2.1. -/
public theorem endemic_concentration_at_highest_risk
    {L dS N : ℝ} {β γ : ℝ → ℝ}
    (hL : 0 < L) (hdS : 0 < dS) (hN : 0 < N)
    (hβpos : ∀ x ∈ Set.Icc 0 L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc 0 L, 0 < γ x)
    (hβ : ContinuousOn β (Set.Icc 0 L))
    (hγ : ContinuousOn γ (Set.Icc 0 L))
    (hβH : ∃ C r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ HolderOnWith C r β (Set.Icc 0 L))
    (hγH : ∃ C r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ HolderOnWith C r γ (Set.Icc 0 L))
    (hk_nonconst : ∃ x ∈ Set.Icc 0 L, ∃ y ∈ Set.Icc 0 L,
      riskFun β γ x ≠ riskFun β γ y)
    (hk_lt : riskMin β γ L < N / L)
    (S I : ℝ → ℝ → ℝ)
    (hEE : ∀ᶠ dI in 𝓝[>] (0 : ℝ),
      IsEndemicEquilibrium L dS dI N β γ (S dI) (I dI)) :
    TendstoUniformlyOn (fun dI x => S dI x) (fun _ => riskMin β γ L)
      (𝓝[>] (0 : ℝ)) (Set.Icc 0 L) ∧
    (∀ x₀ : ℝ, highestRiskSet β γ L = {x₀} →
      (∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc 0 L) →
        Tendsto (fun dI => ∫ x in (0 : ℝ)..L, I dI x * ζ x) (𝓝[>] (0 : ℝ))
          (𝓝 ((N - L * riskMin β γ L) * ζ x₀))) ∧
      TendstoLocallyUniformlyOn (fun dI x => I dI x) 0 (𝓝[>] (0 : ℝ))
        (Set.Icc 0 L \ {x₀})) ∧
    ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < L →
      highestRiskSet β γ L = Set.Icc ρ₁ ρ₂ →
      TendstoUniformlyOn (fun dI x => I dI x) 0 (𝓝[>] (0 : ℝ))
        (Set.Icc 0 ρ₁ ∪ Set.Icc ρ₂ L) ∧
      ∃ Î : ℝ → ℝ, ∃ â : ℝ,
        IsLimitProfile β dS ρ₁ ρ₂ â Î (N - L * riskMin β γ L) ∧
        TendstoUniformlyOn (fun dI x => I dI x) Î (𝓝[>] (0 : ℝ))
          (Set.Icc ρ₁ ρ₂) ∧
        ∀ Î' : ℝ → ℝ, ∀ â' : ℝ,
          IsLimitProfile β dS ρ₁ ρ₂ â' Î' (N - L * riskMin β γ L) →
            Set.EqOn Î' Î (Set.Icc ρ₁ ρ₂) ∧ â' = â
    := by
  have hne := Set.nonempty_Icc.2 hL.le
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn hne hβ
  obtain ⟨w, hw, _⟩ := isCompact_Icc.exists_isMinOn hne hγ
  let B := min (β z) (γ w)
  have hB : 0 < B := lt_min (hβpos z hz) (hγpos w hw)
  have hβlow (x : ℝ) (hx : x ∈ Set.Icc 0 L) : B ≤ β x :=
    (min_le_left _ _).trans (hzmin hx)
  obtain ⟨_, _, hrβ, _, hHolderβ⟩ := hβH
  obtain ⟨_, _, hrγ, _, hHolderγ⟩ := hγH
  have hβc := hHolderβ.continuousOn hrβ
  have hγc := hHolderγ.continuousOn hrγ
  obtain ⟨m, hm, hmval, hmin⟩ := risk_min_attained hL hβpos hβ hγ
  have hS := susceptible_uniform hL hdS hB hβlow hβc hγc hEE
  have hmass := infected_mass_tendsto hL hEE hS
  have hgap := weighted_gap_tendsto hL hN hB hβlow hβc hγc hmin hEE hS
  have hloc := infected_locally_zero hL hβpos hβc hγc hmin hEE hS hgap
  refine ⟨hS, ?_, ?_⟩
  · intro x₀ hx₀
    have heq : m = x₀ := by
      have hmem : m ∈ highestRiskSet β γ L := ⟨hm, hmval⟩
      simpa [hx₀] using hmem
    have hxmem : x₀ ∈ Set.Icc 0 L := heq ▸ hm
    have hstrict (x : ℝ) (hx : x ∈ Set.Icc 0 L) (hne : x ≠ x₀) :
        riskMin β γ L < riskFun β γ x := by
      apply lt_of_le_of_ne (hmin x hx)
      intro he
      have hmem : x ∈ highestRiskSet β γ L := ⟨hx, he.symm⟩
      exact hne (by simpa [hx₀] using hmem)
    have hk : ContinuousOn (riskFun β γ) (Set.Icc 0 L) :=
      hγ.div hβ fun x hx => (hβpos x hx).ne'
    have hfar : ∃ y ∈ Set.Icc 0 L, y ≠ x₀ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hk_nonconst
      by_cases he : x = x₀
      · exact ⟨y, hy, fun he' => hxy (by rw [he, he'])⟩
      · exact ⟨x, hx, he⟩
    exact ⟨fun _ hζ => singleton_weak hL hN hxmem hfar hk hζ hmin hstrict hEE hmass hgap,
      hx₀ ▸ hloc⟩
  · intro a b ha hab hb hflat
    have hmp : 0 < N - L * riskMin β γ L := by
      have h := (lt_div_iff₀ hL).mp hk_lt
      nlinarith
    obtain ⟨p, c, hprof, hlim, hzero⟩ :=
      plateau_limit hL hdS ha hab hb hB hβlow hβ hγ hmin hflat hmp hEE hmass hloc
    have hsub : Set.Icc a b ⊆ Set.Icc 0 L := Set.Icc_subset_Icc ha.le hb.le
    have hwing : Set.Icc 0 a ∪ Set.Icc b L ⊆ Set.Icc 0 L :=
      Set.union_subset (Set.Icc_subset_Icc le_rfl (hab.le.trans hb.le))
        (Set.Icc_subset_Icc (ha.le.trans hab.le) le_rfl)
    exact ⟨(hlim.mono hwing).congr_right hzero, p, c, hprof, hlim.mono hsub,
      fun q d hq => profile_unique hab hdS (hβ.mono hsub)
        (fun x hx => hβpos x (hsub hx)) hq hprof⟩

end WantedExt.Biology.DiffusiveSISConcentrationWanted
