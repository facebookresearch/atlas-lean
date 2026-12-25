/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Data.Finset.CastCard

/-!
# Harmonic functions that vanish on many small discs

Let `N` disjoint closed discs `D(z_j, r)` lie in `|z| ≤ 1 / 2`, and let `h` be harmonic in the unit
disc off these discs, with boundary values `1` on the unit circle and `0` on the discs. We prove
`conjecture_holds`: there is `δ > 0` such that, if `r ≤ δ` and `N ≥ ⌊1 / r⌋ ^ (2 - δ)`, then the
integral of `h (z_j + 2 r e^{iθ})` over `[0, 2π]` is at most `r ^ (2 + δ)` for some `j`. The
docstring of `conjecture_holds` gives the source of the problem; the proof is derived here.

## Outline of the proof

We use nested square grids: the squares of scale `s = 0, …, K` have side `(r / 2) B ^ s`, and each
square of scale `s + 1` consists of `B ^ 2` *subsquares* of scale `s`, where `B` is a large
constant. A square of side `ρ` *decays at level `i`* (`DecaysAt`) if `h z ≤ (1 - c / 48 ^ i) M` for
each point `z` of the square whose disc `D(z, 6 ρ)` lies in the closed unit disc and each bound `M`
of `h` on this disc. A square of scale `0` that contains a centre `z_j` lies in `D(z_j, r)`, where
`h = 0`, so it decays at every level.

* `decaysAt_of_subsquare` and `decaysAt_of_many_subsquares`: if one subsquare decays at level `i`,
  then the square decays at level `i + 1`; if `18432 * 2304 ^ 2` subsquares decay at level `i + 1`,
  then the square decays at level `i`. Both compare `h` with a sum of truncated logarithms by the
  maximum principle.
* `le_of_all_subsquares`: if all subsquares decay at level `0`, then `h` drops by a large factor
  towards the middle of the square.
* `sum_prod_le`: call the scale `s` *useful* for `z_j` (`IsUseful`) if all subsquares of the square
  of scale `s + 1` around `z_j` decay at level `0` and `z_j` lies in one of the middle ones. A
  weighted count over the tree of squares shows that at most `C (B ^ 2 - 1 / 2) ^ K` centres have at
  most `K / 16` useful scales.

If `N ≥ ⌊1 / r⌋ ^ (2 - δ)` with `δ` small, some centre `z_j` therefore has more than `K / 16` useful
scales, and then `h` is far below `r ^ 3` on the circle `|z - z_j| = 2 r`.

## Attribution

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-7040`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem7040Wanted

section Definitions

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-7040`), CC BY 4.0. -/
open MeasureTheory Set

-- closed disc D(z,r) = {w | ‖w - z‖ ≤ r}
/-- The closed disc `{w | ‖w - z‖ ≤ r}` of radius `r` about `z`. -/
def closedDisc (z : ℂ) (r : ℝ) : Set ℂ :=
  {w : ℂ | ‖w - z‖ ≤ r}

-- admissible family of N disjoint discs of radius r contained in |z| ≤ 1/2
/-- The centers give `N` closed discs of radius `r`, each contained in `‖w‖ ≤ 1 / 2`, and the discs
with distinct indices are disjoint. -/
def IsAdmissibleCenters (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Prop :=
  (∀ j : Fin N, ∀ w ∈ closedDisc (centers j) r, ‖w‖ ≤ (1 : ℝ) / 2) ∧
  (∀ i j : Fin N, i ≠ j → Disjoint (closedDisc (centers i) r) (closedDisc (centers j) r))

-- punctured domain Ω = {z | |z|<1} \ ⋃ D(z_j,r)
/-- The open unit disc with the `N` closed discs of radius `r` about `centers` removed. -/
def Omega (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Set ℂ :=
  {z : ℂ | ‖z‖ < 1} \ Set.iUnion (fun j : Fin N => closedDisc (centers j) r)

-- harmonic on a set via mean-value property (nontrivial, uses h and s)
-- continuous and satisfies h(z) = (1/2π) ∫_0^{2π} h(z + r e^{iθ}) dθ
-- whenever the closed disc of radius r about z is contained in s
/-- A mean-value encoding of harmonicity on `s`: `h` is continuous on `s` and, for every `z ∈ s`
and `r > 0` with `closedDisc z r ⊆ s`, `h z` equals `1 / (2π)` times the integral of
`h (z + r e^{iθ})` over `θ` from `0` to `2π`. -/
def HarmonicOn (h : ℂ → ℝ) (s : Set ℂ) : Prop :=
  ContinuousOn h s ∧
  ∀ z ∈ s, ∀ r : ℝ, 0 < r → closedDisc z r ⊆ s →
    h z = (1 / (2 * Real.pi)) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      h (z + (↑r : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ)))

-- Dirichlet data: harmonic in Ω, =1 on |z|=1, =0 on the closed discs,
-- continuous up to |z|≤1
/-- `h` is `HarmonicOn` the domain `Omega N r centers`, equals `1` on the unit circle, equals `0` on
every removed closed disc, and is continuous on the closed unit disc. -/
def IsDirichletData (h : ℂ → ℝ) (N : ℕ) (r : ℝ) (centers : Fin N → ℂ) : Prop :=
  HarmonicOn h (Omega N r centers) ∧
  (∀ z : ℂ, ‖z‖ = 1 → h z = 1) ∧
  (∀ j : Fin N, ∀ w ∈ closedDisc (centers j) r, h w = 0) ∧
  ContinuousOn h {z : ℂ | ‖z‖ ≤ 1}

/-- Problem 7.40 as encoded: there is `δ > 0` such that for every `r` with `0 < r ≤ δ`, every `N`
with `N ≥ (⌊1 / r⌋₊ : ℝ) ^ (2 - δ)` (the natural floor of `1 / r`, cast to `ℝ`, raised to the
real power `2 - δ`), every admissible family of centers and every `h` with
`IsDirichletData h N r centers`, some index `j` has the unnormalized integral of
`h (centers j + 2 r e^{iθ})` over `θ` from `0` to `2π` at most `r ^ (2 + δ)`. -/
noncomputable def conjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ N : ℕ, (N : ℝ) ≥ Real.rpow (↑⌊1 / r⌋₊ : ℝ) (2 - δ) →
        ∀ centers : Fin N → ℂ, IsAdmissibleCenters N r centers →
          ∀ h : ℂ → ℝ, IsDirichletData h N r centers →
            ∃ j : Fin N,
              (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
                h (centers j + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ)))) ≤
              Real.rpow r (2 + δ)

end Definitions

section MaximumPrinciple

open Metric Real Filter Topology

/-- **Maximum principle.** If each point of a compact set `K` outside `T` is the centre of a circle
in `K` over which the average of `f` is at least the value of `f` at the centre, then `f` attains
its maximum over `K` at a point of `T`. -/
private theorem exists_mem_forall_le_of_le_circleAverage {K T : Set ℂ} (hK : IsCompact K)
    (hne : K.Nonempty) {f : ℂ → ℝ} (hf : ContinuousOn f K)
    (hT : ∀ z ∈ K, z ∉ T → ∃ ρ > 0, sphere z ρ ⊆ K ∧ f z ≤ circleAverage f z ρ) :
    ∃ z ∈ K ∩ T, ∀ w ∈ K, f w ≤ f z := by
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hf
  have hmax : ∀ w ∈ K, f w ≤ f p := fun w hw => hmax hw
  by_contra hcon
  push Not at hcon
  -- let `q` have the largest real part among the maximum points
  have hFc : IsCompact (K ∩ f ⁻¹' {f p}) := hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) Set.inter_subset_left
  obtain ⟨q, ⟨hqK, hqf⟩, hqmax⟩ :=
    hFc.exists_isMaxOn ⟨p, hp, rfl⟩ Complex.continuous_re.continuousOn
  have hqT : q ∉ T := fun h => by
    obtain ⟨w, hw, hlt⟩ := hcon q ⟨hqK, h⟩
    exact absurd (hmax w hw) (not_le.2 ((show f q = f p from hqf) ▸ hlt))
  obtain ⟨ρ, hρ, hsub, hle⟩ := hT q hqK hqT
  have hle' (θ : ℝ) : f (circleMap q ρ θ) ≤ f p :=
    hmax _ (hsub (circleMap_mem_sphere q hρ.le θ))
  -- then `q + ρ` is a maximum point too
  have h0 : f (circleMap q ρ 0) = f p := by
    refine le_antisymm (hle' 0) (not_lt.1 fun hlt => ?_)
    have hcont : Continuous fun θ : ℝ => f (circleMap q ρ θ) :=
      hf.comp_continuous (continuous_circleMap q ρ)
        fun θ => hsub (circleMap_mem_sphere q hρ.le θ)
    have h1 : ∫ θ in (0 : ℝ)..2 * π, f (circleMap q ρ θ) < ∫ _ in (0 : ℝ)..2 * π, f p :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
        hcont.continuousOn continuousOn_const (fun θ _ => hle' θ)
        ⟨0, ⟨le_rfl, two_pi_pos.le⟩, hlt⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    rw [circleAverage_def, smul_eq_mul, show f q = f p from hqf] at hle
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.2 two_pi_pos)
    rw [inv_mul_cancel_left₀ two_pi_pos.ne'] at h2
    linarith
  have h1 : (circleMap q ρ 0).re ≤ q.re := hqmax ⟨hsub (circleMap_mem_sphere q hρ.le 0), h0⟩
  have h2 : (circleMap q ρ 0).re = q.re + ρ := by simp [circleMap]
  linarith

/-- The truncated logarithm `log (max ‖w - c‖ ε)` has the mean value property on small circles
around a point `z` with `ε < ‖z - c‖`. -/
private theorem circleAverage_log_max_norm_sub {c z : ℂ} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hz : ρ < ‖z - c‖ - ε) :
    circleAverage (fun w => log (max ‖w - c‖ ε)) z ρ = log (max ‖z - c‖ ε) := by
  have h1 : circleAverage (fun w => log (max ‖w - c‖ ε)) z ρ =
      circleAverage (fun w => log ‖w - c‖) z ρ := by
    refine circleAverage_congr_sphere fun w hw => ?_
    rw [abs_of_pos hρ, mem_sphere, dist_eq_norm] at hw
    have h2 := norm_sub_le_norm_sub_add_norm_sub z w c
    rw [norm_sub_rev z w] at h2
    change log (max ‖w - c‖ ε) = log ‖w - c‖
    rw [max_eq_left (by linarith)]
  have hpos : 0 < ‖z - c‖ := by linarith
  rw [h1, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hρ.ne',
    max_eq_left (by linarith), posLog_eq_log, log_mul (by positivity) hpos.ne', log_inv]
  · ring
  · rw [abs_of_nonneg (by positivity), inv_mul_eq_div, one_le_div hρ]
    linarith

end MaximumPrinciple

section Comparison

open Metric Real Filter Topology Finset

/-- What we use about the function `h` of the problem: `u` is continuous and nonnegative on the
closed unit disc, and at each point of the open disc where `u ≠ 0` it has the mean value property
on all small circles. -/
private structure IsHarmonicOffZeros (u : ℂ → ℝ) : Prop where
  continuousOn : ContinuousOn u (closedBall 0 1)
  nonneg : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ u z
  eventually_eq : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u z = circleAverage u z ρ

/-- A solution of the Dirichlet problem is harmonic off its zeros and at most `1`. -/
private theorem IsDirichletData.isHarmonicOffZeros {h : ℂ → ℝ} {N : ℕ} {r : ℝ} {c : Fin N → ℂ}
    (hh : IsDirichletData h N r c) :
    IsHarmonicOffZeros h ∧ ∀ z ∈ closedBall (0 : ℂ) 1, h z ≤ 1 := by
  obtain ⟨⟨-, hmean⟩, hone, hzero, hcont⟩ := hh
  have hball (z : ℂ) (ρ : ℝ) : closedDisc z ρ = closedBall z ρ := by
    ext w; simp [closedDisc, dist_eq_norm]
  rw [show {z : ℂ | ‖z‖ ≤ 1} = closedBall 0 1 by ext z; simp] at hcont
  have hΩ : IsOpen (Omega N r c) :=
    (isOpen_lt continuous_norm continuous_const).sdiff
      (isClosed_iUnion_of_finite fun j => hball (c j) r ▸ isClosed_closedBall)
  -- the mean value property on small circles about a point of the domain
  have hloc : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ {z | ‖z‖ = 1 ∨ h z = 0} →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), sphere z ρ ⊆ closedBall 0 1 ∧ h z = circleAverage h z ρ := by
    intro z hz hz'
    simp only [Set.mem_ofPred_eq, not_or] at hz'
    have hzΩ : z ∈ Omega N r c := ⟨lt_of_le_of_ne (by simpa using hz) hz'.1, fun h => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact hz'.2 (hzero j z hj)⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hΩ z hzΩ
    filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ
    have h1 : closedBall z ρ ⊆ Omega N r c := (closedBall_subset_ball hρ.2).trans hsub
    refine ⟨fun w hw => ?_, ?_⟩
    · simpa using (show ‖w‖ < 1 from (h1 (sphere_subset_closedBall hw)).1).le
    · rw [hmean z hzΩ ρ hρ.1 (hball z ρ ▸ h1), circleAverage_def, smul_eq_mul, one_div]
      simp only [circleMap, mul_comm Complex.I]
  have hmax (σ : ℝ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      σ * h z ≤ max σ 0 := by
    obtain ⟨p, ⟨-, hpT⟩, hp⟩ := exists_mem_forall_le_of_le_circleAverage
      (T := {z | ‖z‖ = 1 ∨ h z = 0}) (isCompact_closedBall (0 : ℂ) 1) ⟨z, hz⟩
      (f := fun z => σ * h z) (continuousOn_const.mul hcont) fun w hw hwT => by
        obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := ((hloc w hw hwT).and self_mem_nhdsWithin).exists
        refine ⟨ρ, hρ, h1, le_of_eq ?_⟩
        rw [h2]
        exact (circleAverage_fun_smul (a := σ) (f := h)).symm
    refine (hp z hz).trans ?_
    rcases hpT with h1 | h1
    · simp [hone p h1]
    · simp [h1]
  refine ⟨⟨hcont, fun z hz => ?_, fun z hz hz0 => ?_⟩, fun z hz => ?_⟩
  · simpa using hmax (-1) z hz
  · refine (hloc z (ball_subset_closedBall hz) ?_).mono fun ρ hρ => hρ.2
    rintro (h1 | h1)
    · exact absurd h1 (by simpa using hz : ‖z‖ < 1).ne
    · exact hz0 h1
  · simpa using hmax 1 z hz

/-- **Comparison lemma.** Let `z₀` have distance at most `1.45 l` from the points `c d`, `d ∈ S`,
and let `A d` contain the disc `D(c d, σ / 4)`. Suppose that `u z ≤ (1 - φ) M` for each `z ∈ A d`
and each bound `M` of `u` on `D(z, 6 σ)`. If `a ≥ 0` is so small that `haΛ` and `halog` hold, then
`u z₀ ≤ (1 - a #S) M` for each bound `M` of `u` on `D(z₀, 6 l)`. -/
private theorem IsHarmonicOffZeros.le_of_forall_le {ι : Type*} {u : ℂ → ℝ}
    (hu : IsHarmonicOffZeros u) {l σ a φ Λ M : ℝ} (hσ : 0 < σ) (hσl : σ ≤ l) (ha : 0 ≤ a)
    (hφ : 0 < φ) {z₀ : ℂ} (hz₀ : closedBall z₀ (6 * l) ⊆ closedBall 0 1) (S : Finset ι)
    (c : ι → ℂ) (A : ι → Set ℂ) (hc : ∀ d ∈ S, ‖z₀ - c d‖ ≤ 1.45 * l)
    (hA : ∀ d ∈ S, ∀ z ∉ A d, σ / 4 < ‖z - c d‖)
    (hA' : ∀ d ∈ S, ∀ z ∈ A d, closedBall z (6 * σ) ⊆ closedBall z₀ (6 * l))
    (hdecay : ∀ d ∈ S, ∀ z ∈ A d, ∀ M, (∀ w ∈ closedBall z (6 * σ), u w ≤ M) →
      u z ≤ (1 - φ) * M)
    (hΛ : ∀ d ∈ S, ∀ z ∈ A d, ∑ d' ∈ S, (max ‖z - c d'‖ (σ / 4))⁻¹ ≤ Λ)
    (haΛ : 6 * σ * a * Λ ≤ φ / 2) (halog : a * #S * log (16 * l / σ) ≤ 1 / 2)
    (hM : ∀ w ∈ closedBall z₀ (6 * l), u w ≤ M) : u z₀ ≤ (1 - a * #S) * M := by
  have hl : 0 < l := hσ.trans_le hσl
  have hz₀K : z₀ ∈ closedBall z₀ (6 * l) := mem_closedBall_self (by positivity)
  have hM0 : 0 ≤ M := (hu.nonneg z₀ (hz₀ hz₀K)).trans (hM z₀ hz₀K)
  have hMa : 0 ≤ M * a := mul_nonneg hM0 ha
  have hpos (z : ℂ) (d : ι) : 0 < max ‖z - c d‖ (σ / 4) := lt_max_of_lt_right (by positivity)
  -- compare `u` with a sum of truncated logarithms
  set G : ℂ → ℝ := fun z => ∑ d ∈ S, log (max ‖z - c d‖ (σ / 4)) with hG
  have hcont (d : ι) : Continuous fun w : ℂ => log (max ‖w - c d‖ (σ / 4)) :=
    Continuous.log (by fun_prop) fun w => (hpos w d).ne'
  have hGcont : Continuous G := continuous_finsetSum _ fun d _ => hcont d
  have hGlow (z : ℂ) : #S * log (σ / 4) ≤ G z := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun d _ => log_le_log (by positivity) (le_max_right _ _)
  have hlog : M * a * (#S * log (4 * l)) - M * a * (#S * log (σ / 4)) ≤ M / 2 := by
    have h1 : log (16 * l / σ) = log (4 * l) - log (σ / 4) := by
      rw [← log_div (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    rw [h1] at halog
    linarith [mul_le_mul_of_nonneg_left halog hM0]
  set f : ℂ → ℝ := fun z => u z - M * a * G z with hf
  have huf (z : ℂ) : u z = f z + M * a * G z := by simp [hf]
  obtain ⟨p, ⟨hpK, hpT⟩, hpmax⟩ := exists_mem_forall_le_of_le_circleAverage (f := f)
    (T := {z | z ∈ sphere z₀ (6 * l) ∨ (∃ d ∈ S, z ∈ A d) ∨ u z = 0})
    (isCompact_closedBall z₀ (6 * l)) ⟨z₀, hz₀K⟩
    ((hu.continuousOn.mono hz₀).sub (hGcont.const_mul _).continuousOn) fun z hz hzT => by
      simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and] at hzT
      obtain ⟨hz1, hz2, hz3⟩ := hzT
      have hzb : z ∈ ball z₀ (6 * l) := lt_of_le_of_ne hz hz1
      have hzb' : z ∈ ball (0 : ℂ) 1 := by
        have h1 := interior_mono hz₀
        rw [interior_closedBall _ (by positivity), interior_closedBall _ one_ne_zero] at h1
        exact h1 hzb
      have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 6 * l - dist z z₀ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hzb))
      have e2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ d ∈ S, ρ < ‖z - c d‖ - σ / 4 :=
        (Filter.eventually_all_finset S).2 fun d hd =>
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 (hA d hd z (hz2 d hd))))
      obtain ⟨ρ, hρ1, hρ2, hρ3, hρ⟩ :=
        ((hu.eventually_eq z hzb' hz3).and (e1.and (e2.and self_mem_nhdsWithin))).exists
      have hsub : sphere z ρ ⊆ closedBall z₀ (6 * l) :=
        sphere_subset_closedBall.trans (closedBall_subset_closedBall' (by linarith))
      refine ⟨ρ, hρ, hsub, le_of_eq ?_⟩
      have i1 : CircleIntegrable u z ρ :=
        (hu.continuousOn.mono (hsub.trans hz₀)).circleIntegrable (le_of_lt hρ)
      have i2 : CircleIntegrable (fun w => M * a * G w) z ρ :=
        (hGcont.const_mul _).continuousOn.circleIntegrable (le_of_lt hρ)
      have h1 : circleAverage G z ρ = G z := by
        rw [hG, circleAverage_fun_sum fun d _ =>
          (hcont d).continuousOn.circleIntegrable (le_of_lt hρ)]
        exact sum_congr rfl fun d hd =>
          circleAverage_log_max_norm_sub (by positivity) hρ (hρ3 d hd)
      have h2 : circleAverage (fun w => M * a * G w) z ρ = M * a * G z := by
        rw [← h1]
        exact circleAverage_fun_smul (a := M * a) (f := G)
      rw [hf, circleAverage_fun_sub i1 i2, h2, ← hρ1]
  have hGp := mul_le_mul_of_nonneg_left (hGlow p) hMa
  have hup := huf p
  have key : f p ≤ M - M * a * (#S * log (4 * l)) := by
    rcases hpT with hp | ⟨d, hd, hpA⟩ | hp
    · -- on the large circle, the logarithms are at least `log (4 l)`
      have h1 : #S * log (4 * l) ≤ G p := by
        rw [← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun d hd =>
          log_le_log (by positivity) (le_max_of_le_left ?_)
        have h2 : ‖p - z₀‖ = 6 * l := by simpa [dist_eq_norm] using hp
        have h3 := norm_sub_le_norm_sub_add_norm_sub p (c d) z₀
        linarith [hc d hd, norm_sub_rev z₀ (c d)]
      linarith [hM p hpK, mul_le_mul_of_nonneg_left h1 hMa]
    · -- in `A d`, a larger value of `f` contradicts the decay of `u`
      by_contra! hcon
      have h1 := hdecay d hd p hpA (u p + M * (φ / 2)) fun w hw => by
        have h2 : G w - G p ≤ 6 * σ * Λ := by
          simp only [hG]
          rw [← sum_sub_distrib]
          refine le_trans (sum_le_sum fun d' _ => ?_)
            ((mul_sum _ _ _).symm.trans_le
              (mul_le_mul_of_nonneg_left (hΛ d hd p hpA) (by positivity)))
          rw [← log_div (hpos w d').ne' (hpos p d').ne']
          refine (log_le_sub_one_of_pos (div_pos (hpos w d') (hpos p d'))).trans ?_
          rw [← div_eq_mul_inv, div_sub_one (hpos p d').ne']
          refine div_le_div_of_nonneg_right ?_ (hpos p d').le
          have h3 : ‖w - c d'‖ ≤ 6 * σ + ‖p - c d'‖ :=
            (norm_sub_le_norm_sub_add_norm_sub w p (c d')).trans
              (add_le_add_left (by simpa [dist_eq_norm] using hw) _)
          rw [sub_le_iff_le_add]
          refine max_le (h3.trans ?_) ?_
          · linarith [le_max_left ‖p - c d'‖ (σ / 4)]
          · linarith [le_max_right ‖p - c d'‖ (σ / 4)]
        have h3 : M * a * (G w - G p) ≤ M * (φ / 2) := by
          calc M * a * (G w - G p) ≤ M * a * (6 * σ * Λ) := mul_le_mul_of_nonneg_left h2 hMa
            _ = M * (6 * σ * a * Λ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left haΛ hM0
        rw [mul_sub] at h3
        linarith [huf w, hpmax w (hA' d hd p hpA hw)]
      have h2 : M / 2 < u p := by linarith
      linarith [mul_nonneg hM0 (sq_nonneg φ), mul_pos hφ (sub_pos.2 h2)]
    · -- at a zero of `u`
      rw [hp] at hup
      linarith
  -- evaluate at `z₀`, where the logarithms are at most `log (4 l) - 1`
  have h1 : G z₀ ≤ #S * (log (4 * l) - 1) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun d hd => ?_
    refine (log_le_log (hpos _ _) (max_le (hc d hd) (by linarith))).trans ?_
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← log_div (by positivity) (by positivity),
      le_log_iff_exp_le (by positivity), mul_div_mul_right _ _ hl.ne']
    exact exp_one_lt_d9.le.trans (by norm_num)
  linarith [huf z₀, hpmax z₀ hz₀K, mul_le_mul_of_nonneg_left h1 hMa]

end Comparison

section Grid

open Metric Real Finset

/-- The index of the half-open grid square of side `ρ` that contains `z`. -/
private noncomputable def cell (ρ : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / ρ⌋, ⌊z.im / ρ⌋)

/-- The indices of the `B ^ 2` squares of side `σ` in the square of side `B σ` with index `a`. -/
private def subcell (B : ℕ) (a : ℤ × ℤ) (d : Fin B × Fin B) : ℤ × ℤ :=
  (B * a.1 + (d.1 : ℕ), B * a.2 + (d.2 : ℕ))

/-- The centre of the grid square of side `σ` with index `e`. -/
private noncomputable def cellCenter (σ : ℝ) (e : ℤ × ℤ) : ℂ :=
  ⟨(e.1 + 1 / 2) * σ, (e.2 + 1 / 2) * σ⟩

private theorem subcell_injective (B : ℕ) (a : ℤ × ℤ) : Function.Injective (subcell B a) := by
  rintro ⟨d₁, d₂⟩ ⟨e₁, e₂⟩ h
  simp only [subcell, Prod.mk.injEq] at h ⊢
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem cell_eq_iff {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} {e : ℤ × ℤ} :
    cell ρ z = e ↔ (e.1 * ρ ≤ z.re ∧ z.re < (e.1 + 1) * ρ) ∧
      (e.2 * ρ ≤ z.im ∧ z.im < (e.2 + 1) * ρ) := by
  rw [cell, Prod.ext_iff]
  simp only [Int.floor_eq_iff, le_div_iff₀ hρ, div_lt_iff₀ hρ]

private theorem cell_mul (B : ℕ) (σ : ℝ) (z : ℂ) :
    cell (B * σ) z = ((cell σ z).1 / (B : ℤ), (cell σ z).2 / (B : ℤ)) := by
  simp only [cell, mul_comm (B : ℝ), ← div_div, Int.floor_div_natCast]

/-- The square with index `subcell B a d` lies in the larger square with index `a`. -/
private theorem cell_mul_eq {B : ℕ} (hB : 0 < B) {σ : ℝ} {z : ℂ} {a : ℤ × ℤ}
    {d : Fin B × Fin B} (h : cell σ z = subcell B a d) : cell (B * σ) z = a := by
  have hB' : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have key (n : ℤ) (e : Fin B) : (B * n + (e : ℕ)) / (B : ℤ) = n := by
    rw [Int.mul_add_ediv_left _ _ hB',
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast e.isLt), add_zero]
  rw [cell_mul, h]
  exact Prod.ext (key _ _) (key _ _)

private theorem exists_cell_eq_subcell {B : ℕ} (hB : 0 < B) (σ : ℝ) (z : ℂ) :
    ∃ d, cell σ z = subcell B (cell (B * σ) z) d := by
  have hB' : (0 : ℤ) < B := by exact_mod_cast hB
  have key (n : ℤ) : ∃ e : Fin B, n = B * (n / B) + (e : ℕ) := by
    have h1 := Int.emod_nonneg n hB'.ne'
    have h2 := Int.emod_lt_of_pos n hB'
    have h3 := Int.mul_ediv_add_emod n B
    exact ⟨⟨(n % B).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨d₁, h₁⟩ := key (cell σ z).1
  obtain ⟨d₂, h₂⟩ := key (cell σ z).2
  rw [cell_mul]
  exact ⟨(d₁, d₂), Prod.ext h₁ h₂⟩

/-- Two points of a grid square of side `ρ` have distance at most `1.45 ρ`. -/
private theorem norm_sub_le_of_cell_eq {ρ : ℝ} (hρ : 0 < ρ) {z w : ℂ} (h : cell ρ z = cell ρ w) :
    ‖z - w‖ ≤ 1.45 * ρ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (cell_eq_iff hρ).1 h
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := (cell_eq_iff hρ).1 (rfl : cell ρ w = cell ρ w)
  have hre : |(z - w).re| ≤ ρ := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith
  have him : |(z - w).im| ≤ ρ := by
    rw [Complex.sub_im, abs_le]; constructor <;> linarith
  refine (Complex.norm_le_sqrt_two_mul_max _).trans
    (mul_le_mul ?_ (max_le hre him) (by positivity) (by norm_num))
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- A grid square of side `σ` contains the disc of radius `σ / 4` about its centre. -/
private theorem lt_norm_sub_cellCenter {σ : ℝ} (hσ : 0 < σ) {z : ℂ} {e : ℤ × ℤ}
    (h : cell σ z ≠ e) : σ / 4 < ‖z - cellCenter σ e‖ := by
  by_contra! hcon
  refine h ((cell_eq_iff hσ).2 ?_)
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hcon)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hcon)
  simp only [cellCenter, Complex.sub_re, Complex.sub_im] at h1 h2
  constructor <;> constructor <;> linarith

/-- The square of side `B σ` with index `a` contains the centres of its subsquares. -/
private theorem cell_cellCenter {B : ℕ} (hB : 0 < B) {σ : ℝ} (hσ : 0 < σ) (a : ℤ × ℤ)
    (d : Fin B × Fin B) : cell (B * σ) (cellCenter σ (subcell B a d)) = a := by
  refine cell_mul_eq hB (d := d) ((cell_eq_iff hσ).2 ?_)
  simp only [cellCenter]
  constructor <;> constructor <;> linarith

/-- For `z` in a subsquare, the sum of the reciprocal distances (cut off at `σ / 4`) from `z` to the
centres of the subsquares in `S` is at most `(16 L ^ 2 + 2 #S / L) / σ`, for each `L ≥ 1`. -/
private theorem sum_inv_le {B : ℕ} {σ : ℝ} (hσ : 0 < σ) (a : ℤ × ℤ) (S : Finset (Fin B × Fin B))
    {L : ℕ} (hL : 1 ≤ L) (d : Fin B × Fin B) {z : ℂ} (hz : cell σ z = subcell B a d) :
    ∑ d' ∈ S, (max ‖z - cellCenter σ (subcell B a d')‖ (σ / 4))⁻¹ ≤
      (16 * (L : ℝ) ^ 2 + 2 * #S / L) / σ := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  -- split `S` into the subsquares near `z`, which are few, and the others
  set near : Fin B × Fin B → Prop := fun d' =>
    |((d'.1 : ℕ) : ℤ) - (d.1 : ℕ)| < L ∧ |((d'.2 : ℕ) : ℤ) - (d.2 : ℕ)| < L with hnear
  have hcard : #(S.filter near) ≤ (2 * L) ^ 2 := by
    calc #(S.filter near)
      _ ≤ #(Ioo (((d.1 : ℕ) : ℤ) - L) ((d.1 : ℕ) + L) ×ˢ
          Ioo (((d.2 : ℕ) : ℤ) - L) ((d.2 : ℕ) + L)) := by
        refine card_le_card_of_injOn (fun d' => (((d'.1 : ℕ) : ℤ), ((d'.2 : ℕ) : ℤ))) ?_ ?_
        · intro d' hd'
          simp only [coe_filter, Set.mem_ofPred_eq, hnear, abs_lt] at hd'
          simp only [coe_product, Set.mem_prod, SetLike.mem_coe, mem_Ioo]
          omega
        · rintro ⟨d₁, d₂⟩ _ ⟨e₁, e₂⟩ _ h
          simp only [Prod.mk.injEq, Nat.cast_inj] at h
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      _ ≤ (2 * L) ^ 2 := by
        rw [card_product, Int.card_Ioo, Int.card_Ioo, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
  have hnearle : ∀ d' ∈ S.filter near,
      (max ‖z - cellCenter σ (subcell B a d')‖ (σ / 4))⁻¹ ≤ 4 / σ := fun d' _ => by
    rw [← inv_div σ 4]
    exact inv_anti₀ (by positivity) (le_max_right _ _)
  have hfarle : ∀ d' ∈ S.filter (¬ near ·),
      (max ‖z - cellCenter σ (subcell B a d')‖ (σ / 4))⁻¹ ≤ 2 / (L * σ) := by
    intro d' hd'
    rw [mem_filter, hnear, not_and_or, not_lt, not_lt] at hd'
    obtain ⟨h1, h2⟩ := (cell_eq_iff hσ).1 hz
    simp only [subcell] at h1 h2
    push_cast at h1 h2
    have key (x : ℝ) (n e e' : ℕ) (m : ℤ) (hx : (n * m + e : ℝ) * σ ≤ x)
        (hx' : x < (n * m + e + 1 : ℝ) * σ) (h : (L : ℤ) ≤ |(e' : ℤ) - e|) :
        L * σ / 2 ≤ |x - (((n * m + e' : ℤ) : ℝ) + 1 / 2) * σ| := by
      have h3 : (L : ℝ) ≤ |(e' : ℝ) - e| := by exact_mod_cast h
      have h4 := mul_le_mul_of_nonneg_right hL' hσ.le
      push_cast
      rcases le_abs.1 h3 with h5 | h5 <;> have h6 := mul_le_mul_of_nonneg_right h5 hσ.le
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    have h3 : L * σ / 2 ≤ ‖z - cellCenter σ (subcell B a d')‖ := by
      rcases hd'.2 with h | h
      · exact (key _ B _ _ _ h1.1 h1.2 h).trans
          (Complex.abs_re_le_norm (z - cellCenter σ (subcell B a d')))
      · exact (key _ B _ _ _ h2.1 h2.2 h).trans
          (Complex.abs_im_le_norm (z - cellCenter σ (subcell B a d')))
    rw [← inv_div (L * σ) 2]
    exact inv_anti₀ (by positivity) (h3.trans (le_max_left _ _))
  have h1 := sum_le_card_nsmul _ _ _ hnearle
  have h2 := sum_le_card_nsmul _ _ _ hfarle
  rw [nsmul_eq_mul] at h1 h2
  rw [← sum_filter_add_sum_filter_not S near]
  calc _ ≤ (2 * L : ℝ) ^ 2 * (4 / σ) + #S * (2 / (L * σ)) :=
        add_le_add
          (h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_le _ _) (by positivity)))
    _ = _ := by field_simp; ring

/-- If `16 B ρ > 1`, then the grid squares of side `ρ` that meet the disc of radius `1 / 2` about
`0` have indices of absolute value at most `8 B`. -/
private theorem cell_mem_Icc {B : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (h : 1 / 16 < B * ρ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) :
    cell ρ z ∈ Icc (-(8 * B : ℤ)) (8 * B) ×ˢ Icc (-(8 * B : ℤ)) (8 * B) := by
  have key (y : ℝ) (hy : |y| ≤ 1 / 2) : ⌊y / ρ⌋ ∈ Icc (-(8 * B : ℤ)) (8 * B) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    rw [mem_Icc, Int.le_floor, le_div_iff₀ hρ, Int.floor_le_iff, div_lt_iff₀ hρ]
    push_cast
    constructor <;> linarith
  exact mem_product.2
    ⟨key _ ((Complex.abs_re_le_norm _).trans hz), key _ ((Complex.abs_im_le_norm _).trans hz)⟩

/-- The `(2 b) ^ 2` middle squares in a square divided into `(4 b) ^ 2` squares. -/
private def middle (b : ℕ) : Finset (Fin (4 * b) × Fin (4 * b)) :=
  univ.filter (fun d : Fin (4 * b) => b ≤ (d : ℕ) ∧ (d : ℕ) < 3 * b) ×ˢ
    univ.filter fun d : Fin (4 * b) => b ≤ (d : ℕ) ∧ (d : ℕ) < 3 * b

private theorem card_middle (b : ℕ) : #(middle b) = (2 * b) ^ 2 := by
  have h : (univ.filter fun d : Fin (4 * b) => b ≤ (d : ℕ) ∧ (d : ℕ) < 3 * b).map
      Fin.valEmbedding = Ico b (3 * b) := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨fun ⟨d, hd, h⟩ => h ▸ hd, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
  rw [middle, card_product, ← card_map Fin.valEmbedding, h, Nat.card_Ico, sq,
    show 3 * b - b = 2 * b by omega]

end Grid

section Decay

open Metric Real Finset

/-- The grid square of side `ρ` with index `a` *decays at level `i`*: at each point `z` of the
square, `u z` is at most `(1 - c₀ / 48 ^ i) M` for each bound `M` of `u` on `D(z, 6 ρ)`, provided
that this disc lies in the closed unit disc. -/
private def DecaysAt (u : ℂ → ℝ) (c₀ ρ : ℝ) (a : ℤ × ℤ) (i : ℕ) : Prop :=
  ∀ z, cell ρ z = a → closedBall z (6 * ρ) ⊆ closedBall 0 1 →
    ∀ M, (∀ w ∈ closedBall z (6 * ρ), u w ≤ M) → u z ≤ (1 - c₀ / 48 ^ i) * M

/-- If the subsquares in a nonempty set `S` decay at level `i'` and the numerical condition `hle`
holds, then the square decays at level `i`. -/
private theorem decaysAt_of_forall {u : ℂ → ℝ} (hu : IsHarmonicOffZeros u) {B : ℕ} (hB : 2 ≤ B)
    {σ c₀ Λ : ℝ} (hσ : 0 < σ) (hc : 0 < c₀) (hc' : c₀ * log (16 * B) ≤ 1 / 2) {a : ℤ × ℤ}
    {i i' : ℕ} {S : Finset (Fin B × Fin B)} (hS : S.Nonempty)
    (hdecay : ∀ d ∈ S, DecaysAt u c₀ σ (subcell B a d) i')
    (hΛ : ∀ d ∈ S, ∀ z, cell σ z = subcell B a d →
      ∑ d' ∈ S, (max ‖z - cellCenter σ (subcell B a d')‖ (σ / 4))⁻¹ ≤ Λ)
    (hle : 6 * σ * (c₀ / 48 ^ i / #S) * Λ ≤ c₀ / 48 ^ i' / 2) :
    DecaysAt u c₀ (B * σ) a i := by
  intro z₀ hz₀a hz₀ M hM
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : 0 < B := by omega
  have hl : 0 < B * σ := by positivity
  have hcard : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hsub : ∀ d ∈ S, ∀ z, cell σ z = subcell B a d →
      closedBall z (6 * σ) ⊆ closedBall z₀ (6 * (B * σ)) := by
    intro d _ z hz
    have h1 := norm_sub_le_of_cell_eq hl ((cell_mul_eq hB0 hz).trans hz₀a.symm)
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm]
    nlinarith
  have hmul : c₀ / 48 ^ i / #S * #S = c₀ / 48 ^ i := div_mul_cancel₀ _ hcard
  rw [← hmul]
  refine hu.le_of_forall_le hσ (by nlinarith) (by positivity) (φ := c₀ / 48 ^ i') (by positivity)
    hz₀ S (fun d => cellCenter σ (subcell B a d)) (fun d => {z | cell σ z = subcell B a d})
    (fun d _ => norm_sub_le_of_cell_eq hl (hz₀a.trans (cell_cellCenter hB0 hσ a d).symm))
    (fun d _ z hz => lt_norm_sub_cellCenter hσ hz) hsub
    (fun d hd z hz => hdecay d hd z hz ((hsub d hd z hz).trans hz₀)) hΛ hle ?_ hM
  rw [hmul, show 16 * (B * σ) / σ = 16 * B by field_simp]
  have hlog : 0 ≤ log (16 * (B : ℝ)) := log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_right (div_le_self hc.le (one_le_pow₀ (by norm_num))) hlog).trans hc'

/-- If one subsquare decays at level `i`, then the square decays at level `i + 1`. -/
private theorem decaysAt_of_subsquare {u : ℂ → ℝ} (hu : IsHarmonicOffZeros u) {B : ℕ}
    (hB : 2 ≤ B) {σ c₀ : ℝ} (hσ : 0 < σ) (hc : 0 < c₀) (hc' : c₀ * log (16 * B) ≤ 1 / 2)
    {a : ℤ × ℤ} {d : Fin B × Fin B} {i : ℕ} (h : DecaysAt u c₀ σ (subcell B a d) i) :
    DecaysAt u c₀ (B * σ) a (i + 1) := by
  refine decaysAt_of_forall hu hB hσ hc hc' (i' := i) (singleton_nonempty d) (by simpa using h)
    (Λ := 4 / σ) (fun d' _ z _ => ?_) (le_of_eq ?_)
  · rw [sum_singleton, ← inv_div σ 4]
    exact inv_anti₀ (by positivity) (le_max_right _ _)
  · rw [card_singleton, pow_succ]
    field_simp
    norm_num

/-- If `18432 * 2304 ^ 2` subsquares decay at level `i + 1`, then the square decays at
level `i`. -/
private theorem decaysAt_of_many_subsquares {u : ℂ → ℝ} (hu : IsHarmonicOffZeros u) {B : ℕ}
    (hB : 2 ≤ B) {σ c₀ : ℝ} (hσ : 0 < σ) (hc : 0 < c₀) (hc' : c₀ * log (16 * B) ≤ 1 / 2)
    {a : ℤ × ℤ} {i : ℕ} {S : Finset (Fin B × Fin B)}
    (hS : ∀ d ∈ S, DecaysAt u c₀ σ (subcell B a d) (i + 1)) (hcard : #S = 18432 * 2304 ^ 2) :
    DecaysAt u c₀ (B * σ) a i := by
  have hcard' : (#S : ℝ) = 18432 * 2304 ^ 2 := by exact_mod_cast hcard
  refine decaysAt_of_forall hu hB hσ hc hc' (card_pos.1 (by omega)) hS
    (fun d _ z hz => sum_inv_le hσ a S (L := 2304) (by norm_num) d hz) (le_of_eq ?_)
  rw [hcard', pow_succ (48 : ℝ) i]
  field_simp
  norm_num

/-- If all subsquares of a square decay at level `0`, `p` lies in one of the middle subsquares and
`u ≤ M` on the disc of radius `b σ` about `p`, then `u ≤ (1 - c₀) ^ t M` on the disc of radius
`(b - 6 t) σ` about `p`. -/
private theorem le_of_all_subsquares {u : ℂ → ℝ} {b : ℕ} {σ c₀ M : ℝ} (hσ : 0 < σ) {a : ℤ × ℤ}
    (h : ∀ d, DecaysAt u c₀ σ (subcell (4 * b) a d) 0) {p : ℂ} {d : Fin (4 * b) × Fin (4 * b)}
    (hd : d ∈ middle b) (hp : cell σ p = subcell (4 * b) a d)
    (hball : closedBall p (b * σ) ⊆ closedBall 0 1) (hM : ∀ w ∈ closedBall p (b * σ), u w ≤ M)
    (t : ℕ) : ∀ w ∈ closedBall p ((b - 6 * t) * σ), u w ≤ (1 - c₀) ^ t * M := by
  simp only [middle, mem_product, mem_filter, mem_univ, true_and] at hd
  obtain ⟨⟨hd1, hd2⟩, hd3, hd4⟩ := hd
  have hb : 0 < 4 * b := by omega
  have hsub (t : ℕ) : closedBall p ((b - 6 * t) * σ) ⊆ closedBall p (b * σ) :=
    closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t]) hσ.le)
  -- the disc of radius `b σ` about `p` lies in the square with index `a`
  have hcell : ∀ w ∈ closedBall p (b * σ), cell ((4 * b : ℕ) * σ) w = a := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    obtain ⟨h1, h2⟩ := (cell_eq_iff hσ).1 hp
    have hre := abs_le.1 ((Complex.abs_re_le_norm (w - p)).trans hw)
    have him := abs_le.1 ((Complex.abs_im_le_norm (w - p)).trans hw)
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    simp only [subcell] at h1 h2
    push_cast at h1 h2
    have m1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hd1) hσ.le
    have m2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Nat.succ_le_iff.2 hd2)) hσ.le
    have m3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hd3) hσ.le
    have m4 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Nat.succ_le_iff.2 hd4)) hσ.le
    push_cast at m2 m4
    rw [cell_eq_iff (by positivity)]
    push_cast
    constructor <;> constructor <;> linarith
  induction t with
  | zero => simpa using hM
  | succ t ih =>
    intro w hw
    obtain ⟨e, he⟩ := exists_cell_eq_subcell hb σ w
    rw [hcell w (hsub _ hw)] at he
    have hsub' : closedBall w (6 * σ) ⊆ closedBall p ((b - 6 * t) * σ) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hw
      push_cast at hw
      linarith
    have h1 := h e w he ((hsub'.trans (hsub t)).trans hball) _ fun v hv => ih v (hsub' hv)
    rw [pow_zero, div_one] at h1
    rw [pow_succ']
    linarith

end Decay

section Counting

open Finset

open scoped Classical in
/-- **Weighted count over a tree.** A node `a` of scale `s + 1` has the nodes `child a d`, `d : δ`,
of scale `s` as children, and `addr s j` is the ancestor of `j : ι` of scale `s`; distinct `j` have
distinct ancestors of scale `0`. A property `P s a i` of the nodes `a` of scale `s`, with a level
`i`, holds at every level for the ancestors of scale `0`; it holds for a node at level `i + 1` if it
holds for one child at level `i`, and at level `i` if it holds for `n₁` children at level `i + 1`.
Suppose that the scale `s` is useful for `j` if `P` holds at level `0` for `addr s j` and all its
siblings and `addr s j` is one of the children in `C`, a quarter of all children. Then the sum of
the weights `q ^ #{t < s | useful t j}` over the `j` below a node of scale `s` is at most
`(#δ - 3 / 4) ^ s`, and it is at most `(#δ - 3 / 4) ^ s / 4 ^ (i + 1)` if `P` fails for the node at
level `i`. -/
private theorem sum_prod_le {ι α δ : Type*} [Fintype ι] [DecidableEq α] [Fintype δ]
    {addr : ℕ → ι → α} {child : α → δ → α} {P : ℕ → α → ℕ → Prop} {C : Finset δ}
    {useful : ℕ → ι → Prop} {n₁ : ℕ} {q : ℝ}
    (htree : ∀ s j a, addr (s + 1) j = a ↔ ∃ d, addr s j = child a d)
    (hchild : ∀ a, Function.Injective (child a)) (haddr : Function.Injective (addr 0))
    (hP : ∀ j i, P 0 (addr 0 j) i) (hloss : ∀ s a d i, P s (child a d) i → P (s + 1) a (i + 1))
    (hgain : ∀ s a i, n₁ ≤ #{d | P s (child a d) (i + 1)} → P (s + 1) a i)
    (huseful : ∀ s j a, (∀ d, P s (child a d) 0) → ∀ d ∈ C, addr s j = child a d → useful s j)
    (hn₁ : 16 * n₁ ≤ Fintype.card δ) (hC : (Fintype.card δ : ℝ) = 4 * #C) (hq0 : 0 ≤ q)
    (hq : 3 ≤ (Fintype.card δ : ℝ) * (1 - q)) (s : ℕ) (a : α) :
    ∑ j with addr s j = a, ∏ t ∈ range s, (if useful t j then q else 1) ≤
        ((Fintype.card δ : ℝ) - 3 / 4) ^ s ∧
      ∀ i, ¬ P s a i → ∑ j with addr s j = a, ∏ t ∈ range s, (if useful t j then q else 1) ≤
        ((Fintype.card δ : ℝ) - 3 / 4) ^ s * (1 / 4) ^ (i + 1) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, (Fintype.card δ : ℝ) = D := ⟨_, rfl⟩
  have hn₁' : 16 * (n₁ : ℝ) ≤ D := by rw [← hD]; exact_mod_cast hn₁
  rw [hD] at hC hq ⊢
  have hD3 : 3 ≤ D := by
    have : 0 ≤ D := by rw [← hD]; positivity
    nlinarith
  have hD0 : 0 < D - 3 / 4 := by linarith
  have hq1 : q ≤ 1 := by nlinarith
  have hw0 (t : ℕ) (j : ι) : 0 ≤ if useful t j then q else 1 := by split_ifs <;> linarith
  have hw1 (t : ℕ) (j : ι) : (if useful t j then q else 1) ≤ 1 := by split_ifs <;> linarith
  induction s generalizing a with
  | zero =>
    simp only [range_zero, prod_empty, sum_const, nsmul_eq_mul, mul_one, pow_zero, one_mul]
    refine ⟨?_, fun i hi => ?_⟩
    · refine Nat.cast_le_one.2 (card_le_one.2 fun j hj j' hj' => haddr ?_)
      rw [(mem_filter.1 hj).2, (mem_filter.1 hj').2]
    · rw [filter_eq_empty_iff.2 fun j _ (hj : addr 0 j = a) => hi (hj ▸ hP j i), card_empty,
        Nat.cast_zero]
      positivity
  | succ s ih =>
    set Z : α → ℝ := fun a =>
      ∑ j with addr s j = a, ∏ t ∈ range s, (if useful t j then q else 1) with hZ
    -- sort the terms by the ancestor of scale `s`
    have hsplit : ∑ j with addr (s + 1) j = a, ∏ t ∈ range (s + 1), (if useful t j then q else 1) =
        ∑ d, ∑ j with addr s j = child a d,
          (∏ t ∈ range s, if useful t j then q else 1) * if useful s j then q else 1 := by
      have h1 : ({j | addr (s + 1) j = a} : Finset ι) =
          univ.biUnion fun d => ({j | addr s j = child a d} : Finset ι) := by
        ext j; simp [htree]
      rw [h1, sum_biUnion fun d _ d' _ hdd' => disjoint_left.2 fun j hj hj' => hdd' <|
        hchild a ((mem_filter.1 hj).2.symm.trans (mem_filter.1 hj').2)]
      simp only [prod_range_succ]
    rw [hsplit]
    have hle (d : δ) : ∑ j with addr s j = child a d,
        (∏ t ∈ range s, if useful t j then q else 1) * (if useful s j then q else 1) ≤
          Z (child a d) :=
      sum_le_sum fun j _ => mul_le_of_le_one_right (prod_nonneg fun t _ => hw0 t j) (hw1 s j)
    refine ⟨?_, fun i hi => (sum_le_sum fun d _ => hle d).trans ?_⟩
    · by_cases hall : ∀ d, P s (child a d) 0
      · -- `P` holds for all children at level `0`, so a quarter of them carry the factor `q`
        have h1 (d : δ) : ∑ j with addr s j = child a d,
            (∏ t ∈ range s, if useful t j then q else 1) * (if useful s j then q else 1) ≤
              (D - 3 / 4) ^ s - if d ∈ C then (D - 3 / 4) ^ s * (1 - q) else 0 := by
          split_ifs with hd
          · have h2 : ∑ j with addr s j = child a d,
                (∏ t ∈ range s, if useful t j then q else 1) * (if useful s j then q else 1) =
                  Z (child a d) * q := by
              rw [hZ, sum_mul]
              refine sum_congr rfl fun j hj => ?_
              rw [ite_eq_left (huseful s j a hall d hd (mem_filter.1 hj).2)]
            rw [h2]
            linarith [mul_le_mul_of_nonneg_right (ih (child a d)).1 hq0]
          · rw [sub_zero]
            exact (hle d).trans (ih _).1
        refine (sum_le_sum fun d _ => h1 d).trans ?_
        rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul, hD, pow_succ]
        have h2 : 3 / 4 ≤ #C * (1 - q) := by rw [hC] at hq; linarith
        linarith [mul_le_mul_of_nonneg_left h2 (pow_pos hD0 s).le]
      · -- a child for which `P` fails at level `0` has a smaller sum
        push Not at hall
        obtain ⟨d₀, hd₀⟩ := hall
        have h1 : Z (child a d₀) ≤ (D - 3 / 4) ^ s * (1 / 4) := by
          simpa using (ih (child a d₀)).2 0 hd₀
        have h2 : ∑ d ∈ univ.erase d₀, Z (child a d) ≤ (D - 1) * (D - 3 / 4) ^ s := by
          refine (sum_le_card_nsmul _ _ _ fun d _ => (ih (child a d)).1).trans (le_of_eq ?_)
          rw [nsmul_eq_mul, cast_card_erase_of_mem (mem_univ d₀), card_univ, hD]
        refine (sum_le_sum fun d _ => hle d).trans ?_
        rw [← add_sum_erase _ _ (mem_univ d₀), pow_succ]
        linarith
    · -- `P` holds for few children at level `i + 1`, and for none at level `i - 1`
      set S : Finset δ := {d | P s (child a d) (i + 1)} with hS
      have hScard : (#S : ℝ) ≤ n₁ := by
        exact_mod_cast (not_le.1 fun h => hi (hgain s a i h)).le
      have h1 (d : δ) : Z (child a d) ≤ (D - 3 / 4) ^ s * (1 / 4) ^ i := by
        cases i with
        | zero => simpa using (ih (child a d)).1
        | succ i => exact (ih (child a d)).2 i fun h => hi (hloss s a d i h)
      have h2 : ∀ d ∈ Sᶜ, Z (child a d) ≤ (D - 3 / 4) ^ s * (1 / 4) ^ (i + 2) := fun d hd =>
        (ih (child a d)).2 (i + 1) (by simpa [hS] using hd)
      have h3 := (sum_le_card_nsmul S _ _ fun d _ => h1 d).trans_eq (nsmul_eq_mul _ _)
      have h4 := (sum_le_card_nsmul Sᶜ _ _ h2).trans_eq (nsmul_eq_mul _ _)
      have h5 : (#Sᶜ : ℝ) ≤ D := by rw [← hD]; exact_mod_cast card_le_univ _
      rw [← sum_add_sum_compl S]
      calc _ ≤ n₁ * ((D - 3 / 4) ^ s * (1 / 4) ^ i) + D * ((D - 3 / 4) ^ s * (1 / 4) ^ (i + 2)) :=
            add_le_add (h3.trans (mul_le_mul_of_nonneg_right hScard (by positivity)))
              (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
        _ = (D - 3 / 4) ^ s * (1 / 4) ^ (i + 1) * (4 * n₁ + D / 4) := by ring
        _ ≤ (D - 3 / 4) ^ s * (1 / 4) ^ (i + 1) * (D - 3 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring

end Counting

section Conclusion

open Metric Real Finset

/-- Let the grid squares of scale `s` have side `σ s`. The scale `s` is *useful* for `p` if all
subsquares of the square of scale `s + 1` that contains `p` decay at level `0`, and `p` lies in one
of the middle subsquares. -/
private def IsUseful (u : ℂ → ℝ) (c₀ : ℝ) (b : ℕ) (σ : ℕ → ℝ) (p : ℂ) (s : ℕ) : Prop :=
  (∀ d, DecaysAt u c₀ (σ s) (subcell (4 * b) (cell (σ (s + 1)) p) d) 0) ∧
    ∃ d ∈ middle b, cell (σ s) p = subcell (4 * b) (cell (σ (s + 1)) p) d

open scoped Classical in
/-- Each useful scale between `s` and `K` makes `u` smaller near `p` by the factor
`(1 - c₀) ^ T`. -/
private theorem le_pow_card_isUseful {u : ℂ → ℝ} {b : ℕ} (hb : 1 ≤ b) {c₀ : ℝ} {σ : ℕ → ℝ}
    (hσ0 : ∀ s, 0 < σ s) (hσ : ∀ s, σ (s + 1) = (4 * b : ℕ) * σ s) {T : ℕ} (hT : 12 * T ≤ b)
    {p : ℂ} {s K : ℕ} (hsK : s ≤ K) {M : ℝ} (hball : closedBall p (σ K / 4) ⊆ closedBall 0 1)
    (hM : ∀ w ∈ closedBall p (σ K / 4), u w ≤ M) :
    ∀ w ∈ closedBall p (σ s / 4),
      u w ≤ ((1 - c₀) ^ T) ^ #{t ∈ Ico s K | IsUseful u c₀ b σ p t} * M := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  induction K, hsK using Nat.le_induction generalizing M with
  | base => simpa using hM
  | succ K hsK ih =>
    have h1 : σ (K + 1) / 4 = b * σ K := by rw [hσ]; push_cast; ring
    have h2 : closedBall p (σ K / 4) ⊆ closedBall p (σ (K + 1) / 4) :=
      closedBall_subset_closedBall (by rw [h1]; nlinarith [hσ0 K])
    have h3 : Ico s (K + 1) = insert K (Ico s K) := by
      ext t; simp only [mem_Ico, mem_insert]; omega
    rw [h3, filter_insert]
    split_ifs with h
    · obtain ⟨h4, d, hd, hpd⟩ := h
      rw [card_insert_of_notMem (by simp), pow_succ, mul_assoc]
      rw [h1] at hball hM
      refine ih (h2.trans (by rwa [h1])) fun w hw =>
        le_of_all_subsquares (hσ0 K) h4 hd hpd hball hM T w (closedBall_subset_closedBall ?_ hw)
      have hT' : 12 * (T : ℝ) ≤ b := by exact_mod_cast hT
      nlinarith [hσ0 K]
    · exact ih (h2.trans hball) fun w hw => hM w (h2 hw)

/-- The two numerical facts behind the choice of the weights in `sum_prod_le`. -/
private theorem weight_bounds {D : ℝ} (hD : 12 ≤ D) :
    3 ≤ D * (1 - ((1 + 1 / (4 * D)) ^ 16)⁻¹) ∧
      (D - 3 / 4) * (1 + 1 / (4 * D)) ≤ D - 1 / 2 := by
  have hD0 : 0 < D := by linarith
  have h0 : 0 < 1 / (4 * D) := by positivity
  constructor
  · have h1 : 1 + 4 / D ≤ (1 + 1 / (4 * D)) ^ 16 := by
      refine le_trans (le_of_eq ?_) (one_add_mul_le_pow (by linarith) 16)
      push_cast
      field_simp
      ring
    have h2 : (1 + 4 / D)⁻¹ = D / (D + 4) := by field_simp
    have h3 := inv_anti₀ (by positivity) h1
    rw [h2] at h3
    have h4 : D * (D / (D + 4)) ≤ D - 3 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      linarith
    linarith [mul_le_mul_of_nonneg_left h3 hD0.le]
  · have h1 : (D - 3 / 4) * (1 + 1 / (4 * D)) = D - 1 / 2 - 3 / (16 * D) := by field_simp; ring
    have h2 : 0 < 3 / (16 * D) := by positivity
    linarith

open scoped Classical in
/-- If each of the `N` points `c j` has at most `K / 16` useful scales, then `N` is at most a
constant times `(16 b ^ 2 - 1 / 2) ^ K`. -/
private theorem card_le_of_few_useful {u : ℂ → ℝ} (hu : IsHarmonicOffZeros u) {b : ℕ}
    (hb : 1 ≤ b) (hbn : 18432 * 2304 ^ 2 ≤ b ^ 2) {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1)
    (hc' : c₀ * log (16 * (4 * b : ℕ)) ≤ 1 / 2) {σ : ℕ → ℝ} (hσ0 : ∀ s, 0 < σ s)
    (hσ : ∀ s, σ (s + 1) = (4 * b : ℕ) * σ s) {N : ℕ} {c : Fin N → ℂ}
    (hcn : ∀ j, ‖c j‖ ≤ 1 / 2) (hsep : ∀ i j, ‖c i - c j‖ ≤ 1.45 * σ 0 → i = j)
    (hzero : ∀ j w, ‖w - c j‖ ≤ 1.45 * σ 0 → u w = 0) {K : ℕ}
    (hK : 1 / 16 < (4 * b : ℕ) * σ K)
    (hfew : ∀ j, 16 * #{t ∈ range K | IsUseful u c₀ b σ (c j) t} ≤ K) :
    (N : ℝ) ≤ (64 * b + 1) ^ 2 * (16 * (b : ℝ) ^ 2 - 1 / 2) ^ K := by
  have hB0 : 0 < 4 * b := by omega
  have hB2 : 2 ≤ 4 * b := by omega
  have hD : 12 ≤ 16 * (b : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hcard : Fintype.card (Fin (4 * b) × Fin (4 * b)) = 16 * b ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; ring
  have hcard' : (Fintype.card (Fin (4 * b) × Fin (4 * b)) : ℝ) = 16 * (b : ℝ) ^ 2 := by
    rw [hcard]; push_cast; rfl
  obtain ⟨hX1, hX2⟩ := weight_bounds hD
  set X : ℝ := 1 + 1 / (4 * (16 * (b : ℝ) ^ 2)) with hX
  have hX0 : 1 ≤ X := le_add_of_nonneg_right (by positivity)
  have hcount := sum_prod_le (addr := fun s j => cell (σ s) (c j)) (child := subcell (4 * b))
    (P := fun s => DecaysAt u c₀ (σ s)) (C := middle b)
    (useful := fun s j => IsUseful u c₀ b σ (c j) s) (n₁ := 18432 * 2304 ^ 2) (q := (X ^ 16)⁻¹)
    (fun s j a => by
      rw [hσ]
      refine ⟨?_, fun ⟨d, hd⟩ => cell_mul_eq hB0 hd⟩
      rintro rfl
      exact exists_cell_eq_subcell hB0 (σ s) (c j))
    (subcell_injective _)
    (fun i j hij => hsep i j (norm_sub_le_of_cell_eq (hσ0 0) hij))
    (fun j i z hz _ M hM => by
      have h1 : u z = 0 := hzero j z (norm_sub_le_of_cell_eq (hσ0 0) hz)
      have h2 := hM z (mem_closedBall_self (by linarith [hσ0 0]))
      rw [h1] at h2 ⊢
      refine mul_nonneg (sub_nonneg.2 ((div_le_self hc.le ?_).trans hc1)) h2
      exact one_le_pow₀ (by norm_num))
    (fun s a d i h => by rw [hσ]; exact decaysAt_of_subsquare hu hB2 (hσ0 s) hc hc' h)
    (fun s a i h => by
      obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq h
      rw [hσ]
      exact decaysAt_of_many_subsquares hu hB2 (hσ0 s) hc hc'
        (fun d hd => (mem_filter.1 (hS hd)).2) hScard)
    (fun s j a h d hd hj => by
      have h1 : cell (σ (s + 1)) (c j) = a := by rw [hσ]; exact cell_mul_eq hB0 hj
      exact ⟨h1 ▸ h, d, hd, h1 ▸ hj⟩)
    (by rw [hcard]; omega) (by rw [hcard', card_middle]; push_cast; ring) (by positivity)
    (by rw [hcard']; exact hX1) K
  rw [hcard'] at hcount
  -- sum over the squares of scale `K`
  have hsum : ∑ j, ∏ t ∈ range K, (if IsUseful u c₀ b σ (c j) t then (X ^ 16)⁻¹ else 1) ≤
      (64 * b + 1) ^ 2 * (16 * (b : ℝ) ^ 2 - 3 / 4) ^ K := by
    rw [← sum_fiberwise_of_maps_to fun j _ => cell_mem_Icc (hσ0 K) hK (hcn j)]
    refine (sum_le_card_nsmul _ _ _ fun a _ => (hcount a).1).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, card_product, Int.card_Icc,
      show (8 * ((4 * b : ℕ) : ℤ) + 1 - -(8 * ((4 * b : ℕ) : ℤ))).toNat = 64 * b + 1 by omega]
    push_cast
    ring
  have hterm : ∀ j ∈ (univ : Finset (Fin N)), (X ^ K)⁻¹ ≤
      ∏ t ∈ range K, (if IsUseful u c₀ b σ (c j) t then (X ^ 16)⁻¹ else 1) := by
    intro j _
    rw [prod_ite, prod_const, prod_const_one, mul_one, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hX0 (hfew j))
  have hN := (card_nsmul_le_sum _ _ _ hterm).trans hsum
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    mul_assoc, ← mul_pow] at hN
  exact hN.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hX2 K) (by positivity))

/-- If `h ≤ τ ^ m` on `D(p, 2 r)`, where `τ ≤ 1 / B ^ 64`, `K < 16 (m + 1)` and
`1 / (8 r) < B ^ (K + 1)`, then the integral in the problem is at most `r ^ (2 + δ)`. -/
private theorem integral_le_rpow {h : ℂ → ℝ} (hh : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ h z) {p : ℂ}
    (hp : ‖p‖ ≤ 1 / 2) {r δ B τ : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (hδ : δ ≤ 1)
    (hB : 4000 ≤ B) (hτ0 : 0 ≤ τ) (hτ : τ ≤ (B ^ 64)⁻¹) {K m : ℕ} (hK : 64 ≤ K)
    (hK' : 1 / (8 * r) < B ^ (K + 1)) (hm : ∀ w ∈ closedBall p (2 * r), h w ≤ τ ^ m)
    (hKm : K < 16 * (m + 1)) :
    ∫ θ : ℝ in (0 : ℝ)..(2 * π),
      h (p + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ))) ≤ r ^ (2 + δ) := by
  have hB0 : 0 < B := by linarith
  have h1 (θ : ℝ) : p + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ)) ∈
      closedBall p (2 * r) := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (by positivity)]
  have h2 : closedBall p (2 * r) ⊆ closedBall (0 : ℂ) 1 :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have h3 : ∫ θ : ℝ in (0 : ℝ)..(2 * π),
      h (p + (↑(2 * r) : ℂ) * Complex.exp (Complex.I * (↑θ : ℂ))) ≤ τ ^ m * (2 * π) := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := τ ^ m) fun θ _ => ?_).trans_eq (by rw [sub_zero, abs_of_pos two_pi_pos]))
    rw [Real.norm_of_nonneg (hh _ (h2 (h1 θ)))]
    exact hm _ (h1 θ)
  have h4 : τ ^ m ≤ (B ^ (3 * K + 4))⁻¹ := by
    refine (pow_le_pow_left₀ hτ0 hτ m).trans ?_
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have h5 : 1 / (8 * B ^ (K + 1)) ≤ r := by
    rw [div_lt_iff₀ (by positivity)] at hK'
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ (B ^ (3 * K + 4))⁻¹ * (B / 512) := h3.trans
        (mul_le_mul h4 (by linarith [pi_lt_d2]) two_pi_pos.le (by positivity))
    _ = (1 / (8 * B ^ (K + 1))) ^ 3 := by
        rw [div_pow, mul_pow, ← pow_mul, show 3 * K + 4 = (K + 1) * 3 + 1 by ring, pow_succ B]
        field_simp
        norm_num
    _ ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
    _ ≤ r ^ (2 + δ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (by push_cast; linarith)

/-- The problem holds as soon as there are constants `b`, `T` and `c₀` that satisfy the numerical
conditions used above. -/
private theorem conjecture_of_constants {b T : ℕ} {c₀ : ℝ} (hb : 1000 ≤ b)
    (hbn : 18432 * 2304 ^ 2 ≤ b ^ 2) (hc : 0 < c₀) (hc1 : c₀ ≤ 1)
    (hc' : c₀ * log (16 * (4 * b : ℕ)) ≤ 1 / 2) (hT : 12 * T ≤ b)
    (hτ : (1 - c₀) ^ T ≤ (((4 * b : ℕ) : ℝ) ^ 64)⁻¹) : conjecture := by
  classical
  have hbr : (1000 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ((4 * b : ℕ) : ℝ) = B := ⟨_, rfl⟩
  have hBb : B = 4 * b := by rw [← hB]; push_cast; rfl
  rw [hB] at hτ
  have hB4 : 4000 ≤ B := by linarith
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 16 * (b : ℝ) ^ 2 = D := ⟨_, rfl⟩
  have hDB : D = B ^ 2 := by rw [← hD, hBb]; ring
  have hD1 : 1 ≤ D := by rw [hDB]; nlinarith
  have hD0 : 0 < D := by linarith
  have hY : 1 < 1 + 1 / (4 * D) := lt_add_of_pos_right _ (by positivity)
  -- `K₀` is a number of scales for which the count gives a contradiction
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((64 * (b : ℝ) + 1) ^ 2)⁻¹ by positivity)
    (show 1 - 1 / (4 * D) < 1 from sub_lt_self _ (by positivity))
  set δ : ℝ := min (log (1 + 1 / (4 * D)) / log B) (min 1 (1 / (8 * B ^ (K₀ + 64)))) with hδ
  have hδ0 : 0 < δ :=
    lt_min (div_pos (log_pos hY) (log_pos hB1)) (lt_min one_pos (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hBδ : B ^ δ ≤ 1 + 1 / (4 * D) := by
    refine (Real.rpow_le_rpow_of_exponent_le hB1.le (min_le_left _ _)).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hB0, mul_div_cancel₀ _ (log_pos hB1).ne', exp_log (by linarith)]
  refine ⟨δ, hδ0, fun r hr hrδ N hN c hadm h hh => ?_⟩
  -- the number `K` of scales
  have hr1 : B ^ (K₀ + 64) ≤ 1 / (8 * r) := by
    have h1 := hrδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hr2 : (1 : ℝ) ≤ 1 / (8 * r) := (one_le_pow₀ hB1.le).trans hr1
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near hr2 hB1
  have hKK : K₀ + 64 ≤ K := by
    have := (pow_lt_pow_iff_right₀ hB1).1 (hr1.trans_lt hK2)
    omega
  have hr8 : r ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hr2
    linarith
  -- suppose that all the integrals are large
  obtain ⟨hu, hle⟩ := hh.isHarmonicOffZeros
  have hcn (j : Fin N) : ‖c j‖ ≤ 1 / 2 := hadm.1 j _ (by simp [closedDisc, hr.le])
  by_contra! hcon
  set σ : ℕ → ℝ := fun s => r / 2 * B ^ s with hσ
  have hσ0 (s : ℕ) : 0 < σ s := by positivity
  have hσ1 (s : ℕ) : σ (s + 1) = (4 * b : ℕ) * σ s := by rw [hB]; simp only [hσ, pow_succ]; ring
  have hσK : σ K ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity)] at hK1
    simp only [hσ]
    linarith
  have hσK' : 1 / 16 < (4 * b : ℕ) * σ K := by
    rw [div_lt_iff₀ (by positivity)] at hK2
    rw [← hσ1]
    simp only [hσ]
    linarith
  -- then each centre has few useful scales
  have hfew (j : Fin N) : 16 * #{t ∈ range K | IsUseful h c₀ b σ (c j) t} ≤ K := by
    by_contra! hj
    have h1 : #{t ∈ range K | IsUseful h c₀ b σ (c j) t} ≤
        #{t ∈ Ico 1 K | IsUseful h c₀ b σ (c j) t} + 1 := by
      refine (card_le_card (t := insert 0 {t ∈ Ico 1 K | IsUseful h c₀ b σ (c j) t})
        fun t => ?_).trans (card_insert_le _ _)
      simp only [mem_filter, mem_range, mem_insert, mem_Ico]
      rintro ⟨h2, h3⟩
      rcases Nat.eq_zero_or_pos t with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
    have h2 : closedBall (c j) (σ K / 4) ⊆ closedBall 0 1 :=
      closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith [hcn j])
    refine (hcon j).not_ge (integral_le_rpow (m := #{t ∈ Ico 1 K | IsUseful h c₀ b σ (c j) t})
      hu.nonneg (hcn j) hr hr8 hδ1 hB4 (pow_nonneg (by linarith) T) hτ (by omega) hK2
      (fun w hw => ?_) (by omega))
    have h3 := le_pow_card_isUseful (c₀ := c₀) (by omega) hσ0 hσ1 hT (show 1 ≤ K by omega) h2
      (fun w hw => hle w (h2 hw)) w (closedBall_subset_closedBall ?_ hw)
    · rwa [mul_one] at h3
    · simp only [hσ, pow_one]
      nlinarith
  -- compare the bounds for the number of centres
  have hup := card_le_of_few_useful hu (by omega) hbn hc hc1 hc' hσ0 hσ1 hcn
    (fun i j hij => by
      by_contra hne
      refine Set.disjoint_left.1 (hadm.2 i j hne)
        (show c i ∈ closedDisc (c i) r by simp [closedDisc, hr.le]) (hij.trans ?_)
      simp only [hσ, pow_zero]
      linarith)
    (fun j w hw => hh.2.2.1 j w (hw.trans (by simp only [hσ, pow_zero]; linarith))) hσK' hfew
  rw [hD] at hup
  have hlow : (B ^ K) ^ (2 - δ) ≤ (N : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) ?_ (by linarith)).trans hN
    rw [← hB, ← Nat.cast_pow, Nat.cast_le]
    refine Nat.le_floor ?_
    rw [Nat.cast_pow, hB]
    exact hK1.trans (one_div_le_one_div_of_le hr (by linarith))
  have h1 : D ^ K ≤ (N : ℝ) * (1 + 1 / (4 * D)) ^ K := by
    have h2 : (B ^ K) ^ (2 - δ) * (B ^ δ) ^ K = D ^ K := by
      rw [← Real.rpow_natCast (B ^ δ), ← Real.rpow_mul hB0.le, mul_comm δ, Real.rpow_mul hB0.le,
        Real.rpow_natCast, ← Real.rpow_add (by positivity), sub_add_cancel, hDB, Real.rpow_two,
        ← pow_mul, ← pow_mul, mul_comm]
    rw [← h2]
    exact mul_le_mul hlow (pow_le_pow_left₀ (by positivity) hBδ K) (by positivity) (by positivity)
  have h2 : (D - 1 / 2) * (1 + 1 / (4 * D)) ≤ D * (1 - 1 / (4 * D)) := by
    have h3 : (D - 1 / 2) * (1 + 1 / (4 * D)) = D * (1 - 1 / (4 * D)) - 1 / (8 * D) := by
      field_simp; ring
    have h4 : 0 < 1 / (8 * D) := by positivity
    linarith
  have h3 : D ^ K ≤ (64 * (b : ℝ) + 1) ^ 2 * (1 - 1 / (4 * D)) ^ K * D ^ K := by
    refine h1.trans ((mul_le_mul_of_nonneg_right hup (by positivity)).trans ?_)
    rw [mul_assoc, ← mul_pow, mul_assoc, ← mul_pow, mul_comm (1 - _) D]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h2 K) (by positivity)
  have h4 : (1 - 1 / (4 * D)) ^ K ≤ (1 - 1 / (4 * D)) ^ K₀ := by
    refine pow_le_pow_of_le_one ?_ (sub_le_self _ (by positivity)) (by omega)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have h5 : (64 * (b : ℝ) + 1) ^ 2 * (1 - 1 / (4 * D)) ^ K < 1 := by
    have h6 := mul_lt_mul_of_pos_left (h4.trans_lt hK₀)
      (show 0 < (64 * (b : ℝ) + 1) ^ 2 by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at h6
  exact absurd h3 (not_le.2 (mul_lt_of_lt_one_left (by positivity) h5))

-- Carried source audit `UM-02307040-Q001` (see the Moved/ record).

/--
Resolved true: Problem 7.40 of Hayman-Lingham (arXiv:1809.07200v2) asks exactly the Lean
question: closed discs D(z_j,r) disjoint and contained in |z|<=1/2, h harmonic in Omega with h=1
on |z|=1 and h=0 on the discs, and asks for delta>0 with r<=delta and N>=[1/r]^(2-delta)
implying the integral of h(z_j+2re^{i theta}) over [0,2pi] is <= r^(2+delta) for at least one j.
Update 7.40 of the same book states it has been proved by Lewis and Wu. Lean matches clause by
clause (floor, endpoints r<=delta, existential j; mean-value HarmonicOn plus continuity on the
closed disc pins h uniquely by the maximum principle). Polarity holds. The Lewis-Wu paper itself
is paywalled and was not opened; the book update is the explicit maintained record, as accepted
for other moved AMR22 entries. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: W. K. Hayman and E. F. Lingham, Research
Problems in Function Theory, Problem 7.40 and Update 7.40, https://arxiv.org/abs/1809.07200v2;
J. L. Lewis and J.-M. G. Wu, On conjectures of Arakelyan and Littlewood, J. Analyse Math. 50
(1988), 259-283, https://doi.org/10.1007/BF02796126. Moved from
`OpenConjectures/Analysis/AMR22Problem7040`.
-/
public theorem conjecture_holds : conjecture := by
  have hexp (n : ℕ) : (2.7 : ℝ) ^ n ≤ exp n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  refine conjecture_of_constants (b := 10 ^ 6) (T := 83333) (c₀ := 1 / 42) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · have h1 : log (16 * ((4 * 10 ^ 6 : ℕ) : ℝ)) ≤ 21 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact le_trans (by norm_num) (hexp 21)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by norm_num)
  · have h1 : ((4 * 10 ^ 6 : ℕ) : ℝ) ^ 64 ≤ exp (1984 : ℕ) := by
      have h2 : ((4 * 10 ^ 6 : ℕ) : ℝ) ≤ exp (31 : ℕ) := le_trans (by norm_num) (hexp 31)
      refine (pow_le_pow_left₀ (by positivity) h2 64).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      norm_num
    refine ((pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _).trans ?_).trans
      (inv_anti₀ (by positivity) h1)
    rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    norm_num

end Conclusion

end MathlibExt.Analysis.AMR22Problem7040Wanted
