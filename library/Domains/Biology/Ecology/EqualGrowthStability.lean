/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EqualGrowthDensityGame
import Domains.Biology.Dynamics.ReplicatorStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability in density and frequency coordinates

Stability is relative to the nonnegative, positive-total states for the density game
and to the simplex for the replicator equation. Neither relative domain omits its axes.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2, <https://doi.org/10.1016/j.jtbi.2013.05.029> (not read; unverified).
-/

@[expose] public noncomputable section

open Filter Set Topology Matrix
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Demography.LifeTable
open MathlibExt.Biology.Dynamics.Replicator
open Domains.Biology.Ecology.DensityGame

namespace Domains.Biology.Ecology.EqualGrowthDensityGame

local notation "V" => Fin 2 → ℝ
local notation "Pay" => Matrix (Fin 2) (Fin 2) ℝ

variable {A : Pay} {r : ℝ} {e : V} {x y : ℝ → V}

/-- A forward density trajectory of the two-strategy game with both growth rates `r`,
starting at a nonnegative population of positive total. -/
def DensityPath (r : ℝ) (A : Pay) (x : ℝ → V) : Prop :=
  IsValidPopulation (x 0) ∧ IsForwardSolution (field (fun _ => r) A) x

/-- A replicator solution for the two-strategy payoff matrix `A`, starting on the simplex. -/
def FrequencyPath (A : Pay) (y : ℝ → V) : Prop :=
  ((∀ i, 0 ≤ y 0 i) ∧ ∑ i, y 0 i = 1) ∧ IsSolution (fun v => A *ᵥ v) y

/-- Lyapunov stability for two-coordinate trajectories in the sup metric: for each
`ε > 0`, all paths starting sufficiently close to `e` stay within `ε` at every `t ≥ 0`. -/
def Stable (paths : (ℝ → V) → Prop) (e : V) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, paths x → dist (x 0) e < δ → ∀ t ≥ 0, dist (x t) e < ε

/-- Local attraction in the sup metric: all paths in this family of two-coordinate
trajectories starting sufficiently close to `e` tend to it as time tends to infinity. -/
def Attracting (paths : (ℝ → V) → Prop) (e : V) : Prop :=
  ∃ δ > 0, ∀ x, paths x → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

private def invTotal (x : V) := 1 / ∑ i, x i

private def recover (p : (Fin 2 → ℝ) × ℝ) : V := fun i => p.1 i / p.2

private theorem recover_eq (he : IsValidPopulation e) :
    recover (populationShare e, invTotal e) = e := by
  funext i
  exact (div_div_div_cancel_right₀ he.sum_pos.ne' (e i) 1).trans (div_one _)

private theorem cont_recover (he : IsValidPopulation e) :
    ContinuousAt recover (populationShare e, invTotal e) := by
  have hp : invTotal e ≠ 0 := (one_div_pos.mpr he.sum_pos).ne'
  refine continuousAt_pi.2 fun i => ?_
  exact ((continuous_apply i).comp continuous_fst).continuousAt.div continuousAt_snd hp

private theorem cont_share (he : IsValidPopulation e) : ContinuousAt populationShare e := by
  refine continuousAt_pi.2 fun i => ?_
  exact (continuous_apply i).continuousAt.div (by simp only [Fin.sum_univ_two]; fun_prop)
    he.sum_pos.ne'

private theorem cont_invTotal (he : IsValidPopulation e) : ContinuousAt invTotal e := by
  unfold invTotal
  exact continuousAt_const.div (by simp only [Fin.sum_univ_two]; fun_prop) he.sum_pos.ne'

private theorem pressure_eq (hr : 0 < r) (hA : ∀ i j, 0 < A i j) (he : IsValidPopulation e)
    (hrest : field (fun _ => r) A e = 0) : pressure A (populationShare e 0) = invTotal e := by
  have hs : IsForwardSolution (field (fun _ => r) A) (fun _ => e) := by
    intro t _
    rw [hrest]
    exact hasDerivAt_const t e
  have h := (frequency_equation hr hA hs he).2.2.2 0 le_rfl
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.unique (hasDerivAt_const _ _))).resolve_left hr.ne')

-- A constant band traps the inverse total if it contains the initial value and the input.
private theorem band {w H : ℝ → ℝ} {a δ : ℝ} (hr : 0 < r)
    (hw : ∀ t ≥ 0, HasDerivAt w (r * (H t - w t)) t) (h0 : dist (w 0) a < δ)
    (hH : ∀ t ≥ 0, dist (H t) a < δ) (t : ℝ) (ht : 0 ≤ t) : dist (w t) a ≤ δ := by
  simp only [Real.dist_eq, abs_lt] at h0 hH
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := nonneg_of_derivative_nonneg_below_zero (a := 0) (b := t)
      (u := fun s => w s - (a - δ)) (u' := fun s => r * (H s - w s))
      (fun s hs => (hw s hs.1).sub_const _) (by linarith) (fun s hs h =>
        mul_nonneg hr.le (by linarith [(hH s hs.1).1])) t ⟨ht, le_rfl⟩
    linarith
  · have h := nonneg_of_derivative_nonneg_below_zero (a := 0) (b := t)
      (u := fun s => a + δ - w s) (u' := fun s => -(r * (H s - w s)))
      (fun s hs => (hw s hs.1).const_sub _) (by linarith) (fun s hs h =>
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith [(hH s hs.1).2])))
      t ⟨ht, le_rfl⟩
    linarith

/-- Every density path has a replicator solution with the same initial frequencies. -/
theorem DensityPath.frequency (hx : DensityPath r A x) :
    ∃ y, FrequencyPath A y ∧ y 0 = populationShare (x 0) := by
  have h := And.intro (fun i => (populationShare_mem_Icc hx.1 i).1)
    (sum_populationShare hx.1.sum_pos.ne')
  obtain ⟨y, hy, hs⟩ := exists_isSolution_mulVec A h
  exact ⟨y, ⟨hy.symm ▸ h, hs⟩, hy⟩

-- Lift at the fixed total of the equilibrium, preserving any prescribed initial frequency.
private theorem lift_near (hr : 0 < r) (hA : ∀ i j, 0 < A i j) (he : IsValidPopulation e)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ y, FrequencyPath A y → dist (y 0) (populationShare e) < η →
      ∃ x, DensityPath r A x ∧ dist (x 0) e < δ ∧ y 0 = populationShare (x 0) := by
  let T := ∑ i, e i
  have hp : 0 < T := he.sum_pos
  have hc : Continuous (fun v : V => T • v) := by fun_prop
  have hfix : T • populationShare e = e := by
    funext i
    exact mul_div_cancel₀ _ hp.ne'
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := populationShare e)) δ hδ
  refine ⟨η, hη, fun y hy hnear => ?_⟩
  have hs : ∑ i, (T • y 0) i = T := by simp [← Finset.mul_sum, hy.1.2]
  have hv : IsValidPopulation (T • y 0) :=
    ⟨fun i => mul_nonneg hp.le (hy.1.1 i), hs.symm ▸ hp⟩
  obtain ⟨x, hx, hd⟩ := exists_density hr hA hv
  refine ⟨x, ⟨hx.symm ▸ hv, hd⟩, ?_, ?_⟩
  · simpa only [hx, hfix] using hclose hnear
  · rw [hx]
    funext i
    rw [populationShare, hs, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hp.ne']

/-- For equal positive growth and positive payoffs, a density trajectory tends to a
nonnegative positive-total equilibrium exactly when a replicator solution with matching
initial frequencies tends to its frequencies. Neither starting point needs full support.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem limit_iff (hr : 0 < r) (hA : ∀ i j, 0 < A i j) (he : IsValidPopulation e)
    (hrest : field (fun _ => r) A e = 0) (hx : DensityPath r A x) (hy : FrequencyPath A y)
    (h0 : y 0 = populationShare (x 0)) :
    Tendsto x atTop (𝓝 e) ↔ Tendsto y atTop (𝓝 (populationShare e)) := by
  obtain ⟨τ, hτ0, hm, htop, hsurj, _, heq⟩ := frequency_clock hr hA hx.2 hx.1
  have eq := heq y hy.2 h0
  constructor
  · intro h
    have hu := (cont_share he).tendsto.comp h
    rw [Metric.tendsto_atTop] at hu ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hu ε hε
    let a := max T 0
    refine ⟨τ a, fun s hs => ?_⟩
    have hpos : 0 ≤ a := le_max_right _ _
    have hs0 : 0 ≤ s := hτ0 ▸ (hm.monotoneOn self_mem_Ici hpos hpos).trans hs
    obtain ⟨t, ht, rfl⟩ := hsurj hs0
    have hle : a ≤ t := le_of_not_gt (fun hgt => (hm ht hpos hgt).not_ge hs)
    rw [← eq t ht]
    exact hT t ((le_max_left _ _).trans hle)
  · intro h
    have hu : Tendsto (fun t => populationShare (x t)) atTop (𝓝 (populationShare e)) :=
      (h.comp htop).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (eq t ht).symm)
    have hH := (pressure_continuousAt hA (populationShare_mem_Icc he 0)).tendsto.comp
      (tendsto_pi_nhds.mp hu 0)
    rw [pressure_eq hr hA he hrest] at hH
    obtain ⟨hv, _, _, hd⟩ := frequency_equation hr hA hx.2 hx.1
    have hw : Tendsto (fun s => invTotal (x s)) atTop (𝓝 (invTotal e)) :=
      tendsto_of_hasDerivAt_mul_sub hr hd hH
    have hlim := (cont_recover he).tendsto.comp (hu.prodMk_nhds hw)
    rw [recover_eq he] at hlim
    exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => recover_eq (hv t ht))

private theorem stable_of_frequency (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (he : IsValidPopulation e) (hrest : field (fun _ => r) A e = 0)
    (h : Stable (FrequencyPath A) (populationShare e)) : Stable (DensityPath r A) e := by
  intro ε hε
  obtain ⟨a, ha, hout⟩ := Metric.continuousAt_iff.mp (cont_recover he) ε hε
  obtain ⟨b, hb, hH⟩ := Metric.continuousAt_iff.mp (pressure_continuousAt hA
    (populationShare_mem_Icc he 0)) (a / 2) (by positivity)
  obtain ⟨d, hd, hst⟩ := h (min a b) (lt_min ha hb)
  obtain ⟨d₁, hd₁, hs⟩ := Metric.continuousAt_iff.mp (cont_share he) d hd
  obtain ⟨d₂, hd₂, hw⟩ := Metric.continuousAt_iff.mp (cont_invTotal he) (a / 2) (by positivity)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun x hx hnear t ht => ?_⟩
  obtain ⟨y, hy, h0⟩ := hx.frequency
  obtain ⟨τ, hτ0, hm, _, _, _, heq⟩ := frequency_clock hr hA hx.2 hx.1
  have hfreq (s : ℝ) (hs0 : 0 ≤ s) :
      dist (populationShare (x s)) (populationShare e) < min a b := by
    rw [heq y hy.2 h0 s hs0]
    exact hst y hy (h0 ▸ hs (lt_min_iff.mp hnear).1) _
      (hτ0 ▸ hm.monotoneOn self_mem_Ici hs0 hs0)
  obtain ⟨hv, _, _, hder⟩ := frequency_equation hr hA hx.2 hx.1
  have hbound : dist (invTotal (x t)) (invTotal e) ≤ a / 2 := by
    refine band hr hder (hw (lt_min_iff.mp hnear).2) (fun s hs0 => ?_) t ht
    rw [← pressure_eq hr hA he hrest]
    exact hH ((dist_le_pi_dist _ _ 0).trans_lt (lt_min_iff.mp (hfreq s hs0)).2)
  have hdist :
      dist (populationShare (x t), invTotal (x t)) (populationShare e, invTotal e) < a := by
    rw [Prod.dist_eq]
    exact max_lt (lt_min_iff.mp (hfreq t ht)).1 (hbound.trans_lt (half_lt_self ha))
  simpa only [recover_eq he, recover_eq (hv t ht)] using hout hdist

/-- The frequency map bijects nonnegative nonzero equilibria with replicator rest
points in the simplex. It preserves and reflects Lyapunov stability and local attraction.
Stability is relative to the nonnegative positive-total domain and the closed simplex,
respectively. Growth rates are equal and positive, payoffs are positive, and ties are allowed.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem equilibrium_correspondence (hr : 0 < r) (hA : ∀ i j, 0 < A i j) :
    BijOn populationShare {x | (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ field (fun _ => r) A x = 0}
      {y | ((∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1) ∧ IsRestPoint (fun v => A *ᵥ v) y} ∧
    ∀ e, IsValidPopulation e → field (fun _ => r) A e = 0 →
      (Stable (DensityPath r A) e ↔ Stable (FrequencyPath A) (populationShare e)) ∧
      (Attracting (DensityPath r A) e ↔ Attracting (FrequencyPath A) (populationShare e)) := by
  refine ⟨bijOn_populationShare (fun _ => hr) hA, fun e he hrest => ?_⟩
  refine ⟨⟨?_, stable_of_frequency hr hA he hrest⟩, ?_, ?_⟩
  · intro h ε hε
    obtain ⟨a, ha, hs⟩ := Metric.continuousAt_iff.mp (cont_share he) ε hε
    obtain ⟨δ, hδ, hst⟩ := h a ha
    obtain ⟨η, hη, hl⟩ := lift_near hr hA he hδ
    refine ⟨η, hη, fun y hy hnear s hs0 => ?_⟩
    obtain ⟨x, hx, hclose, h0⟩ := hl y hy hnear
    obtain ⟨τ, _, _, _, hsurj, _, heq⟩ := frequency_clock hr hA hx.2 hx.1
    obtain ⟨t, ht, rfl⟩ := hsurj hs0
    rw [← heq y hy.2 h0 t ht]
    exact hs (hst x hx hclose t ht)
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨η, hη, hl⟩ := lift_near hr hA he hδ
    refine ⟨η, hη, fun y hy hnear => ?_⟩
    obtain ⟨x, hx, hclose, h0⟩ := hl y hy hnear
    exact (limit_iff hr hA he hrest hx hy h0).mp (h x hx hclose)
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨η, hη, hs⟩ := Metric.continuousAt_iff.mp (cont_share he) δ hδ
    refine ⟨η, hη, fun x hx hnear => ?_⟩
    obtain ⟨y, hy, h0⟩ := hx.frequency
    exact (limit_iff hr hA he hrest hx hy h0).mpr (h y hy (by rw [h0]; exact hs hnear))

end Domains.Biology.Ecology.EqualGrowthDensityGame
