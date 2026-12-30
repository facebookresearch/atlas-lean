/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for the global boundedness of the chemotaxis May–Nowak model

The unit ball of `ℝⁿ` with `n ≥ 1` is a smooth bounded domain, with signed distance `1 - ‖y‖` away
from the origin. The main theorem is applied there to the initial data `u0 = 1`, `v0 = 0`,
`w0 = 1`, first with the saturated conversion rate `s / (1 + s)` in every dimension (`α = 0`), then
with the superlinear rate `s ^ (3 / 2)` in dimension one (`α = 3 / 2`). The last test derives that
two nonnegative classical solutions with the same data agree.
-/

namespace DomainsTest.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Metric Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped ContDiff ENNReal

/-- Distance from a nonzero point to its radial projection on the unit sphere. -/
private lemma dist_radial {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    dist y (‖y‖⁻¹ • y) = |1 - ‖y‖| := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have e : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg y), ← abs_mul,
    abs_of_nonneg (norm_nonneg y), abs_sub_comm 1 ‖y‖]
  congr 1
  field_simp

/-- The signed distance of the unit ball, away from the origin. -/
private lemma signedDist_ball {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    signedDist (ball (0 : EuclideanSpace ℝ (Fin n)) 1) y = 1 - ‖y‖ := by
  have hp : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  unfold signedDist
  rcases lt_or_ge ‖y‖ 1 with h | h
  · have m : ‖y‖⁻¹ • y ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, hp]
      exact lt_irrefl _
    have h1 : infDist y (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = 1 - ‖y‖ := by
      refine le_antisymm ((infDist_le_dist_of_mem m).trans ?_) ((le_infDist ⟨_, m⟩).2 ?_)
      · rw [dist_radial hy, abs_of_pos (by linarith)]
      · intro z hz
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
        have := norm_sub_norm_le z y
        rw [dist_comm, dist_eq_norm]
        linarith
    rw [h1, infDist_zero_of_mem (mem_ball_zero_iff.2 h), sub_zero]
  · have h1 : infDist y (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ‖y‖ - 1 := by
      refine le_antisymm ?_ ((le_infDist ⟨0, mem_ball_self one_pos⟩).2 ?_)
      · rw [← infDist_closure, closure_ball _ one_ne_zero]
        refine (infDist_le_dist_of_mem (mem_closedBall_zero_iff.2 hp.le)).trans ?_
        rw [dist_radial hy, abs_of_nonpos (by linarith)]
        linarith
      · intro z hz
        rw [mem_ball_zero_iff] at hz
        have := norm_sub_norm_le y z
        rw [dist_eq_norm]
        linarith
    have m : y ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff]
      exact not_lt.2 h
    rw [h1, infDist_zero_of_mem m]
    ring

/-- The unit ball is a smooth bounded domain. -/
private lemma isSmoothBoundedDomain_ball {n : ℕ} :
    IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h0 : ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin n)) 1), x ≠ 0 := by
    intro x hx
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
    rintro rfl
    simp at hx
  refine ⟨isOpen_ball, ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball 0 1).isPreconnected⟩,
    isBounded_ball, ⟨0, mem_ball_self one_pos⟩, {0}ᶜ,
    isOpen_compl_singleton, h0, ?_, fun x hx => ?_⟩
  · exact (contDiffOn_const.sub (contDiffOn_id.norm ℝ fun x hx => hx)).congr
      fun x hx => signedDist_ball hx
  · have hx0 := h0 x hx
    have e : signedDist (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =ᶠ[nhds x] fun y => 1 - ‖y‖ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy using signedDist_ball hy
    have nt : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨x, 0, hx0⟩
    rw [gradient, LinearIsometryEquiv.norm_map, e.fderiv_eq, fderiv_const_sub, norm_neg]
    exact norm_fderiv_norm ((contDiffAt_norm ℝ hx0 (n := 1)).differentiableAt one_ne_zero)

/-- The zero function lies in `W^{1,∞}`. -/
private lemma memW1InftyOn_zero {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemW1InftyOn Ω fun _ => 0 :=
  ⟨MemLp.zero, fun _ => ⟨fun _ => 0, MemLp.zero, fun φ _ => by simp⟩⟩

/-- Saturated conversion in every dimension: with initial data `(u0, v0, w0) = (1, 0, 1)`, there
exists a nonnegative global classical solution, and it stays uniformly bounded in time. -/
example {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsClassicalSolution (ball 0 1) (fun s => s / (1 + s)) κ (fun _ => 1) (fun _ => 0) (fun _ => 1)
        u v w ∧ IsNonnegativeSolution (ball 0 1) u v w ∧ IsBoundedSolution (ball 0 1) u v w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, v, w, h1, h2, h3, -⟩ := exists_unique_globalBounded_of_subcritical hn (ball 0 1)
    isSmoothBoundedDomain_ball (fun s => s / (1 + s)) κ 0 hκ
    (contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun s hs => by
      have : (0 : ℝ) ≤ s := hs
      change (1 : ℝ) + s ≠ 0
      positivity)
    (fun s hs => div_nonneg hs (add_nonneg zero_le_one hs)) (by simp) 1 one_pos
    (fun s hs => by
      rw [Real.rpow_zero, mul_one, div_le_one (by linarith)]
      linarith)
    (by positivity) (fun _ => 1) (fun _ => 0) (fun _ => 1) continuousOn_const
    (fun _ _ => zero_le_one) (memW1InftyOn_zero _) continuousOn_const (fun _ _ => le_rfl)
    continuousOn_const fun _ _ => zero_le_one
  exact ⟨u, v, w, h1, h2, h3⟩

/-- Superlinear conversion in dimension one does not blow up. -/
example (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ u v w : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
      IsClassicalSolution (ball 0 1) (fun s => s ^ (3 / 2 : ℝ)) κ (fun _ => 1) (fun _ => 0)
        (fun _ => 1) u v w ∧ IsNonnegativeSolution (ball 0 1) u v w ∧
        IsBoundedSolution (ball 0 1) u v w := by
  obtain ⟨u, v, w, h1, h2, h3, -⟩ := exists_unique_globalBounded_of_subcritical le_rfl (ball 0 1)
    isSmoothBoundedDomain_ball (fun s => s ^ (3 / 2 : ℝ)) κ (3 / 2) hκ
    (Real.contDiff_rpow_const_of_le (by norm_num)).contDiffOn
    (fun s hs => Real.rpow_nonneg hs _) (Real.zero_rpow (by norm_num)) 1 one_pos
    (fun s _ => (one_mul _).ge) (by norm_num) (fun _ => 1) (fun _ => 0) (fun _ => 1)
    continuousOn_const (fun _ _ => zero_le_one) (memW1InftyOn_zero _) continuousOn_const
    (fun _ _ => le_rfl) continuousOn_const fun _ _ => zero_le_one
  exact ⟨u, v, w, h1, h2, h3⟩

/-- Two nonnegative classical solutions of the mass-action model in dimension one with the same
initial data agree on all three components. -/
example {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsSmoothBoundedDomain Ω)
    {u0 v0 w0 : EuclideanSpace ℝ (Fin 1) → ℝ} (cu : ContinuousOn u0 (closure Ω))
    (pu : ∀ x ∈ closure Ω, 0 ≤ u0 x) (mv : MemW1InftyOn Ω v0) (cv : ContinuousOn v0 (closure Ω))
    (pv : ∀ x ∈ closure Ω, 0 ≤ v0 x) (cw : ContinuousOn w0 (closure Ω))
    (pw : ∀ x ∈ closure Ω, 0 ≤ w0 x) {u v w u' v' w' : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (h : IsClassicalSolution Ω (fun s => s) 1 u0 v0 w0 u v w) (p : IsNonnegativeSolution Ω u v w)
    (h' : IsClassicalSolution Ω (fun s => s) 1 u0 v0 w0 u' v' w')
    (p' : IsNonnegativeSolution Ω u' v' w') :
    EqOn u u' (closure Ω ×ˢ Ici 0) ∧ EqOn v v' (closure Ω ×ˢ Ici 0) ∧
      EqOn w w' (closure Ω ×ˢ Ici 0) := by
  obtain ⟨_, _, _, -, -, -, q⟩ := exists_unique_globalBounded_of_subcritical le_rfl Ω hΩ
    (fun s => s) 1 1 zero_le_one contDiffOn_id (fun s hs => hs) rfl 1 one_pos
    (fun s _ => by rw [Real.rpow_one, one_mul]) (by norm_num) u0 v0 w0 cu pu mv cv pv cw pw
  refine ⟨fun z hz => ((q u v w h p).1 hz).trans ((q u' v' w' h' p').1 hz).symm,
    fun z hz => ((q u v w h p).2.1 hz).trans ((q u' v' w' h' p').2.1 hz).symm,
    fun z hz => ((q u v w h p).2.2 hz).trans ((q u' v' w' h' p').2.2 hz).symm⟩

end DomainsTest.Biology.Epidemiology.ChemotaxisMayNowakBoundedness
