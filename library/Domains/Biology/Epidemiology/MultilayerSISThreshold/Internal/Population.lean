/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultilayerSISThreshold.Model
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.LongTimeLimit
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ReachableRoot
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Population dynamics of the multi-layer model

For finite classes and patches and `Admissible P`, the population counts of each class solve the
forward equation of its movement generator on `[0, ∞)`, conserve the total count of the class and
converge to a stationary vector that depends linearly on the initial counts. If every initial count
is positive, all counts stay positive for `t ≥ 0`, and the limit is positive exactly at the sink
nodes.

## Main results

* `population_pos`, `population_sum`: positivity and conservation of mass.
* `dist_population_le`: stability of stationary populations.
* `exists_population_limit`: convergence to a stationary vector, linear in the initial counts.
* `limit_pos_iff_sink`: the limit of a positive population is positive exactly at the sink nodes.
* `stationary_unique`: for strongly connected layers, uniqueness at the class totals of a positive
  stationary population.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal

open Matrix Filter Set
open scoped Topology
open ProbabilityTheory (IsRateMatrix)
open WantedExt.Biology.MultilayerSISThresholdWanted

variable {Class Patch : Type*} [Fintype Class] [Fintype Patch] {P : Params Class Patch}

omit [Fintype Class] in
private theorem isRateMatrix_move (hP : Admissible P) (α : Class) : IsRateMatrix (P.move α) :=
  ⟨fun i j hij => hP.1 α i j hij, hP.2.1 α⟩

omit [Fintype Class] in
private theorem populationField_layer (x : Class × Patch → ℝ) (α : Class) (i : Patch) :
    populationField P x (α, i) = ((fun k => x (α, k)) ᵥ* P.move α) i := by
  simp only [populationField, vecMul, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [Fintype Class] in
private theorem populationField_eq_zero_iff {x : Class × Patch → ℝ} :
    populationField P x = 0 ↔ ∀ α, (fun k => x (α, k)) ᵥ* P.move α = 0 := by
  constructor
  · intro h α
    funext i
    rw [← populationField_layer, h]
    rfl
  · intro h
    funext a
    rw [← Prod.mk.eta (p := a), populationField_layer, h]
    rfl

-- The counts of one class solve the forward equation of its movement generator.
private theorem hasDerivWithinAt_layer {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) (α : Class) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t k => x t (α, k)) ((fun k => x t (α, k)) ᵥ* P.move α) (Ici 0) t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  rw [← populationField_layer]
  exact hasDerivWithinAt_pi.1 (hx t ht) (α, i)

/-- For `Admissible P`, population counts that are all positive at time `0` are positive for all
`t ≥ 0`. -/
theorem population_pos (hP : Admissible P) {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) (h0 : ∀ a, 0 < x 0 a) {t : ℝ} (ht : 0 ≤ t)
    (a : Class × Patch) : 0 < x t a :=
  (isRateMatrix_move hP a.1).pos_of_hasDerivWithinAt (hasDerivWithinAt_layer hx a.1)
    (fun k => (h0 (a.1, k)).le) (i := a.2) (h0 a) ht

/-- For `Admissible P`, the total count of each class is conserved for all `t ≥ 0`. -/
theorem population_sum (hP : Admissible P) {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) {t : ℝ} (ht : 0 ≤ t) (α : Class) :
    ∑ i, x t (α, i) = ∑ i, x 0 (α, i) := by
  have hd := hasDerivWithinAt_layer hx α
  have hflow : ProbabilityTheory.IsForwardFlow (fun _ => P.move α) 0 t fun t k => x t (α, k) :=
    ⟨fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self,
      fun s hs => (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)⟩
  exact hflow.sum_eq (fun _ _ i => hP.2.1 α i) t ⟨ht, le_rfl⟩

/-- For `Admissible P` and all `t ≥ 0`, the distance of a population to a stationary vector is at
most the number of patches times its value at time `0`. -/
theorem dist_population_le (hP : Admissible P) {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) {π : Class × Patch → ℝ} (hπ : populationField P π = 0)
    {t : ℝ} (ht : 0 ≤ t) : dist (x t) π ≤ Fintype.card Patch * dist (x 0) π := by
  rw [dist_pi_le_iff (by positivity)]
  intro a
  have h1 := (isRateMatrix_move hP a.1).sum_abs_le_of_hasDerivWithinAt
    (p := fun t k => x t (a.1, k) - π (a.1, k)) (fun s hs => by
      have h2 := (hasDerivWithinAt_layer hx a.1 s hs).sub_const fun k => π (a.1, k)
      have h3 : (fun k => x s (a.1, k) - π (a.1, k)) ᵥ* P.move a.1 =
          (fun k => x s (a.1, k)) ᵥ* P.move a.1 := by
        have : (fun k => x s (a.1, k) - π (a.1, k)) =
          (fun k => x s (a.1, k)) - fun k => π (a.1, k) := rfl
        rw [this, Matrix.sub_vecMul, populationField_eq_zero_iff.1 hπ a.1, sub_zero]
      rw [h3]
      exact h2) ht
  calc dist (x t a) (π a) ≤ ∑ k, |x t (a.1, k) - π (a.1, k)| := by
        rw [Real.dist_eq]
        exact Finset.single_le_sum (f := fun k => |x t (a.1, k) - π (a.1, k)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a.2)
    _ ≤ ∑ k, |x 0 (a.1, k) - π (a.1, k)| := h1
    _ ≤ ∑ _k : Patch, dist (x 0) π := Finset.sum_le_sum fun k _ => by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist (x 0) π (a.1, k)
    _ = Fintype.card Patch * dist (x 0) π := by simp

omit [Fintype Class] in
/-- Every initial vector has a solution of the population equation for all times. -/
theorem exists_population [Finite Class] (P : Params Class Patch) (x₀ : Class × Patch → ℝ) :
    ∃ x : ℝ → Class × Patch → ℝ, x 0 = x₀ ∧ ∀ t, HasDerivAt x (populationField P (x t)) t := by
  have := Fintype.ofFinite Class
  choose p hp0 hp using fun α =>
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => LinearMap.toContinuousLinearMap (Matrix.vecMulLinear (P.move α))) 0
      (fun k => x₀ (α, k)) continuous_const).exists
  refine ⟨fun t a => p a.1 t a.2, ?_, fun t => hasDerivAt_pi.2 fun a => ?_⟩
  · funext a
    exact congrFun (hp0 a.1) a.2
  · rw [← Prod.mk.eta (p := a), populationField_layer]
    exact hasDerivAt_pi.1 (hp a.1 t) a.2

/-- For `Admissible P`, there is a linear map `T` onto the stationary vectors, fixing them, such
that every solution `x` of the population equation tends to `T (x 0)`. -/
theorem exists_population_limit (hP : Admissible P) :
    ∃ T : (Class × Patch → ℝ) →ₗ[ℝ] (Class × Patch → ℝ), (∀ x, populationField P (T x) = 0) ∧
      (∀ x, populationField P x = 0 → T x = x) ∧
      ∀ x : ℝ → Class × Patch → ℝ, Solution (populationField P) x →
        Tendsto x atTop (𝓝 (T (x 0))) := by
  choose L hL1 hL2 _ hL3 using fun α => (isRateMatrix_move hP α).exists_limit_projection
  refine ⟨LinearMap.pi fun a => (LinearMap.proj a.2).comp
    ((L a.1).comp (LinearMap.funLeft ℝ ℝ fun k => (a.1, k))), fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · refine populationField_eq_zero_iff.2 fun α => ?_
    exact hL1 α fun k => x (α, k)
  · funext a
    exact congrFun (hL2 a.1 _ (populationField_eq_zero_iff.1 hx a.1)) a.2
  · refine tendsto_pi_nhds.2 fun a => ?_
    exact (tendsto_pi_nhds.1 (hL3 a.1 _ (hasDerivWithinAt_layer hx a.1))) a.2

/-- For `Admissible P`, if a population that is positive at time `0` converges, its limit is
positive exactly at the sink nodes. -/
theorem limit_pos_iff_sink (hP : Admissible P) {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) (h0 : ∀ a, 0 < x 0 a) {π : Class × Patch → ℝ}
    (hlim : Tendsto x atTop (𝓝 π)) (a : Class × Patch) : 0 < π a ↔ Sink P a.1 a.2 :=
  (isRateMatrix_move hP a.1).pos_iff_of_tendsto (hasDerivWithinAt_layer hx a.1)
    (fun k => h0 (a.1, k)) (tendsto_pi_nhds.2 fun k => (tendsto_pi_nhds.1 hlim) (a.1, k))
    (i := a.2)

/-- For `Admissible P`, if a population converges, its limit has the initial total count of each
class. -/
theorem limit_sum (hP : Admissible P) {x : ℝ → Class × Patch → ℝ}
    (hx : Solution (populationField P) x) {π : Class × Patch → ℝ}
    (hlim : Tendsto x atTop (𝓝 π)) (α : Class) : ∑ i, π (α, i) = ∑ i, x 0 (α, i) := by
  have h1 : Tendsto (fun t => ∑ i, x t (α, i)) atTop (𝓝 (∑ i, π (α, i))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hlim) (α, i)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (population_sum hP hx ht α).symm

omit [Fintype Class] in
/-- For `Admissible P` and strongly connected layers, a stationary vector with the class totals of
a positive stationary population is that population. -/
theorem stationary_unique (hP : Admissible P) (hconn : ∀ α i j, Reachable P α i j)
    {π π' : Class × Patch → ℝ} (hπ : ∀ a, 0 < π a) (hs : populationField P π = 0)
    (hs' : populationField P π' = 0) (hsum : ∀ α, ∑ i, π' (α, i) = ∑ i, π (α, i)) : π' = π := by
  funext ⟨α, i⟩
  have h1 := populationField_eq_zero_iff.1 hs α
  have h2 := populationField_eq_zero_iff.1 hs' α
  set c := π' (α, i) / π (α, i) with hc
  have h3 : (fun k => π' (α, k)) = c • fun k => π (α, k) :=
    (isRateMatrix_move hP α).stationary_ext_of_reachable_root i (fun k => hconn α k i) h2
      (by rw [Matrix.smul_vecMul, h1, smul_zero])
      (by simp only [Pi.smul_apply, smul_eq_mul]; rw [hc, div_mul_cancel₀ _ (hπ (α, i)).ne'])
  have h4 : ∀ k, π' (α, k) = c * π (α, k) := fun k => congrFun h3 k
  have h5 : 0 < ∑ k, π (α, k) := Finset.sum_pos (fun k _ => hπ (α, k)) ⟨i, Finset.mem_univ i⟩
  have h6 : c = 1 := by
    have h7 := hsum α
    simp only [h4, ← Finset.mul_sum] at h7
    exact mul_right_cancel₀ h5.ne' (by rw [h7, one_mul])
  rw [h4, h6, one_mul]

end Domains.Biology.Epidemiology.MultilayerSISThreshold.Internal
