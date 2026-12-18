/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Least-squares estimates of microvascular network flows

`flowMatrix` is the Poiseuille matrix taking node pressures to segment flows, and
`feasiblePressures` the pressures meeting the constraints at the nodes of
`interior ∪ knownBoundary`: the value `pressureBoundary` at nodes of `prescribedPressure`, and
conservation of mass with inflow `externalInflow` at the others. A least-squares flow estimate
is a feasible pressure assignment minimizing the weighted deviation from target pressures and
shear stresses. One exists because the deviation is continuous and, on a connected network
with a segment, grows quadratically in every node pressure, so it is coercive and attains its
minimum on the closed feasible set. A connected network with no segment has a single node, and
there the deviation is identically zero.
-/

@[expose] public section

namespace WantedExt.Biology.LeastSquaresFlowEstimateWanted

open FluidDynamics.Hydraulics.PoiseuilleSeries (Tube)
open scoped BigOperators

noncomputable def flowMatrix {N S : Type*} [DecidableEq N]
    (start finish : S → N) (tube : S → Tube) : Matrix S N ℝ :=
  fun j k => if k = start j then (tube j).resistance⁻¹
    else if k = finish j then -(tube j).resistance⁻¹ else 0

noncomputable def feasiblePressures {N S : Type*} [Fintype N] [Fintype S]
    [DecidableEq N] (start finish : S → N) (tube : S → Tube)
    (interior knownBoundary prescribedPressure : Finset N)
    (externalInflow pressureBoundary : N → ℝ) : Set (N → ℝ) :=
  let M := flowMatrix start finish tube
  let L : Matrix N S ℝ := fun i j =>
    if i = start j then -1 else if i = finish j then 1 else 0
  let K := L * M
  let modifiedK : Matrix N N ℝ := fun i k =>
    if i ∈ prescribedPressure then (if i = k then 1 else 0) else K i k
  let b : N → ℝ := fun i =>
    if i ∈ prescribedPressure then pressureBoundary i else -externalInflow i
  {p | ∀ i ∈ interior ∪ knownBoundary, modifiedK.mulVec p i = b i}

attribute [nolint docBlame] flowMatrix feasiblePressures

/-- A **least-squares flow estimate** on a finite microvascular network is a pressure
assignment `p` satisfying the prescribed constraints and globally minimizing
`D(p) = (1/2) kPressure ∑ i, w i (p i - pressureTarget i)^2 +
(1/2) kShear ∑ j, (tube j).length (τ j(p) - shearTarget j)^2`.
The returned subtype carries both feasibility and `IsMinOn D feasible p`.

Nodes and independently indexed segments are finite. The underlying undirected graph
is connected in Mathlib's sense, including a nonempty node set; parallel segments are
allowed, and `start j ≠ finish j`. Each segment uses `PoiseuilleSeries.Tube` with positive
radius, length and effective viscosity. Its conductance is the inverse of
`Tube.resistance = 8 μ_j ℓ_j / (π r_j^4)`, so `M` has this conductance at the start,
its negative at the end and zero elsewhere, and `Q(p) = M.mulVec p`.

The incidence matrix `L` has entries -1 at the start and +1 at the end, and `K = L * M`.
Conservation is `Kp = -externalInflow`, with zero external inflow at interior nodes.
Interior and boundary nodes are complementary. `knownBoundary` contains only boundary
nodes, and `prescribedPressure ⊆ knownBoundary`; the other known boundary nodes have
prescribed inflow. At prescribed-pressure nodes, replace the corresponding row of `K`
with the identity row and its right side with `pressureBoundary`. Impose the resulting
rows only on `interior ∪ knownBoundary`, and assume these constraints are feasible.
Boundary nodes outside `knownBoundary` impose no constraint.

Targets are fixed real node pressures and signed segment shear stresses. The weights
satisfy `kPressure > 0` and `kShear ≥ 0`. Node weights are
`w i = (1/2) ∑ j meeting i, (tube j).length`. Shear is
`τ j(p) = (4 μ / (π (tube j).radius^3)) Q j(p)`, with a fixed real, unindexed `μ`
separate from the segment effective viscosities. Flows are derived from the returned
pressure assignment. No uniqueness condition is imposed.

Three of the conditions above belong to the source's model and stay as hypotheses, although a
minimizer exists without them (derived here): `interior` and `knownBoundary` are disjoint,
`prescribedPressure ⊆ knownBoundary`, and the external inflow vanishes at interior nodes.

Source: B. C. Fry, J. Lee, N. P. Smith and T. W. Secomb,
"Estimation of blood flow rates in large microvascular networks", Microcirculation
19(6) (2012), 530–538, Methods, "Network hemodynamics", Eqs. (1)–(6) and Fig. 1 caption,
and "Estimation of flows with incomplete boundary conditions", Eqs. (7)–(12);
https://doi.org/10.1111/j.1549-8719.2012.00184.x;
https://pmc.ncbi.nlm.nih.gov/articles/PMC3407827/. -/
noncomputable def leastSquaresFlowEstimate (N S : Type*) [Fintype N] [Fintype S]
    [DecidableEq N] (start finish : S → N) (tube : S → Tube)
    (hNoLoops : ∀ j, start j ≠ finish j)
    (hConnected : (SimpleGraph.fromRel
      (fun i k : N => ∃ j : S, start j = i ∧ finish j = k)).Connected)
    (interior knownBoundary prescribedPressure : Finset N)
    (_hKnownBoundary : Disjoint interior knownBoundary)
    (_hPrescribedPressure : prescribedPressure ⊆ knownBoundary)
    (externalInflow pressureBoundary pressureTarget : N → ℝ)
    (_hInteriorInflow : ∀ i ∈ interior, externalInflow i = 0)
    (shearTarget : S → ℝ) (μ kPressure kShear : ℝ)
    (hPressureWeight : 0 < kPressure) (hShearWeight : 0 ≤ kShear)
    (hFeasible : (feasiblePressures start finish tube interior knownBoundary
      prescribedPressure externalInflow pressureBoundary).Nonempty) :
    let M := flowMatrix start finish tube
    let Q := fun p : N → ℝ => M.mulVec p
    let w := fun i : N => (1 / 2 : ℝ) *
      ∑ j : S, if start j = i ∨ finish j = i then (tube j).length else 0
    let τ := fun (p : N → ℝ) (j : S) =>
      (4 * μ / (Real.pi * (tube j).radius ^ 3)) * Q p j
    let D := fun p : N → ℝ =>
      (1 / 2 : ℝ) * kPressure * (∑ i : N, w i * (p i - pressureTarget i) ^ 2) +
      (1 / 2 : ℝ) * kShear *
        (∑ j : S, (tube j).length * (τ p j - shearTarget j) ^ 2)
    let feasible := feasiblePressures start finish tube interior knownBoundary
      prescribedPressure externalInflow pressureBoundary
    {p : N → ℝ // p ∈ feasible ∧ IsMinOn D feasible p} := by
  intro M Q w τ D feasible
  have hw : ∀ i, 0 ≤ w i := fun i => mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [(tube j).length_pos.le, le_rfl])
  have hlow : ∀ p i, (1 / 2 : ℝ) * kPressure * w i * (p i - pressureTarget i) ^ 2 ≤ D p := by
    intro p i
    have h1 := Finset.single_le_sum (f := fun n => w n * (p n - pressureTarget n) ^ 2)
      (fun n _ => mul_nonneg (hw n) (sq_nonneg _)) (Finset.mem_univ i)
    have h2 : 0 ≤ (1 / 2 : ℝ) * kShear * ∑ j, (tube j).length * (τ p j - shearTarget j) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hShearWeight)
        (Finset.sum_nonneg fun j _ => mul_nonneg (tube j).length_pos.le (sq_nonneg _))
    calc (1 / 2 : ℝ) * kPressure * w i * (p i - pressureTarget i) ^ 2
        = (1 / 2 : ℝ) * kPressure * (w i * (p i - pressureTarget i) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * kPressure * ∑ n, w n * (p n - pressureTarget n) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (mul_pos (by norm_num) hPressureWeight).le
      _ ≤ D p := le_add_of_nonneg_right h2
  have hQ : ∀ j, Continuous fun p => Q p j := fun j =>
    (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)
  have hD : Continuous D := by
    simp only [D, τ]
    fun_prop
  have hF : IsClosed feasible := by
    simp only [feasible, feasiblePressures, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop)
      continuous_const
  have h : ∃ p, p ∈ feasible ∧ IsMinOn D feasible p := by
    -- Coercivity: a continuous function on a closed nonempty set that bounds a positive multiple
    -- of each coordinate's squared distance from `t` attains its minimum there.
    have hmin : ∀ {F' : Set (N → ℝ)} {D' : (N → ℝ) → ℝ}, IsClosed F' → F'.Nonempty →
        Continuous D' → ∀ t : N → ℝ, (∀ i, ∃ c > 0, ∀ p, c * (p i - t i) ^ 2 ≤ D' p) →
        ∃ p ∈ F', IsMinOn D' F' p := by
      intro F' D' hF' hne' hD' t h'
      choose c hc hcD using h'
      obtain ⟨p₀, hp₀⟩ := hne'
      refine hD'.continuousOn.exists_isMinOn' hF' hp₀
        (Filter.Eventually.filter_mono inf_le_left ?_)
      refine Filter.mem_of_superset (isCompact_closedBall (0 : N → ℝ)
        (‖t‖ + ∑ i, √(D' p₀ / c i))).compl_mem_cocompact fun p hp => le_of_not_gt fun hlt => hp ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have h1 : |p i - t i| ≤ √(D' p₀ / c i) :=
        Real.abs_le_sqrt ((le_div_iff₀' (hc i)).2 ((hcD i p).trans hlt.le))
      have h2 : √(D' p₀ / c i) ≤ ∑ j, √(D' p₀ / c j) :=
        Finset.single_le_sum (f := fun j => √(D' p₀ / c j)) (fun j _ => Real.sqrt_nonneg _)
          (Finset.mem_univ i)
      calc ‖p i‖ = |t i + (p i - t i)| := by rw [Real.norm_eq_abs, add_sub_cancel]
        _ ≤ |t i| + |p i - t i| := abs_add_le _ _
        _ ≤ ‖t‖ + ∑ j, √(D' p₀ / c j) :=
          add_le_add ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm t i)) (h1.trans h2)
    by_cases hpos : ∀ i, 0 < w i
    · exact hmin hF hFeasible hD pressureTarget fun i =>
        ⟨_, mul_pos (mul_pos (by norm_num) hPressureWeight) (hpos i), (hlow · i)⟩
    simp only [not_forall, not_lt] at hpos
    obtain ⟨i, hi⟩ := hpos
    have hall : ∀ k, k = i := by
      intro k
      by_contra hk
      obtain ⟨W⟩ := hConnected.preconnected i k
      cases W with
      | nil => exact hk rfl
      | cons hadj _ =>
        obtain ⟨j, hj⟩ : ∃ j, start j = i ∨ finish j = i := by
          rcases (SimpleGraph.fromRel_adj _ _ _).1 hadj with ⟨-, ⟨j, h1, -⟩ | ⟨j, -, h2⟩⟩
          exacts [⟨j, Or.inl h1⟩, ⟨j, Or.inr h2⟩]
        have hle := Finset.single_le_sum
          (f := fun j => if start j = i ∨ finish j = i then (tube j).length else 0)
          (fun j _ => by split_ifs; exacts [(tube j).length_pos.le, le_rfl]) (Finset.mem_univ j)
        simp only [hj, ↓reduceIte] at hle
        have : 0 < w i := mul_pos (by norm_num) ((tube j).length_pos.trans_le hle)
        linarith
    have hD0 : ∀ p, D p = 0 := by
      intro p
      have hS : ∀ j, False := fun j => hNoLoops j ((hall _).trans (hall _).symm)
      simp only [D, Finset.sum_eq_zero fun j _ => (hS j).elim, mul_zero, add_zero]
      rw [Finset.sum_eq_zero fun n _ => by rw [hall n, le_antisymm hi (hw i), zero_mul], mul_zero]
    exact ⟨_, hFeasible.some_mem, fun q _ => show D _ ≤ D q by rw [hD0, hD0]⟩
  exact ⟨h.choose, h.choose_spec⟩

end WantedExt.Biology.LeastSquaresFlowEstimateWanted
