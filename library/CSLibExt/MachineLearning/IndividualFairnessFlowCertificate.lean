/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.IndividualFairnessBias
public import MathlibExt.Probability.FiniteTransport
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Individual fairness: flow certificate for maximal bias

Net-supply flow upper certificate from the proof of Theorem 3.3 of Dwork et al.,
Fairness Through Awareness, ITCS 2012.
-/

open scoped BigOperators Matrix

namespace Cslib.MachineLearning.IndividualFairness

@[expose] public section

noncomputable section

open MathlibExt.Probability.FiniteTransport

/-- Net-supply-feasible directed flow for probability vectors `S T`: nonnegative entries
with outgoing minus incoming mass at each vertex covering `S - T`. Generalizes couplings;
no row-sum or column-sum equalities, no bound on the ground cost. -/
def IsNetSupplyFeasible {V : Type*} [Fintype V] (S T : V → ℝ)
    (h : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ h x y) ∧
    ∀ x, S x - T x ≤ (∑ y, h x y) - (∑ y, h y x)

/-- The real-valued `iInf` of `transportCost d h` over net-supply-feasible flows for `S T`, with
value `0` if the cost set is empty or unbounded below. -/
noncomputable def feasibleFlowInf {V : Type*} [Fintype V] (d : V → V → ℝ)
    (S T : V → ℝ) : ℝ :=
  ⨅ h : {h : V → V → ℝ // IsNetSupplyFeasible S T h}, transportCost d h

/-- Every native coupling is a net-supply-feasible flow: row sums give `S x` and column
sums give `T x`, respecting the native `IsCoupling` orientation. -/
theorem isCoupling_toNetSupplyFeasible {V : Type*} [Fintype V]
    {S T : V → ℝ} {π : V → V → ℝ} (hπ : IsCoupling S T π) :
    IsNetSupplyFeasible S T π := by
  obtain ⟨hnn, hrow, hcol⟩ := hπ
  refine ⟨hnn, fun x => ?_⟩
  rw [hrow x, hcol x]

/-- Primal edge bound for a fair classifier: `M x 0 - M y 0 ≤ d x y`. -/
private theorem primal_edge_bound {V : Type*}
    {d : V → V → ℝ} {M : V → Fin 2 → ℝ} (hM : IsLipschitzFair d M)
    (x y : V) : M x 0 - M y 0 ≤ d x y :=
  le_trans (le_abs_self _) (abs_outcome_sub_le_of_fair hM x y 0)

/-- Incidence summation identity: net outflow weighted by `u` equals the edge sum of
`h x y * (u x - u y)`. -/
private theorem incidence_identity {V : Type*} [Fintype V]
    (h : V → V → ℝ) (u : V → ℝ) :
    ∑ x, (((∑ y, h x y) - (∑ y, h y x)) * u x) =
      ∑ x, ∑ y, h x y * (u x - u y) := by
  have e1 : ∀ x : V, ((∑ y, h x y) - (∑ y, h y x)) * u x =
      (∑ y, h x y * u x) - (∑ y, h y x * u x) := by
    intro x
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun x _ => e1 x)]
  rw [Finset.sum_sub_distrib]
  have e2 : (∑ x, ∑ y, h y x * u x) = (∑ x, ∑ y, h x y * u y) :=
    Finset.sum_comm
  rw [e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_sub]

/-- Maximal bias is bounded by every feasible flow cost. Assume finite `V`, cost `d`
with `0 ≤ d x y`, genuine probability weights `S T`, and a nonnegative directed flow `h`
with outgoing minus incoming mass at least `S - T` at each vertex. Then native
`maximalBias d S T` is at most `transportCost d h`. Source: LP certificate in the proof
of Theorem 3.3, statement (9), of Dwork et al., ITCS 2012; generalizes the coupling-only
bound to all feasible flows. -/
theorem maximalBias_le_transportCost_of_feasible {V : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {S T : V → ℝ} (_hS : IsDist S) (_hT : IsDist T)
    {h : V → V → ℝ} (hfeas : IsNetSupplyFeasible S T h) :
    maximalBias d S T ≤ transportCost d h := by
  have hr : IsDist (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
    refine ⟨fun o => by norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  have hne : Nonempty {M : V → Fin 2 → ℝ // IsLipschitzFair d M} :=
    ⟨⟨_, isLipschitzFair_const hd _ hr⟩⟩
  refine @ciSup_le _ _ _ hne _ _ ?_
  intro ⟨M, hM⟩
  set u : V → ℝ := fun x => M x 0 with hu
  have hu_nn : ∀ x, 0 ≤ u x := fun x => (hM.1 x).1 0
  obtain ⟨hhnn, hnet⟩ := hfeas
  have hobj : (S ᵥ* Matrix.of M) 0 - (T ᵥ* Matrix.of M) 0 = ∑ x, (S x - T x) * u x := by
    rw [Matrix.vecMul_apply_eq_sum, Matrix.vecMul_apply_eq_sum]
    have e1 : ∀ x : V, (S x - T x) * u x = S x * M x 0 - T x * M x 0 := by
      intro x
      rw [sub_mul]
    rw [Finset.sum_congr rfl (fun x _ => e1 x)]
    rw [Finset.sum_sub_distrib]
    simp only [Matrix.of_apply]
  rw [hobj]
  unfold transportCost
  calc ∑ x, (S x - T x) * u x
      ≤ ∑ x, (((∑ y, h x y) - (∑ y, h y x)) * u x) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hnet x) (hu_nn x)
    _ = ∑ x, ∑ y, h x y * (u x - u y) := incidence_identity h u
    _ ≤ ∑ x, ∑ y, h x y * d x y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (primal_edge_bound hM x y) (hhnn x y)

/-- Feasible flows exist for genuine probability weights via the independent coupling. -/
theorem nonempty_feasibleSubtype {V : Type*} [Fintype V]
    {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T) :
    Nonempty {h : V → V → ℝ // IsNetSupplyFeasible S T h} :=
  ⟨⟨_, isCoupling_toNetSupplyFeasible (isCoupling_mul hS hT)⟩⟩

/-- For nonnegative ground costs on a finite type, the costs of net-supply-feasible flows are
bounded below. -/
theorem feasibleFlow_bddBelow {V : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {S T : V → ℝ} :
    BddBelow (Set.range fun h : {h : V → V → ℝ // IsNetSupplyFeasible S T h} =>
      transportCost d h.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨h, ⟨hnn, _⟩⟩, rfl⟩
  unfold transportCost
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg (hnn x y) (hd x y)

/-- Two-sided flow certificate chain for finite `V`, nonnegative cost `d`, and genuine
probability weights `S T`: native `maximalBias` is at most the infimum of `transportCost`
over net-supply-feasible flows, which is at most the native `earthmover` value. -/
theorem maximalBias_le_flowInf_le_earthmover {V : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {S T : V → ℝ} (hS : IsDist S) (hT : IsDist T) :
    maximalBias d S T ≤ feasibleFlowInf d S T ∧
      feasibleFlowInf d S T ≤ earthmover d ⟨S, hS⟩ ⟨T, hT⟩ := by
  have hne : Nonempty {h : V → V → ℝ // IsNetSupplyFeasible S T h} :=
    nonempty_feasibleSubtype hS hT
  have hbb : BddBelow (Set.range fun h : {h : V → V → ℝ // IsNetSupplyFeasible S T h} =>
      transportCost d h.1) :=
    feasibleFlow_bddBelow hd
  refine ⟨?_, ?_⟩
  · unfold feasibleFlowInf
    exact @le_ciInf _ _ _ hne _ _
      (fun π' => maximalBias_le_transportCost_of_feasible hd hS hT π'.2)
  · unfold feasibleFlowInf
    exact le_earthmover fun π hπ =>
      ciInf_le hbb ⟨π, isCoupling_toNetSupplyFeasible hπ⟩

end

end

end Cslib.MachineLearning.IndividualFairness
