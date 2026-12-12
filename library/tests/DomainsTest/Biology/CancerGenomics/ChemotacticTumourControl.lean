/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Tests for the chemotactic phase-field tumour control model

A concrete model satisfying every assumption (the unit ball, quartic potential split as
`F₁(r) = r⁴/4`, `F₂(r) = (1 - 2r²)/4`, no proliferation, `𝕙 ≡ 1`, zero initial data), with a state
solution, an adjoint solution, the first-order condition and the coercivity condition at the zero
control: every hypothesis of the second-order sufficient condition and of the first-order necessary
condition is satisfiable. Discriminating checks of the singular interval, the critical cone and the
projection characterization of the first-order condition.
-/

open MeasureTheory Set

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl

open Domains.Biology.CancerGenomics.ChemotacticTumourControl
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- A model satisfying `Model.Assumptions`. -/
noncomputable def witness : Model where
  Ω := Metric.ball 0 1
  T := 1
  α := 1
  β := 1
  χ := 1
  P := fun _ => 0
  h := fun _ => 1
  F₁ := fun r => ENNReal.ofReal (r ^ 4 / 4)
  F₂ := fun r => (1 - 2 * r ^ 2) / 4
  rMinus := ⊥
  rPlus := ⊤
  μ₀ := 0
  φ₀ := 0
  σ₀ := 0

/-- Cost data satisfying (C1)–(C2) and (C4). -/
noncomputable def witnessCost : CostData := ⟨1, 0, 0, 0, 0⟩

/-- The box `[-1, 1]²`, satisfying (C3). -/
noncomputable def witnessBox : ControlBox := ⟨(fun _ => -1, fun _ => -1), (fun _ => 1, fun _ => 1)⟩

theorem witness_interval : witness.interval = univ := by
  ext r
  simp [Model.interval, witness, EReal.bot_lt_coe, EReal.coe_lt_top]

theorem witness_F : witness.F = fun r => r ^ 4 / 4 + (1 - 2 * r ^ 2) / 4 := by
  funext r
  simp only [Model.F, witness]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem witness_deriv_F (r : ℝ) : deriv witness.F r = r ^ 3 - r := by
  rw [witness_F]
  have h4 := (hasDerivAt_pow 4 r).div_const 4
  have h2 := (((hasDerivAt_pow 2 r).const_mul 2).const_sub 1).div_const 4
  have h : HasDerivAt (fun r : ℝ => r ^ 4 / 4 + (1 - 2 * r ^ 2) / 4) (r ^ 3 - r) r := by
    convert h4.fun_add h2 using 1
    push_cast
    ring
  exact h.deriv

theorem witness_deriv_F₂ : deriv witness.F₂ = fun r => -r := by
  funext r
  have h : HasDerivAt (fun r : ℝ => (1 - 2 * r ^ 2) / 4) (-(2 * (2 * r)) / 4) r := by
    simpa using (((hasDerivAt_pow 2 r).const_mul 2).const_sub 1).div_const 4
  simp only [witness]
  rw [h.deriv]
  ring

theorem witness_assumptions : witness.Assumptions where
  domain := isSmoothBoundedDomain_ball
  T_pos := one_pos
  α_pos := one_pos
  β_pos := one_pos
  χ_pos := one_pos
  F₁_convex := by
    intro x y a b ha hb hab
    simp only [witness]
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc := (show Even 4 by decide).convexOn_pow.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith
  F₁_lsc := (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous
  F₁_zero := by simp [witness]
  F₂_contDiff := by simp only [witness]; fun_prop
  F₂_deriv_lipschitz := by
    rw [witness_deriv_F₂]
    exact ⟨1, LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, show -x - -y = -(x - y) by ring, abs_neg]; simp⟩
  rMinus_neg := by simp [witness]
  rPlus_pos := by simp [witness]
  F₁_ne_top := fun r _ => ENNReal.ofReal_ne_top
  F₁_contDiffOn := by
    refine (show ContDiff ℝ 5 (fun r : ℝ => r ^ 4 / 4) by fun_prop).contDiffOn.congr ?_
    intro r _
    simp only [witness]
    exact ENNReal.toReal_ofReal (by positivity)
  deriv_F_upper := by
    intro C
    refine ⟨|C| + 2, by simp [witness_interval], fun r _ hr => ?_⟩
    rw [witness_deriv_F]
    have h2 : 2 ≤ r := by linarith [abs_nonneg C]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by nlinarith : (0 : ℝ) ≤ r ^ 2 - 2),
      le_abs_self C]
  deriv_F_lower := by
    intro C
    refine ⟨-(|C| + 2), by simp [witness_interval], fun r _ hr => ?_⟩
    rw [witness_deriv_F]
    have h2 : r ≤ -2 := by linarith [abs_nonneg C]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -r) (by nlinarith : (0 : ℝ) ≤ r ^ 2 - 2),
      neg_abs_le C]
  P_nonneg := fun _ => le_rfl
  P_contDiff := contDiff_const
  P_bounded := fun k _ => ⟨0, fun r => by simp [witness]⟩
  P_lipschitz := ⟨0, LipschitzWith.const 0⟩
  h_nonneg := fun _ => zero_le_one
  h_contDiff := contDiff_const
  h_bounded := fun k _ => ⟨1, fun r => by
    simp only [witness, iteratedDeriv_const]; split_ifs <;> simp⟩
  h_lipschitz := ⟨0, LipschitzWith.const 1⟩
  h_pos := fun _ _ => one_pos
  μ₀_memH1 := ⟨MemLp.zero, fun _ => ⟨0, MemLp.zero, fun _ _ => by simp [witness]⟩⟩
  μ₀_bdd := MemLp.zero
  σ₀_memH1 := ⟨MemLp.zero, fun _ => ⟨0, MemLp.zero, fun _ _ => by simp [witness]⟩⟩
  σ₀_bdd := MemLp.zero
  φ₀_memW0 := memNeumannH2_zero _
  φ₀_continuousOn := continuousOn_const
  φ₀_mem := fun _ _ => by simp [witness_interval]

theorem witnessCost_assumptions : witnessCost.Assumptions witness :=
  ⟨one_pos, le_rfl, le_rfl, MemLp.zero, MemLp.zero⟩

theorem witnessBox_assumptions : witnessBox.Assumptions witness :=
  ⟨memLp_top_const _, memLp_top_const _, memLp_top_const _, memLp_top_const _,
    ae_of_all _ fun _ => by simp [witnessBox]⟩

theorem zero_mem_witness_admissible : (0 : Control) ∈ witness.admissibleControls witnessBox :=
  ⟨MemLp.zero, MemLp.zero, ae_of_all _ fun _ => by simp [witnessBox]⟩

/-- The zero state solves the witness state system for the zero control. -/
theorem witness_isStateSolution : witness.IsStateSolution 0 0 0 0 := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, hasWeakTimeDerivInitial_zero _ _,
    hasWeakTimeDerivInitial_zero _ _, hasWeakTimeDerivInitial_zero _ _,
    hasNeumannLaplacian_zero _ _, hasNeumannLaplacian_zero _ _, hasNeumannLaplacian_zero _ _,
    ae_of_all _ fun z => ?_⟩, MemLp.zero, MemLp.zero, continuousOn_const,
    fun _ _ => by simp [witness_interval]⟩
  have hF := witness_deriv_F 0
  simp only [witness] at hF ⊢
  simp [hF, Model.coupling]

/-- The zero adjoint state solves the witness adjoint system at the zero control. -/
theorem witness_isAdjointSolution : witness.IsAdjointSolution witnessCost 0 0 0 0 0 0 0 := by
  refine ⟨⟨0, 0, 0, 0, 0, 0, 0, hasWeakTimeDerivTerminal_zero _ _,
    hasWeakTimeDerivTerminal_zero _ _, hasNeumannLaplacian_zero _ _,
    hasNeumannLaplacian_zero _ _, (hasNeumannLaplacian_zero _ _).1, fun ψ _ => ?_,
    ae_of_all _ fun z => ?_⟩, MemLp.zero, MemLp.zero, 0, ae_of_all _ fun t => by simp⟩
  · simp [witnessCost]
  · simp [witness]

theorem witness_firstOrder : witness.SatisfiesFirstOrderCondition witnessCost witnessBox 0 0 0 0 :=
  fun u _ => by simp [Model.firstOrderDirection, witnessCost]

theorem witness_coercive :
    witness.IsSecondOrderCoercive witnessCost witnessBox 0 0 0 0 0 0 0 1 1 :=
  fun k _ η ξ θ _ => by simp [Model.secondVariation, witnessCost]

/-- The zero control is optimal for the witness problem (`b₁ = b₂ = 0`). -/
theorem witness_optimal : ∀ u ∈ witness.admissibleControls witnessBox, ∀ μ φ σ : SpaceTime → ℝ,
    witness.IsStateSolution u μ φ σ → witness.cost witnessCost 0 0 ≤ witness.cost witnessCost φ u :=
  fun u _ μ φ σ _ => by
    have h := Model.cost_nonneg witnessCost_assumptions φ u
    simpa [Model.cost, witnessCost] using h

/-- Every hypothesis of the second-order sufficient optimality condition is satisfiable. -/
example : ∃ (M : Model) (c : CostData) (B : ControlBox) (ū : Control)
    (μb φb σb p q r : SpaceTime → ℝ) (δ τ : ℝ), M.Assumptions ∧ c.Assumptions M ∧ c.b₂ = 0 ∧
      B.Assumptions M ∧ ū ∈ M.admissibleControls B ∧ M.IsStateSolution ū μb φb σb ∧
      M.IsAdjointSolution c ū μb φb σb p q r ∧ M.SatisfiesFirstOrderCondition c B ū φb p r ∧
      0 < δ ∧ 0 < τ ∧ M.IsSecondOrderCoercive c B ū μb φb σb p q r δ τ :=
  ⟨witness, witnessCost, witnessBox, 0, 0, 0, 0, 0, 0, 0, 1, 1, witness_assumptions,
    witnessCost_assumptions, rfl, witnessBox_assumptions, zero_mem_witness_admissible,
    witness_isStateSolution, witness_isAdjointSolution, witness_firstOrder, one_pos, one_pos,
    witness_coercive⟩

/-- Every hypothesis of the first-order necessary optimality condition is satisfiable. -/
example : ∃ (M : Model) (c : CostData) (B : ControlBox) (ū : Control)
    (μb φb σb p q r : SpaceTime → ℝ), M.Assumptions ∧ c.Assumptions M ∧ B.Assumptions M ∧
      ū ∈ M.admissibleControls B ∧ M.IsStateSolution ū μb φb σb ∧
      (∀ u ∈ M.admissibleControls B, ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
        M.cost c φb ū ≤ M.cost c φ u) ∧ M.IsAdjointSolution c ū μb φb σb p q r :=
  ⟨witness, witnessCost, witnessBox, 0, 0, 0, 0, 0, 0, 0, witness_assumptions,
    witnessCost_assumptions, witnessBox_assumptions, zero_mem_witness_admissible,
    witness_isStateSolution, witness_optimal, witness_isAdjointSolution⟩

theorem witness_volume_Q_pos : 0 < volume witness.Q := by
  simp only [Model.Q, MathlibExt.Analysis.PDE.NeumannCylinder.cylinder, witness]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_pos (Metric.measure_ball_pos volume _ one_pos).ne' (by simp)

theorem witness_ae_neBot : (ae (volume.restrict witness.Q)).NeBot :=
  ae_restrict_neBot.2 witness_volume_Q_pos.ne'

/-- A model whose potential is smooth only on `(-1, 1)`. -/
noncomputable def boundedInterval : Model :=
  { witness with rMinus := ((-1 : ℝ) : EReal), rPlus := ((1 : ℝ) : EReal) }

/-- The singular interval is open: interior points belong to it, endpoints do not. -/
example : (1 / 2 : ℝ) ∈ boundedInterval.interval ∧ (1 : ℝ) ∉ boundedInterval.interval := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · exact EReal.coe_lt_coe_iff.2 (by norm_num)
  · exact EReal.coe_lt_coe_iff.2 (by norm_num)
  · exact lt_irrefl _ (EReal.coe_lt_coe_iff.1 h.2)

/-- A strong solution keeps `φ` inside the singular interval: `φ ≡ 2` is never a state when the
potential is smooth only on `(-1, 1)`. -/
example (u : Control) (μ σ : SpaceTime → ℝ) :
    ¬ boundedInterval.IsStateSolution u μ (fun _ => 2) σ := by
  rintro ⟨-, -, -, -, h⟩
  have hz : ((0 : Space), (1 / 2 : ℝ)) ∈ closure boundedInterval.Q :=
    subset_closure ⟨by simp [boundedInterval, witness], by norm_num,
      show (1 / 2 : ℝ) < 1 by norm_num⟩
  exact absurd (EReal.coe_lt_coe_iff.1 (h _ hz).2) (by norm_num)

/-- A direction pointing below the lower bound where `ū = u̲` is not critical. -/
example : ((fun _ => -1, 0) : Control) ∉
    witness.criticalCone witnessCost witnessBox witnessBox.lower 0 0 0 2 := by
  rintro ⟨-, -, h⟩
  have := witness_ae_neBot
  obtain ⟨z, hz⟩ := h.exists
  have hA : z ∉ witness.activeSet₁ witnessCost witnessBox.lower 0 0 2 := by
    simp [Model.activeSet₁, witnessCost, witnessBox]
  have := hz.2.1 hA rfl
  norm_num at this

/-- A direction pointing above the lower bound where `ū = u̲` is critical. -/
example : ((fun _ => 1, 0) : Control) ∈
    witness.criticalCone witnessCost witnessBox witnessBox.lower 0 0 0 2 := by
  refine ⟨memLp_top_const _, MemLp.zero, ae_of_all _ fun z => ?_⟩
  simp [Model.activeSet₁, Model.activeSet₂, witnessCost, witnessBox]
  norm_num

theorem witness_isFiniteMeasure : IsFiniteMeasure (volume.restrict witness.Q) :=
  isFiniteMeasure_restrict.2 (volume_cylinder_lt_top Metric.isBounded_ball 1).ne

/-- With `d = (-2, 0)` the zero control fails the first-order condition: the projection of
`-d / b₀ = (2, 0)` onto `[-1, 1]²` is `(1, 0)`. -/
example : ¬ witness.SatisfiesVariationalInequality 1 witnessBox (fun _ => -2, 0) 0 := by
  have := witness_isFiniteMeasure
  rw [Model.satisfiesVariationalInequality_iff Metric.isBounded_ball witnessBox_assumptions one_pos
    (memLp_const _) MemLp.zero zero_mem_witness_admissible]
  rintro ⟨h1, -⟩
  have := witness_ae_neBot
  obtain ⟨z, hz⟩ := h1.exists
  simp [witnessBox] at hz

/-- With `d = 0` the zero control satisfies the first-order condition. -/
example : witness.SatisfiesVariationalInequality 1 witnessBox 0 0 := by
  rw [Model.satisfiesVariationalInequality_iff Metric.isBounded_ball witnessBox_assumptions one_pos
    MemLp.zero MemLp.zero zero_mem_witness_admissible]
  exact ⟨ae_of_all _ fun z => by simp [witnessBox], ae_of_all _ fun z => by simp [witnessBox]⟩

end DomainsTest.Biology.CancerGenomics.ChemotacticTumourControl
