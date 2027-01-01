/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import MathlibExt.Analysis.ODE.CooperativeComparison
import MathlibExt.Analysis.ODE.LinearFlow
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Instances.Matrix

/-!
# Linear positive-system bounds on network SIR cost and node impact

On a directed network with spreading rates $\beta_{ij} \ge 0$ and recovery rates
$\delta_i \ge 0$, the mean-field SIR system is

$$\dot\chi_i = (1 - \chi_i - z_i) \sum_j \beta_{ij} \chi_j - \delta_i \chi_i, \qquad
  \dot z_i = \delta_i \chi_i,$$

and its linearization at the disease-free state is $\dot x = A x$ with the Metzler matrix
$A = \beta - \operatorname{diag}(\delta)$. For a nonnegative cost vector $C$ and a discount rate
$r$, the discounted linear cost of an initial state $x_0$ is
$J_L(x_0) = \int_0^\infty e^{-rt} C e^{tA} x_0 \, dt$.

A mean-field solution started at a probability state ($\chi(0), z(0) \ge 0$ and
$\chi(0) + z(0) \le 1$) stays in that region, and the linearization started above it stays above
it, so its discounted cost is at least the mean-field one whenever the linear cost integral
converges. When $A - rI$ is Hurwitz, $J_L(x_0) = p^{\mathsf T} x_0$ with the node impact vector
$p^{\mathsf T} = C (rI - A)^{-1} \ge 0$, which solves the linear program of minimizing
$\|p\|_1$ subject to $p \ge 0$ and $p^{\mathsf T} A - r p^{\mathsf T} \le -C$; these two
statements need only $\beta_{ij} \ge 0$. For a cost vector with every entry positive, this program
is feasible exactly when $A - rI$ is Hurwitz.

## Main results

* `meanField_le_linearization`: invariance of the probability region, comparison with the
  linearization, and the comparison of discounted costs.
* `nodeImpact`: the linear cost through the node impact vector, and its optimality.
* `nodeImpact_feasible_iff`: feasibility of the linear program and the Hurwitz property.

## References

* [Vera L. J. Somers and Ian R. Manchester, *Minimizing the Risk of Spreading Processes via
  Surveillance Schedules and Sparse Control* (Equations (eq1)–(eq:epi), Lemmas 1–4,
  Corollary 1)][somers2021minimizing] (not read; unverified)
-/

public section

namespace Domains.Biology.Epidemiology.NetworkSIRNodeImpact

open Matrix MeasureTheory Set Filter
open scoped Topology

/-- **Comparison of the mean-field network SIR system with its linearization.** Let a directed
network on the nodes $\iota$ have spreading rates $\beta_{ij} \ge 0$ and recovery rates
$\delta_i \ge 0$, and let $\chi, z$ solve the mean-field SIR system

$$\dot\chi_i = (1 - \chi_i - z_i) \sum_j \beta_{ij} \chi_j - \delta_i \chi_i, \qquad
  \dot z_i = \delta_i \chi_i$$

for $t \ge 0$, from an initial state with $\chi(0), z(0) \ge 0$ and $\chi(0) + z(0) \le 1$. Let
$A = \beta - \operatorname{diag}(\delta)$, the Metzler matrix of the linearization
$\dot x = A x$ (with $a_{ii} = -\delta_i$ when the network has no self-loops), and let
$x(t) = e^{tA} x_0$ be its solution with $x(0) = x_0 \ge \chi(0)$. Then, for all $t \ge 0$:

1. $\chi(t) \ge 0$, $z(t) \ge 0$ and $\chi(t) + z(t) \le 1$;
2. $x(t) \ge \chi(t)$;
3. for a nonnegative cost vector $C$ and a discount rate $r$, if $t \mapsto e^{-rt} C x(t)$ is
   integrable on $(0, \infty)$, then
   $\int_0^\infty e^{-rt} C \chi(t) \, dt \le \int_0^\infty e^{-rt} C x(t) \, dt$.

Requiring the initial mean-field state to be a probability state, $\chi(0), z(0) \ge 0$ and
$\chi(0) + z(0) \le 1$, and taking $A = \beta - \operatorname{diag}(\delta)$, which keeps the
self-loop rates $\beta_{ii}$ on the diagonal, are introduced here.

Source: Derived here from the repository page
[Linear positive-system bound on network SIR cost and node impact](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/risk-bounded-surveillance-of-network-spreading-processes/linear-positive-system-bound-on-network-sir-cost-and-node-impact.md),
which credits [Vera L. J. Somers and Ian R. Manchester, *Minimizing the Risk of Spreading
Processes via Surveillance Schedules and Sparse Control* (Equations (eq1)–(eq:epi), Lemmas 1–4,
Corollary 1)][somers2021minimizing] (not read; unverified). -/
theorem meanField_le_linearization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Matrix ι ι ℝ) (hβ : ∀ i j, 0 ≤ β i j) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (χ z : ℝ → ι → ℝ)
    (hχ : ∀ t, 0 ≤ t → HasDerivAt χ
      (fun i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i) t)
    (hz : ∀ t, 0 ≤ t → HasDerivAt z (fun i => δ i * χ t i) t)
    (hχ0 : 0 ≤ χ 0) (hz0 : 0 ≤ z 0) (hs0 : χ 0 + z 0 ≤ 1) (x₀ : ι → ℝ) (hx₀ : χ 0 ≤ x₀)
    (C : ι → ℝ) (hC : 0 ≤ C) (r : ℝ) :
    (∀ t, 0 ≤ t → 0 ≤ χ t ∧ 0 ≤ z t ∧ χ t + z t ≤ 1) ∧
      (∀ t, 0 ≤ t → χ t ≤ NormedSpace.exp (t • (β - diagonal δ)) *ᵥ x₀) ∧
      (IntegrableOn (fun t => Real.exp (-(r * t)) *
          (C ⬝ᵥ (NormedSpace.exp (t • (β - diagonal δ)) *ᵥ x₀))) (Ioi 0) →
        ∫ t in Ioi 0, Real.exp (-(r * t)) * (C ⬝ᵥ χ t) ≤
          ∫ t in Ioi 0, Real.exp (-(r * t)) *
            (C ⬝ᵥ (NormedSpace.exp (t • (β - diagonal δ)) *ᵥ x₀))) := by
  set A := β - diagonal δ with hA_def
  have hAoff : ∀ i j, i ≠ j → A i j = β i j := fun i j hij => by
    simp [hA_def, Matrix.sub_apply, diagonal_apply_ne _ hij]
  have hAmul : ∀ v : ι → ℝ, ∀ i, (A *ᵥ v) i = (β *ᵥ v) i - δ i * v i := fun v i => by
    simp [hA_def, sub_mulVec, mulVec_diagonal]
  -- Continuity and bounds on compact intervals.
  have hcoordC : ∀ (u : ℝ → ι → ℝ), (∀ t, 0 ≤ t → ContinuousAt u t) → ∀ b i,
      ContinuousOn (fun s => u s i) (Icc 0 b) := fun u hu b i s hs =>
    ((continuous_apply i).continuousAt.comp (hu s hs.1)).continuousWithinAt
  have hbound : ∀ (u : ℝ → ι → ℝ), (∀ t, 0 ≤ t → ContinuousAt u t) → ∀ b,
      ∃ K, ∀ t ∈ Icc 0 b, ‖u t‖ ≤ K := fun u hu b =>
    isCompact_Icc.exists_bound_of_continuousOn fun s hs => (hu s hs.1).continuousWithinAt
  have hcoord_le : ∀ (v : ι → ℝ) (i : ι), v i ≤ ‖v‖ := fun v i =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i))
  have hχc : ∀ t, 0 ≤ t → ContinuousAt χ t := fun t ht => (hχ t ht).continuousAt
  have hzc : ∀ t, 0 ≤ t → ContinuousAt z t := fun t ht => (hz t ht).continuousAt
  have key : ∀ b, 0 ≤ b → (∀ t ∈ Icc 0 b, 0 ≤ χ t ∧ 0 ≤ z t ∧ χ t + z t ≤ 1) ∧
      ∀ t ∈ Icc 0 b, χ t ≤ NormedSpace.exp (t • A) *ᵥ x₀ := by
    intro b hb
    -- The susceptible fractions `s = 1 - χ - z`.
    set s : ℝ → ι → ℝ := fun t => 1 - χ t - z t with hs_def
    have hsd : ∀ t, 0 ≤ t → HasDerivAt s (fun i => -(s t i * (β *ᵥ χ t) i)) t := by
      intro t ht
      have h := ((hasDerivAt_const t (1 : ι → ℝ)).sub (hχ t ht)).sub (hz t ht)
      convert h using 1
      funext i
      simp only [hs_def, Pi.sub_apply, Pi.one_apply, Pi.neg_apply, zero_sub]
      ring
    have hsc : ∀ t, 0 ≤ t → ContinuousAt s t := fun t ht => (hsd t ht).continuousAt
    have hβχc : ∀ t, 0 ≤ t → ContinuousAt (fun t => β *ᵥ χ t) t := fun t ht =>
      ((Continuous.matrix_mulVec continuous_const continuous_id).continuousAt).comp (hχc t ht)
    obtain ⟨K₁, hK₁⟩ := hbound (fun t => β *ᵥ χ t) hβχc b
    obtain ⟨K₂, hK₂⟩ := hbound s hsc b
    -- The susceptible fractions stay nonnegative.
    have hs_nonneg : ∀ t ∈ Icc 0 b, 0 ≤ s t := by
      have h0 : 0 ≤ s 0 := fun i => by
        have h := hs0 i
        simp only [Pi.add_apply, Pi.one_apply] at h
        simp only [hs_def, Pi.sub_apply, Pi.one_apply, Pi.zero_apply]
        linarith
      have hcmp : ∀ t ∈ Ioc (0 : ℝ) b, (diagonal fun i => -(β *ᵥ χ t) i) *ᵥ s t ≤
          fun i => -(s t i * (β *ᵥ χ t) i) := fun t _ i => by
        rw [mulVec_diagonal]
        exact le_of_eq (by ring)
      have hM : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i j, i ≠ j →
          0 ≤ (diagonal fun i => -(β *ᵥ χ t) i) i j := fun t _ i j hij => by
        rw [diagonal_apply_ne _ hij]
      have hrow : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i,
          ∑ j, (diagonal fun i => -(β *ᵥ χ t) i) i j ≤ K₁ := fun t ht i => by
        rw [Finset.sum_eq_single i (fun j _ hji => diagonal_apply_ne _ (Ne.symm hji))
          (fun h => absurd (Finset.mem_univ i) h), diagonal_apply_eq]
        exact (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans
          ((norm_le_pi_norm _ i).trans (hK₁ t (Ioc_subset_Icc_self ht))))
      exact CooperativeComparison.nonneg_of_mulVec_le_deriv
        (fun t => diagonal fun i => -(β *ᵥ χ t) i) s (fun t i => -(s t i * (β *ᵥ χ t) i))
        (hcoordC s hsc b) (fun t ht i => hasDerivAt_pi.1 (hsd t ht.1.le) i) h0 hcmp hM hrow
    -- The infected fractions stay nonnegative.
    have hχ_nonneg : ∀ t ∈ Icc 0 b, 0 ≤ χ t := by
      have hcmp : ∀ t ∈ Ioc (0 : ℝ) b, (diagonal (s t) * β - diagonal δ) *ᵥ χ t ≤
          fun i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i := fun t _ i => by
        rw [sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_diagonal]
        simp only [hs_def, Pi.sub_apply, Pi.one_apply, le_refl]
      have hM : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i j, i ≠ j →
          0 ≤ (diagonal (s t) * β - diagonal δ) i j := fun t ht i j hij => by
        rw [Matrix.sub_apply, diagonal_mul, diagonal_apply_ne _ hij, sub_zero]
        exact mul_nonneg (hs_nonneg t (Ioc_subset_Icc_self ht) i) (hβ i j)
      have hrow : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i,
          ∑ j, (diagonal (s t) * β - diagonal δ) i j ≤ |K₂| * ∑ i, ∑ j, β i j := by
        intro t ht i
        have hrow : ∑ j, (diagonal (s t) * β - diagonal δ) i j =
            s t i * ∑ j, β i j - δ i := by
          simp only [Matrix.sub_apply, diagonal_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [Finset.sum_eq_single i (fun j _ hji => diagonal_apply_ne _ (Ne.symm hji))
            (fun h => absurd (Finset.mem_univ i) h), diagonal_apply_eq]
        rw [hrow]
        have hsi : s t i ≤ |K₂| := (hcoord_le _ i).trans
          ((hK₂ t (Ioc_subset_Icc_self ht)).trans (le_abs_self _))
        have hβi : 0 ≤ ∑ j, β i j := Finset.sum_nonneg fun j _ => hβ i j
        have hβle : ∑ j, β i j ≤ ∑ i, ∑ j, β i j :=
          Finset.single_le_sum (f := fun i => ∑ j, β i j)
            (fun i _ => Finset.sum_nonneg fun j _ => hβ i j) (Finset.mem_univ i)
        calc s t i * ∑ j, β i j - δ i ≤ |K₂| * ∑ j, β i j := by
              nlinarith [hδ i, mul_le_mul_of_nonneg_right hsi hβi]
          _ ≤ |K₂| * ∑ i, ∑ j, β i j := mul_le_mul_of_nonneg_left hβle (abs_nonneg _)
      exact CooperativeComparison.nonneg_of_mulVec_le_deriv
        (fun t => diagonal (s t) * β - diagonal δ) χ
        (fun t i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i)
        (hcoordC χ hχc b) (fun t ht i => hasDerivAt_pi.1 (hχ t ht.1.le) i) hχ0 hcmp hM hrow
    -- The recovered fractions stay nonnegative.
    have hz_nonneg : ∀ t ∈ Icc 0 b, 0 ≤ z t := by
      have hcmp : ∀ t ∈ Ioc (0 : ℝ) b, (0 : Matrix ι ι ℝ) *ᵥ z t ≤ fun i => δ i * χ t i :=
        fun t ht i => by
          rw [zero_mulVec, Pi.zero_apply]
          exact mul_nonneg (hδ i) (hχ_nonneg t (Ioc_subset_Icc_self ht) i)
      have hM : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i j, i ≠ j → 0 ≤ (0 : Matrix ι ι ℝ) i j :=
        fun _ _ _ _ _ => le_rfl
      have hrow : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i, ∑ j, (0 : Matrix ι ι ℝ) i j ≤ 0 := fun _ _ i => by
        simp
      exact CooperativeComparison.nonneg_of_mulVec_le_deriv (fun _ => 0) z
        (fun t i => δ i * χ t i) (hcoordC z hzc b)
        (fun t ht i => hasDerivAt_pi.1 (hz t ht.1.le) i) hz0 hcmp hM hrow
    refine ⟨fun t ht => ⟨hχ_nonneg t ht, hz_nonneg t ht, fun i => ?_⟩, fun t ht => ?_⟩
    · have h := hs_nonneg t ht i
      simp only [hs_def, Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at h
      simp only [Pi.add_apply, Pi.one_apply]
      linarith
    · -- The linearization stays above the mean-field state.
      set u : ℝ → ι → ℝ := fun t => NormedSpace.exp (t • A) *ᵥ x₀ - χ t with hu_def
      have hud : ∀ t, 0 ≤ t → HasDerivAt u (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) -
          fun i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i) t := fun t ht =>
        HasDerivAt.sub (by
          simpa [MathlibExt.Analysis.ODE.LinearFlow.linearFlow, Matrix.exp_to_clm] using
            MathlibExt.Analysis.ODE.LinearFlow.hasDerivAt_linearFlow
              (LinearMap.toContinuousLinearMap A.toLin') x₀ t) (hχ t ht)
      have huc : ∀ t, 0 ≤ t → ContinuousAt u t := fun t ht => (hud t ht).continuousAt
      have h0 : 0 ≤ u 0 := fun i => by
        simp only [hu_def, zero_smul, NormedSpace.exp_zero, one_mulVec, Pi.sub_apply,
          Pi.zero_apply]
        exact sub_nonneg.2 (hx₀ i)
      have hcmp : ∀ t ∈ Ioc (0 : ℝ) b, A *ᵥ u t ≤ A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) -
          fun i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i := fun t ht i => by
        have hχt := hχ_nonneg t (Ioc_subset_Icc_self ht)
        have hzt := hz_nonneg t (Ioc_subset_Icc_self ht)
        have hβχ : 0 ≤ (β *ᵥ χ t) i :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hβ i j) (hχt j)
        simp only [hu_def, mulVec_sub, Pi.sub_apply, hAmul]
        nlinarith [mul_nonneg (add_nonneg (hχt i) (hzt i)) hβχ]
      have hM : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i j, i ≠ j → 0 ≤ A i j := fun _ _ i j hij => by
        rw [hAoff i j hij]
        exact hβ i j
      have hrow : ∀ t ∈ Ioc (0 : ℝ) b, ∀ i, ∑ j, A i j ≤ ∑ i, ∑ j, |A i j| := fun _ _ i =>
        calc ∑ j, A i j ≤ ∑ j, |A i j| := Finset.sum_le_sum fun j _ => le_abs_self _
          _ ≤ ∑ i, ∑ j, |A i j| := Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
              (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have h := CooperativeComparison.nonneg_of_mulVec_le_deriv (fun _ => A) u
        (fun t => A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀) -
          fun i => (1 - χ t i - z t i) * (β *ᵥ χ t) i - δ i * χ t i)
        (hcoordC u huc b) (fun t ht i => hasDerivAt_pi.1 (hud t ht.1.le) i) h0 hcmp hM hrow t ht
      exact sub_nonneg.1 h
  have hinv : ∀ t, 0 ≤ t → 0 ≤ χ t ∧ 0 ≤ z t ∧ χ t + z t ≤ 1 := fun t ht =>
    (key t ht).1 t ⟨ht, le_rfl⟩
  have hcmp : ∀ t, 0 ≤ t → χ t ≤ NormedSpace.exp (t • A) *ᵥ x₀ := fun t ht =>
    (key t ht).2 t ⟨ht, le_rfl⟩
  refine ⟨hinv, hcmp, fun hint => integral_mono_of_nonneg ?_ hint ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (dotProduct_nonneg_of_nonneg hC (hinv t ht.out.le).1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_mul_of_nonneg_left
      (dotProduct_le_dotProduct_of_nonneg_left (hcmp t ht.out.le) hC) (Real.exp_pos _).le

/-- **Node impact of the network SIR cost.** Let a directed network on the nodes $\iota$ have
spreading rates $\beta_{ij} \ge 0$ and recovery rates $\delta_i$, let
$A = \beta - \operatorname{diag}(\delta)$, and let $C$ be a nonnegative row cost vector and $r$ a
discount rate with $A - rI$ Hurwitz, where $I$ is the identity matrix: every eigenvalue of $A$
has real part less than $r$. Let $p^{\mathsf T} = C (rI - A)^{-1}$ be the node impact vector.
Then:

1. the discounted linear cost of every initial state $x_0$ is
   $J_L(x_0) = \int_0^\infty e^{-rt} C e^{tA} x_0 \, dt = \sum_i p_i x_{0,i}$;
2. $p \ge 0$, and $p$ satisfies the constraints $p^{\mathsf T} A - r p^{\mathsf T} \le -C$;
3. every $q \ge 0$ with $q^{\mathsf T} A - r q^{\mathsf T} \le -C$ satisfies $q \ge p$
   entrywise, hence $\|q\|_1 = \sum_i q_i \ge \sum_i p_i = \|p\|_1$, with equality only for
   $q = p$: $p$ is the unique optimal solution of the linear program of minimizing $\|p\|_1$ under
   these constraints.

Source: Derived here from the repository page
[Linear positive-system bound on network SIR cost and node impact](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/risk-bounded-surveillance-of-network-spreading-processes/linear-positive-system-bound-on-network-sir-cost-and-node-impact.md),
which credits [Vera L. J. Somers and Ian R. Manchester, *Minimizing the Risk of Spreading
Processes via Surveillance Schedules and Sparse Control* (Equations (eq1)–(eq:epi), Lemmas 1–4,
Corollary 1)][somers2021minimizing] (not read; unverified). -/
theorem nodeImpact {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Matrix ι ι ℝ)
    (hβ : ∀ i j, 0 ≤ β i j) (δ : ι → ℝ) (r : ℝ) (C : ι → ℝ) (hC : 0 ≤ C)
    (hH : (β - diagonal δ - r • (1 : Matrix ι ι ℝ)).IsHurwitz) :
    let A := β - diagonal δ
    let p := C ᵥ* (r • (1 : Matrix ι ι ℝ) - A)⁻¹
    (∀ x₀ : ι → ℝ, ∫ t in Ioi 0, Real.exp (-(r * t)) * (C ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) =
        p ⬝ᵥ x₀) ∧
      0 ≤ p ∧ p ᵥ* A - r • p ≤ -C ∧
      ∀ q : ι → ℝ, 0 ≤ q → q ᵥ* A - r • q ≤ -C →
        p ≤ q ∧ ∑ i, p i ≤ ∑ i, q i ∧ (∑ i, q i = ∑ i, p i → q = p) := by
  intro A p
  have hA : A = β - diagonal δ := rfl
  have hp : p = C ᵥ* (r • (1 : Matrix ι ι ℝ) - A)⁻¹ := rfl
  set V := r • (1 : Matrix ι ι ℝ) - A with hV_def
  set B := A - r • (1 : Matrix ι ι ℝ) with hB_def
  have hBV : B = -V := by rw [hB_def, hV_def, neg_sub]
  have hVZ : V.IsZMatrix := fun i j hij => by
    rw [hV_def, hA, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hij, diagonal_apply_ne _ hij, smul_zero, sub_zero, zero_sub, neg_nonpos]
    exact hβ i j
  have hVM : V.IsNonsingularMMatrix := ⟨hVZ, by rw [← hBV]; exact hH⟩
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hVM.isUnit
  have hinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVdet
  have hVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVdet
  have hvm_nonneg : ∀ w : ι → ℝ, 0 ≤ w → 0 ≤ w ᵥ* V⁻¹ := fun w hw j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hVM.inv_nonneg i j)
  have hpV : p ᵥ* V = C := by
    rw [hp, vecMul_vecMul, hinvV, vecMul_one]
  have hfeas_eq : ∀ q : ι → ℝ, q ᵥ* A - r • q = -(q ᵥ* V) := by
    intro q
    rw [hV_def, vecMul_sub (r • (1 : Matrix ι ι ℝ)) A q, vecMul_smul, vecMul_one, neg_sub]
  refine ⟨fun x₀ => ?_, hvm_nonneg C hC, by rw [hfeas_eq, hpV], fun q hq hqf => ?_⟩
  · -- The discounted linear cost.
    have hexpB : ∀ t : ℝ, NormedSpace.exp (t • B) =
        Real.exp (-(r * t)) • NormedSpace.exp (t • A) := by
      intro t
      have hcomm : Commute (t • A) ((-(r * t)) • (1 : Matrix ι ι ℝ)) :=
        (Commute.one_right _).smul_right _
      have hsplit : t • B = t • A + (-(r * t)) • (1 : Matrix ι ι ℝ) := by
        rw [hB_def, smul_sub, smul_smul, neg_smul, sub_eq_add_neg, mul_comm t r]
      have hscalar : NormedSpace.exp ((-(r * t)) • (1 : Matrix ι ι ℝ)) =
          Real.exp (-(r * t)) • (1 : Matrix ι ι ℝ) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
          ← Matrix.diagonal_smul]
        congr 1
        funext i
        simp [← Real.exp_eq_exp_ℝ]
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hscalar, Matrix.mul_smul, mul_one]
    have hint_eq : ∀ t : ℝ, Real.exp (-(r * t)) * (C ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) =
        C ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x₀) := fun t => by
      rw [hexpB, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [hint_eq]
    obtain ⟨M, α, hM, hα, hdec⟩ := hH.exists_norm_exp_smul_mulVec_le
    set e : ℝ → ι → ℝ := fun t => NormedSpace.exp (t • B) *ᵥ x₀ with he_def
    have hed : ∀ t, HasDerivAt e (B *ᵥ e t) t := fun t => by
      simpa [he_def, MathlibExt.Analysis.ODE.LinearFlow.linearFlow, Matrix.exp_to_clm] using
        MathlibExt.Analysis.ODE.LinearFlow.hasDerivAt_linearFlow
          (LinearMap.toContinuousLinearMap B.toLin') x₀ t
    have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (hed t).continuousAt
    -- The primitive `F t = -(p ⬝ e t)`.
    have hF : ∀ t, HasDerivAt (fun s => -(p ⬝ᵥ e s)) (C ⬝ᵥ e t) t := by
      intro t
      have hsum : HasDerivAt (fun s => ∑ i, p i * e s i) (∑ i, p i * (B *ᵥ e t) i) t :=
        HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 (hed t) i).const_mul (p i)
      convert hsum.neg using 1
      · funext s
        simp only [Pi.neg_apply, dotProduct]
      · have hpB : p ᵥ* B = -C := by rw [hBV, vecMul_neg, hpV]
        rw [show (∑ i, p i * (B *ᵥ e t) i) = p ⬝ᵥ (B *ᵥ e t) by simp only [dotProduct],
          dotProduct_mulVec p B (e t), hpB, neg_dotProduct, neg_neg]
    have hbound : ∀ w : ι → ℝ, |C ⬝ᵥ w| ≤ (∑ i, |C i|) * ‖w‖ := fun w => by
      calc |C ⬝ᵥ w| ≤ ∑ i, |C i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |C i| * ‖w‖ := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w i)) (abs_nonneg _)
        _ = (∑ i, |C i|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    have hint : IntegrableOn (fun t => C ⬝ᵥ e t) (Ioi 0) := by
      refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hα).const_mul
        ((∑ i, |C i|) * M * ‖x₀‖))) (continuous_const.dotProduct hec).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      calc |C ⬝ᵥ e t| ≤ (∑ i, |C i|) * ‖e t‖ := hbound _
        _ ≤ (∑ i, |C i|) * (M * Real.exp (-(α * t)) * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (hdec t ht.out.le x₀)
              (Finset.sum_nonneg fun i _ => abs_nonneg _)
        _ = (∑ i, |C i|) * M * ‖x₀‖ * Real.exp (-α * t) := by ring_nf
    have hlim : Tendsto (fun s => -(p ⬝ᵥ e s)) atTop (𝓝 0) := by
      have he0 : Tendsto e atTop (𝓝 0) := by
        have hb : Tendsto (fun t => M * Real.exp (-(α * t)) * ‖x₀‖) atTop (𝓝 0) := by
          have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hα)).const_mul M).mul_const ‖x₀‖
          simpa using h
        refine squeeze_zero_norm' ?_ hb
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact hdec t ht x₀
      have hcont : Continuous fun v : ι → ℝ => -(p ⬝ᵥ v) :=
        (continuous_const.dotProduct continuous_id).neg
      have h := (hcont.tendsto 0).comp he0
      rw [dotProduct_zero, neg_zero] at h
      exact h
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (hF 0).continuousAt.continuousWithinAt
      (fun t _ => hF t) hint hlim
    rw [h]
    simp [he_def]
  · -- Optimality.
    have hw : 0 ≤ q ᵥ* V - C := by
      intro i
      have h := hqf i
      rw [hfeas_eq] at h
      simp only [Pi.neg_apply, neg_le_neg_iff] at h
      simp only [Pi.sub_apply, Pi.zero_apply]
      linarith
    have hdiff : q - p = (q ᵥ* V - C) ᵥ* V⁻¹ := by
      rw [sub_vecMul, vecMul_vecMul, hVinv, vecMul_one]
    have hle : p ≤ q := fun i => by
      have h := hvm_nonneg _ hw i
      rw [← hdiff] at h
      simp only [Pi.sub_apply, Pi.zero_apply] at h
      linarith
    refine ⟨hle, Finset.sum_le_sum fun i _ => hle i, fun hsum => funext fun i => ?_⟩
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 hsum.symm i (Finset.mem_univ i)).symm

/-- **Feasibility of the node impact program.** Let a directed network on the nodes $\iota$ have
spreading rates $\beta_{ij} \ge 0$ and recovery rates $\delta_i$, let
$A = \beta - \operatorname{diag}(\delta)$, let $r$ be a discount rate, and let $C$ be a cost vector
with every entry positive. Then there is $p \ge 0$ with $p^{\mathsf T} A - r p^{\mathsf T} \le -C$
if and only if $A - rI$, where $I$ is the identity matrix, is Hurwitz, that is, every eigenvalue
of $A$ has real part less than $r$.

Source: Derived here from the repository page
[Linear positive-system bound on network SIR cost and node impact](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/spreading-processes-on-networks/risk-bounded-surveillance-of-network-spreading-processes/linear-positive-system-bound-on-network-sir-cost-and-node-impact.md),
which credits [Vera L. J. Somers and Ian R. Manchester, *Minimizing the Risk of Spreading
Processes via Surveillance Schedules and Sparse Control* (Equations (eq1)–(eq:epi), Lemmas 1–4,
Corollary 1)][somers2021minimizing] (not read; unverified). -/
theorem nodeImpact_feasible_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Matrix ι ι ℝ)
    (hβ : ∀ i j, 0 ≤ β i j) (δ : ι → ℝ) (r : ℝ) (C : ι → ℝ) (hC : ∀ i, 0 < C i) :
    (∃ q : ι → ℝ, 0 ≤ q ∧ q ᵥ* (β - diagonal δ) - r • q ≤ -C) ↔
      (β - diagonal δ - r • (1 : Matrix ι ι ℝ)).IsHurwitz := by
  set A := β - diagonal δ with hA_def
  constructor
  · rintro ⟨q, hq, hqf⟩
    set B := A - r • (1 : Matrix ι ι ℝ) with hB_def
    have hBoff : ∀ i j, i ≠ j → B i j = β i j := fun i j hij => by
      simp [hB_def, hA_def, Matrix.sub_apply, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hqB : ∀ j, (q ᵥ* B) j ≤ -C j := by
      intro j
      have h := hqf j
      simpa [hB_def, vecMul_sub, vecMul_smul, vecMul_one] using h
    have hqpos : ∀ j, 0 < q j := by
      intro j
      by_contra hle
      have hq0 : q j = 0 := le_antisymm (not_lt.1 hle) (hq j)
      have hsum : 0 ≤ (q ᵥ* B) j := by
        simp only [vecMul, dotProduct]
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          rw [hq0, zero_mul]
        · rw [hBoff i j hij]
          exact mul_nonneg (hq i) (hβ i j)
      linarith [hqB j, hC j]
    set M := diagonal q * B * diagonal (fun i => (q i)⁻¹) with hM_def
    have hMapp : ∀ i j, M i j = q i * B i j * (q j)⁻¹ := fun i j => by
      simp [hM_def, mul_diagonal, diagonal_mul]
    have hMH : M.IsHurwitz := by
      refine isHurwitz_of_sum_col_neg (fun i j hij => ?_) (fun j => ?_)
      · rw [hMapp, hBoff i j hij]
        exact mul_nonneg (mul_nonneg (hq i) (hβ i j)) (inv_nonneg.2 (hq j))
      · simp_rw [hMapp]
        rw [← Finset.sum_mul]
        have h1 : ∑ i, q i * B i j = (q ᵥ* B) j := rfl
        rw [h1]
        exact mul_neg_of_neg_of_pos (by linarith [hqB j, hC j]) (inv_pos.2 (hqpos j))
    have hqne : ∀ i, (q i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hqpos i).ne'
    have hu₁ : (diagonal fun i => (q i : ℂ)) * (diagonal fun i => ((q i : ℂ))⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hqne i)
    have hu₂ : (diagonal fun i => ((q i : ℂ))⁻¹) * (diagonal fun i => (q i : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hqne i)
    let u : (Matrix ι ι ℂ)ˣ :=
      ⟨diagonal fun i => (q i : ℂ), diagonal fun i => ((q i : ℂ))⁻¹, hu₁, hu₂⟩
    have hconj : M.map (algebraMap ℝ ℂ) =
        (↑u : Matrix ι ι ℂ) * B.map (algebraMap ℝ ℂ) * (↑u⁻¹ : Matrix ι ι ℂ) := by
      ext i j
      simp [u, hMapp, mul_diagonal, diagonal_mul]
    intro μ hμ
    apply hMH μ
    rw [hconj, spectrum.units_conjugate]
    exact hμ
  · intro hH
    obtain ⟨-, hp0, hfeas, -⟩ := nodeImpact β hβ δ r C (fun i => (hC i).le) hH
    exact ⟨_, hp0, hfeas⟩

end Domains.Biology.Epidemiology.NetworkSIRNodeImpact
