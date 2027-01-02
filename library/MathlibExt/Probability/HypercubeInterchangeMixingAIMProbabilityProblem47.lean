/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Chebyshev
import MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.PoincareMixing
import MathlibExt.Probability.RandomTranspositionRank
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-!
# The mixing time of the hypercube interchange process

The unit-rate interchange process on the Boolean cube has mixing time of order its dimension.
For the lower bound, a signed coordinate overlap distinguishes the walk from stationarity.
For the upper bound, random coordinate flips transport one endpoint of an edge transposition.
A quadratic estimate for the successive averages compares the cube's Dirichlet form to that of
all transpositions. Bounds on the spectrum and the ranks of permutation marginals then control
the heat trace. In dimension one the mixing time is exactly `(1 - log 2) / 2`.


## Attribution
Source: AimPL: Markov chain mixing times, Problem 4.2, http://aimpl.org/markovmixing/4/.
UnsolvedMath record UM-20002605 (`AIM-PROBABILITY-0047`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47Wanted

open MathlibExt.Probability.MarkovMixing

open Classical in
/-- The generator of the interchange process on the hypercube `Q_n` (MathlibExt's
`SimpleGraph.hypercubeGraph n`) with unit edge rates: from `σ` it jumps to `σ * swap x y` at
rate `1` for every edge `{x, y}` (the particles at `x` and `y` exchange positions), so
`L(σ, σ * swap x y) = 1` and `L(σ, σ) = -|E|`. Ordered adjacent pairs count each edge twice,
hence the factors `1/2`. -/
noncomputable def interchangeGenerator (n : ℕ) :
    Matrix (Equiv.Perm (Fin n → Bool)) (Equiv.Perm (Fin n → Bool)) ℝ :=
  fun σ τ =>
    (1 / 2 : ℝ) * ((Finset.univ.filter fun xy : (Fin n → Bool) × (Fin n → Bool) =>
        (SimpleGraph.hypercubeGraph n).Adj xy.1 xy.2 ∧ τ = σ * Equiv.swap xy.1 xy.2).card : ℝ) -
      if τ = σ then
        (1 / 2 : ℝ) * ((Finset.univ.filter fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          (SimpleGraph.hypercubeGraph n).Adj xy.1 xy.2).card : ℝ)
      else 0

/-- Half the sum of the absolute differences between the identity row `e^{tL}(id, ·)` and the
uniform weights on permutations of the vertices, for every real `t`. For `t ≥ 0` that row is the
law at time `t` of the interchange process started at the identity, and this is its total variation
distance to the uniform distribution; for `t < 0` the row need not be a probability law (it can
have negative entries). -/
noncomputable def interchangeDistToUniform (n : ℕ) (t : ℝ) : ℝ :=
  tvDist (fun τ => (NormedSpace.exp (t • interchangeGenerator n)) 1 τ)
    (fun _ => 1 / (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ))

/-- The total variation mixing time `min {t ≥ 0 | d(t) ≤ 1/e}` of the interchange process on the
`n`-dimensional hypercube (the convention of Hermon and Salez). -/
noncomputable def interchangeMixingTime (n : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ interchangeDistToUniform n t ≤ Real.exp (-1)}

/-- AimPL Markov chain mixing times, Problem 4.2, answered as a claim: the mixing time of the
unit-rate interchange process on the hypercube `{0, 1}ⁿ` is of order `n`: there are constants
`0 < c ≤ C` with `c n ≤ t_mix ≤ C n` for every `n ≥ 1`. -/
def hypercubeInterchangeMixingOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    c * n ≤ interchangeMixingTime n ∧ interchangeMixingTime n ≤ C * n

open Finset ProbabilityTheory

private abbrev Vertex (n : ℕ) := Fin n → Bool
private abbrev State (n : ℕ) := Equiv.Perm (Vertex n)

open Classical in
private noncomputable def edges (n : ℕ) : Finset (Vertex n × Vertex n) :=
  univ.filter fun e => (SimpleGraph.hypercubeGraph n).Adj e.1 e.2

open Matrix in
private theorem generator_action {n : ℕ} (σ : State n) (f : State n → ℝ) :
    (interchangeGenerator n *ᵥ f) σ = 1 / 2 * ∑ e ∈ edges n,
      (f (σ * Equiv.swap e.1 e.2) - f σ) := by
  classical
  let step := fun e : Vertex n × Vertex n => σ * Equiv.swap e.1 e.2
  have rewriteFiber (τ : State n) :
      (univ.filter fun e : Vertex n × Vertex n =>
        (SimpleGraph.hypercubeGraph n).Adj e.1 e.2 ∧ τ = step e) =
        (edges n).filter fun e => step e = τ := by
    ext e
    simp [edges, eq_comm]
  have hsum : ∑ τ : State n, ((((edges n).filter fun e => step e = τ).card : ℝ) * f τ) =
      ∑ e ∈ edges n, f (step e) := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := step) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro τ _
    calc
      _ = ∑ _ ∈ (edges n).filter (fun e => step e = τ), f τ := by simp
      _ = _ := sum_congr rfl fun e he => congrArg f (mem_filter.mp he).2.symm
  change (∑ τ : State n, ((1 / 2 : ℝ) * ((univ.filter fun e : Vertex n × Vertex n =>
    (SimpleGraph.hypercubeGraph n).Adj e.1 e.2 ∧ τ = step e).card : ℝ) -
    (if τ = σ then 1 / 2 * ((edges n).card : ℝ) else 0)) * f τ) = _
  simp_rw [rewriteFiber, sub_mul, mul_assoc, ite_mul, zero_mul]
  rw [sum_sub_distrib, ← mul_sum, hsum, sum_ite_eq', sum_sub_distrib, mul_sub]
  simp [step, mul_assoc]

private theorem generator_rate (n : ℕ) : IsRateMatrix (interchangeGenerator n) := by
  classical
  constructor
  · intro σ τ h
    simp only [interchangeGenerator, ite_eq_right h.symm, sub_zero]
    positivity
  · intro σ
    simpa [Matrix.mulVec, dotProduct] using generator_action σ (fun _ => 1)

private theorem generator_symm (n : ℕ) (σ τ : State n) :
    interchangeGenerator n σ τ = interchangeGenerator n τ σ := by
  classical
  have swap_iff (x y : Vertex n) : τ = σ * Equiv.swap x y ↔ σ = τ * Equiv.swap x y := by
    constructor <;> rintro rfl <;> simp [mul_assoc]
  have hf : (univ.filter fun e : Vertex n × Vertex n =>
      (SimpleGraph.hypercubeGraph n).Adj e.1 e.2 ∧ τ = σ * Equiv.swap e.1 e.2) =
      univ.filter fun e => (SimpleGraph.hypercubeGraph n).Adj e.1 e.2 ∧
        σ = τ * Equiv.swap e.1 e.2 := by
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => swap_iff _ _
  unfold interchangeGenerator
  rw [hf]
  by_cases h : τ = σ <;> simp only [h, eq_comm (a := σ) (b := τ)]

/-- Total variation from the uniform law is nonincreasing in time. -/
theorem interchangeDistToUniform_antitone (n : ℕ) : Antitone (interchangeDistToUniform n) := by
  let Q := interchangeGenerator n
  let π := fun _ : State n => 1 / (Fintype.card (State n) : ℝ)
  have hQ : IsRateMatrix Q := generator_rate n
  have hbal : IsDetailedBalance π Q := fun σ τ => congrArg (_ * ·) (generator_symm n σ τ)
  intro s t hst
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hst
  change tvDist (ctmcTransition Q (s + u) 1) π ≤ tvDist (ctmcTransition Q s 1) π
  rw [ctmcTransition_add, Matrix.mul_apply_eq_vecMul]
  have h := PoincareMixing.tvDist_vecMul_le (hQ.ctmcTransition_mem_rowStochastic hu)
    (ctmcTransition Q s 1) π
  rwa [hbal.vecMul_ctmcTransition hQ.sum_row] at h

open scoped Matrix.Norms.Operator in
private theorem continuous_distance (n : ℕ) : Continuous (interchangeDistToUniform n) := by
  have h : Continuous (ctmcTransition (interchangeGenerator n)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_ctmcTransition_forward _ t).continuousAt
  change Continuous (fun t => (1 / 2 : ℝ) * ∑ τ : State n,
    |ctmcTransition (interchangeGenerator n) t 1 τ - 1 / (Fintype.card (State n) : ℝ)|)
  fun_prop

/-- If the distance is above the threshold at `s` and at most the threshold at a
nonnegative time `t`, the mixing time lies in `(s, t]`. -/
theorem interchangeMixingTime_bounds {n : ℕ} {s t : ℝ} (ht : 0 ≤ t)
    (hs : Real.exp (-1) < interchangeDistToUniform n s)
    (hm : interchangeDistToUniform n t ≤ Real.exp (-1)) :
    s < interchangeMixingTime n ∧ interchangeMixingTime n ≤ t := by
  let times := {u : ℝ | 0 ≤ u ∧ interchangeDistToUniform n u ≤ Real.exp (-1)}
  have hclosed : IsClosed times :=
    isClosed_Ici.inter (isClosed_le (continuous_distance n) continuous_const)
  have ht' : t ∈ times := ⟨ht, hm⟩
  have hmin := hclosed.isLeast_csInf ⟨_, ht'⟩ ⟨0, fun _ hu => hu.1⟩
  refine ⟨lt_of_not_ge (fun h => ?_), hmin.2 ht'⟩
  exact hs.not_ge ((interchangeDistToUniform_antitone n h).trans hmin.1.2)

open BooleanCube Matrix

private theorem sum_crossing {n : ℕ} (i : Fin n) (f : Vertex n → Vertex n → ℝ)
    (h : ∀ x y, x i = y i → f x y = 0) :
    ∑ e ∈ edges n, f e.1 e.2 = ∑ x, f x (flipCoord x i) := by
  classical
  simp only [edges, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (flipCoord x i)]
  · have adj : (SimpleGraph.hypercubeGraph n).Adj x (flipCoord x i) := by
      rw [SimpleGraph.hypercubeGraph_adj]
      exact ⟨i, by simp, fun j hj => by_contra fun hji => hj (by simp [hji])⟩
    exact ite_eq_left adj
  · intro y _ hy
    split_ifs with he
    · apply h
      by_contra hne
      apply hy
      obtain ⟨k, _, hk⟩ := (SimpleGraph.hypercubeGraph_adj _ _ _).mp he
      have hik := hk i hne
      funext j
      by_cases hj : j = i
      · subst j
        simpa using Bool.eq_not_of_ne (Ne.symm hne)
      · simpa [hj] using (not_ne_iff.mp (fun hxy => hj ((hk j hxy).trans hik.symm))).symm
    · rfl
  · simp

private noncomputable def overlap {n : ℕ} (i : Fin n) (σ : State n) : ℝ :=
  ∑ x : Vertex n, cubeVal (x i) * cubeVal (σ x i)

private theorem overlap_swap {n : ℕ} (i : Fin n) (σ : State n) {x y : Vertex n}
    (hne : x ≠ y) :
    overlap i (σ * Equiv.swap x y) - overlap i σ =
      (cubeVal (x i) - cubeVal (y i)) * (cubeVal (σ y i) - cubeVal (σ x i)) := by
  classical
  unfold overlap
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ x),
    ← add_sum_erase _ _ (mem_erase_of_ne_of_mem hne.symm (mem_univ y))]
  have hz (z : Vertex n) (hz : z ∈ (univ.erase x).erase y) :
      (σ * Equiv.swap x y) z = σ z := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)]
  rw [sum_eq_zero (fun z hz' => by rw [hz z hz', sub_self])]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private theorem overlap_same {n : ℕ} (i : Fin n) (σ : State n) (x y : Vertex n)
    (hxy : x i = y i) : overlap i (σ * Equiv.swap x y) = overlap i σ := by
  by_cases h : x = y
  · subst y
    rw [Equiv.swap_self]
    rfl
  · apply sub_eq_zero.mp
    rw [overlap_swap i σ h, hxy, sub_self, zero_mul]

private theorem generator_overlap {n : ℕ} (i : Fin n) (σ : State n) :
    (interchangeGenerator n *ᵥ overlap i) σ = -2 * overlap i σ := by
  classical
  rw [generator_action, sum_crossing i (fun x y => overlap i (σ * Equiv.swap x y) - overlap i σ)
    (fun x y h => sub_eq_zero.mpr (overlap_same i σ x y h))]
  let g := fun x : Vertex n => cubeVal (x i) * cubeVal (σ x i)
  have hterm (x : Vertex n) : overlap i (σ * Equiv.swap x (flipCoord x i)) - overlap i σ =
      -2 * (g (flipCoord x i) + g x) := by
    rw [overlap_swap i σ (flipCoord_ne_self x i).symm]
    simp only [g, flipCoord_apply_self, cubeVal_not]
    ring
  simp_rw [hterm]
  have hflip := Equiv.sum_comp (flipCoord_involutive i).toPerm g
  change (∑ x, g (flipCoord x i)) = ∑ x, g x at hflip
  rw [← mul_sum, sum_add_distrib, hflip]
  change 1 / 2 * (-2 * (overlap i σ + overlap i σ)) = _
  ring

private theorem generator_overlap_sq {n : ℕ} (i : Fin n) (σ : State n) :
    (interchangeGenerator n *ᵥ (fun τ => overlap i τ ^ 2)) σ ≤
      -4 * overlap i σ ^ 2 + 8 * Fintype.card (Vertex n) := by
  classical
  let d := fun (x y : Vertex n) => overlap i (σ * Equiv.swap x y) - overlap i σ
  have flat (x y : Vertex n) (h : x i = y i) : d x y = 0 :=
    sub_eq_zero.mpr (overlap_same i σ x y h)
  have hc : (∑ e ∈ edges n, d e.1 e.2 ^ 2) ≤ 16 * (Fintype.card (Vertex n) : ℝ) := by
    rw [sum_crossing i (fun x y => d x y ^ 2) (fun x y h => by simp [flat x y h])]
    have bound (x : Vertex n) : d x (flipCoord x i) ^ 2 ≤ 16 := by
      dsimp only [d]
      rw [overlap_swap i σ (flipCoord_ne_self x i).symm, flipCoord_apply_self, cubeVal_not]
      cases x i <;> cases σ (flipCoord x i) i <;> cases σ x i <;> norm_num
    simpa [mul_comm] using sum_le_sum (fun x (_ : x ∈ univ) => bound x)
  have hd := generator_overlap i σ
  rw [generator_action] at hd
  change 1 / 2 * (∑ e ∈ edges n, d e.1 e.2) = _ at hd
  have expand (e : Vertex n × Vertex n) :
      overlap i (σ * Equiv.swap e.1 e.2) ^ 2 - overlap i σ ^ 2 =
        2 * overlap i σ * d e.1 e.2 + d e.1 e.2 ^ 2 := by unfold d; ring
  rw [generator_action]
  simp_rw [expand]
  rw [sum_add_distrib, ← mul_sum]
  nlinarith only [hc, congrArg (· * (2 * overlap i σ)) hd]

private noncomputable def mean {n : ℕ} (f : State n → ℝ) (t : ℝ) : ℝ :=
  (ctmcTransition (interchangeGenerator n) t *ᵥ f) 1

open scoped Matrix.Norms.Operator in
private theorem deriv_mean {n : ℕ} (f : State n → ℝ) (t : ℝ) :
    HasDerivAt (mean f) (mean (interchangeGenerator n *ᵥ f) t) t := by
  let Q := interchangeGenerator n
  let L : Matrix (State n) (State n) ℝ →L[ℝ] (State n → ℝ) :=
    ((mulVecBilin ℝ ℝ).flip f).toContinuousLinearMap
  let ev := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : State n => ℝ) 1
  have hd := (ev.comp L).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ctmcTransition_forward Q t)
  change HasDerivAt (mean f) (((ctmcTransition Q t * Q) *ᵥ f) 1) t at hd
  change HasDerivAt (mean f) ((ctmcTransition Q t *ᵥ (Q *ᵥ f)) 1) t
  rw [mulVec_mulVec]
  exact hd

private theorem overlap_identity {n : ℕ} (i : Fin n) : overlap i 1 = Fintype.card (Vertex n) := by
  unfold overlap
  have term (x : Vertex n) : cubeVal (x i) * cubeVal (x i) = 1 := by cases x i <;> norm_num
  simp [term]

private theorem mean_overlap {n : ℕ} (i : Fin n) (t : ℝ) :
    mean (overlap i) t = Fintype.card (Vertex n) * Real.exp (-(2 * t)) := by
  let m := mean (overlap i)
  have h (u : ℝ) : HasDerivAt m (-2 * m u) u := by
    have hgen : interchangeGenerator n *ᵥ overlap i = (-2 : ℝ) • overlap i :=
      funext (generator_overlap i)
    simpa only [hgen, mean, mulVec_smul, Pi.smul_apply, smul_eq_mul, m] using
      deriv_mean (overlap i) u
  have hconst (u : ℝ) : HasDerivAt (fun v => m v * Real.exp (2 * v)) 0 u := by
    convert (h u).mul (((hasDerivAt_id u).const_mul 2).exp) using 1 <;> first | rfl | dsimp; ring
  have he := is_const_of_deriv_eq_zero (fun u => (hconst u).differentiableAt)
    (fun u => (hconst u).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at he
  have hz : m 0 = Fintype.card (Vertex n) := by simp [m, mean, overlap_identity]
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact he.trans hz

private theorem mean_overlap_sq {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    mean (fun σ => overlap i σ ^ 2) t ≤
      (Fintype.card (Vertex n) : ℝ) ^ 2 * Real.exp (-(4 * t)) + 2 * Fintype.card (Vertex n) := by
  let N : ℝ := Fintype.card (Vertex n)
  let f := fun σ => overlap i σ ^ 2
  let Q := interchangeGenerator n
  let v := mean f
  let dv := mean (Q *ᵥ f)
  have ineq (u : ℝ) (hu : 0 ≤ u) : dv u ≤ -4 * v u + 8 * N := by
    let p := ctmcTransition Q u 1
    have norm : ∑ τ, p τ = 1 := (generator_rate n).sum_ctmcTransition u 1
    calc
      dv u ≤ ∑ τ, p τ * (-4 * f τ + 8 * N) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (generator_overlap_sq i τ)
          ((generator_rate n).ctmcTransition_nonneg hu 1 τ)
      _ = -4 * v u + 8 * N := by
        simp only [mul_add, mul_left_comm (p _) (-4 : ℝ), sum_add_distrib, ← mul_sum,
          ← sum_mul, norm, one_mul]
        rfl
  let g := fun u => (v u - 2 * N) * Real.exp (4 * u)
  have dg (u : ℝ) : HasDerivAt g
      ((dv u + 4 * (v u - 2 * N)) * Real.exp (4 * u)) u := by
    convert ((deriv_mean f u).sub_const (2 * N)).mul
      (((hasDerivAt_id u).const_mul 4).exp) using 1 <;> first | rfl | dsimp [dv, v, Q]; ring
  have anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (dg u).continuousAt.continuousWithinAt)
      (fun u _ => (dg u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(dg u).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ineq u (interior_subset hu)])
          (Real.exp_pos _).le)
  have h := anti (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht
  have h0 : v 0 = N ^ 2 := by simp [v, mean, f, N, overlap_identity]
  change (v t - 2 * N) * Real.exp (4 * t) ≤ (v 0 - 2 * N) * Real.exp (4 * 0) at h
  rw [h0, mul_zero, Real.exp_zero, mul_one] at h
  change v t ≤ N ^ 2 * Real.exp (-(4 * t)) + 2 * N
  rw [Real.exp_neg, ← div_eq_mul_inv, ← sub_le_iff_le_add, le_div_iff₀ (Real.exp_pos _)]
  linarith [show 0 ≤ N by dsimp [N]; positivity]

private theorem mixed_moment_bounds {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    (hm : interchangeDistToUniform n t ≤ Real.exp (-1)) :
    Real.exp (-(2 * t)) ≤ 2 * Real.exp (-1) ∧
      Fintype.card (Vertex n) * Real.exp (-(4 * t)) ≤ 16 := by
  classical
  let N : ℝ := Fintype.card (Vertex n)
  let Q := interchangeGenerator n
  let p := ctmcTransition Q t 1
  let q := fun _ : State n => 1 / (Fintype.card (State n) : ℝ)
  let f := overlap i
  let μ := N * Real.exp (-(2 * t))
  have hp (σ) : 0 ≤ p σ := (generator_rate n).ctmcTransition_nonneg ht 1 σ
  have hq (σ) : 0 ≤ q σ := by dsimp [q]; positivity
  have hp1 : ∑ σ, p σ = 1 := (generator_rate n).sum_ctmcTransition t 1
  have hq1 : ∑ σ, q σ = 1 := by simp [q, Fintype.card_ne_zero]
  have bal : IsDetailedBalance q Q := fun σ τ => congrArg (_ * ·) (generator_symm n σ τ)
  have stationary (g : State n → ℝ) : ∑ σ, q σ * (Q *ᵥ g) σ = 0 := by
    change q ⬝ᵥ (Q *ᵥ g) = 0
    rw [dotProduct_mulVec, bal.vecMul_eq_zero (generator_rate n).sum_row, zero_dotProduct]
  have ef : ∑ σ, q σ * f σ = 0 := by
    have hz := stationary f
    simp only [Q, f, generator_overlap, mul_left_comm (q _) (-2 : ℝ), ← mul_sum] at hz
    linarith
  have ef2 : ∑ σ, q σ * f σ ^ 2 ≤ 2 * N := by
    have h := sum_le_sum (s := univ) fun σ _ =>
      mul_le_mul_of_nonneg_left (generator_overlap_sq i σ) (hq σ)
    change (∑ σ, q σ * (Q *ᵥ (fun τ => f τ ^ 2)) σ) ≤
      ∑ σ, q σ * (-4 * f σ ^ 2 + 8 * N) at h
    rw [stationary] at h
    simp only [mul_add, mul_left_comm (q _) (-4 : ℝ), sum_add_distrib, ← mul_sum,
      ← sum_mul, hq1, one_mul] at h
    linarith
  have ep : ∑ σ, p σ * f σ = μ := mean_overlap i t
  have hN : 0 < N := by dsimp [N]; positivity
  change tvDist p q ≤ Real.exp (-1) at hm
  constructor
  · have hb (σ) : |f σ| ≤ N := by
      exact (abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, N])
    have h := FiniteStatisticalDistance.abs_score_difference_le p q f hb
    rw [ep, ef, sub_zero, abs_of_pos (show 0 < μ by dsimp [μ]; positivity)] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    change N * Real.exp (-(2 * t)) ≤ _ at hh
    apply le_of_mul_le_mul_left _ hN
    linarith
  · have variance : ∑ σ, p σ * (f σ - μ) ^ 2 ≤ 2 * N := by
      have moment := mean_overlap_sq i ht
      change (∑ σ, p σ * f σ ^ 2) ≤ N ^ 2 * Real.exp (-(4 * t)) + 2 * N at moment
      have hs : μ ^ 2 = N ^ 2 * Real.exp (-(4 * t)) := by
        rw [show -(4 * t) = -(2 * t) + -(2 * t) by ring, Real.exp_add]
        dsimp only [μ]
        ring
      have term (σ) : p σ * (f σ - μ) ^ 2 =
          p σ * f σ ^ 2 - (p σ * f σ) * (2 * μ) + p σ * μ ^ 2 := by ring
      simp_rw [term]
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hp1, ep, one_mul]
      nlinarith only [moment, hs]
    -- The common mass of the two laws is close to one only if their means are close.
    have two (σ) : min (p σ) (q σ) * μ ^ 2 ≤
        2 * (p σ * (f σ - μ) ^ 2 + q σ * f σ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (p σ) (q σ)) (sq_nonneg (f σ - μ))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (p σ) (q σ)) (sq_nonneg (f σ))
      have h3 := mul_nonneg (le_min (hp σ) (hq σ)) (sq_nonneg (2 * f σ - μ))
      nlinarith only [h1, h2, h3]
    have h := sum_le_sum (s := univ) fun σ _ => two σ
    rw [← sum_mul, FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist hp1 hq1,
      ← mul_sum, sum_add_distrib] at h
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hmass : 1 / 2 ≤ 1 - tvDist p q := by linarith
    have hs : μ ^ 2 ≤ 16 * N := by
      linarith [mul_le_mul_of_nonneg_right hmass (sq_nonneg μ)]
    have expSq : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    change N * Real.exp (-(4 * t)) ≤ 16
    rw [expSq]
    apply le_of_mul_le_mul_left _ hN
    simpa [μ, mul_pow, sq, mul_assoc, mul_comm, mul_left_comm] using hs

private theorem heat_positive (n : ℕ) (σ τ : State n) {t : ℝ} (ht : 0 < t) :
    0 < ctmcTransition (interchangeGenerator n) t σ τ := by
  classical
  let Q := interchangeGenerator n
  let P := ctmcTransition Q
  let pos := fun (a b : State n) => ∀ u : ℝ, 0 < u → 0 < P u a b
  have hQ := generator_rate n
  obtain ⟨c, _, hshift⟩ := hQ.exists_add_smul_one_nonneg
  have direct (a b : State n) (h : a = b ∨ 0 < Q a b) : pos a b := by
    intro u hu
    dsimp only [P]
    rw [ctmcTransition_eq_exp_smul_uniformized Q c u]
    apply mul_pos (Real.exp_pos _)
    apply lt_of_lt_of_le _ (one_add_le_ctmcTransition_of_nonneg hshift hu.le a b)
    by_cases hab : a = b
    · subst b
      rw [one_apply_eq]
      linarith [mul_nonneg hu.le (hshift a a)]
    · have hpos := h.resolve_left hab
      simpa [one_apply_ne hab] using mul_pos hu hpos
  have trans {a b d : State n} (hab : pos a b) (hbd : pos b d) : pos a d := by
    intro u hu
    let v := u / 2
    have hv' : 0 < v := half_pos hu
    change 0 < ctmcTransition Q u a d
    rw [show u = v + v by dsimp [v]; ring, ctmcTransition_add, Matrix.mul_apply]
    apply lt_of_lt_of_le (mul_pos (hab v hv') (hbd v hv'))
    exact single_le_sum (f := fun k => P v a k * P v k d) (fun k _ =>
      mul_nonneg (hQ.ctmcTransition_nonneg hv'.le _ _) (hQ.ctmcTransition_nonneg hv'.le _ _))
      (mem_univ b)
  have edge (x y : Vertex n) (hxy : (SimpleGraph.hypercubeGraph n).Adj x y) (a : State n) :
      pos a (a * Equiv.swap x y) := by
    apply direct _ _ (Or.inr ?_)
    have hne : a * Equiv.swap x y ≠ a := by simpa [Equiv.swap_eq_one_iff] using hxy.ne
    change 0 < interchangeGenerator n a (a * Equiv.swap x y)
    simp only [interchangeGenerator, ite_eq_right hne, sub_zero]
    apply mul_pos (by norm_num)
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hxy, rfl⟩⟩
  -- Conjugating by one edge swap shortens the remaining swap by one coordinate.
  let diff := fun (x y : Vertex n) => univ.filter fun i => x i ≠ y i
  have swap (x y : Vertex n) (a : State n) : pos a (a * Equiv.swap x y) := by
    generalize hd : (diff x y).card = k
    induction k using Nat.strong_induction_on generalizing x y a with
    | ind k ih =>
      by_cases hxy : x = y
      · subst y
        rw [Equiv.swap_self]
        exact direct a a (Or.inl rfl)
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
      let z := flipCoord x i
      have hxz : x ≠ z := (flipCoord_ne_self x i).symm
      have adj : (SimpleGraph.hypercubeGraph n).Adj x z := by
        rw [SimpleGraph.hypercubeGraph_adj]
        exact ⟨i, by simp [z], fun j hj => by_contra fun hji => hj (by simp [z, hji])⟩
      by_cases hzy : z = y
      · exact edge x y (hzy ▸ adj) a
      have smaller : diff z y = (diff x y).erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [diff, z, Bool.eq_not_of_ne (Ne.symm hi)]
        · simp [diff, z, hj]
      have hi' : i ∈ diff x y := mem_filter.mpr ⟨mem_univ _, hi⟩
      have lt : (diff z y).card < k := by rw [smaller, ← hd]; exact card_erase_lt_of_mem hi'
      have path := trans (trans (edge x z adj a) (ih _ lt z y _ rfl))
        (edge x z adj _)
      have twist : Equiv.swap x z * Equiv.swap z y * Equiv.swap x z = Equiv.swap x y := by
        rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap x z) z y, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) (Ne.symm hzy), mul_assoc,
          Equiv.swap_mul_self, mul_one]
      rw [← twist]
      simpa only [mul_assoc] using path
  have allPerm (g : State n) (a : State n) : pos a (a * g) := by
    induction g using Equiv.Perm.swap_induction_on generalizing a with
    | one => simpa using direct a a (Or.inl rfl)
    | swap_mul g x y _ ih => simpa [mul_assoc] using trans (swap x y a) (ih (a * Equiv.swap x y))
  have h : pos σ τ := by simpa using allPerm (σ⁻¹ * τ) σ
  exact h t ht

private theorem exists_mixed (n : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ interchangeDistToUniform n t ≤ Real.exp (-1) := by
  let Q := interchangeGenerator n
  let P := ctmcTransition Q 1
  let π := fun _ : State n => 1 / (Fintype.card (State n) : ℝ)
  have hQ := generator_rate n
  have hP := hQ.ctmcTransition_mem_rowStochastic (by norm_num : (0 : ℝ) ≤ 1)
  have bal : IsDetailedBalance π Q := fun a b => congrArg (_ * ·) (generator_symm n a b)
  have prim : P.IsPrimitive := by
    refine ⟨fun a b => hQ.ctmcTransition_nonneg (by norm_num) a b, 1, by decide, ?_⟩
    simpa only [pow_one] using fun a b => heat_positive n a b (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C, α, hα, hα', hb⟩ := FiniteMarkovChainConvergence.exists_tvDist_pow_le hP prim
    (π := π) (fun _ => by dsimp [π]; positivity) (by simp [π, Fintype.card_ne_zero])
    (bal.vecMul_ctmcTransition hQ.sum_row 1)
  have lim : Filter.Tendsto (fun k : ℕ => C * α ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα hα').const_mul C
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const (Real.exp_pos (-1))).exists
  have power (r : ℕ) : ctmcTransition Q r = P ^ r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.cast_succ, ctmcTransition_add, ih, pow_succ]
  refine ⟨k, Nat.cast_nonneg _, ?_⟩
  change tvDist (ctmcTransition Q k 1) π ≤ _
  rw [power]
  exact (hb k 1).trans hk.le

/-- The mixing time is bounded below by a positive constant times the cube dimension. -/
theorem interchangeMixingTime_linear_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * n ≤ interchangeMixingTime n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  let c := min (Real.log 2 / 8) ((1 - Real.log 2) / 16)
  refine ⟨c, lt_min (by positivity) (by linarith), ?_⟩
  intro n hn
  obtain ⟨s, hs, hsm⟩ := exists_mixed n
  apply le_csInf (show {t : ℝ | 0 ≤ t ∧ interchangeDistToUniform n t ≤ Real.exp (-1)}.Nonempty
    from ⟨s, hs, hsm⟩)
  intro t ⟨ht, hm⟩
  obtain ⟨h₁, h₂⟩ := mixed_moment_bounds (n := n) ⟨0, hn⟩ ht hm
  by_cases hlarge : 8 ≤ n
  · have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hlarge
    have h₂' : (2 : ℝ) ^ n * Real.exp (-(4 * t)) ≤ 16 := by simpa [Vertex] using h₂
    have hl := Real.log_le_log (by positivity) h₂'
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans
    norm_num at hl
    nlinarith [mul_le_mul_of_nonneg_right hn8 hlog.le]
  · have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast (by omega : n ≤ 8)
    have htwo : (2 : ℝ) * Real.exp (-1) = Real.exp (Real.log 2 - 1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
    rw [htwo, Real.exp_le_exp] at h₁
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans
    nlinarith [mul_le_mul_of_nonneg_right hn8 (sub_nonneg.mpr hlog'.le)]

private theorem distance_sq_le_return (n : ℕ) (t : ℝ) :
    4 * interchangeDistToUniform n t ^ 2 ≤
      Fintype.card (State n) * ctmcTransition (interchangeGenerator n) (t + t) 1 1 - 1 := by
  let Q := interchangeGenerator n
  let p := ctmcTransition Q t 1
  let M : ℝ := Fintype.card (State n)
  have hM : 0 < M := by dsimp [M]; positivity
  have hp : ∑ σ, p σ = 1 := (generator_rate n).sum_ctmcTransition t 1
  have bal : IsDetailedBalance (fun _ => 1) Q := fun a b => by simpa using generator_symm n a b
  have ret : ctmcTransition Q (t + t) 1 1 = ∑ σ, p σ ^ 2 := by
    rw [ctmcTransition_add, Matrix.mul_apply]
    apply sum_congr rfl
    intro σ _
    have hs : ctmcTransition Q t σ 1 = p σ := by simpa using bal.ctmcTransition t σ 1
    rw [hs]
    exact (sq _).symm
  have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (State n)))
    (f := fun σ => |p σ - 1 / M|)
  simp only [sq_abs, card_univ] at hc
  have term (σ) : (p σ - 1 / M) ^ 2 = p σ ^ 2 - p σ * (2 / M) + (1 / M) ^ 2 := by ring
  simp_rw [term] at hc
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp, one_mul, sum_const, card_univ,
    nsmul_eq_mul] at hc
  change (∑ σ, |p σ - 1 / M|) ^ 2 ≤
    M * ((∑ σ, p σ ^ 2) - 2 / M + M * (1 / M) ^ 2) at hc
  change 4 * (1 / 2 * ∑ σ, |p σ - 1 / M|) ^ 2 ≤ M * ctmcTransition Q (t + t) 1 1 - 1
  rw [ret]
  calc
    _ = (∑ σ, |p σ - 1 / M|) ^ 2 := by ring
    _ ≤ _ := hc
    _ = _ := by field_simp; ring

/-- A return-probability bound at twice a linear time suffices for linear mixing. -/
theorem hypercubeInterchangeMixingOrder_of_return_bound {C : ℝ} (hC : 0 < C)
    (hreturn : ∀ n : ℕ, 1 ≤ n →
      Fintype.card (Equiv.Perm (Fin n → Bool)) *
        (NormedSpace.exp ((2 * (C * n)) • interchangeGenerator n)) 1 1 ≤
          1 + 4 * Real.exp (-1) ^ 2) : hypercubeInterchangeMixingOrder := by
  obtain ⟨c, hc, lower⟩ := interchangeMixingTime_linear_lower
  refine ⟨c, C, hc, hC, fun n hn => ⟨lower n hn, ?_⟩⟩
  apply csInf_le (show BddBelow {t : ℝ | 0 ≤ t ∧ interchangeDistToUniform n t ≤ Real.exp (-1)}
    from ⟨0, fun _ ht => ht.1⟩)
  refine ⟨by positivity, ?_⟩
  have h := distance_sq_le_return n (C * n)
  rw [← two_mul, ctmcTransition] at h
  nlinarith only [h, hreturn n hn, Real.exp_pos (-1)]

private theorem generator_hermitian (n : ℕ) : (interchangeGenerator n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simpa using generator_symm n j i

open scoped Matrix.Norms.Operator in
private theorem trace_heat_eq_return (n : ℕ) (t : ℝ) :
    (NormedSpace.exp (t • interchangeGenerator n)).trace =
      Fintype.card (State n) * (NormedSpace.exp (t • interchangeGenerator n)) 1 1 := by
  classical
  let Q := interchangeGenerator n
  have shift (a i j : State n) : Q (a * i) (a * j) = Q i j := by
    simp [Q, interchangeGenerator, mul_assoc]
  have diag (a : State n) : NormedSpace.exp (t • Q) a a = NormedSpace.exp (t • Q) 1 1 := by
    let R := Matrix.reindexAlgEquiv ℝ ℝ (Equiv.mulLeft a).symm
    have fixed : R Q = Q := by ext i j; exact shift a i j
    have cont : Continuous R := R.toLinearMap.continuous_of_finiteDimensional
    have h := NormedSpace.map_exp R.toRingHom cont (t • Q)
    change R (NormedSpace.exp (t • Q)) = NormedSpace.exp (R (t • Q)) at h
    rw [map_smul, fixed] at h
    have := congrArg (fun A : Matrix (State n) (State n) ℝ => A 1 1) h
    change NormedSpace.exp (t • Q) (a * 1) (a * 1) = _ at this
    simpa only [mul_one] using this
  change (∑ a : State n, NormedSpace.exp (t • Q) a a) = _
  simp_rw [diag]
  simp [Q]

private theorem sum_exp_levels {ι : Type*} [Fintype ι] (rates : ι → ℝ) (level : ι → ℕ)
    {n N : ℕ} {a : ℝ} (ha : 0 < a) (hn : 1 ≤ n)
    (hN : N = 2 ^ n) (hmax : ∀ i, level i ≤ N)
    (hrate : ∀ i, rates i ≤ -a * level i)
    (hcard : ∀ j ≤ N, (univ.filter (fun i => level i = j)).card ≤ N ^ (2 * j)) :
    ∑ i, Real.exp ((6 * Real.log 2 / a * n) * rates i) ≤ 8 / 7 := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htime : 0 ≤ 6 * Real.log 2 / a * (n : ℝ) := by positivity
  have term (i : ι) : Real.exp (6 * Real.log 2 / a * n * rates i) ≤
      (1 / (2 : ℝ) ^ (6 * n)) ^ level i := by
    calc
      _ ≤ Real.exp (6 * Real.log 2 / a * n * (-a * level i)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hrate i) htime)
      _ = Real.exp (-(((6 * n * level i : ℕ) : ℝ) * Real.log 2)) := by
        congr 1
        push_cast
        field_simp
      _ = _ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_mul]
        simp
  let b := (1 / (2 : ℝ) ^ (6 * n))
  have hj (j : ℕ) (hj : j ≤ N) :
      ∑ i ∈ univ.filter (fun i => level i = j), b ^ level i ≤ (1 / 8 : ℝ) ^ j := by
    calc
      _ = ((univ.filter (fun i => level i = j)).card : ℝ) * b ^ j := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun i hi => congrArg (b ^ ·) (mem_filter.mp hi).2
      _ ≤ (N : ℝ) ^ (2 * j) * b ^ j := by
        gcongr
        exact_mod_cast hcard j hj
      _ = ((1 / (2 : ℝ) ^ (4 * n))) ^ j := by
        dsimp [b]
        rw [hN]
        push_cast
        rw [pow_mul, ← mul_pow]
        congr 1
        rw [show 6 * n = n * 2 + 4 * n by omega, pow_add, pow_mul]
        field_simp
      _ ≤ _ := by
        gcongr
        exact (show (8 : ℝ) ≤ 2 ^ (4 * n) from
          (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have geom (k : ℕ) : ∑ j ∈ range k, (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
    have h := geom_sum_mul (1 / 8 : ℝ) k
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) k]
  calc
    _ ≤ ∑ i, b ^ level i := sum_le_sum fun i _ => term i
    _ = ∑ j ∈ range (N + 1), ∑ i ∈ univ.filter (fun i => level i = j), b ^ level i :=
      (sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hmax i))) _).symm
    _ ≤ _ := (sum_le_sum fun j hj' => hj j (Nat.le_of_lt_succ (mem_range.mp hj'))).trans (geom _)


open MathlibExt.Probability.RandomTranspositionFiltration
open MathlibExt.Analysis.InnerProductSpace.CourantFischer
open MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing

private abbrev ShuffleSpace (V : Type*) [Fintype V] := EuclideanSpace ℝ (Equiv.Perm V)

private noncomputable def swapSum (V : Type*) [Fintype V] [DecidableEq V] :
    ShuffleSpace V →ₗ[ℝ] ShuffleSpace V where
  toFun f := WithLp.toLp 2 (transSum univ f.ofLp)
  map_add' f g := by ext; simp [transSum, sum_add_distrib]
  map_smul' c f := by ext; simp [transSum, mul_sum]

private theorem swapSum_symmetric (V : Type*) [Fintype V] [DecidableEq V] :
    (swapSum V).IsSymmetric := by
  intro f g
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, swapSum, LinearMap.coe_mk,
    AddHom.coe_mk, transSum, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [sum_comm]; enter [2, x]; rw [sum_comm]
  conv_rhs => rw [sum_comm]; enter [2, x]; rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  let e := Equiv.mulRight (Equiv.swap x y)
  simpa [e, mul_assoc] using
    Equiv.sum_comp e (fun σ => g.ofLp (σ * Equiv.swap x y) * f.ofLp σ)

private noncomputable def marginals (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) :
    ShuffleSpace V →ₗ[ℝ] (((Fin j → V) × (Fin j → V)) → ℝ) where
  toFun f p := ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => ∀ i, σ (p.1 i) = p.2 i), f.ofLp σ
  map_add' f g := by ext; simp [sum_add_distrib]
  map_smul' c f := by ext; simp [mul_sum]

private theorem swapSum_preserves_kernel {V : Type*} [Fintype V] [DecidableEq V] (j : ℕ)
    (f : ShuffleSpace V) (hf : f ∈ (marginals V j).ker) :
    swapSum V f ∈ (marginals V j).ker := by
  classical
  apply LinearMap.mem_ker.mpr
  funext p
  change (∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => ∀ i, σ (p.1 i) = p.2 i),
    ∑ x : V, ∑ y : V, f.ofLp (σ * Equiv.swap x y)) = 0
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  let s := Equiv.swap x y
  let v : Fin j → V := s ∘ p.1
  have hz := congrFun (LinearMap.mem_ker.mp hf) (v, p.2)
  change (∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => ∀ i, σ (v i) = p.2 i), f.ofLp σ) = 0 at hz
  rw [← hz]
  apply sum_nbij' (· * s) (· * s)
  · intro σ hσ
    simpa [v, s, Equiv.Perm.mul_apply] using hσ
  · intro σ hσ
    simpa [v, s, Equiv.Perm.mul_apply] using hσ
  · simp [s, mul_assoc]
  · simp [s, mul_assoc]
  · exact fun _ _ => rfl

private theorem marginals_sym_zero {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : j ≤ Fintype.card V) {f : ShuffleSpace V} (hf : f ∈ (marginals V j).ker)
    {R : Finset V} (hR : Fintype.card V - j ≤ R.card) : symSum R f.ofLp = 0 := by
  classical
  apply symSum_eq_zero_of_card_ge _ R hR
  intro B hB
  let e : ↥Bᶜ ≃ Fin j := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_compl, hB]
    omega)
  let v : Fin j → V := fun i => e.symm i
  funext σ
  have he (τ : Equiv.Perm V) : (∀ i, τ (v i) = σ (v i)) ↔ ∀ x ∉ B, τ x = σ x := by
    constructor
    · intro h x hx
      simpa [v] using h (e ⟨x, mem_compl.mpr hx⟩)
    · exact fun h i => h _ (mem_compl.mp (e.symm i).property)
  have hz := congrFun (LinearMap.mem_ker.mp hf) (v, σ ∘ v)
  change (∑ τ ∈ univ.filter (fun τ : Equiv.Perm V => ∀ i, τ (v i) = σ (v i)), f.ofLp τ) = 0 at hz
  simpa only [symSum_eq_sum_agree, ← he, Pi.zero_apply] using hz

private theorem swap_rayleigh_bound {V : Type*} [Fintype V] [DecidableEq V]
    (K : Submodule ℝ (ShuffleSpace V)) (t : ℕ)
    (hK : ∀ x ∈ K, swapSum V x ∈ K)
    (hvan : ∀ x ∈ K, ∀ B : Finset V, t < B.card → symSum B x.ofLp = 0)
    (x : ShuffleSpace V) (hx : x ∈ K) :
    rayleighForm (swapSum V) x ≤ Fintype.card V * (t : ℝ) * ‖x‖ ^ 2 := by
  let S := (swapSum V).restrict hK
  have hS : S.IsSymmetric := (swapSum_symmetric V).restrict_invariant hK
  let b := hS.eigenvectorBasis rfl
  let u := hS.eigenvalues rfl
  have hbound (i) : u i ≤ (Fintype.card V : ℝ) * t := by
    let f := ((b i : K) : ShuffleSpace V)
    have hf : f.ofLp ≠ 0 := by
      intro h
      apply b.toBasis.ne_zero i
      exact Subtype.ext ((WithLp.linearEquiv 2 ℝ _).injective h)
    have he : transSum univ f.ofLp = u i • f.ofLp :=
      congrArg (fun z : K => (z : ShuffleSpace V).ofLp) (hS.apply_eigenvectorBasis rfl i)
    simpa only [card_univ] using eigenvalue_le_card_mul univ t hf he
      (fun B _ hb => hvan f (b i).property B hb)
  let z : K := ⟨x, hx⟩
  change rayleighForm S z ≤ (Fintype.card V : ℝ) * t * ‖z‖ ^ 2
  rw [rayleighForm_eq_expansion hS rfl, ← b.sum_sq_norm_inner_right z, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)

private theorem trace_bound_of_comparison {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (hcompare : ∀ x : ShuffleSpace (Vertex n),
      rayleighForm (interchangeGenerator n).toEuclideanLin x ≤
        a * (rayleighForm (swapSum (Vertex n)) x / Fintype.card (Vertex n) -
          Fintype.card (Vertex n) * ‖x‖ ^ 2)) :
    (NormedSpace.exp ((6 * Real.log 2 / a * n) • interchangeGenerator n)).trace ≤ 8 / 7 := by
  classical
  let N := Fintype.card (Vertex n)
  let m := Fintype.card (State n)
  let Q := interchangeGenerator n
  have hN : N = 2 ^ n := by simp [N]
  have hNpos : 0 < N := Fintype.card_pos
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  let H := generator_hermitian n
  let T := Q.toEuclideanLin
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr H
  have hdim : Module.finrank ℝ (ShuffleSpace (Vertex n)) = m := finrank_euclideanSpace
  let rates := hT.eigenvalues hdim
  have fit (i : Fin m) : (i : ℕ) < N ^ (2 * N) := by
    have hm : m = N.factorial := Fintype.card_perm
    exact (i.isLt.trans_le (hm.le.trans (Nat.factorial_le_pow _))).trans_le
      (Nat.pow_le_pow_right hNpos (by omega))
  -- The marginals of j labeled positions have at most N^(2j) coordinates.
  let lev (i : Fin m) := Nat.find (show ∃ j : ℕ, i.val < N ^ (2 * j) from ⟨N, fit i⟩)
  have hs (i : Fin m) : i.val < N ^ (2 * lev i) :=
    Nat.find_spec (p := fun j => i.val < N ^ (2 * j)) _
  have hlev (i : Fin m) : lev i ≤ N := Nat.find_min' _ (fit i)
  have bound (i : Fin m) : rates i ≤ -a * lev i := by
    by_cases h : lev i = 0
    · rw [h, Nat.cast_zero, mul_zero]
      let x := hT.eigenvectorBasis hdim i
      have hw := swap_rayleigh_bound (V := Vertex n) ⊤ N (by simp)
        (fun _ _ B hb => (hb.not_ge B.card_le_univ).elim) x (by simp)
      have hx : ‖x‖ = 1 := (hT.eigenvectorBasis hdim).norm_eq_one _
      have hr : rayleighForm T x = rates i := by
        change inner ℝ (T x) x = _
        rw [hT.apply_eigenvectorBasis hdim i, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
        simp [rates]
      have hc := hcompare x
      change rayleighForm T x ≤ a * (rayleighForm (swapSum (Vertex n)) x / N - N * ‖x‖ ^ 2) at hc
      rw [← hr]
      apply hc.trans
      apply mul_nonpos_of_nonneg_of_nonpos ha.le
      apply sub_nonpos.mpr
      apply (div_le_iff₀ hNreal).mpr
      nlinarith only [hw]
    · let j := lev i - 1
      have hj : j < N := by have := hlev i; dsimp [j]; omega
      have hprev : N ^ (2 * j) ≤ i.val := by
        apply le_of_not_gt
        intro hi
        have hl : lev i ≤ j := Nat.find_min' _ hi
        dsimp [j] at hl
        omega
      let L := marginals (Vertex n) j
      have hrange : Module.finrank ℝ L.range ≤ N ^ (2 * j) := by
        have := L.range.finrank_le
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun,
          two_mul, pow_add, N] using this
      have hrank := L.finrank_range_add_finrank_ker
      rw [hdim] at hrank
      obtain ⟨W, hW, hdimW⟩ := exists_submodule_le_finrank_eq (W := L.ker)
        (show m - i.val ≤ Module.finrank ℝ L.ker by omega)
      obtain ⟨x, hx, hx1, hr⟩ := exists_unit_ge_of_submodule hT hdim i.isLt W hdimW
      have hw := swap_rayleigh_bound L.ker (N - (j + 1))
        (swapSum_preserves_kernel j) (fun f hf B hb => marginals_sym_zero hj.le hf (by omega))
        x (hW hx)
      have ht : ((N - (j + 1) : ℕ) : ℝ) = N - (lev i : ℝ) := by
        rw [Nat.cast_sub (by omega), show j + 1 = lev i by dsimp [j]; omega]
      have hw' : rayleighForm (swapSum (Vertex n)) x / N ≤ N - (lev i : ℝ) := by
        apply (div_le_iff₀ hNreal).mpr
        rw [hx1, one_pow, mul_one, ht] at hw
        simpa [mul_comm, N] using hw
      have hc := hcompare x
      change rayleighForm T x ≤ a * (rayleighForm (swapSum (Vertex n)) x / N - N * ‖x‖ ^ 2) at hc
      rw [hx1, one_pow, mul_one] at hc
      exact hr.trans (hc.trans (by nlinarith [mul_le_mul_of_nonneg_left hw' ha.le]))
  have count (j : ℕ) (_hj : j ≤ N) :
      (univ.filter (fun i => lev i = j)).card ≤ N ^ (2 * j) := by
    rw [← card_range (N ^ (2 * j))]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2 ▸ hs i)
  have spectral := sum_exp_levels rates lev ha hn hN hlev bound count
  rw [H.trace_exp_smul_eq_sum]
  let e : State n ≃ Fin m := (Fintype.equivOfCardEq (Fintype.card_fin m)).symm
  exact (e.sum_comp (fun i => Real.exp ((6 * Real.log 2 / a * n) * rates i))).le.trans spectral

/-- A dimension-independent Dirichlet form comparison with all vertex transpositions
implies the linear upper bound for the hypercube. The all-pairs sum is divided by the
number of vertices. -/
private theorem hypercubeInterchangeMixingOrder_of_comparison {a : ℝ} (ha : 0 < a)
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ f : Equiv.Perm (Fin n → Bool) → ℝ,
      ∑ σ, f σ * (interchangeGenerator n *ᵥ f) σ ≤ a *
        ((∑ σ, f σ * ∑ x, ∑ y, f (σ * Equiv.swap x y)) / (2 : ℝ) ^ n -
          2 ^ n * ∑ σ, (f σ) ^ 2)) : hypercubeInterchangeMixingOrder := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply hypercubeInterchangeMixingOrder_of_return_bound (C := 3 * Real.log 2 / a) (by positivity)
  intro n hn
  rw [← trace_heat_eq_return, show 2 * (3 * Real.log 2 / a * n) = 6 * Real.log 2 / a * n by ring]
  apply (trace_bound_of_comparison hn ha ?_).trans
  · have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
    nlinarith [sq_nonneg (Real.exp (-1) - 1 / 3)]
  · intro x
    simpa [rayleighForm, swapSum, transSum, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
      RCLike.inner_apply] using h n hn x.ofLp

open scoped BigOperators

private def route {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X)
    (b : Vertex n) : List (Fin n) → Equiv.Perm X
  | [] => 1
  | i :: l => route s b l * (if b i then s i else 1)

private theorem route_flip {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X) (b : Vertex n)
    {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) : route s (flipCoord b i) l = route s b l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : i ≠ j ∧ i ∉ l := by simpa using hi
    simp only [route, ih h.2, flipCoord_apply_of_ne b h.1.symm]

-- When a coordinate is averaged, the increase in this potential is bounded by the squared
-- displacement of the original function along that coordinate.
private def potentialTerm (u v : ℝ) := 4 * u * (u - v) - u ^ 2 + v ^ 2

private theorem potential_step {X : Type*} [Fintype X] (s : Equiv.Perm X)
    (hs : Function.Involutive s) (u v : X → ℝ) :
    ∑ x, potentialTerm (u x) ((v x + v (s x)) / 2) ≤
      ∑ x, potentialTerm (u x) (v x) + ∑ x, (u x - u (s x)) ^ 2 := by
  let cost (x : X) := potentialTerm (u x) ((v x + v (s x)) / 2) -
    potentialTerm (u x) (v x) - (u x - u (s x)) ^ 2
  have pair (x) : cost x + cost (s x) ≤ 0 := by
    dsimp only [cost, potentialTerm]
    rw [hs x]
    nlinarith [sq_nonneg (2 * (u x - u (s x)) - (v x - v (s x)))]
  have hh := sum_le_sum (s := univ) fun x _ => pair x
  rw [sum_add_distrib, Equiv.sum_comp s cost, sum_const_zero] at hh
  dsimp only [cost] at hh
  simp only [sum_sub_distrib] at hh
  linarith

private noncomputable def routeMean {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X)
    (u : X → ℝ) (l : List (Fin n)) (x : X) : ℝ :=
  𝔼 b : Vertex n, u (route s b l x)

private theorem routeMean_cons {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X)
    (u : X → ℝ) (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) (x : X) :
    routeMean s u (i :: l) x = (routeMean s u l x + routeMean s u l (s i x)) / 2 := by
  let g (b : Vertex n) := u (route s b (i :: l) x)
  have pair (b) : g b + g (flipCoord b i) = u (route s b l x) + u (route s b l (s i x)) := by
    dsimp only [g, route]
    rw [route_flip s b hi, flipCoord_apply_self]
    cases h : b i <;> simp [add_comm]
  have hh := expect_congr (s := univ) rfl fun b _ => pair b
  rw [expect_add_distrib, expect_comp_flipCoord, expect_add_distrib] at hh
  change (𝔼 b, g b) = _
  dsimp only [routeMean]
  linarith

private theorem route_cost {X : Type*} [Fintype X] {n : ℕ} (s : Fin n → Equiv.Perm X)
    (hs : ∀ i, Function.Involutive (s i)) (u : X → ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    (𝔼 b : Vertex n, ∑ x, (u x - u (route s b l x)) ^ 2) ≤
      ∑ i ∈ l.toFinset, ∑ x, (u x - u (s i x)) ^ 2 := by
  classical
  have hp (k : List (Fin n)) (hk : k.Nodup) :
      ∑ x, potentialTerm (u x) (routeMean s u k x) ≤
        ∑ i ∈ k.toFinset, ∑ x, (u x - u (s i x)) ^ 2 := by
    induction k with
    | nil => simp [routeMean, route, potentialTerm]
    | cons i k ih =>
      obtain ⟨hi, hk⟩ := List.nodup_cons.mp hk
      have hi' : i ∉ k.toFinset := by simpa using hi
      simp only [routeMean_cons s u i k hi, List.toFinset_cons, sum_insert hi']
      linarith only [potential_step (s i) (hs i) u (routeMean s u k), ih hk]
  have ident (b : Vertex n) : (∑ x, (u x - u (route s b l x)) ^ 2) =
      ∑ x, 2 * u x * (u x - u (route s b l x)) := by
    have h := Equiv.sum_comp (route s b l) (fun x => u x ^ 2)
    simp_rw [sub_sq, mul_sub, sum_add_distrib, sum_sub_distrib, h]
    ring_nf
    rw [sum_mul]
    ring
  calc
    _ = ∑ x, 2 * u x * (u x - routeMean s u l x) := by
      simp_rw [ident, expect_sum_comm, ← mul_expect, expect_sub_distrib, Fintype.expect_const]
      rfl
    _ ≤ ∑ x, potentialTerm (u x) (routeMean s u l x) := sum_le_sum fun x _ => by
      dsimp only [potentialTerm]
      nlinarith [sq_nonneg (u x - routeMean s u l x)]
    _ ≤ _ := hp l hl

private def moveParticle {n : ℕ} (i : Fin n) (p : Vertex n × State n) : Vertex n × State n :=
  (flipCoord p.1 i, p.2 * Equiv.swap p.1 (flipCoord p.1 i))

private theorem moveParticle_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (moveParticle i) := by
  rintro ⟨z, σ⟩
  simp [moveParticle, Equiv.swap_comm (flipCoord z i) z, mul_assoc]

private def particleStep {n : ℕ} (i : Fin n) : Equiv.Perm (Vertex n × State n) :=
  (moveParticle_involutive i).toPerm _

private theorem route_cons_true {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X) {b : Vertex n}
    {i : Fin n} (hi : b i = true) (l : List (Fin n)) (p : X) :
    route s b (i :: l) p = route s b l (s i p) := by simp [route, hi, Equiv.Perm.mul_apply]

private theorem route_cons_false {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X) {b : Vertex n}
    {i : Fin n} (hi : b i = false) (l : List (Fin n)) (p : X) :
    route s b (i :: l) p = route s b l p := by simp [route, hi]

private theorem route_preserves {X : Type*} {n : ℕ} (s : Fin n → Equiv.Perm X)
    (b : Vertex n) (l : List (Fin n)) (P : X → Prop)
    (h : ∀ i ∈ l, ∀ x, P x → P (s i x)) {p : X} (hp : P p) : P (route s b l p) := by
  induction l generalizing p with
  | nil => exact hp
  | cons i l ih =>
    have tail {q : X} (hq : P q) : P (route s b l q) :=
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) hq
    cases hi : b i with
    | false => rw [route_cons_false s hi]; exact tail hp
    | true => rw [route_cons_true s hi]; exact tail (h i List.mem_cons_self p hp)

private theorem route_translate {n : ℕ} (b : Vertex n) (l : List (Fin n))
    (a : State n) (p : Vertex n × State n) :
    route particleStep b l (p.1, a * p.2) =
      ((route particleStep b l p).1, a * (route particleStep b l p).2) := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    cases h : b i with
    | false => simpa only [route_cons_false particleStep h] using ih p
    | true =>
      simp only [route_cons_true particleStep h]
      simpa [particleStep, Function.Involutive.toPerm, moveParticle, mul_assoc] using
        ih (particleStep i p)

private theorem route_endpoint {n : ℕ} (b : Vertex n) (l : List (Fin n))
    (hl : l.Nodup) (p : Vertex n × State n) (k : Fin n) :
    (route particleStep b l p).1 k = if k ∈ l ∧ b k = true then !(p.1 k) else p.1 k := by
  induction l generalizing p with
  | nil => simp [route]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    cases h : b i with
    | false =>
      rw [route_cons_false particleStep h, ih hl]
      by_cases hk : k = i
      · subst k; simp [h]
      · simp [hk]
    | true =>
      rw [route_cons_true particleStep h, ih hl]
      change (if k ∈ l ∧ b k = true then !(flipCoord p.1 i k) else flipCoord p.1 i k) = _
      by_cases hk : k = i
      · subst k; simp [hi, h]
      · simp [hk]

private def maskedFlip {n : ℕ} (z b : Vertex n) : Vertex n := fun i => if b i then !(z i) else z i

private theorem mask_involutive {n : ℕ} (z : Vertex n) : Function.Involutive (maskedFlip z) := by
  intro b
  funext i
  cases hz : z i <;> cases hb : b i <;> simp [maskedFlip, hz, hb]

private def layerFlip {n : ℕ} (a : Fin n) (b z : Vertex n) : Vertex n :=
  fun k => if k ≠ a ∧ b k = true then !(z k) else z k

private theorem layer_involutive {n : ℕ} (a : Fin n) (b : Vertex n) :
    Function.Involutive (layerFlip a b) := by
  intro z
  funext k
  by_cases h : k ≠ a ∧ b k = true <;> simp [layerFlip, h]

private noncomputable def layerCoords {n : ℕ} (a : Fin n) := (univ.erase a).toList

private theorem layer_transport {n : ℕ} (a : Fin n) (b z : Vertex n) :
    let q := route particleStep b (layerCoords a) (z, (1 : State n))
    q.1 = layerFlip a b z ∧ q.2 q.1 = z ∧ q.2 (flipCoord z a) = flipCoord z a := by
  classical
  let l := layerCoords a
  have ha : a ∉ l := by simp [l, layerCoords]
  refine ⟨funext (fun k => ?_), ?_, ?_⟩
  · simpa [layerCoords, layerFlip] using
      route_endpoint b (layerCoords a) (Finset.nodup_toList _) (z, 1) k
  · apply route_preserves particleStep b l (fun p => p.2 p.1 = z) (p := (z, 1))
    · intro i _ p hp
      simpa [particleStep, Function.Involutive.toPerm, moveParticle, Equiv.Perm.mul_apply] using hp
    · rfl
  · let x := flipCoord z a
    have h := route_preserves particleStep b l (P := fun p => p.1 a = z a ∧ p.2 x = x)
      (fun i hi p hp => by
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        have hne : x ≠ p.1 := by
          intro h
          have e := congrFun h a
          simp [x, hp.1] at e
        have hne' : x ≠ flipCoord p.1 i := by
          intro h
          have e := congrFun h a
          simp [x, hp.1, hia.symm] at e
        simpa [particleStep, Function.Involutive.toPerm, moveParticle, Equiv.Perm.mul_apply,
          hia.symm, Equiv.swap_apply_of_ne_of_ne hne hne'] using hp)
      (p := (z, (1 : State n))) (by exact ⟨rfl, rfl⟩)
    exact h.2

private noncomputable def displacement {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (g : G) :=
  ∑ σ, (f σ - f (σ * g)) ^ 2

private theorem displacement_nonneg {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (g : G) :
    0 ≤ displacement f g := sum_nonneg fun _ _ => sq_nonneg _

private theorem displacement_inv {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (g : G) :
    displacement f g⁻¹ = displacement f g := by
  have h := Equiv.sum_comp (Equiv.mulRight g⁻¹) (fun σ => (f σ - f (σ * g)) ^ 2)
  simpa [displacement, mul_assoc, sub_sq_comm] using h

private theorem displacement_three {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (p q r : G) :
    displacement f (p * q * r) ≤
      3 * (displacement f p + displacement f q + displacement f r) := by
  let v (a b : G) := (f a - f (a * b)) ^ 2
  have h (a : G) : v a (p * q * r) ≤ 3 * (v a p + v (a * p) q + v (a * (p * q)) r) := by
    dsimp only [v]
    simp only [mul_assoc]
    nlinarith only [sq_nonneg (f a - 2 * f (a * p) + f (a * (p * q))),
      sq_nonneg (f (a * p) - 2 * f (a * (p * q)) + f (a * (p * (q * r)))),
      sq_nonneg (f a - f (a * p) - f (a * (p * q)) + f (a * (p * (q * r))))]
  have shift (g k : G) : (∑ a, v (a * g) k) = displacement f k :=
    Equiv.sum_comp (Equiv.mulRight g) (fun a => v a k)
  have hh := sum_le_sum (s := univ) fun a _ => h a
  simp only [← mul_sum, sum_add_distrib, shift] at hh
  exact hh

private theorem swap_via {V : Type*} [Fintype V] [DecidableEq V] (f : Equiv.Perm V → ℝ)
    (x w y : V) : displacement f (Equiv.swap x y) ≤
      3 * displacement f (Equiv.swap x w) + 6 * displacement f (Equiv.swap w y) := by
  have self (v : V) : displacement f (Equiv.swap v v) = 0 := by
    rw [Equiv.swap_self, ← Equiv.Perm.one_def]
    simp [displacement]
  by_cases hxw : x = w
  · subst w
    rw [self]
    linarith [displacement_nonneg f (Equiv.swap x y)]
  by_cases hxy : x = y
  · subst y
    rw [self]
    linarith [displacement_nonneg f (Equiv.swap x w), displacement_nonneg f (Equiv.swap w x)]
  let s := Equiv.swap w y
  have he : s * Equiv.swap x w * s = Equiv.swap x y := by
    rw [Equiv.mul_swap_eq_swap_mul s x w, mul_assoc]
    simp [s, Equiv.swap_apply_of_ne_of_ne hxw hxy]
  have hh := displacement_three f s (Equiv.swap x w) s
  rw [he] at hh
  dsimp only [s] at hh
  linarith

private noncomputable def axisCost {n : ℕ} (f : State n → ℝ) (i : Fin n) :=
  ∑ z : Vertex n, displacement f (Equiv.swap z (flipCoord z i))

private theorem comparison_cost {n : ℕ} (a : Fin n) (f : State n → ℝ) :
    (∑ x : Vertex n, ∑ y : Vertex n, displacement f (Equiv.swap x y)) /
        Fintype.card (Vertex n) ≤ 33 * ∑ i, axisCost f i := by
  classical
  let l := layerCoords a
  let g (b z : Vertex n) := (route particleStep b l (z, (1 : State n))).2
  let d (x y : Vertex n) := displacement f (Equiv.swap x y)
  let A (z : Vertex n) := d z (flipCoord z a)
  have routeCost : (𝔼 b : Vertex n, ∑ z, displacement f (g b z)) ≤ ∑ i, axisCost f i := by
    have h := route_cost particleStep moveParticle_involutive (fun p => f p.2) l
      (Finset.nodup_toList _)
    have step (b z σ) : (route particleStep b l (z, σ)).2 = σ * g b z := by
      simpa [g] using congrArg Prod.snd (route_translate b l σ (z, 1))
    simp only [Fintype.sum_prod_type, step] at h
    apply h.trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg fun z _ => displacement_nonneg f (Equiv.swap z (flipCoord z i)))
  -- Move the endpoint z inside its layer while its neighbor across coordinate a stays fixed.
  -- Conjugating their original swap by this route exchanges the new pair of endpoints.
  have point (b z : Vertex n) :
      d (flipCoord z a) (maskedFlip z b) ≤
        18 * displacement f (g b z) + 9 * A z + 6 * A (layerFlip a b z) := by
    let x := flipCoord z a
    let w := layerFlip a b z
    let y := maskedFlip z b
    obtain ⟨hw, hgz, hgx⟩ := layer_transport a b z
    have h1 : g b z w = z := by rw [hw] at hgz; exact hgz
    have h2 : g b z x = x := hgx
    have he : (g b z)⁻¹ * Equiv.swap x z * g b z = Equiv.swap x w := by
      have H := Equiv.mul_swap_eq_swap_mul (g b z) x w
      rw [h1, h2] at H
      rw [mul_assoc, ← H, inv_mul_cancel_left]
    have hh := displacement_three f (g b z)⁻¹ (Equiv.swap x z) (g b z)
    rw [he, displacement_inv, Equiv.swap_comm x z] at hh
    have hwy : d w y ≤ A w := by
      by_cases hb : b a = true
      · have hy : y = flipCoord w a := by
          funext k
          by_cases hk : k = a
          · subst k; simp [y, w, maskedFlip, layerFlip, hb]
          · simp [y, w, maskedFlip, layerFlip, hk]
        rw [hy]
      · have hy : y = w := by
          funext k
          by_cases hk : k = a
          · subst k; simp [y, w, maskedFlip, layerFlip, hb]
          · simp [y, w, maskedFlip, layerFlip, hk]
        rw [hy]
        change displacement f (Equiv.swap w w) ≤ A w
        rw [Equiv.swap_self, ← Equiv.Perm.one_def]
        have hid : displacement f 1 = 0 := by simp [displacement]
        rw [hid]
        exact displacement_nonneg f _
    have htri := swap_via f x w y
    change d x y ≤ _
    change d x y ≤ 3 * d x w + 6 * d w y at htri
    change d x w ≤ 3 * (displacement f (g b z) + A z + displacement f (g b z)) at hh
    linarith
  have hsum (b : Vertex n) : ∑ z, d (flipCoord z a) (maskedFlip z b) ≤
      18 * ∑ z, displacement f (g b z) + 15 * axisCost f a := by
    have h := sum_le_sum (s := univ) fun z _ => point b z
    simp only [sum_add_distrib, ← mul_sum] at h
    have hA := Equiv.sum_comp ((layer_involutive a b).toPerm _) A
    change (∑ z, A (layerFlip a b z)) = axisCost f a at hA
    rw [hA] at h
    change _ ≤ 18 * _ + 9 * axisCost f a + 6 * axisCost f a at h
    linarith
  have left : (𝔼 b : Vertex n, ∑ z, d (flipCoord z a) (maskedFlip z b)) =
      (∑ x, ∑ y, d x y) / Fintype.card (Vertex n) := by
    rw [expect_sum_comm]
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
    have row (z : Vertex n) : (∑ b, d (flipCoord z a) (maskedFlip z b)) =
        ∑ y, d (flipCoord z a) y :=
      Equiv.sum_comp ((mask_involutive z).toPerm _) (d (flipCoord z a))
    simp_rw [row]
    rw [sum_comp_flipCoord (fun z => ∑ y, d z y) a]
  have h := expect_le_expect (s := univ) fun b _ => hsum b
  rw [left, expect_add_distrib, ← mul_expect, Fintype.expect_const] at h
  have haxis : axisCost f a ≤ ∑ i, axisCost f i :=
    single_le_sum (fun i _ => sum_nonneg fun z _ => displacement_nonneg f (Equiv.swap z
      (flipCoord z i))) (mem_univ a)
  change (∑ x, ∑ y, d x y) / _ ≤ _
  linarith

private theorem sum_axes {n : ℕ} (d : Vertex n → Vertex n → ℝ) :
    ∑ i, ∑ z, d z (flipCoord z i) = ∑ e ∈ edges n, d e.1 e.2 := by
  classical
  let D (i : Fin n) (x y : Vertex n) := if x i ≠ y i then d x y else 0
  have hi (i : Fin n) : (∑ z, d z (flipCoord z i)) = ∑ e ∈ edges n, D i e.1 e.2 := by
    simpa [D] using (sum_crossing i (D i) (fun x y h => by simp [D, h])).symm
  simp_rw [hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨i, hdiff, honly⟩ := (SimpleGraph.hypercubeGraph_adj _ _ _).mp (mem_filter.mp he).2
  rw [sum_eq_single i]
  · simp [D, hdiff]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (honly j h))
  · simp

private theorem displacement_eq {G : Type*} [Group G] [Fintype G] (f : G → ℝ) (g : G) :
    displacement f g = 2 * ((∑ σ, (f σ) ^ 2) - ∑ σ, f σ * f (σ * g)) := by
  have hs := Equiv.sum_comp (Equiv.mulRight g) (fun σ => f σ ^ 2)
  change (∑ σ, f (σ * g) ^ 2) = ∑ σ, f σ ^ 2 at hs
  simp only [displacement, sub_sq, sum_add_distrib, sum_sub_distrib, hs]
  simp_rw [mul_assoc, ← mul_sum]
  ring

private theorem dirichlet_comparison {n : ℕ} (hn : 1 ≤ n) (f : State n → ℝ) :
    ∑ σ, f σ * (interchangeGenerator n *ᵥ f) σ ≤ (1 / 66 : ℝ) *
      ((∑ σ, f σ * ∑ x, ∑ y, f (σ * Equiv.swap x y)) / (2 : ℝ) ^ n -
        2 ^ n * ∑ σ, (f σ) ^ 2) := by
  classical
  let N : ℝ := Fintype.card (Vertex n)
  have hN : N = 2 ^ n := by simp [N]
  have hp : 0 < N := by dsimp [N]; positivity
  let Z := ∑ σ, (f σ) ^ 2
  let D (x y : Vertex n) := displacement f (Equiv.swap x y)
  have energy (x y : Vertex n) :
      (∑ σ, f σ * (f (σ * Equiv.swap x y) - f σ)) = -D x y / 2 := by
    dsimp only [D]
    rw [displacement_eq]
    simp only [mul_sub, sum_sub_distrib, ← sq]
    ring
  have cube : (∑ σ, f σ * (interchangeGenerator n *ᵥ f) σ) =
      -(∑ i, axisCost f i) / 4 := by
    change _ = -(∑ i, ∑ z, D z (flipCoord z i)) / 4
    rw [sum_axes]
    have row (σ : State n) : f σ * (interchangeGenerator n *ᵥ f) σ =
        1 / 2 * ∑ e ∈ edges n, f σ * (f (σ * Equiv.swap e.1 e.2) - f σ) := by
      rw [generator_action, ← mul_sum, mul_left_comm]
    simp_rw [row]
    rw [← mul_sum, sum_comm]
    simp_rw [energy, ← sum_div, ← sum_neg_distrib]
    ring
  have complete : (∑ σ, f σ * ∑ x, ∑ y, f (σ * Equiv.swap x y)) / N - N * Z =
      -((∑ x, ∑ y, D x y) / N) / 2 := by
    have commute : (∑ x, ∑ y, ∑ σ, f σ * f (σ * Equiv.swap x y)) =
        ∑ σ, f σ * ∑ x, ∑ y, f (σ * Equiv.swap x y) := by
      simp_rw [mul_sum]
      conv_lhs => enter [2, x]; rw [sum_comm]
      rw [sum_comm]
    have total : (∑ x, ∑ y, D x y) = 2 * (N ^ 2 * Z -
        ∑ σ, f σ * ∑ x, ∑ y, f (σ * Equiv.swap x y)) := by
      simp only [D, displacement_eq, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, commute]
      dsimp only [Z, N]
      ring
    rw [total]
    field_simp
    ring
  rw [cube, ← hN]
  change _ ≤ 1 / 66 * (_ / N - N * Z)
  rw [complete]
  have h := comparison_cost (⟨0, hn⟩ : Fin n) f
  change (∑ x, ∑ y, D x y) / N ≤ 33 * ∑ i, axisCost f i at h
  linarith only [h]

private theorem card_states_one : Fintype.card (Equiv.Perm (Fin 1 → Bool)) = 2 := by
  norm_num [Fintype.card_perm, Fintype.card_fun, Nat.factorial]

open Classical in
private theorem card_edges_one :
    (univ.filter fun xy : (Fin 1 → Bool) × (Fin 1 → Bool) =>
      (SimpleGraph.hypercubeGraph 1).Adj xy.1 xy.2).card = 2 := by
  have adj (x y : Fin 1 → Bool) : (SimpleGraph.hypercubeGraph 1).Adj x y ↔ x 0 ≠ y 0 := by
    rw [SimpleGraph.hypercubeGraph_adj]
    constructor
    · rintro ⟨i, hi, -⟩
      simpa [Subsingleton.elim i 0] using hi
    · exact fun h => ⟨0, h, fun j _ => Subsingleton.elim j 0⟩
  simp_rw [adj]
  decide

private theorem generator_one :
    interchangeGenerator 1 =
      equalInputRate (fun _ : Equiv.Perm (Fin 1 → Bool) => 1 / 2) 2 := by
  classical
  ext σ τ
  have hcard : Nat.card (Equiv.Perm (Fin 1 → Bool)) = 2 := by
    rw [Nat.card_eq_fintype_card, card_states_one]
  obtain ⟨υ, _, hu⟩ := (Nat.card_eq_two_iff' σ).mp hcard
  have moves (x y : Fin 1 → Bool) (h : (SimpleGraph.hypercubeGraph 1).Adj x y) :
      σ * Equiv.swap x y ≠ σ := by
    simpa [Equiv.swap_eq_one_iff] using h.ne
  simp only [interchangeGenerator, equalInputRate, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, equalInput_apply, Matrix.one_apply, card_edges_one]
  by_cases h : τ = σ
  · subst τ
    have hempty : (univ.filter fun xy : (Fin 1 → Bool) × (Fin 1 → Bool) =>
        (SimpleGraph.hypercubeGraph 1).Adj xy.1 xy.2 ∧ σ = σ * Equiv.swap xy.1 xy.2) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun xy _ ⟨hxy, he⟩ => moves _ _ hxy he.symm
    rw [hempty]
    norm_num
  · have hfilter : (univ.filter fun xy : (Fin 1 → Bool) × (Fin 1 → Bool) =>
        (SimpleGraph.hypercubeGraph 1).Adj xy.1 xy.2 ∧ τ = σ * Equiv.swap xy.1 xy.2) =
        univ.filter (fun xy => (SimpleGraph.hypercubeGraph 1).Adj xy.1 xy.2) := by
      ext xy
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.left, fun he => ⟨he, (hu τ h).trans (hu _ (moves _ _ he)).symm⟩⟩
    rw [hfilter, card_edges_one]
    norm_num [h, Ne.symm h]

/-- In dimension one the distance to the uniform law is half the decaying exponential. -/
theorem interchangeDistToUniform_one (t : ℝ) :
    interchangeDistToUniform 1 t = Real.exp (-(2 * t)) / 2 := by
  classical
  have hπ : ∑ _ : Equiv.Perm (Fin 1 → Bool), (1 / 2 : ℝ) = 1 := by
    norm_num [card_states_one]
  unfold interchangeDistToUniform
  change tvDist (ctmcTransition (interchangeGenerator 1) t 1) _ = _
  rw [generator_one, ctmcTransition_equalInputRate hπ]
  simp only [tvDist, card_states_one, Nat.cast_ofNat]
  set r := Real.exp (-(2 * t))
  have hr : 0 < r := Real.exp_pos _
  have hterm (τ : Equiv.Perm (Fin 1 → Bool)) :
      |stickyKernel (fun _ => (1 / 2 : ℝ)) r 1 τ - 1 / 2| = r / 2 := by
    rw [stickyKernel_apply]
    split_ifs <;> rw [abs_eq (by positivity : 0 ≤ r / 2)]
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  simp_rw [hterm]
  norm_num [card_states_one]
  ring

/-- The one-dimensional interchange process has mixing time `(1 - log 2) / 2`. -/
theorem interchangeMixingTime_one : interchangeMixingTime 1 = (1 - Real.log 2) / 2 := by
  have hpos : 0 ≤ (1 - Real.log 2) / 2 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hset : {t : ℝ | 0 ≤ t ∧ interchangeDistToUniform 1 t ≤ Real.exp (-1)} =
      Set.Ici ((1 - Real.log 2) / 2) := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_Ici, interchangeDistToUniform_one,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    conv_lhs => rhs; rhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    rw [Real.exp_le_exp]
    constructor
    · rintro ⟨_, h⟩
      linarith
    · intro h
      exact ⟨hpos.trans h, by linarith⟩
  rw [interchangeMixingTime, hset, csInf_Ici]

/--
Resolved: Hermon and Salez proved that the mixing time of the unit-rate interchange process on the
hypercube `{0, 1}ⁿ` is of order `n` (`t_mix ≍ log |V|` on product graphs of fixed side length),
resolving Wilson's conjecture recorded as this AIM problem. Source: AimPL: Markov chain mixing
times, Problem 4.2, http://aimpl.org/markovmixing/4/; resolution: J. Hermon and J. Salez, The
interchange process on high-dimensional products, Ann. Appl. Probab. 31 (2021), no. 1, 84-98,
arXiv:1905.02146, abstract and Corollary 2: every connected product graph of side length ℓ ≥ 2 has
t_mix^ip(G) ≍_ℓ log |V_G|, so the unit-rate interchange process on the hypercube {0,1}^n mixes in
time of order n, Wilson's conjecture, which the paper notes was reiterated as Problem 4.2 of the AIM
workshop; t_mix = min {t ≥ 0 : max_A |P(ξ_t ∈ A) - P(ξ* ∈ A)| ≤ 1/e},
https://doi.org/10.1214/20-AAP1583.
-/
public theorem hypercubeInterchangeMixingOrder_holds : hypercubeInterchangeMixingOrder
    := hypercubeInterchangeMixingOrder_of_comparison (by norm_num : (0 : ℝ) < 1 / 66)
      (fun _ hn => dirichlet_comparison hn)

end MathlibExt.Probability.HypercubeInterchangeMixingAIMProbabilityProblem47Wanted
