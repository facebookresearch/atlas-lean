/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import MathlibExt.LinearAlgebra.Matrix.PathTracing
import CSLibExt.MachineLearning.GraphicalModels.LinearSEM

/-!
# Unexpected correlations in linear regulatory networks

Yambartsev et al. (2016) model a gene regulatory network as a finite directed acyclic graph with
a root `o`, the primary regulator, and real edge weights `c_uv`. The expression levels satisfy the
linear structural equations `M_v = ∑_{u ∈ pa(v)} c_uv M_u + ε_v` for `v ≠ o`, with mutually
independent noise `ε_v` of mean `0` and variance `σ_v²`, and fixing the law of the root variable
`M_o` gives an *equilibrium state*. For two states `P` and `Q` and the mean changes
`Δ_v = E M_v^(P) - E M_v^(Q)`, a pair of genes `v, w` is an *expected link* when
`Δ_v * Δ_w * cov(M_v^(P), M_w^(P)) > 0` and `Δ_v * Δ_w * cov(M_v^(Q), M_w^(Q)) > 0`, and an
*unexpected link* otherwise. Their Lemma 1 says that small enough noise leaves no unexpected
links. It is stated without the hypotheses it needs; the claim here adds them: the two states'
root means differ, their root variances are positive, and the pair `v, w` has `a_v * a_w ≠ 0`
(both genes depend on the root).

## Encoding

* The vertices are `Fin n`, listed in a topological order, and the weights form a matrix `B`:
  `B v u` is the weight `c_uv` of the edge `u → v`, and `0` when there is no such edge. So `B` is
  strictly lower triangular (`B v u = 0` for `v ≤ u`), and the root has no parents (`B o u = 0`).
* `W u v = ∑ p ∈ increasingPaths u v, pathWeight B p` is the total path coefficient from `u` to
  `v`: the sum, over the directed paths from `u` to `v`, of the products of their edge weights
  (`Matrix.pathWeight`, `Matrix.increasingPaths`), and the source's `a_v` is `W o v`. By path
  tracing (`Matrix.inv_one_sub_apply_eq_sum_pathWeight`), `W u v = ((1 - B)⁻¹) v u`.
* `IsEquilibriumState B o μ e M`: on the probability space `(Ω, μ)`, the expression levels `M`
  satisfy `M v = ∑ u, B v u * M u + e v` for every `v`, where the exogenous variables `e v` are
  mutually independent and square-integrable, `e o` is the root variable (`M o = e o`, as `o` has
  no parents) and `e v`, for `v ≠ o`, is the noise `ε_v`, of mean `0`.
* Each of the two states lives on a probability space of its own: the claim involves a state only
  through its means and covariances. Their noise need not have the same law, and no result needs
  `o` to be the only vertex without parents.

## Main definitions and results

* `IsEquilibriumState`: an equilibrium state of the network.
* `low_noise_no_unexpected_correlations`: the expansion `M_v = a_v M_o + η_v` with its moments,
  the claim (for two states whose root means differ and whose root variances are positive, there
  is `σ₀ > 0` such that noise variances below `σ₀²` in both states make every pair `v, w` with
  `a_v * a_w ≠ 0` an expected link), and the factor two of the error estimate in its idealized
  form.

Its parts are also stated on their own: for one state by `IsEquilibriumState.noise_eq`,
`IsEquilibriumState.indepFun_noise`, `IsEquilibriumState.integral_expression`,
`IsEquilibriumState.covariance_expression`, `IsEquilibriumState.covariance_noise` and
`IsEquilibriumState.abs_covariance_noise_le`; for two states by
`IsEquilibriumState.sub_integral_expression` and `IsEquilibriumState.mul_covariance_eq`; the claim
by `exists_noise_threshold`, whose proof takes `σ₀ ^ 2 = min sP sQ / (L + 1)` for a constant `L`
of the network; and the error estimate by `integral_twice_unexpected_proportion`.

## References

* A. Yambartsev, M. A. Perlin, Y. Kovchegov, N. Shulzhenko, K. L. Mine, X. Dong and A. Morgun,
  *Unexpected links reflect the noise in networks*, Biology Direct 11 (2016), 52: Eq. (1), the
  Definition and Lemma 1; Additional file 1, Sections II.1 and II.3 (the main text cites the
  latter as Section III.3).
* S. Wright, *The method of path coefficients*, Ann. Math. Statist. 5 (1934), 161–215.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Domains.Biology.Omics.UnexpectedCorrelations

variable {n : ℕ}

/-- **Equilibrium state of a linear regulatory network.** Let the genes be `Fin n`, let `B` be any
real matrix, read as the weights of the network (`B v u` is the weight `c_uv` of the edge `u → v`,
and `0` when there is no such edge), and let `o` be any gene, read as the root; the definition
asks neither that `B` be acyclic nor that `o` have no parents. An equilibrium state on a
probability space `(Ω, μ)` is given by exogenous variables `e : Fin n → Ω → ℝ` and expression
levels `M : Fin n → Ω → ℝ` such that

* `M v ω = ∑ u, B v u * M u ω + e v ω` for every gene `v` and every outcome `ω` (the linear
  structural equations);
* the variables `e v` are mutually independent (`iIndepFun e μ`);
* each `e v` is square-integrable (`MemLp (e v) 2 μ`);
* `μ[e v] = 0` for every `v ≠ o`.

Here `e o` is the root variable, whose law the state fixes, and `e v` for `v ≠ o` is the noise of
gene `v`.

Source: A. Yambartsev et al., *Unexpected links reflect the noise in networks*, Biology Direct 11
(2016), 52, Eq. (1) and the equilibrium states it defines. -/
structure IsEquilibriumState {Ω : Type*} [MeasurableSpace Ω] (B : Matrix (Fin n) (Fin n) ℝ)
    (o : Fin n) (μ : Measure Ω) (e M : Fin n → Ω → ℝ) : Prop where
  -- the structural equations, at every vertex and every outcome
  structural : ∀ v ω, M v ω = ∑ u, B v u * M u ω + e v ω
  -- the root variable and the noise variables are mutually independent
  indep : iIndepFun e μ
  -- each of them has a finite second moment
  memLp : ∀ v, MemLp (e v) 2 μ
  -- the noise has mean `0`
  integral_noise : ∀ v, v ≠ o → μ[e v] = 0

section Combination

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {e : Fin n → Ω → ℝ}

-- The covariance of two linear combinations of independent square-integrable variables.
private theorem covariance_sum_mul_sum (hind : iIndepFun e μ) (hL : ∀ u, MemLp (e u) 2 μ)
    (α β : Fin n → ℝ) :
    cov[fun ω => ∑ u, α u * e u ω, fun ω => ∑ u, β u * e u ω; μ] =
      ∑ u, α u * β u * Var[e u; μ] := by
  rw [covariance_fun_sum_fun_sum (fun u => (hL u).const_mul (α u))
    (fun u => (hL u).const_mul (β u))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u]
  · rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_self (hL u).aemeasurable]
    ring
  · intro u' _ hu'
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind.indepFun (Ne.symm hu')).covariance_eq_zero (hL u) (hL u'), mul_zero, mul_zero]
  · simp

end Combination

section State

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Matrix (Fin n) (Fin n) ℝ}
  {o : Fin n} {e M : Fin n → Ω → ℝ}

open Cslib.MachineLearning.GraphicalModels in
-- Solving the structural equations: `M v = ∑ u, ((1 - B)⁻¹) v u * e u`.
theorem IsEquilibriumState.eq_sum (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (v : Fin n) (ω : Ω) :
    M v ω = ∑ u, (1 - B)⁻¹ v u * e u ω := by
  have hx : (fun u => M u ω) = B *ᵥ (fun u => M u ω) + fun u => e u ω := by
    funext u
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact h.structural u ω
  have := congrFun ((LinearSEM.eq_solve_iff hB _ _).mp hx) v
  simpa [LinearSEM.solve, mulVec, dotProduct] using this

-- The root's expression level is the root variable.
theorem IsEquilibriumState.root_eq (h : IsEquilibriumState B o μ e M) (ho : ∀ u, B o u = 0) :
    M o = e o := by
  funext ω
  simpa [ho] using h.structural o ω

end State

section Expansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Matrix (Fin n) (Fin n) ℝ} {o : Fin n} {e M η : Fin n → Ω → ℝ} {W : Fin n → Fin n → ℝ}

-- Path tracing: the total path coefficient from `u` to `v` is `((1 - B)⁻¹) v u`.
theorem pathCoefficient_eq_inv (hB : ∀ v u, v ≤ u → B v u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) (u v : Fin n) :
    W u v = (1 - B)⁻¹ v u := by
  rw [hW, inv_one_sub_apply_eq_sum_pathWeight hB v u]

-- The only path from `u` to itself is `[u]`, of weight `1`, so `a_o = W o o = 1`.
theorem pathCoefficient_self (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (u : Fin n) : W u u = 1 := by
  simp [hW, increasingPaths_self, pathWeight]

-- `M v = ∑ u, W u v * e u`.
theorem IsEquilibriumState.eq_sum_pathCoefficient (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) (v : Fin n) :
    M v = fun ω => ∑ u, W u v * e u ω := by
  funext ω
  simp only [pathCoefficient_eq_inv hB hW]
  exact h.eq_sum hB v ω

-- The noise terms `η v = M v - W o v * M o` are `∑ u ≠ o, W u v * e u`.
theorem IsEquilibriumState.noise_eq (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hη : ∀ v ω, η v ω = M v ω - W o v * M o ω) (v : Fin n) (ω : Ω) :
    η v ω = ∑ u ∈ univ.erase o, W u v * e u ω := by
  rw [hη, h.root_eq ho, h.eq_sum_pathCoefficient hB hW v]
  beta_reduce
  rw [← Finset.add_sum_erase _ _ (mem_univ o)]
  ring

omit [MeasurableSpace Ω] in
private theorem sum_erase_eq_sum_ite (o : Fin n) (f : Fin n → ℝ) (g : Fin n → Ω → ℝ) (ω : Ω) :
    ∑ u ∈ univ.erase o, f u * g u ω = ∑ u, (if u = o then 0 else f u) * g u ω := by
  rw [← Finset.add_sum_erase _ _ (mem_univ o)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]

-- `E M_v = a_v E M_o`, as the noise has mean `0`.
theorem IsEquilibriumState.integral_expression [IsProbabilityMeasure μ]
    (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) (v : Fin n) :
    μ[M v] = W o v * μ[M o] := by
  rw [h.eq_sum_pathCoefficient hB hW v,
    integral_finsetSum _ fun u _ => ((h.memLp u).integrable one_le_two).const_mul _,
    h.root_eq ho, Finset.sum_eq_single o]
  · rw [integral_const_mul]
  · intro u _ hu
    rw [integral_const_mul, h.integral_noise u hu, mul_zero]
  · simp

-- `cov(η_v, η_w) = ∑ u ≠ o, W u v * W u w * Var(e u)`, by independence.
theorem IsEquilibriumState.covariance_noise [IsProbabilityMeasure μ]
    (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hη : ∀ v ω, η v ω = M v ω - W o v * M o ω) (v w : Fin n) :
    cov[η v, η w; μ] = ∑ u ∈ univ.erase o, W u v * W u w * Var[e u; μ] := by
  have hηv : η v = fun ω => ∑ u, (if u = o then 0 else W u v) * e u ω := funext fun ω => by
    rw [h.noise_eq hB ho hW hη, sum_erase_eq_sum_ite]
  have hηw : η w = fun ω => ∑ u, (if u = o then 0 else W u w) * e u ω := funext fun ω => by
    rw [h.noise_eq hB ho hW hη, sum_erase_eq_sum_ite]
  rw [hηv, hηw, covariance_sum_mul_sum h.indep h.memLp, ← Finset.add_sum_erase _ _ (mem_univ o)]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]

-- `cov(M_v, M_w) = a_v a_w Var(M_o) + cov(η_v, η_w)`.
theorem IsEquilibriumState.covariance_expression [IsProbabilityMeasure μ]
    (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hη : ∀ v ω, η v ω = M v ω - W o v * M o ω) (v w : Fin n) :
    cov[M v, M w; μ] = W o v * W o w * Var[M o; μ] + cov[η v, η w; μ] := by
  rw [h.covariance_noise hB ho hW hη, h.eq_sum_pathCoefficient hB hW v,
    h.eq_sum_pathCoefficient hB hW w, covariance_sum_mul_sum h.indep h.memLp, h.root_eq ho,
    ← Finset.add_sum_erase _ _ (mem_univ o)]

-- The noise terms are independent of the root variable.
theorem IsEquilibriumState.indepFun_noise (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hη : ∀ v ω, η v ω = M v ω - W o v * M o ω) (v : Fin n) :
    IndepFun (M o) (η v) μ := by
  have hind := h.indep.indepFun_finset₀ {o} (univ.erase o) (by simp)
    (fun u => (h.memLp u).aemeasurable)
  have hcomp := hind.comp (_mγ := Real.measurableSpace) (_mγ' := Real.measurableSpace)
    (φ := fun x : ↥({o} : Finset (Fin n)) → ℝ => x ⟨o, mem_singleton_self o⟩)
    (ψ := fun x : ↥(univ.erase o) → ℝ => ∑ u : ↥(univ.erase o), W u v * x u)
    (measurable_pi_apply (⟨o, mem_singleton_self o⟩ : ↥({o} : Finset (Fin n)))) (by fun_prop)
  convert hcomp using 1
  · rw [h.root_eq ho]
    rfl
  · funext ω
    rw [h.noise_eq hB ho hW hη]
    simp only [Function.comp_apply]
    exact (Finset.sum_coe_sort (univ.erase o) fun u => W u v * e u ω).symm

-- If every noise variance is at most `s`, then
-- `|cov(η_v, η_w)| ≤ (∑ u ≠ o, |W u v| * |W u w|) * s`.
theorem IsEquilibriumState.abs_covariance_noise_le [IsProbabilityMeasure μ]
    (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hη : ∀ v ω, η v ω = M v ω - W o v * M o ω) {s : ℝ} (hs : ∀ u, u ≠ o → Var[e u; μ] ≤ s)
    (v w : Fin n) :
    |cov[η v, η w; μ]| ≤ (∑ u ∈ univ.erase o, |W u v| * |W u w|) * s := by
  rw [h.covariance_noise hB ho hW hη, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (variance_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hs u (Finset.ne_of_mem_erase hu)) (by positivity)

end Expansion

section Claim

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Matrix (Fin n) (Fin n) ℝ} {o : Fin n} {e M : Fin n → Ω → ℝ} {W : Fin n → Fin n → ℝ}

-- In one state, `(W o v * D) * (W o w * D) * cov(M v, M w) > 0` when `D ≠ 0`, `0 < s ≤ Var(M o)`,
-- `0 ≤ L`, `W o v * W o w ≠ 0`, `∑ u ≠ o, |W u v| * |W u w| ≤ |W o v * W o w| * L` and every
-- noise variance is at most `s / (L + 1)`.
private theorem mul_covariance_pos (h : IsEquilibriumState B o μ e M)
    (hB : ∀ v u, v ≤ u → B v u = 0) (ho : ∀ u, B o u = 0)
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) {D L s : ℝ} (hD : D ≠ 0)
    (hs : 0 < s) (hL : 0 ≤ L) (hsV : s ≤ Var[M o; μ])
    (hnoise : ∀ u, u ≠ o → Var[e u; μ] ≤ s / (L + 1)) {v w : Fin n} (hc : W o v * W o w ≠ 0)
    (hK : ∑ u ∈ univ.erase o, |W u v| * |W u w| ≤ |W o v * W o w| * L) :
    0 < W o v * D * (W o w * D) * cov[M v, M w; μ] := by
  have hcov := h.covariance_expression hB ho hW (η := fun v ω => M v ω - W o v * M o ω)
    (fun _ _ => rfl) v w
  have hR := h.abs_covariance_noise_le hB ho hW (η := fun v ω => M v ω - W o v * M o ω)
    (fun _ _ => rfl) hnoise v w
  set R := cov[fun ω => M v ω - W o v * M o ω, fun ω => M w ω - W o w * M o ω; μ]
  set c := W o v * W o w
  set t := s / (L + 1)
  have ht : 0 < t := by positivity
  have hst : s = (L + 1) * t := by
    simp only [t]
    field_simp
  have hcR : |c * R| ≤ c ^ 2 * L * t := by
    rw [abs_mul]
    calc |c| * |R| ≤ |c| * ((∑ u ∈ univ.erase o, |W u v| * |W u w|) * t) :=
          mul_le_mul_of_nonneg_left hR (abs_nonneg _)
      _ ≤ |c| * (|c| * L * t) := by gcongr
      _ = c ^ 2 * L * t := by rw [← sq_abs c]; ring
  have hlow : -(c ^ 2 * L * t) ≤ c * R := neg_le_of_abs_le hcR
  have hc2 : 0 < c ^ 2 := by positivity
  have hD2 : 0 < D ^ 2 := by positivity
  have hmain : 0 < c ^ 2 * Var[M o; μ] + c * R := by nlinarith
  rw [hcov]
  have : W o v * D * (W o w * D) * (c * Var[M o; μ] + R) =
      D ^ 2 * (c ^ 2 * Var[M o; μ] + c * R) := by simp only [c]; ring
  rw [this]
  positivity

end Claim

section ErrorEstimate

variable {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The error estimate in exact form: if no true link is unexpected and each false link is
-- unexpected with probability `1 / 2`, then twice the expected proportion of unexpected links is
-- the proportion of false links, and on average half of the false links are not unexpected.
theorem integral_twice_unexpected_proportion (L F : Finset ι) (hFL : F ⊆ L) (U : ι → Set Ω)
    (hU : ∀ ℓ ∈ L, MeasurableSet (U ℓ)) (htrue : ∀ ℓ ∈ L, ℓ ∉ F → μ.real (U ℓ) = 0)
    (hfalse : ∀ ℓ ∈ F, μ.real (U ℓ) = 1 / 2) :
    ∫ ω, 2 * (∑ ℓ ∈ L, (U ℓ).indicator (1 : Ω → ℝ) ω) / (#L : ℝ) ∂μ = (#F : ℝ) / #L ∧
      ∫ ω, ∑ ℓ ∈ F, (U ℓ)ᶜ.indicator (1 : Ω → ℝ) ω ∂μ = (#F : ℝ) / 2 := by
  classical
  have hsum : ∑ ℓ ∈ L, μ.real (U ℓ) = (#F : ℝ) / 2 := by
    rw [← Finset.sum_sdiff hFL, Finset.sum_eq_zero fun ℓ hℓ =>
        htrue ℓ (Finset.mem_sdiff.mp hℓ).1 (Finset.mem_sdiff.mp hℓ).2, zero_add,
      Finset.sum_congr rfl hfalse, Finset.sum_const, nsmul_eq_mul]
    ring
  constructor
  · have hfun : (fun ω => 2 * (∑ ℓ ∈ L, (U ℓ).indicator (1 : Ω → ℝ) ω) / #L) =
        fun ω => 2 / #L * ∑ ℓ ∈ L, (U ℓ).indicator (1 : Ω → ℝ) ω := by
      funext ω
      ring
    rw [hfun, integral_const_mul,
      integral_finsetSum (f := fun ℓ => (U ℓ).indicator (1 : Ω → ℝ)) _
        fun ℓ hℓ => (integrable_const (1 : ℝ)).indicator (hU ℓ hℓ),
      Finset.sum_congr rfl fun ℓ hℓ => integral_indicator_one (hU ℓ hℓ), hsum]
    ring
  · rw [integral_finsetSum (f := fun ℓ => (U ℓ)ᶜ.indicator (1 : Ω → ℝ)) _ fun ℓ hℓ =>
        (integrable_const (1 : ℝ)).indicator (hU ℓ (hFL hℓ)).compl,
      Finset.sum_congr rfl fun ℓ hℓ => integral_indicator_one (hU ℓ (hFL hℓ)).compl,
      Finset.sum_congr rfl fun ℓ hℓ => by
        rw [probReal_compl_eq_one_sub (hU ℓ (hFL hℓ)), hfalse ℓ hℓ],
      Finset.sum_const, nsmul_eq_mul]
    ring

end ErrorEstimate

section TwoStates

variable {ΩP ΩQ : Type*} [MeasurableSpace ΩP] [MeasurableSpace ΩQ] {μP : Measure ΩP}
  {μQ : Measure ΩQ} [IsProbabilityMeasure μP] [IsProbabilityMeasure μQ]
  {B : Matrix (Fin n) (Fin n) ℝ} {o : Fin n} {W : Fin n → Fin n → ℝ}
  {eP MP ηP : Fin n → ΩP → ℝ} {eQ MQ ηQ : Fin n → ΩQ → ℝ}

-- The mean change of gene `v` between two states is `Δ_v = W o v * Δ_o`.
theorem IsEquilibriumState.sub_integral_expression (hP : IsEquilibriumState B o μP eP MP)
    (hQ : IsEquilibriumState B o μQ eQ MQ) (hB : ∀ v u, v ≤ u → B v u = 0)
    (ho : ∀ u, B o u = 0) (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (v : Fin n) : μP[MP v] - μQ[MQ v] = W o v * (μP[MP o] - μQ[MQ o]) := by
  rw [hP.integral_expression hB ho hW, hQ.integral_expression hB ho hW]
  ring

-- `Δ_v * Δ_w * cov(M_v^P, M_w^P) = a_v² a_w² Δ_o² Var(M_o^P) + a_v a_w Δ_o² cov(η_v^P, η_w^P)`.
theorem IsEquilibriumState.mul_covariance_eq (hP : IsEquilibriumState B o μP eP MP)
    (hQ : IsEquilibriumState B o μQ eQ MQ) (hB : ∀ v u, v ≤ u → B v u = 0)
    (ho : ∀ u, B o u = 0) (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hηP : ∀ v ω, ηP v ω = MP v ω - W o v * MP o ω) (v w : Fin n) :
    (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MP v, MP w; μP] =
      W o v ^ 2 * W o w ^ 2 * (μP[MP o] - μQ[MQ o]) ^ 2 * Var[MP o; μP] +
        W o v * W o w * (μP[MP o] - μQ[MQ o]) ^ 2 * cov[ηP v, ηP w; μP] := by
  rw [hP.sub_integral_expression hQ hB ho hW v, hP.sub_integral_expression hQ hB ho hW w,
    hP.covariance_expression hB ho hW hηP]
  ring

-- The same identity with the covariance taken in the second state.
theorem IsEquilibriumState.mul_covariance_eq' (hQ : IsEquilibriumState B o μQ eQ MQ)
    (hP : IsEquilibriumState B o μP eP MP) (hB : ∀ v u, v ≤ u → B v u = 0)
    (ho : ∀ u, B o u = 0) (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p)
    (hηQ : ∀ v ω, ηQ v ω = MQ v ω - W o v * MQ o ω) (v w : Fin n) :
    (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MQ v, MQ w; μQ] =
      W o v ^ 2 * W o w ^ 2 * (μP[MP o] - μQ[MQ o]) ^ 2 * Var[MQ o; μQ] +
        W o v * W o w * (μP[MP o] - μQ[MQ o]) ^ 2 * cov[ηQ v, ηQ w; μQ] := by
  rw [hP.sub_integral_expression hQ hB ho hW v, hP.sub_integral_expression hQ hB ho hW w,
    hQ.covariance_expression hB ho hW hηQ]
  ring

end TwoStates

-- The claim: for root variances `sP, sQ > 0` there is a noise threshold `σ₀ > 0` such that, for
-- two states with `μP[MP o] ≠ μQ[MQ o]`, `Var[MP o; μP] = sP` and `Var[MQ o; μQ] = sQ`, noise
-- variances below `σ₀ ^ 2` in both states make every pair of genes with `a_v * a_w ≠ 0` an
-- expected link. Here `σ₀ ^ 2 = min sP sQ / (L + 1)`, where
-- `L = ∑ v, ∑ w, (∑ u ≠ o, |W u v| * |W u w|) / |W o v * W o w|`.
theorem exists_noise_threshold {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ v u, v ≤ u → B v u = 0)
    {o : Fin n} (ho : ∀ u, B o u = 0) {W : Fin n → Fin n → ℝ}
    (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) {sP sQ : ℝ}
    (hsP : 0 < sP) (hsQ : 0 < sQ) :
    ∃ σ₀ > 0, ∀ {ΩP ΩQ : Type*} [MeasurableSpace ΩP] [MeasurableSpace ΩQ] {μP : Measure ΩP}
      {μQ : Measure ΩQ} [IsProbabilityMeasure μP] [IsProbabilityMeasure μQ]
      {eP MP : Fin n → ΩP → ℝ} {eQ MQ : Fin n → ΩQ → ℝ},
      IsEquilibriumState B o μP eP MP → IsEquilibriumState B o μQ eQ MQ →
      μP[MP o] ≠ μQ[MQ o] → Var[MP o; μP] = sP → Var[MQ o; μQ] = sQ →
      (∀ v, v ≠ o → Var[eP v; μP] < σ₀ ^ 2 ∧ Var[eQ v; μQ] < σ₀ ^ 2) →
      ∀ v w, W o v * W o w ≠ 0 →
        0 < (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MP v, MP w; μP] ∧
        0 < (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MQ v, MQ w; μQ] := by
  set K : Fin n → Fin n → ℝ := fun v w => ∑ u ∈ univ.erase o, |W u v| * |W u w|
  have hKnn : ∀ v w, 0 ≤ K v w / |W o v * W o w| := fun v w =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (abs_nonneg _)
  set L : ℝ := ∑ v, ∑ w, K v w / |W o v * W o w|
  have hL : 0 ≤ L := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => hKnn v w
  set s := min sP sQ
  have hs : 0 < s := lt_min hsP hsQ
  refine ⟨Real.sqrt (s / (L + 1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro ΩP ΩQ _ _ μP μQ _ _ eP MP eQ MQ hP hQ hD hVP hVQ hnoise v w hc
  have hσ : Real.sqrt (s / (L + 1)) ^ 2 = s / (L + 1) := Real.sq_sqrt (by positivity)
  have hK : K v w ≤ |W o v * W o w| * L := by
    have hle : K v w / |W o v * W o w| ≤ L :=
      calc K v w / |W o v * W o w| ≤ ∑ w', K v w' / |W o v * W o w'| :=
            Finset.single_le_sum (f := fun w' => K v w' / |W o v * W o w'|)
              (fun w' _ => hKnn v w') (mem_univ w)
        _ ≤ L := Finset.single_le_sum (f := fun v' => ∑ w', K v' w' / |W o v' * W o w'|)
              (fun v' _ => Finset.sum_nonneg fun w' _ => hKnn v' w') (mem_univ v)
    rw [div_le_iff₀ (abs_pos.mpr hc)] at hle
    linarith
  have hD' : μP[MP o] - μQ[MQ o] ≠ 0 := sub_ne_zero.mpr hD
  rw [hP.sub_integral_expression hQ hB ho hW v, hP.sub_integral_expression hQ hB ho hW w]
  exact ⟨mul_covariance_pos hP hB ho hW hD' hs hL (hVP ▸ min_le_left _ _)
      (fun u hu => hσ ▸ (hnoise u hu).1.le) hc hK,
    mul_covariance_pos hQ hB ho hW hD' hs hL (hVQ ▸ min_le_right _ _)
      (fun u hu => hσ ▸ (hnoise u hu).2.le) hc hK⟩

/-- **Expected low-noise correlations for genes affected by a shift in root mean.**

Let `B` be the weight matrix of a finite directed acyclic graph on the vertices `Fin n`, listed in a
topological order: `B v u` is the weight of the edge `u → v`, and `B v u = 0` for `v ≤ u`. Let `o`
be a root (`B o u = 0` for every `u`), and let `W u v` be the total path coefficient from `u` to
`v`, the sum over the directed paths from `u` to `v` of the products of their edge weights, so that
`a_v = W o v`. In an equilibrium state (`IsEquilibriumState B o μ e M`) the expression levels
satisfy `M v = ∑ u, B v u * M u + e v`, where the root variable `e o = M o` and the noise variables
`e v`, `v ≠ o`, are mutually independent and square-integrable, and the noise has mean `0`. For two
states `P` and `Q`, write `Δ_v = μP[MP v] - μQ[MQ v]`.

1. In every state, with the noise terms `η v = M v - W o v * M o`:
   `η v = ∑ u ∈ univ.erase o, W u v * e u` is a linear combination of the noise variables;
   `η v` is independent of `M o`; `μ[M v] = W o v * μ[M o]`;
   `cov[M v, M w; μ] = W o v * W o w * Var[M o; μ] + cov[η v, η w; μ]`;
   `cov[η v, η w; μ] = ∑ u ∈ univ.erase o, W u v * W u w * Var[e u; μ]`; and, whenever
   `Var[e u; μ] ≤ s` for every `u ≠ o`,
   `|cov[η v, η w; μ]| ≤ (∑ u ∈ univ.erase o, |W u v| * |W u w|) * s` (for `v = w`, the
   variance of `η v` is at most a constant, which depends only on the network, times the largest
   noise variance).
2. For any two states, `Δ_v = W o v * Δ_o` and, in each state `S`,
   `Δ_v * Δ_w * cov(M_v^S, M_w^S) = W o v ^ 2 * W o w ^ 2 * Δ_o ^ 2 * Var(M_o^S) +
   W o v * W o w * Δ_o ^ 2 * cov(η_v^S, η_w^S)`.
3. For all `sP, sQ > 0` there is `σ₀ > 0` such that, for any two states with
   `μP[MP o] ≠ μQ[MQ o]`, root variances `Var[MP o; μP] = sP` and `Var[MQ o; μQ] = sQ`, and noise
   variances below `σ₀ ^ 2` in both states (`Var[eP v; μP] < σ₀ ^ 2` and `Var[eQ v; μQ] < σ₀ ^ 2`
   for every `v ≠ o`), every pair of vertices `v, w` with `W o v * W o w ≠ 0` is an expected
   link: `0 < Δ_v * Δ_w * cov[MP v, MP w; μP]` and `0 < Δ_v * Δ_w * cov[MQ v, MQ w; μQ]`. The
   pair may have `v = w`, or `v = o`, for which `W o o = 1`. The states may be on any probability
   spaces, and `σ₀` is chosen before them.
4. For a finite set `L` of links with false links `F ⊆ L`, and measurable events `U ℓ` (the link
   `ℓ` is unexpected) on a probability space, such that `μ.real (U ℓ) = 0` for every true link
   (`ℓ ∈ L`, `ℓ ∉ F`) and `μ.real (U ℓ) = 1 / 2` for every false link: twice the expected
   proportion of unexpected links, `∫ ω, 2 * (∑ ℓ ∈ L, (U ℓ).indicator 1 ω) / #L ∂μ`, is the
   proportion `#F / #L` of false links, and the expected number of false links that are not
   unexpected, `∫ ω, ∑ ℓ ∈ F, (U ℓ)ᶜ.indicator 1 ω ∂μ`, is `#F / 2`.

Source: A. Yambartsev, M. A. Perlin, Y. Kovchegov, N. Shulzhenko, K. L. Mine, X. Dong and
A. Morgun, *Unexpected links reflect the noise in networks*, Biology Direct 11 (2016), 52. Their
Eq. (1), Definition and Lemma 1 give the model, the expected links and the claim of part 3; they
state Lemma 1 without the hypotheses `Δ_o ≠ 0`, positive root variances and `a_v * a_w ≠ 0`,
which it needs and part 3 adds. Their Additional file 1, Section II.1, proves the lemma from the
formulas of parts 1 and 2 (its formulas (6), (7), (8) and (10)), and Section II.3 (which the main
text cites as Section III.3) argues for the factor two of part 4, which part 4 states under its
idealized hypotheses. -/
theorem low_noise_no_unexpected_correlations {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ v u, v ≤ u → B v u = 0) {o : Fin n} (ho : ∀ u, B o u = 0)
    {W : Fin n → Fin n → ℝ} (hW : ∀ u v, W u v = ∑ p ∈ increasingPaths u v, pathWeight B p) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {e M η : Fin n → Ω → ℝ}, IsEquilibriumState B o μ e M →
        (∀ v ω, η v ω = M v ω - W o v * M o ω) →
        (∀ v ω, η v ω = ∑ u ∈ univ.erase o, W u v * e u ω) ∧
        (∀ v, IndepFun (M o) (η v) μ) ∧
        (∀ v, μ[M v] = W o v * μ[M o]) ∧
        (∀ v w, cov[M v, M w; μ] = W o v * W o w * Var[M o; μ] + cov[η v, η w; μ]) ∧
        (∀ v w, cov[η v, η w; μ] = ∑ u ∈ univ.erase o, W u v * W u w * Var[e u; μ]) ∧
        ∀ s, (∀ u, u ≠ o → Var[e u; μ] ≤ s) → ∀ v w,
          |cov[η v, η w; μ]| ≤ (∑ u ∈ univ.erase o, |W u v| * |W u w|) * s) ∧
    (∀ {ΩP ΩQ : Type*} [MeasurableSpace ΩP] [MeasurableSpace ΩQ] {μP : Measure ΩP}
        {μQ : Measure ΩQ} [IsProbabilityMeasure μP] [IsProbabilityMeasure μQ]
        {eP MP ηP : Fin n → ΩP → ℝ} {eQ MQ ηQ : Fin n → ΩQ → ℝ},
        IsEquilibriumState B o μP eP MP → IsEquilibriumState B o μQ eQ MQ →
        (∀ v ω, ηP v ω = MP v ω - W o v * MP o ω) →
        (∀ v ω, ηQ v ω = MQ v ω - W o v * MQ o ω) → ∀ v w,
        μP[MP v] - μQ[MQ v] = W o v * (μP[MP o] - μQ[MQ o]) ∧
        (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MP v, MP w; μP] =
          W o v ^ 2 * W o w ^ 2 * (μP[MP o] - μQ[MQ o]) ^ 2 * Var[MP o; μP] +
            W o v * W o w * (μP[MP o] - μQ[MQ o]) ^ 2 * cov[ηP v, ηP w; μP] ∧
        (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MQ v, MQ w; μQ] =
          W o v ^ 2 * W o w ^ 2 * (μP[MP o] - μQ[MQ o]) ^ 2 * Var[MQ o; μQ] +
            W o v * W o w * (μP[MP o] - μQ[MQ o]) ^ 2 * cov[ηQ v, ηQ w; μQ]) ∧
    (∀ sP sQ : ℝ, 0 < sP → 0 < sQ → ∃ σ₀ > 0,
      ∀ {ΩP ΩQ : Type*} [MeasurableSpace ΩP] [MeasurableSpace ΩQ] {μP : Measure ΩP}
        {μQ : Measure ΩQ} [IsProbabilityMeasure μP] [IsProbabilityMeasure μQ]
        {eP MP : Fin n → ΩP → ℝ} {eQ MQ : Fin n → ΩQ → ℝ},
        IsEquilibriumState B o μP eP MP → IsEquilibriumState B o μQ eQ MQ →
        μP[MP o] ≠ μQ[MQ o] → Var[MP o; μP] = sP → Var[MQ o; μQ] = sQ →
        (∀ v, v ≠ o → Var[eP v; μP] < σ₀ ^ 2 ∧ Var[eQ v; μQ] < σ₀ ^ 2) →
        ∀ v w, W o v * W o w ≠ 0 →
          0 < (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MP v, MP w; μP] ∧
          0 < (μP[MP v] - μQ[MQ v]) * (μP[MP w] - μQ[MQ w]) * cov[MQ v, MQ w; μQ]) ∧
    (∀ {ι : Type*} (L F : Finset ι), F ⊆ L →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (U : ι → Set Ω), (∀ ℓ ∈ L, MeasurableSet (U ℓ)) →
        (∀ ℓ ∈ L, ℓ ∉ F → μ.real (U ℓ) = 0) → (∀ ℓ ∈ F, μ.real (U ℓ) = 1 / 2) →
        ∫ ω, 2 * (∑ ℓ ∈ L, (U ℓ).indicator (1 : Ω → ℝ) ω) / (#L : ℝ) ∂μ = (#F : ℝ) / #L ∧
          ∫ ω, ∑ ℓ ∈ F, (U ℓ)ᶜ.indicator (1 : Ω → ℝ) ω ∂μ = (#F : ℝ) / 2) := by
  refine ⟨fun h hη => ⟨h.noise_eq hB ho hW hη, h.indepFun_noise hB ho hW hη,
      h.integral_expression hB ho hW, h.covariance_expression hB ho hW hη,
      h.covariance_noise hB ho hW hη, fun _ hs => h.abs_covariance_noise_le hB ho hW hη hs⟩,
    ?_, ?_, fun L F hFL _ _ _ _ U hU htrue hfalse =>
      integral_twice_unexpected_proportion L F hFL U hU htrue hfalse⟩
  · intro ΩP ΩQ _ _ μP μQ _ _ eP MP ηP eQ MQ ηQ hP hQ hηP hηQ v w
    exact ⟨hP.sub_integral_expression hQ hB ho hW v, hP.mul_covariance_eq hQ hB ho hW hηP v w,
      hQ.mul_covariance_eq' hP hB ho hW hηQ v w⟩
  · exact fun sP sQ hsP hsQ => exists_noise_threshold hB ho hW hsP hsQ

end Domains.Biology.Omics.UnexpectedCorrelations
