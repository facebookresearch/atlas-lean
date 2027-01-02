/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTraceOperator
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Value iteration with multi-step improvement and multi-step evaluation, off policy

In a finite Markov decision process with discount `γ`, data from a behaviour policy `μ` and a
trace level `c ≥ 0`, the operator `R^p` of a target policy `p` evaluates `p` over several steps:
`R^p V` is the unique `U` with
`U(x) = ∑ a, p(a | x) Q_V(x, a) + γ ∑ y, K_p(x, y) (U(y) - V(y))`, where
`Q_V(x, a) = r(x, a) + γ ∑ y, P(x, a, y) V(y)` and
`K_p(x, y) = ∑ a, min(c μ(a | x), p(a | x)) P(x, a, y)` is the trace kernel of V-trace. Value
iteration with multi-step improvement and multi-step evaluation picks `π_{i+1}` maximizing
`R^p V_i` over `p` at all states and sets `V_{i+1} = R^{π_{i+1}} V_i`.

* `operator`, `rate`: the operator `R^p` and the rate `η_p ∈ [0, γ]` of a policy (helpers).
* `operator_spec`: `R^p V` solves its equation uniquely, fixes the value of `p`, moves by at most
  `η_p` times an upper bound of a perturbation, agrees with the V-trace operator when `μ > 0`
  and the first truncation level is large, and one policy maximizes `R^p V` at all states.
* `multiStep_value_iteration_le`: the values approach the optimal value from below at the rate
  `η*` of an optimal policy and from above at the rates of the chosen policies, and the values of
  the chosen policies approach it too.

## References

* [Y. Tang, T. Kozuno, M. Rowland, A. Harutyunyan, R. Munos, B. Ávila Pires and M. Valko,
  *DoMo-AC: Doubly Multi-step Off-policy Actor-Critic Algorithm*, ICML 2023 (read: Sections 2 and 3
  and their proofs in the appendix)][tang2023domo].
* L. Espeholt et al., *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner
  Architectures*, ICML 2018 (not read; unverified), for the V-trace operator.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.MultiStep

open Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy stochValue)
open Cslib.Algorithms.Lean.MarkovDecision.VTrace (traceKernel truncatedRatio)

universe u

variable {S A : Type u} [Fintype S] [DecidableEq S] [Fintype A]

-- The operator `R^p` of a target policy `p`, with the behaviour policy `μ` and the trace level
-- `c`: `R^p V = V + (1 - γ K_p)⁻¹ g`, where `K_p` is the trace kernel
-- `K_p(x, y) = ∑ a, μ(a | x) min(c, p(a | x)/μ(a | x)) P(x, a, y)` and
-- `g(x) = ∑ a, p(a | x) (r(x, a) + γ ∑ y, P(x, a, y) V(y)) - V(x)`.
@[nolint docBlame]
noncomputable def operator (M : MDP S A ℝ) (γ c : ℝ) (μ p : StochasticPolicy S A) (V : S → ℝ) :
    S → ℝ :=
  V + (1 - γ • traceKernel c M p μ)⁻¹ *ᵥ fun x => ∑ a, p.prob x a * qValue M γ V x a - V x

-- The rate `η_p` of a target policy `p`: the largest entry of
-- `e = (1 - γ K_p)⁻¹ (x ↦ γ ∑ a, (p(a | x) - μ(a | x) min(c, p(a | x)/μ(a | x))))`.
@[nolint docBlame]
noncomputable def rate (M : MDP S A ℝ) (γ c : ℝ) (μ p : StochasticPolicy S A) : ℝ :=
  ⨆ x, ((1 - γ • traceKernel c M p μ)⁻¹ *ᵥ
    fun x => γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a)) x

/-! ### Kernels with rows summing to at most one -/

-- The `x`-entry of `(1 - γ K) v`.
private lemma one_sub_mulVec_apply (γ : ℝ) (K : Matrix S S ℝ) (v : S → ℝ) (x : S) :
    ((1 - γ • K) *ᵥ v) x = v x - γ * ∑ y, K x y * v y := by
  simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

omit [DecidableEq S] in
-- The maximum principle: if `W ≤ γ K W` for a nonnegative kernel `K` with rows summing to at
-- most `1` and `0 ≤ γ < 1`, then `W ≤ 0`.
private lemma nonpos_of_le_kernel {K : Matrix S S ℝ} (hK0 : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W : S → ℝ}
    (hW : ∀ x, W x ≤ γ * ∑ y, K x y * W y) (x : S) : W x ≤ 0 := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max W
  by_contra h
  have hpos : 0 < W x0 := (not_le.1 h).trans_le (hx0 x)
  have : W x0 ≤ γ * W x0 :=
    calc W x0 ≤ γ * ∑ y, K x0 y * W y := hW x0
      _ ≤ γ * ∑ y, K x0 y * W x0 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx0 y) (hK0 x0 y)) hγ0
      _ = γ * ((∑ y, K x0 y) * W x0) := by rw [Finset.sum_mul]
      _ ≤ γ * (1 * W x0) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hK1 x0) hpos.le) hγ0
      _ = γ * W x0 := by rw [one_mul]
  nlinarith

-- Under the same hypotheses `1 - γ K` is invertible, `(1 - γ K)⁻¹ b` solves `W = b + γ K W`, and
-- it is the only solution.
private lemma inv_mulVec_spec {K : Matrix S S ℝ} (hK0 : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (b : S → ℝ) :
    (∀ x, ((1 - γ • K)⁻¹ *ᵥ b) x = b x + γ * ∑ y, K x y * ((1 - γ • K)⁻¹ *ᵥ b) y) ∧
    ∀ U : S → ℝ, (∀ x, U x = b x + γ * ∑ y, K x y * U y) → U = (1 - γ • K)⁻¹ *ᵥ b := by
  have hdet : IsUnit (1 - γ • K).det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have hfix : ∀ x, v x = γ * ∑ y, K x y * v y := fun x => by
      have := congrFun hv x
      rw [one_sub_mulVec_apply, Pi.zero_apply] at this
      linarith
    apply hv0
    funext x
    refine le_antisymm (nonpos_of_le_kernel hK0 hK1 hγ0 hγ1 (fun x => (hfix x).le) x) ?_
    have := nonpos_of_le_kernel hK0 hK1 hγ0 hγ1 (W := -v) (fun x => by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hfix x]
      rw [← hfix x]) x
    simpa using this
  refine ⟨fun x => ?_, fun U hU => ?_⟩
  · have h : (1 - γ • K) *ᵥ ((1 - γ • K)⁻¹ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have := congrFun h x
    rw [one_sub_mulVec_apply] at this
    linarith
  · have h : (1 - γ • K) *ᵥ U = b := funext fun x => by
      rw [one_sub_mulVec_apply]
      linarith [hU x]
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-! ### The operator and the rate -/

variable {M : MDP S A ℝ} {γ c : ℝ}

omit [Fintype S] [DecidableEq S] [Fintype A] in
-- `μ(a | x) min(c, p(a | x)/μ(a | x)) = min(c μ(a | x), p(a | x))`, also when `μ(a | x) = 0`.
private lemma kappa_eq (μ p : StochasticPolicy S A) (x : S) (a : A) :
    μ.prob x a * truncatedRatio c p μ x a = min (c * μ.prob x a) (p.prob x a) := by
  rcases (μ.prob_nonneg x a).eq_or_lt with h | h
  · rw [← h, zero_mul, mul_zero, min_eq_left (p.prob_nonneg x a)]
  · rw [truncatedRatio, mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne', mul_comm]

omit [DecidableEq S] in
-- The trace kernel against a function, as a sum over the actions.
private lemma sum_traceKernel_mul (μ p : StochasticPolicy S A) (f : S → ℝ) (x : S) :
    ∑ y, traceKernel c M p μ x y * f y =
      ∑ a, μ.prob x a * truncatedRatio c p μ x a * ∑ y, M.prob x a y * f y := by
  simp only [traceKernel, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq S] in
-- `∑ a, (p(a | x) - κ_p(x, a)) = 1 - ∑ y, K_p(x, y)`.
private lemma sum_sub_kappa (hM : M.Stochastic) (μ p : StochasticPolicy S A) (x : S) :
    ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) =
      1 - ∑ y, traceKernel c M p μ x y := by
  have h := sum_traceKernel_mul (c := c) (M := M) μ p (fun _ => 1) x
  simp only [mul_one, hM.2] at h
  rw [Finset.sum_sub_distrib, p.sum_prob, h]

section Operator

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c)
include hM hγ0 hγ1 hc

-- `R^p V` solves its equation.
private lemma operator_eq (μ p : StochasticPolicy S A) (V : S → ℝ) (x : S) :
    operator M γ c μ p V x = ∑ a, p.prob x a * qValue M γ V x a +
      γ * ∑ y, traceKernel c M p μ x y * (operator M γ c μ p V y - V y) := by
  have h := (inv_mulVec_spec (VTrace.traceKernel_nonneg hc hM p μ)
    (VTrace.sum_traceKernel_le_one c hM p μ) hγ0 hγ1
    (fun x => ∑ a, p.prob x a * qValue M γ V x a - V x)).1 x
  simp only [operator, Pi.add_apply, add_sub_cancel_left]
  rw [h]
  ring

-- `R^p V` is the only solution of its equation.
private lemma eq_operator (μ p : StochasticPolicy S A) (V : S → ℝ) {U : S → ℝ}
    (hU : ∀ x, U x = ∑ a, p.prob x a * qValue M γ V x a +
      γ * ∑ y, traceKernel c M p μ x y * (U y - V y)) : U = operator M γ c μ p V := by
  have h := (inv_mulVec_spec (VTrace.traceKernel_nonneg hc hM p μ)
    (VTrace.sum_traceKernel_le_one c hM p μ) hγ0 hγ1
    (fun x => ∑ a, p.prob x a * qValue M γ V x a - V x)).2 (U - V) fun x => by
      simp only [Pi.sub_apply]
      rw [hU x]
      ring
  funext x
  have hx := congrFun h x
  simp only [Pi.sub_apply] at hx
  simp only [operator, Pi.add_apply, ← hx]
  ring

-- The rate vector `e` solves `e = γ (1 - K_p 1) + γ K_p e` and `0 ≤ e ≤ γ`.
private lemma rate_vec (μ p : StochasticPolicy S A) {e : S → ℝ}
    (he : e = (1 - γ • traceKernel c M p μ)⁻¹ *ᵥ
      fun x => γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a)) :
    (∀ x, e x = γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) +
      γ * ∑ y, traceKernel c M p μ x y * e y) ∧ ∀ x, 0 ≤ e x ∧ e x ≤ γ := by
  have hK0 := VTrace.traceKernel_nonneg hc hM p μ
  have hK1 := VTrace.sum_traceKernel_le_one c hM p μ
  have heq : ∀ x, e x = γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) +
      γ * ∑ y, traceKernel c M p μ x y * e y := fun x => by
    rw [he]
    exact (inv_mulVec_spec hK0 hK1 hγ0 hγ1 _).1 x
  have heq' : ∀ x, e x = γ * (1 - ∑ y, traceKernel c M p μ x y) +
      γ * ∑ y, traceKernel c M p μ x y * e y := fun x => by
    rw [← sum_sub_kappa hM μ p x]
    exact heq x
  have hnn : ∀ x, 0 ≤ e x := fun x => by
    have := nonpos_of_le_kernel hK0 hK1 hγ0 hγ1 (W := -e) (fun x => by
      have h1 := heq' x
      have h2 : 0 ≤ γ * (1 - ∑ y, traceKernel c M p μ x y) :=
        mul_nonneg hγ0 (sub_nonneg.2 (hK1 x))
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith) x
    simpa using this
  have hle1 : ∀ x, e x ≤ 1 := fun x => by
    have := nonpos_of_le_kernel hK0 hK1 hγ0 hγ1 (W := fun x => e x - 1) (fun x => by
      have h1 := heq' x
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith) x
    linarith
  refine ⟨heq, fun x => ⟨hnn x, ?_⟩⟩
  have h1 : ∑ y, traceKernel c M p μ x y * e y ≤ ∑ y, traceKernel c M p μ x y :=
    Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hK0 x y) (hle1 y)
  have h2 := heq' x
  nlinarith

-- The rate lies in `[0, γ]`.
private lemma rate_mem (μ p : StochasticPolicy S A) :
    0 ≤ rate M γ c μ p ∧ rate M γ c μ p ≤ γ := by
  obtain ⟨-, he⟩ := rate_vec hM hγ0 hγ1 hc μ p rfl
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [rate, hγ0]
  · exact ⟨(he hS.some).1.trans (le_ciSup (Set.finite_range _).bddAbove hS.some),
      ciSup_le fun x => (he x).2⟩

-- If `V - V' ≤ B` with `B ≥ 0`, then `R^p V - R^p V' ≤ η_p B`.
private lemma operator_sub_le (μ p : StochasticPolicy S A) {V V' : S → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hVV : ∀ x, V x - V' x ≤ B) (x : S) :
    operator M γ c μ p V x - operator M γ c μ p V' x ≤ rate M γ c μ p * B := by
  set e := (1 - γ • traceKernel c M p μ)⁻¹ *ᵥ
    fun x => γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) with he
  obtain ⟨heq, hbd⟩ := rate_vec hM hγ0 hγ1 hc μ p he
  have hK0 := VTrace.traceKernel_nonneg hc hM p μ
  have hK1 := VTrace.sum_traceKernel_le_one c hM p μ
  set D : S → ℝ := fun x => operator M γ c μ p V x - operator M γ c μ p V' x with hD
  -- `D - γ K_p D` is at most `B (e - γ K_p e)`
  have hstep : ∀ x, D x - γ * ∑ y, traceKernel c M p μ x y * D y ≤
      B * (γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a)) := fun x => by
    have h1 := operator_eq hM hγ0 hγ1 hc μ p V x
    have h2 := operator_eq hM hγ0 hγ1 hc μ p V' x
    have hK : ∑ y, traceKernel c M p μ x y * D y =
        ∑ y, traceKernel c M p μ x y * (operator M γ c μ p V y - V y) -
          ∑ y, traceKernel c M p μ x y * (operator M γ c μ p V' y - V' y) +
          ∑ y, traceKernel c M p μ x y * (V y - V' y) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp only [hD]; ring
    have hq : ∑ a, p.prob x a * qValue M γ V x a - ∑ a, p.prob x a * qValue M γ V' x a =
        γ * ∑ a, p.prob x a * ∑ y, M.prob x a y * (V y - V' y) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [qValue, mul_sub, Finset.sum_sub_distrib]
      ring
    have hf := sum_traceKernel_mul (c := c) (M := M) μ p (fun y => V y - V' y) x
    have hbound : γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) *
        ∑ y, M.prob x a y * (V y - V' y) ≤
        B * (γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hpk : 0 ≤ p.prob x a - μ.prob x a * truncatedRatio c p μ x a :=
        sub_nonneg.2 (VTrace.prob_mul_truncatedRatio_le c p μ x a)
      have hPB : ∑ y, M.prob x a y * (V y - V' y) ≤ B := by
        calc ∑ y, M.prob x a y * (V y - V' y) ≤ ∑ y, M.prob x a y * B :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hVV y) (hM.1 x a y)
          _ = B := by rw [← Finset.sum_mul, hM.2, one_mul]
      have := mul_le_mul_of_nonneg_left hPB (mul_nonneg hγ0 hpk)
      linarith
    have hsplit : γ * ∑ a, (p.prob x a - μ.prob x a * truncatedRatio c p μ x a) *
        ∑ y, M.prob x a y * (V y - V' y) =
        γ * ∑ a, p.prob x a * ∑ y, M.prob x a y * (V y - V' y) -
          γ * ∑ y, traceKernel c M p μ x y * (V y - V' y) := by
      rw [hf, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hD]
    rw [hK]
    linarith
  have hmax := nonpos_of_le_kernel hK0 hK1 hγ0 hγ1 (W := fun x => D x - B * e x) (fun x => by
    have h1 := hstep x
    have h2 := heq x
    have h3 : ∑ y, traceKernel c M p μ x y * (D y - B * e y) =
        ∑ y, traceKernel c M p μ x y * D y - B * ∑ y, traceKernel c M p μ x y * e y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h3]
    nlinarith) x
  have hrate : e x ≤ rate M γ c μ p := le_ciSup (Set.finite_range e).bddAbove x
  have : D x ≤ B * e x := by simpa using hmax
  simp only [hD] at this
  nlinarith

-- The value of `p` is a fixed point of `R^p`.
private lemma operator_stochValue (μ p : StochasticPolicy S A) :
    operator M γ c μ p (stochValue M γ hM hγ0 hγ1 p) = stochValue M γ hM hγ0 hγ1 p :=
  (eq_operator hM hγ0 hγ1 hc μ p _ fun x => by
    simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    exact Simplex.stochValue_eq hM hγ0 hγ1 p x).symm

-- `R^p V* ≤ V*` for every `p`.
private lemma operator_optimalValue_le [Nonempty A] (μ p : StochasticPolicy S A) (x : S) :
    operator M γ c μ p (optimalValue M γ hM hγ0 hγ1) x ≤ optimalValue M γ hM hγ0 hγ1 x := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hg : ∀ x, ∑ a, p.prob x a * qValue M γ Vs x a ≤ Vs x := fun x => by
    conv_rhs => rw [hVs, ← bellman_optimalValue hM hγ0 hγ1]
    calc ∑ a, p.prob x a * qValue M γ Vs x a ≤ ∑ a, p.prob x a * bellman M γ Vs x :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (qValue M γ Vs x) (Finset.mem_univ a)) (p.prob_nonneg x a)
      _ = bellman M γ Vs x := by rw [← Finset.sum_mul, p.sum_prob, one_mul]
  have := nonpos_of_le_kernel (VTrace.traceKernel_nonneg hc hM p μ)
    (VTrace.sum_traceKernel_le_one c hM p μ) hγ0 hγ1
    (W := fun x => operator M γ c μ p Vs x - Vs x) (fun x => by
      have h1 := operator_eq hM hγ0 hγ1 hc μ p Vs x
      linarith [hg x]) x
  linarith

end Operator

-- With `μ > 0` and `ρ̄ ≥ p/μ`, the V-trace operator of `Parameters` `P` is `R^p` with the
-- discount `P.discount` and the trace level `P.cBar`.
private lemma vtrace_operator_eq (hM : M.Stochastic) (μ p : StochasticPolicy S A)
    (hμ : ∀ x a, 0 < μ.prob x a) (P : VTrace.Parameters)
    (hρ : ∀ x a, p.prob x a / μ.prob x a ≤ P.rhoBar) (V : S → ℝ) :
    VTrace.operator P M hM p μ V = operator M P.discount P.cBar μ p V := by
  funext x
  set K := traceKernel P.cBar M p μ with hK
  set g : S → ℝ := fun x => ∑ a, p.prob x a * qValue M P.discount V x a - V x with hg
  have hone : VTrace.oneStep P.rhoBar P.discount M p μ V = g := funext fun x => by
    have h : ∀ a, μ.prob x a * truncatedRatio P.rhoBar p μ x a = p.prob x a := fun a => by
      rw [truncatedRatio, min_eq_right (hρ x a), mul_div_cancel₀ _ (hμ x a).ne']
    simp only [VTrace.oneStep, hg, h, qValue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      p.sum_prob, one_mul]
  set W := (1 - P.discount • K)⁻¹ *ᵥ g with hW
  have hWeq := (inv_mulVec_spec (VTrace.traceKernel_nonneg P.cBar_nonneg hM p μ)
    (VTrace.sum_traceKernel_le_one P.cBar hM p μ) P.discount_nonneg P.discount_lt_one g).1
  -- `W` minus the partial sums of the series is `γ^n K^n W`
  have hWg : W - g = P.discount • (K *ᵥ W) := funext fun y => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    linarith [hWeq y]
  have hrem : ∀ n : ℕ, W - ∑ t ∈ range n, P.discount ^ t • (K ^ t *ᵥ g) =
      P.discount ^ n • (K ^ n *ᵥ W) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, ← smul_sub, ← Matrix.mulVec_sub, hWg,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ, smul_smul, ← pow_succ]
  -- the remainder tends to `0`
  have hB : ∀ y, |W y| ≤ ∑ z, |W z| := fun y =>
    Finset.single_le_sum (f := fun z => |W z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  have h0 : Filter.Tendsto (fun n : ℕ => P.discount ^ n * (K ^ n *ᵥ W) x) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one P.discount_nonneg
        P.discount_lt_one).mul_const (∑ z, |W z|))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.discount_nonneg n)]
    exact mul_le_mul_of_nonneg_left
      (VTrace.abs_pow_traceKernel_mulVec_le P.cBar_nonneg hM p μ hB n x)
      (pow_nonneg P.discount_nonneg n)
  have hpart : Filter.Tendsto
      (fun n : ℕ => ∑ t ∈ range n, P.discount ^ t * (K ^ t *ᵥ g) x) Filter.atTop
      (nhds (W x)) := by
    have h := (tendsto_const_nhds (x := W x)).sub h0
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have := congrFun (hrem n) x
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- the series of the V-trace operator
  have hsum : Summable fun t : ℕ => P.discount ^ t * (K ^ t *ᵥ g) x := by
    have h := VTrace.summable_abs_discountedTerm P hM p μ V x
    simp only [VTrace.expectedTerm_eq_mulVec, hone] at h
    exact h.of_abs
  rw [VTrace.operator_eq_tsum_mulVec, hone, operator, Pi.add_apply,
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hpart]

-- The quantity that the multi-step greedy policy maximizes at `x`, for weights `q` on the actions:
-- `∑ a, q(a) q_V(x, a) + γ ∑ a, min(c μ(a | x), q(a)) ∑ y, P(x, a, y) (U(y) - V(y))`.
private noncomputable def objective (M : MDP S A ℝ) (γ c : ℝ) (μ : StochasticPolicy S A)
    (V U : S → ℝ) (x : S) (q : A → ℝ) : ℝ :=
  ∑ a, q a * qValue M γ V x a +
    γ * ∑ a, min (c * μ.prob x a) (q a) * ∑ y, M.prob x a y * (U y - V y)

omit [DecidableEq S] in
-- The right side of the equation of `R^p V` is the objective at the weights `p(· | x)`.
private lemma objective_prob (μ p : StochasticPolicy S A) (V U : S → ℝ) (x : S) :
    ∑ a, p.prob x a * qValue M γ V x a + γ * ∑ y, traceKernel c M p μ x y * (U y - V y) =
      objective M γ c μ V U x (p.prob x) := by
  rw [sum_traceKernel_mul, objective]
  simp only [kappa_eq]

omit [DecidableEq S] in
-- Two objectives with the same weights differ by `γ ∑ a, min(c μ, q) ∑ y, P (U - U')`.
private lemma objective_sub (μ : StochasticPolicy S A) (V U U' : S → ℝ) (x : S) (q : A → ℝ) :
    objective M γ c μ V U x q - objective M γ c μ V U' x q =
      γ * ∑ a, min (c * μ.prob x a) (q a) * ∑ y, M.prob x a y * (U y - U' y) := by
  simp only [objective, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype S] [DecidableEq S] in
-- For weights `σ` in the simplex and `c ≥ 0`, the weights `min(c μ, σ)` are nonnegative and sum
-- to at most `1`.
private lemma min_weights (hc : 0 ≤ c) (μ : StochasticPolicy S A) (x : S)
    (σ : Convexity.StdSimplex ℝ A) :
    (∀ a, 0 ≤ min (c * μ.prob x a) (σ.weights a)) ∧
      ∑ a, min (c * μ.prob x a) (σ.weights a) ≤ 1 :=
  ⟨fun a => le_min (mul_nonneg hc (μ.prob_nonneg x a)) (σ.weights_nonneg a),
    (Finset.sum_le_sum fun _ _ => min_le_right _ _).trans σ.total_of_fintype.le⟩

-- One policy improves on every policy at every state.
private lemma exists_greedy [Nonempty A] (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hc : 0 ≤ c) (μ : StochasticPolicy S A) (V : S → ℝ) :
    ∃ π : StochasticPolicy S A, ∀ p x, operator M γ c μ p V x ≤ operator M γ c μ π V x := by
  classical
  -- a maximizer of the objective over the simplex, at every `U` and `x`
  have hmax : ∀ (U : S → ℝ) (x : S), ∃ σ : Convexity.StdSimplex ℝ A,
      ∀ σ' : Convexity.StdSimplex ℝ A, objective M γ c μ V U x (fun a => σ'.weights a) ≤
        objective M γ c μ V U x (fun a => σ.weights a) := by
    intro U x
    have hcont : Continuous fun σ : Convexity.StdSimplex ℝ A =>
        objective M γ c μ V U x (fun a => σ.weights a) := by
      unfold objective
      exact (continuous_finsetSum _ fun a _ =>
        (Convexity.StdSimplex.continuous_weights_apply ℝ a).mul continuous_const).add
        (continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_const.min
          (Convexity.StdSimplex.continuous_weights_apply ℝ a)).mul continuous_const))
    obtain ⟨σ, -, hσ⟩ := isCompact_univ.exists_isMaxOn
      ⟨Convexity.StdSimplex.single (Classical.arbitrary A), Set.mem_univ _⟩ hcont.continuousOn
    exact ⟨σ, fun σ' => hσ (Set.mem_univ σ')⟩
  choose qm hqmax using hmax
  -- the map `G(U)(x) = max_σ objective(U, x, σ)` is a `γ`-contraction
  set G : (S → ℝ) → S → ℝ := fun U x =>
    objective M γ c μ V U x (fun a => (qm U x).weights a) with hG
  have hle : ∀ U U' x, G U x - G U' x ≤ γ * ∑ a, min (c * μ.prob x a) ((qm U x).weights a) *
      ∑ y, M.prob x a y * (U y - U' y) :=
    fun U U' x => by
      have h1 := hqmax U' x (qm U x)
      have h2 := objective_sub (M := M) (γ := γ) (c := c) μ V U U' x
        (fun a => (qm U x).weights a)
      simp only [hG]
      linarith
  have hbd : ∀ (U U' : S → ℝ) (d : ℝ), (∀ s, |U s - U' s| ≤ d) →
      ∀ x (σ : Convexity.StdSimplex ℝ A),
      γ * ∑ a, min (c * μ.prob x a) (σ.weights a) * ∑ y, M.prob x a y * (U y - U' y) ≤
        γ * d := by
    intro U U' d hd x σ
    obtain ⟨hw0, hw1⟩ := min_weights hc μ x σ
    have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd x)
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc ∑ a, min (c * μ.prob x a) (σ.weights a) * ∑ y, M.prob x a y * (U y - U' y)
        ≤ ∑ a, min (c * μ.prob x a) (σ.weights a) * d := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (by
            calc ∑ y, M.prob x a y * (U y - U' y) ≤ ∑ y, M.prob x a y * d :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                    ((le_abs_self _).trans (hd y)) (hM.1 x a y)
              _ = d := by rw [← Finset.sum_mul, hM.2, one_mul]) (hw0 a)
      _ = (∑ a, min (c * μ.prob x a) (σ.weights a)) * d := by rw [Finset.sum_mul]
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right hw1 hd0
      _ = d := one_mul d
  have hcon : ContractingWith γ.toNNReal G := contractingWith_of_abs_le hγ0 hγ1
    fun U U' d hd x => by
      rw [abs_le]
      constructor
      · have h1 := hle U' U x
        have h2 := hbd U' U d (fun s => by rw [abs_sub_comm]; exact hd s) x (qm U' x)
        linarith
      · exact (hle U U' x).trans (hbd U U' d hd x (qm U x))
  set Us := ContractingWith.fixedPoint G hcon with hUs
  have hfix : G Us = Us := ContractingWith.fixedPoint_isFixedPt hcon
  -- the policy that plays a maximizer at `Us`
  let π : StochasticPolicy S A := fun x => qm Us x
  have hUsop : Us = operator M γ c μ π V := eq_operator hM hγ0 hγ1 hc μ π V fun x => by
    rw [objective_prob]
    exact (congrFun hfix x).symm
  refine ⟨π, fun p x => ?_⟩
  rw [← hUsop]
  -- `W = R^p V` satisfies `W - Us ≤ γ K' (W - Us)` for a kernel `K'` built from maximizers at `W`
  set W := operator M γ c μ p V with hW
  set K' : Matrix S S ℝ := fun x y =>
    ∑ a, min (c * μ.prob x a) ((qm W x).weights a) * M.prob x a y with hK'
  have hK'0 : ∀ x y, 0 ≤ K' x y := fun x y => Finset.sum_nonneg fun a _ =>
    mul_nonneg ((min_weights hc μ x (qm W x)).1 a) (hM.1 x a y)
  have hK'1 : ∀ x, ∑ y, K' x y ≤ 1 := fun x => by
    simp only [hK']
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hM.2, mul_one]
    exact (min_weights hc μ x (qm W x)).2
  have hstep : ∀ x, W x - Us x ≤ γ * ∑ y, K' x y * (W y - Us y) := fun x => by
    have h1 : W x = objective M γ c μ V W x (fun a => (p x).weights a) := by
      rw [hW, operator_eq hM hγ0 hγ1 hc μ p V x, objective_prob]
      rfl
    have h2 := hqmax W x (p x)
    have h3 := hle W Us x
    have h4 : G Us x = Us x := congrFun hfix x
    have h5 : ∑ y, K' x y * (W y - Us y) =
        ∑ a, min (c * μ.prob x a) ((qm W x).weights a) * ∑ y, M.prob x a y * (W y - Us y) := by
      simp only [hK', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h5]
    simp only [hG] at h3 h4
    linarith
  have := nonpos_of_le_kernel hK'0 hK'1 hγ0 hγ1 hstep x
  linarith

/-! ### The theorems -/

/-- **The multi-step evaluation operator of a policy: its equation, its fixed point, its rate, a
policy that maximizes it at all states, and V-trace.** Let $X$ be a finite set of states and $A$ a
finite nonempty set of actions, with real rewards $r(x, a)$ and transition probabilities
$P(x, a, y) \ge 0$ that sum to $1$ over $y$. Let $0 \le \gamma < 1$, $c \ge 0$, and let $\mu$ (the
behaviour policy) and $p$ (a target policy) be stationary stochastic policies, giving probabilities
$\mu(a \mid x)$ and $p(a \mid x)$. Write $\kappa_p(x, a) = \mu(a \mid x) \min(c, p(a \mid x)/\mu(a
\mid x)) = \min(c\, \mu(a \mid x), p(a \mid x))$ (with $z/0 = 0$),
$K_p(x, y) = \sum_a \kappa_p(x, a) P(x, a, y)$, and
$Q_V(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) V(y)$ for $V : X \to \mathbb{R}$. The operator $R^p$
maps $V$ to $R^p V = V + (I - \gamma K_p)^{-1} g$, where
$g(x) = \sum_a p(a \mid x) Q_V(x, a) - V(x)$. Let $e_p = (I - \gamma K_p)^{-1} h_p$ with
$h_p(x) = \gamma \sum_a (p(a \mid x) - \kappa_p(x, a))$, let $\eta_p = \max_x e_p(x)$ be the rate of
$p$ ($0$ if there are no states), and let $V^p$ be the value of $p$. Then:

1. $R^p V$ solves $U(x) = \sum_a p(a \mid x) Q_V(x, a) + \gamma \sum_y K_p(x, y) (U(y) - V(y))$
   for every state $x$, and it is the only solution;
2. $R^p V^p = V^p$;
3. $0 \le \eta_p \le \gamma$, and if $B \ge 0$ and $V(x) - V'(x) \le B$ for every state $x$, then
   $R^p V(x) - R^p V'(x) \le \eta_p B$ for every state $x$;
4. for every $V$ there is a stationary stochastic policy $\pi$ with $R^p V(x) \le R^\pi V(x)$ for
   every policy $p$ and every state $x$;
5. if $\mu(a \mid x) > 0$ and $p(a \mid x)/\mu(a \mid x) \le \bar\rho$ for all $x$ and $a$, then
   $R^p V$ is the V-trace operator of the target policy $p$, the behaviour policy $\mu$, the
   discount $\gamma$, the truncation level $\bar\rho$ of the first weight and $c$ of the traces:
   $V(x) + \sum_{t \ge 0} \gamma^t \mathbb{E}_\mu[(c_0 \cdots c_{t-1}) \rho_t (r_t +
   \gamma V(x_{t+1}) - V(x_t)) \mid x_0 = x]$, with $\rho_t = \min(\bar\rho, p(a_t \mid x_t)/
   \mu(a_t \mid x_t))$ and $c_s = \min(c, p(a_s \mid x_s)/\mu(a_s \mid x_s))$.

Source: [Y. Tang, T. Kozuno, M. Rowland, A. Harutyunyan, R. Munos, B. Ávila Pires and M. Valko,
*DoMo-AC: Doubly Multi-step Off-policy Actor-Critic Algorithm*, ICML 2023 (read: Sections 2 and 3
and their proofs in the appendix)][tang2023domo], who take for $R^p$ the V-trace operator with the
first weight not truncated (item 5), write it in this matrix form, state that it is a contraction
with fixed point $V^p$ and a rate in $[0, \gamma]$, and prove item 4. The V-trace operator is that
of L. Espeholt et al., *IMPALA: Scalable Distributed Deep-RL with Importance Weighted Actor-Learner
Architectures*, ICML 2018 (not read; unverified). Derived here: the proof of item 4 through the
fixed point of a contraction, the bound of item 3 from an upper bound of $V - V'$ only, and the case
where $\mu$ gives probability $0$ to some actions. -/
theorem operator_spec [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ c : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hc : 0 ≤ c) (μ : StochasticPolicy S A) :
    (∀ (p : StochasticPolicy S A) (V : S → ℝ),
      (∀ x, operator M γ c μ p V x = ∑ a, p.prob x a * qValue M γ V x a +
        γ * ∑ y, traceKernel c M p μ x y * (operator M γ c μ p V y - V y)) ∧
      ∀ U : S → ℝ, (∀ x, U x = ∑ a, p.prob x a * qValue M γ V x a +
        γ * ∑ y, traceKernel c M p μ x y * (U y - V y)) → U = operator M γ c μ p V) ∧
    (∀ p : StochasticPolicy S A,
      operator M γ c μ p (stochValue M γ hM hγ0 hγ1 p) = stochValue M γ hM hγ0 hγ1 p) ∧
    (∀ p : StochasticPolicy S A, (0 ≤ rate M γ c μ p ∧ rate M γ c μ p ≤ γ) ∧
      ∀ (V V' : S → ℝ) (B : ℝ), 0 ≤ B → (∀ x, V x - V' x ≤ B) →
        ∀ x, operator M γ c μ p V x - operator M γ c μ p V' x ≤ rate M γ c μ p * B) ∧
    (∀ V : S → ℝ, ∃ π : StochasticPolicy S A,
      ∀ (p : StochasticPolicy S A) (x : S), operator M γ c μ p V x ≤ operator M γ c μ π V x) ∧
    ∀ (p : StochasticPolicy S A) (P : VTrace.Parameters), P.discount = γ → P.cBar = c →
      (∀ x a, 0 < μ.prob x a) → (∀ x a, p.prob x a / μ.prob x a ≤ P.rhoBar) →
        ∀ V : S → ℝ, VTrace.operator P M hM p μ V = operator M γ c μ p V := by
  refine ⟨fun p V => ⟨operator_eq hM hγ0 hγ1 hc μ p V,
      fun U hU => eq_operator hM hγ0 hγ1 hc μ p V hU⟩,
    operator_stochValue hM hγ0 hγ1 hc μ, fun p => ⟨rate_mem hM hγ0 hγ1 hc μ p,
      fun V V' B hB hVV => operator_sub_le hM hγ0 hγ1 hc μ p hB hVV⟩,
    exists_greedy hM hγ0 hγ1 hc μ, fun p P hPγ hPc hμ hρ V => ?_⟩
  subst hPγ hPc
  exact vtrace_operator_eq hM μ p hμ P hρ V

/-- **Value iteration with multi-step improvement and multi-step evaluation, off policy, converges
at the rates of the traces.** Let $X$ be a finite set of states and $A$ a finite nonempty set of
actions, with real rewards $r(x, a)$ and transition probabilities $P(x, a, y) \ge 0$ that sum to $1$
over $y$. Let $0 \le \gamma < 1$, $c \ge 0$, and let $\mu$ (the behaviour policy) be a stationary
stochastic policy. For a stationary stochastic policy $p$ let
$\kappa_p(x, a) = \min(c\, \mu(a \mid x), p(a \mid x))$ and
$K_p(x, y) = \sum_a \kappa_p(x, a) P(x, a, y)$. The multi-step evaluation operator $R^p$ of $p$ maps
$V : X \to \mathbb{R}$ to the only solution $U$ of
$U(x) = \sum_a p(a \mid x) Q_V(x, a) + \gamma \sum_y K_p(x, y) (U(y) - V(y))$, where
$Q_V(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) V(y)$. The rate $\eta_p \in [0, \gamma]$ of $p$ is
the largest coordinate of $(I - \gamma K_p)^{-1} h_p$, where
$h_p(x) = \gamma \sum_a (p(a \mid x) - \kappa_p(x, a))$.

Let $V^*$ be the optimal value, $\pi^*$ a stationary stochastic policy whose value is $V^*$, and
$\eta^* = \eta_{\pi^*}$. Let $V_0 : X \to \mathbb{R}$, and for every $i \ge 0$ let $\pi_{i+1}$ be a
policy with $R^p V_i(x) \le R^{\pi_{i+1}} V_i(x)$ for every policy $p$ and every state $x$, and
$V_{i+1} = R^{\pi_{i+1}} V_i$. Then, for every $i \ge 0$ and every state:

1. if $B \ge 0$ and $V^* - V_0 \le B$, then $V^* - V_i \le (\eta^*)^i B$;
2. if $B \ge 0$ and $V_0 - V^* \le B$, then $V_i - V^* \le (\prod_{j=1}^{i} \eta_{\pi_j}) B$;
3. if $|V_0 - V^*| \le B$, then $|V_i - V^*| \le \max((\eta^*)^i, \prod_{j=1}^{i} \eta_{\pi_j}) B
   \le \gamma^i B$;
4. if $B, B' \ge 0$, $V^* - V_0 \le B$ and $V_0 - V_1 \le B'$, then the value $V^{\pi_{i+1}}$ of
   $\pi_{i+1}$ satisfies $V^* - V^{\pi_{i+1}} \le (\eta^*)^{i+1} B +
   \frac{\prod_{j=1}^{i+1} \eta_{\pi_j}}{1 - \eta_{\pi_{i+1}}} B'$; when $V_0 \le V_1$, the
   choice $B' = 0$ is allowed and the second term vanishes.

Source: [Y. Tang, T. Kozuno, M. Rowland, A. Harutyunyan, R. Munos, B. Ávila Pires and M. Valko,
*DoMo-AC: Doubly Multi-step Off-policy Actor-Critic Algorithm*, ICML 2023 (read: Sections 2 and 3
and their proofs in the appendix)][tang2023domo], for the algorithm, item 1 and the two parts of
item 4: for rewards bounded by $\bar R$ in absolute value, they bound $V^* - V^{\pi_{i+1}}$ by
$\max((\eta^*)^i, \prod_{j=1}^{i} \eta_{\pi_j})\, 4 \bar R/(1 - \gamma)^2$. Derived here: the upper
bound of item 2 and hence item 3, the form of item 4 with the constants $B$ and $B'$ of any start,
and the case where $\mu$ gives probability $0$ to some actions. -/
theorem multiStep_value_iteration_le [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ c : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc : 0 ≤ c) (μ : StochasticPolicy S A)
    {πstar : StochasticPolicy S A}
    (hstar : stochValue M γ hM hγ0 hγ1 πstar = optimalValue M γ hM hγ0 hγ1)
    (V : ℕ → S → ℝ) (π : ℕ → StochasticPolicy S A)
    (hgreedy : ∀ i p x, operator M γ c μ p (V i) x ≤ operator M γ c μ (π (i + 1)) (V i) x)
    (hV : ∀ i, V (i + 1) = operator M γ c μ (π (i + 1)) (V i)) :
    (∀ B, 0 ≤ B → (∀ x, optimalValue M γ hM hγ0 hγ1 x - V 0 x ≤ B) →
      ∀ i x, optimalValue M γ hM hγ0 hγ1 x - V i x ≤ rate M γ c μ πstar ^ i * B) ∧
    (∀ B, 0 ≤ B → (∀ x, V 0 x - optimalValue M γ hM hγ0 hγ1 x ≤ B) →
      ∀ i x, V i x - optimalValue M γ hM hγ0 hγ1 x ≤
        (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B) ∧
    (∀ B, (∀ x, |V 0 x - optimalValue M γ hM hγ0 hγ1 x| ≤ B) → ∀ i x,
      |V i x - optimalValue M γ hM hγ0 hγ1 x| ≤
        max (rate M γ c μ πstar ^ i) (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B ∧
      max (rate M γ c μ πstar ^ i) (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B ≤
        γ ^ i * B) ∧
    ∀ B B', 0 ≤ B → 0 ≤ B' → (∀ x, optimalValue M γ hM hγ0 hγ1 x - V 0 x ≤ B) →
      (∀ x, V 0 x - V 1 x ≤ B') → ∀ i x,
        optimalValue M γ hM hγ0 hγ1 x - stochValue M γ hM hγ0 hγ1 (π (i + 1)) x ≤
          rate M γ c μ πstar ^ (i + 1) * B +
            (∏ j ∈ range (i + 1), rate M γ c μ (π (j + 1))) /
              (1 - rate M γ c μ (π (i + 1))) * B' := by
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  have hfix : operator M γ c μ πstar Vs = Vs := by
    rw [← hstar]
    exact operator_stochValue hM hγ0 hγ1 hc μ πstar
  have hrate := rate_mem hM hγ0 hγ1 hc μ
  have hprod0 : ∀ i, 0 ≤ ∏ j ∈ range i, rate M γ c μ (π (j + 1)) := fun i =>
    Finset.prod_nonneg fun j _ => (hrate _).1
  -- the error below `V*`
  have hlow : ∀ B, 0 ≤ B → (∀ x, Vs x - V 0 x ≤ B) →
      ∀ i x, Vs x - V i x ≤ rate M γ c μ πstar ^ i * B := by
    intro B hB0 hB i
    induction i with
    | zero => simpa using hB
    | succ i ih =>
      intro x
      have h1 := hgreedy i πstar x
      have h2 := operator_sub_le hM hγ0 hγ1 hc μ πstar
        (mul_nonneg (pow_nonneg (hrate πstar).1 i) hB0) ih x
      rw [hfix] at h2
      rw [hV i, pow_succ]
      nlinarith
  -- the error above `V*`
  have hup : ∀ B, 0 ≤ B → (∀ x, V 0 x - Vs x ≤ B) →
      ∀ i x, V i x - Vs x ≤ (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B := by
    intro B hB0 hB i
    induction i with
    | zero => simpa using hB
    | succ i ih =>
      intro x
      have h1 := operator_optimalValue_le hM hγ0 hγ1 hc μ (π (i + 1)) x
      have h2 := operator_sub_le hM hγ0 hγ1 hc μ (π (i + 1))
        (mul_nonneg (hprod0 i) hB0) ih x
      rw [hV i, Finset.prod_range_succ]
      nlinarith
  refine ⟨hlow, hup, fun B hB i x => ?_, fun B B' hB0 hB'0 hB hB' i x => ?_⟩
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
    have h1 := hlow B hB0 (fun x => by have := hB x; rw [abs_le] at this; linarith) i x
    have h2 := hup B hB0 (fun x => (abs_le.1 (hB x)).2) i x
    have hm1 := mul_le_mul_of_nonneg_right
      (le_max_left (rate M γ c μ πstar ^ i) (∏ j ∈ range i, rate M γ c μ (π (j + 1)))) hB0
    have hm2 := mul_le_mul_of_nonneg_right
      (le_max_right (rate M γ c μ πstar ^ i) (∏ j ∈ range i, rate M γ c μ (π (j + 1)))) hB0
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, mul_le_mul_of_nonneg_right (max_le
      (pow_le_pow_left₀ (hrate πstar).1 (hrate πstar).2 i) ?_) hB0⟩
    calc ∏ j ∈ range i, rate M γ c μ (π (j + 1)) ≤ ∏ _j ∈ range i, γ :=
          Finset.prod_le_prod₀ (fun j _ => (hrate _).1) fun j _ => (hrate _).2
      _ = γ ^ i := by rw [Finset.prod_const, Finset.card_range]
  · -- the successive differences of the values
    have hdiff : ∀ i x, V i x - V (i + 1) x ≤ (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B' := by
      intro i
      induction i with
      | zero => simpa using hB'
      | succ i ih =>
        intro x
        have h1 := hgreedy (i + 1) (π (i + 1)) x
        have h2 := operator_sub_le hM hγ0 hγ1 hc μ (π (i + 1))
          (mul_nonneg (hprod0 i) hB'0) ih x
        rw [hV (i + 1), hV i, Finset.prod_range_succ]
        rw [hV i] at h1 h2
        nlinarith
    -- the policy `π (i + 1)` against its own value
    set η := rate M γ c μ (π (i + 1)) with hη
    set b := (∏ j ∈ range i, rate M γ c μ (π (j + 1))) * B' with hb
    have hb0 : 0 ≤ b := mul_nonneg (hprod0 i) hB'0
    have hη0 := (hrate (π (i + 1))).1
    have hη1 : η < 1 := (hrate (π (i + 1))).2.trans_lt hγ1
    set Vp := stochValue M γ hM hγ0 hγ1 (π (i + 1)) with hVp
    have hpfix : operator M γ c μ (π (i + 1)) Vp = Vp := operator_stochValue hM hγ0 hγ1 hc μ _
    have hD : ∀ y, V (i + 1) y - Vp y ≤ η * b / (1 - η) := by
      have : Nonempty S := ⟨x⟩
      obtain ⟨x0, hx0⟩ := Finite.exists_max fun y => V (i + 1) y - Vp y
      set Dm := max 0 (V (i + 1) x0 - Vp x0) with hDm
      have hDm0 : 0 ≤ Dm := le_max_left _ _
      have hbd : ∀ y, V i y - Vp y ≤ b + Dm := fun y => by
        have h1 := hdiff i y
        have h2 : V (i + 1) y - Vp y ≤ Dm := (hx0 y).trans (le_max_right _ _)
        linarith
      have hstep : ∀ y, V (i + 1) y - Vp y ≤ η * (b + Dm) := fun y => by
        have h := operator_sub_le hM hγ0 hγ1 hc μ (π (i + 1)) (add_nonneg hb0 hDm0) hbd y
        rw [hpfix, ← hV i] at h
        exact h
      have hDmle : Dm ≤ η * (b + Dm) :=
        max_le (mul_nonneg hη0 (add_nonneg hb0 hDm0)) (hstep x0)
      have hDmle' : Dm ≤ η * b / (1 - η) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      exact fun y => ((hx0 y).trans (le_max_right _ _)).trans hDmle'
    have h1 := hlow B hB0 hB (i + 1) x
    have h2 := hD x
    have heq : η * b / (1 - η) =
        (∏ j ∈ range (i + 1), rate M γ c μ (π (j + 1))) / (1 - η) * B' := by
      rw [hb, Finset.prod_range_succ, ← hη]
      field_simp
    linarith

end Cslib.Algorithms.Lean.MarkovDecision.MultiStep
