/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AspirationDynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import MathlibExt.Probability.StationaryDistributionContinuity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The aspiration-independent sigma rule

In the aspiration dynamics of B. Wu and L. Zhou on a regular network of degree `d - 1`, with
payoff entries `a k`, `b k`, aspirations `e i` and decision functions `g i : ℝ → (0, 1)`
differentiable at `0`, the average abundance `⟨x_A⟩` of strategy `A` in the stationary regime has
a derivative in the selection intensity `β` at `β = 0` of the form
`∑_{k < d} σ_k (a_k - b_{d-1-k})`, where the coefficients `σ_k` depend on the population size,
the network and the decision functions but on neither the payoff entries nor the aspirations.
Since `⟨x_A⟩ = 1/2` at `β = 0`, strategy `A` is more abundant than `B` for every small positive
selection intensity when this sum is positive.

## Main results

* `Domains.Biology.Ecology.AspirationDynamics.exists_sigma_rule`: for `N ≥ 1` individuals on a
  regular network of degree `d - 1`, `d ≥ 1`, and decision functions with values in `(0, 1)`
  differentiable at `0`, there are coefficients `σ_k` for which every family of stationary
  distributions has `d⟨x_A⟩/dβ = ∑_{k < d} σ_k (a_k - b_{d-1-k})` at `β = 0`; if the sum is
  positive, `⟨x_A⟩ > 1/2` for small positive `β`; and aspirations `e i` and a homogeneous level
  give the same derivative.

## Implementation notes

* The proof is derived here. At `β = 0` the stationary distribution `u` is uniform. The function
  `h(s) = ∑_{i : s_i = A} 1 / (2 g_i(0))` solves `h - P₀ h = #{i | s_i = A} / N - 1/2` for the
  transition matrix `P₀` at `β = 0`, so a stationary distribution `κ` at intensity `β` has
  `⟨x_A⟩ - 1/2 = κ · ((P_β - P₀) h)`. As `κ` tends to `u` when `β` tends to `0`
  (`MathlibExt.Probability.tendsto_stationary_of_unique`), the derivative at `β = 0` is
  `u · (P' h)`, where `P'` is the derivative of the transition matrix at `0`. In it the
  aspirations cancel, and relabelling `A ↔ B` turns the part in the `b_k` into the part in the
  `a_k`.
* `sigmaCoeff G g k` is the explicit coefficient: the uniform average over profiles `s` of the
  sum of `g_i'(0) / (2 N g_i(0))` over the individuals `i` that play `A` in `s` and have `k`
  neighbours playing `A` (`hasDerivAt_averageAbundance`).

## References

* B. Wu and L. Zhou, *Individualised aspiration dynamics: Calculation by proofs*, PLoS Comput.
  Biol. 14(9) (2018), e1006035, <https://doi.org/10.1371/journal.pcbi.1006035>, read in the
  PubMed Central full text (PMC6177198): the Models section (the assumptions on `g_i` and `β`),
  Lemma 1 and Eq. (2) (the expansion in `β`), Theorem 1 and Eqs. (3)–(9).
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace Domains.Biology.Ecology.AspirationDynamics

variable {N : ℕ}

/-! ### Switching and relabelling -/

theorem switchAt_switchAt (s : Fin N → Bool) (i : Fin N) : switchAt (switchAt s i) i = s := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [switchAt]
  · rw [switchAt, switchAt, Function.update_of_ne hj, Function.update_of_ne hj]

theorem eq_switchAt_iff {s t : Fin N → Bool} {i : Fin N} :
    t = switchAt s i ↔ s = switchAt t i :=
  ⟨fun h => by rw [h, switchAt_switchAt], fun h => by rw [h, switchAt_switchAt]⟩

-- The sum over profiles of a function of the strategy of `i` is unchanged when that strategy is
-- negated.
private theorem sum_apply_not (i : Fin N) (f : Bool → ℝ) :
    ∑ s : Fin N → Bool, f (!s i) = ∑ s : Fin N → Bool, f (s i) := by
  let e : Equiv.Perm (Fin N → Bool) :=
    Function.Involutive.toPerm (fun s => switchAt s i) fun s => switchAt_switchAt s i
  calc ∑ s : Fin N → Bool, f (!s i) = ∑ s : Fin N → Bool, f (e s i) :=
        sum_congr rfl fun s _ => by
          rw [show e s = switchAt s i from rfl, switchAt, Function.update_self]
    _ = ∑ s : Fin N → Bool, f (s i) := Equiv.sum_comp e (fun s => f (s i))

private theorem card_profiles : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

-- On a regular network of degree `d - 1`, at most `d - 1` neighbours play `A`.
private theorem card_neighbors_le (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree (d - 1)) (s : Fin N → Bool) (i : Fin N) :
    #{j ∈ G.neighborFinset i | s j} ≤ d - 1 := by
  rw [← hG.degree_eq i, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_filter_le _ _

-- On a regular network of degree `d - 1`, relabelling `A ↔ B` turns `k` neighbours playing `A`
-- into `d - 1 - k`.
private theorem card_neighbors_relabel (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree (d - 1)) (s : Fin N → Bool) (i : Fin N) :
    #{j ∈ G.neighborFinset i | relabel s j} = d - 1 - #{j ∈ G.neighborFinset i | s j} := by
  have h := card_filter_add_card_filter_not (s := G.neighborFinset i) (p := fun j => s j = true)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG.degree_eq i] at h
  simp only [relabel_apply, Bool.not_eq_true'] at h ⊢
  simp only [Bool.not_eq_true] at h
  omega

/-! ### The chain at selection intensity zero -/

section Zero

variable {π : (Fin N → Bool) → Fin N → ℝ} {e : Fin N → ℝ} {g : Fin N → ℝ → ℝ}

-- For `N ≥ 1`, the columns of the transition matrix at `β = 0` sum to one.
private theorem sum_transitionMatrix_zero (hN : 0 < N) (t : Fin N → Bool) :
    ∑ s, transitionMatrix π e g 0 s t = 1 := by
  simp only [transitionMatrix, Matrix.of_apply, zero_mul]
  rw [sum_comm]
  have hterm (i : Fin N) : ∑ s : Fin N → Bool, (N : ℝ)⁻¹ *
      ((if t = switchAt s i then g i 0 else 0) + if t = s then 1 - g i 0 else 0) =
      (N : ℝ)⁻¹ := by
    simp only [eq_switchAt_iff (s := _) (t := t), ← mul_sum, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true, sum_ite_eq, add_sub_cancel, mul_one]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The uniform weights `2⁻ᴺ`.
private noncomputable def uniform (N : ℕ) : (Fin N → Bool) → ℝ := fun _ => (2 ^ N : ℝ)⁻¹

private theorem sum_uniform : ∑ s, uniform N s = 1 := by
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul, card_profiles]
  field_simp

private theorem uniform_vecMul (hN : 0 < N) :
    uniform N ᵥ* transitionMatrix π e g 0 = uniform N := by
  funext t
  simp only [vecMul, dotProduct, uniform, ← mul_sum, sum_transitionMatrix_zero hN, mul_one]

/-! ### The Poisson equation -/

-- `h(s) = ∑_{i : s_i = A} 1 / (2 g_i(0))`.
private noncomputable def poissonFn (g : Fin N → ℝ → ℝ) (s : Fin N → Bool) : ℝ :=
  ∑ j, if s j then (2 * g j 0)⁻¹ else 0

private theorem poissonFn_switchAt (g : Fin N → ℝ → ℝ) (s : Fin N → Bool) (i : Fin N) :
    poissonFn g (switchAt s i) - poissonFn g s =
      if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹ := by
  simp only [poissonFn, ← sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [switchAt, Function.update_self]
    cases s i <;> simp
  · intro j _ hj
    rw [switchAt, Function.update_of_ne hj, sub_self]
  · simp

-- For `N ≥ 1` and `g_i(0) ≠ 0` for every `i`, `h - P₀ h = #{i | s_i = A} / N - 1/2`.
private theorem poissonFn_sub_mulVec (hN : 0 < N) (hg0 : ∀ i, g i 0 ≠ 0) (s : Fin N → Bool) :
    poissonFn g s - (transitionMatrix π e g 0 *ᵥ poissonFn g) s = (#{i | s i} : ℝ) / N - 1 / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hrow : (transitionMatrix π e g 0 *ᵥ poissonFn g) s =
      ∑ i, (N : ℝ)⁻¹ * (g i 0 * poissonFn g (switchAt s i) + (1 - g i 0) * poissonFn g s) := by
    simp only [mulVec, dotProduct, transitionMatrix, Matrix.of_apply, zero_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
  have hself : ∑ i : Fin N, (N : ℝ)⁻¹ * poissonFn g s = poissonFn g s := by
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN',
      one_mul]
  have hterm (i : Fin N) : (N : ℝ)⁻¹ * poissonFn g s -
      (N : ℝ)⁻¹ * (g i 0 * poissonFn g (switchAt s i) + (1 - g i 0) * poissonFn g s) =
      (N : ℝ)⁻¹ * ((if s i then 1 else 0) - 1 / 2) := by
    have h := poissonFn_switchAt g s i
    have hsw : poissonFn g (switchAt s i) =
        poissonFn g s + if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹ := by linarith
    rw [hsw]
    have hgi := hg0 i
    cases s i
    · simp only [Bool.false_eq_true, ite_false]
      field_simp
      ring
    · simp only [ite_true]
      field_simp
      ring
  calc poissonFn g s - (transitionMatrix π e g 0 *ᵥ poissonFn g) s
      = ∑ i, ((N : ℝ)⁻¹ * poissonFn g s -
          (N : ℝ)⁻¹ * (g i 0 * poissonFn g (switchAt s i) + (1 - g i 0) * poissonFn g s)) := by
        rw [hrow, sum_sub_distrib, hself]
    _ = ∑ i, (N : ℝ)⁻¹ * ((if s i then 1 else 0) - 1 / 2) := sum_congr rfl fun i _ => hterm i
    _ = (#{i | s i} : ℝ) / N - 1 / 2 := by
        rw [← mul_sum, sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp

end Zero

/-! ### The abundance through the Poisson solution -/

-- For `N ≥ 1`, `g_i(0) ≠ 0` for every `i`, and a vector `κ` with `∑_s κ s = 1` and
-- `κ ᵥ* P_β = κ`: `⟨x_A⟩ - 1/2 = κ · ((P_β - P₀) h)`.
private theorem averageAbundance_sub_half {π : (Fin N → Bool) → Fin N → ℝ} {e : Fin N → ℝ}
    {g : Fin N → ℝ → ℝ} (hN : 0 < N) (hg0 : ∀ i, g i 0 ≠ 0) {β : ℝ} {κ : (Fin N → Bool) → ℝ}
    (hκ1 : ∑ s, κ s = 1) (hκP : κ ᵥ* transitionMatrix π e g β = κ) :
    averageAbundance κ - 1 / 2 =
      κ ⬝ᵥ ((transitionMatrix π e g β - transitionMatrix π e g 0) *ᵥ poissonFn g) := by
  have h1 : averageAbundance κ - 1 / 2 = ∑ s, κ s * ((#{i | s i} : ℝ) / N - 1 / 2) := by
    simp only [averageAbundance, mul_sub, sum_sub_distrib, ← sum_mul, hκ1, one_mul]
  rw [h1, sub_mulVec, dotProduct_sub, dotProduct_mulVec, hκP, ← dotProduct_sub]
  simp only [dotProduct, Pi.sub_apply, poissonFn_sub_mulVec hN hg0]

/-! ### The derivative of the transition matrix -/

-- `P'(s, t) = ∑_i N⁻¹ g_i'(0) (e_i - π_i(s)) ([t = switchAt s i] - [t = s])`, the derivative of the
-- transition matrix at `β = 0` when every `g_i` is differentiable at `0`.
private noncomputable def derivMatrix (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  Matrix.of fun s t => ∑ i, (N : ℝ)⁻¹ *
    ((if t = switchAt s i then deriv (g i) 0 * (e i - π s i) else 0) +
      if t = s then -(deriv (g i) 0 * (e i - π s i)) else 0)

private theorem hasDerivAt_transitionMatrix_apply {π : (Fin N → Bool) → Fin N → ℝ}
    {e : Fin N → ℝ} {g : Fin N → ℝ → ℝ} (hdiff : ∀ i, DifferentiableAt ℝ (g i) 0)
    (s t : Fin N → Bool) :
    HasDerivAt (fun β => transitionMatrix π e g β s t) (derivMatrix π e g s t) 0 := by
  simp only [transitionMatrix, derivMatrix, Matrix.of_apply]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have hcomp : HasDerivAt (fun β => g i (β * (e i - π s i))) (deriv (g i) 0 * (e i - π s i)) 0 := by
    have hin : HasDerivAt (fun β : ℝ => β * (e i - π s i)) (e i - π s i) 0 :=
      hasDerivAt_mul_const _
    have hout : HasDerivAt (g i) (deriv (g i) 0) (0 * (e i - π s i)) := by
      rw [zero_mul]
      exact (hdiff i).hasDerivAt
    exact hout.comp 0 hin
  refine HasDerivAt.add ?_ ?_
  · by_cases h : t = switchAt s i
    · simp only [h, ite_true]
      exact hcomp
    · simp only [h, ite_false]
      exact hasDerivAt_const _ _
  · by_cases h : t = s
    · simp only [h, ite_true]
      exact (hasDerivAt_const _ _).sub hcomp |>.congr_deriv (by ring)
    · simp only [h, ite_false]
      exact hasDerivAt_const _ _

/-! ### The coefficients -/

-- `σ_k`: the uniform average over profiles `s` of `∑ g_i'(0) / (2 N g_i(0))` over the individuals
-- `i` that play `A` in `s` and have `k` neighbours playing `A`.
noncomputable def sigmaCoeff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (g : Fin N → ℝ → ℝ)
    (k : ℕ) : ℝ :=
  ∑ s : Fin N → Bool, ∑ i, if s i ∧ #{j ∈ G.neighborFinset i | s j} = k then
    deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N else 0

-- `(P' h)(s) = ∑_i N⁻¹ g_i'(0) (e_i - π_i(s)) (h(switch s i) - h(s))`.
private theorem derivMatrix_mulVec_poissonFn (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (s : Fin N → Bool) :
    (derivMatrix π e g *ᵥ poissonFn g) s =
      ∑ i, (N : ℝ)⁻¹ * (deriv (g i) 0 * (e i - π s i)) *
        (if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹) := by
  simp only [mulVec, dotProduct, derivMatrix, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hsw := poissonFn_switchAt g s i
  simp only [mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  rw [show poissonFn g (switchAt s i) =
    poissonFn g s + (if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹) by linarith]
  split_ifs <;> ring

-- The sum over profiles of `-x` where `i` plays `A` and `x` where it plays `B` is zero.
private theorem sum_ite_neg_self (i : Fin N) (x : ℝ) :
    ∑ s : Fin N → Bool, (if s i then -x else x) = 0 := by
  have h := sum_apply_not i (fun y => if y then -x else x)
  have hneg : ∑ s : Fin N → Bool, (if !s i then -x else x) =
      -∑ s : Fin N → Bool, (if s i then -x else x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    cases s i <;> simp
  linarith

-- `u · (P' h) = ∑_s ∑_i ± W_i π_i(s)`, with `+` if `s_i = A` and `-` otherwise, where
-- `W_i = g_i'(0) / (2 N g_i(0)) / 2ᴺ`: the aspirations drop out.
private theorem uniform_dotProduct_derivMatrix_eq (π : (Fin N → Bool) → Fin N → ℝ)
    (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ) :
    uniform N ⬝ᵥ (derivMatrix π e g *ᵥ poissonFn g) =
      ∑ s : Fin N → Bool, ∑ i, (if s i then deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * π s i
        else -(deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * π s i)) := by
  have hterm (s : Fin N → Bool) (i : Fin N) :
      (2 ^ N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * (deriv (g i) 0 * (e i - π s i)) *
        (if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹)) =
      (2 ^ N : ℝ)⁻¹ * (N : ℝ)⁻¹ * deriv (g i) 0 * e i *
          (if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹) +
        (if s i then deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * π s i
          else -(deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * π s i)) := by
    cases s i
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  have he : ∑ s : Fin N → Bool, ∑ i, (2 ^ N : ℝ)⁻¹ * (N : ℝ)⁻¹ * deriv (g i) 0 * e i *
      (if s i then -(2 * g i 0)⁻¹ else (2 * g i 0)⁻¹) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, sum_ite_neg_self, mul_zero]
  simp only [dotProduct, uniform, derivMatrix_mulVec_poissonFn, mul_sum, hterm, sum_add_distrib,
    he, zero_add]

-- On a network regular of degree `d - 1`, `d ≥ 1`, the `A`-part
-- `∑_s ∑_{i : s_i = A} W_i c(k_i(s))` of a payoff sequence `c` equals `∑_{k < d} σ_k c_k`, where
-- `W_i = g_i'(0) / (2 N g_i(0)) / 2ᴺ` and `k_i(s)` is the number of neighbours of `i` playing `A`.
private theorem sum_sum_ite_eq_sigmaCoeff (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hG : G.IsRegularOfDegree (d - 1)) (g : Fin N → ℝ → ℝ) (c : ℕ → ℝ) :
    ∑ s : Fin N → Bool, ∑ i, (if s i then
        deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * c #{j ∈ G.neighborFinset i | s j} else 0) =
      ∑ k ∈ range d, sigmaCoeff G g k * c k := by
  symm
  simp only [sigmaCoeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hk : #{j ∈ G.neighborFinset i | s j} ∈ range d := by
    have := card_neighbors_le G hG s i
    rw [mem_range]
    omega
  by_cases hs : s i
  · simp only [hs, true_and, ite_true, ite_mul, zero_mul, sum_ite_eq, hk]
  · simp only [hs, Bool.false_eq_true, false_and, ite_false, zero_mul, sum_const_zero]

-- On a network regular of degree `d - 1`, `d ≥ 1`: `u · (P' h) = ∑_{k < d} σ_k (a_k - b_{d-1-k})`.
private theorem uniform_dotProduct_derivMatrix (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hG : G.IsRegularOfDegree (d - 1)) (a b : ℕ → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) :
    uniform N ⬝ᵥ (derivMatrix (payoff G a b) e g *ᵥ poissonFn g) =
      ∑ k ∈ range d, sigmaCoeff G g k * (a k - b (d - 1 - k)) := by
  -- The `B`-part, through the relabelling `A ↔ B`.
  have hB : ∑ s : Fin N → Bool, ∑ i, (if s i then 0 else
      deriv (g i) 0 / (2 * N * g i 0) / 2 ^ N * b #{j ∈ G.neighborFinset i | s j}) =
      ∑ k ∈ range d, sigmaCoeff G g k * b (d - 1 - k) := by
    rw [← sum_sum_ite_eq_sigmaCoeff G hd hG g (fun k => b (d - 1 - k)),
      ← Equiv.sum_comp relabel]
    refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
    rw [card_neighbors_relabel G hG s i, relabel_apply]
    cases s i <;> simp
  have hsplit : ∑ k ∈ range d, sigmaCoeff G g k * (a k - b (d - 1 - k)) =
      ∑ k ∈ range d, sigmaCoeff G g k * a k -
        ∑ k ∈ range d, sigmaCoeff G g k * b (d - 1 - k) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [uniform_dotProduct_derivMatrix_eq, hsplit, ← sum_sum_ite_eq_sigmaCoeff G hd hG g a, ← hB,
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [payoff]
  cases s i <;> simp

/-! ### The derivative of the average abundance -/

-- For `N ≥ 1` individuals on a regular network of degree `d - 1`, `d ≥ 1`, and decision functions
-- with values in `(0, 1)` differentiable at `0`, every family of stationary distributions has
-- `d⟨x_A⟩/dβ = ∑_{k < d} σ_k (a_k - b_{d-1-k})` at `β = 0`, with `σ = sigmaCoeff G g`.
theorem hasDerivAt_averageAbundance (hN : 0 < N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hG : G.IsRegularOfDegree (d - 1)) (a b : ℕ → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1)
    (hdiff : ∀ i, DifferentiableAt ℝ (g i) 0) {κ : ℝ → (Fin N → Bool) → ℝ}
    (hκ : ∀ β, (∀ s, 0 ≤ κ β s) ∧ ∑ s, κ β s = 1 ∧
      κ β ᵥ* transitionMatrix (payoff G a b) e g β = κ β) :
    HasDerivAt (fun β => averageAbundance (κ β))
      (∑ k ∈ range d, sigmaCoeff G g k * (a k - b (d - 1 - k))) 0 := by
  have hg0 : ∀ i, g i 0 ≠ 0 := fun i => (hg i 0).1.ne'
  set P := fun β => transitionMatrix (payoff G a b) e g β with hP
  -- The stationary distribution at `β = 0` is unique, and it is uniform.
  have huniq := (averageAbundance_eq_half hN G hG a b e g hg 0).2.2.2.2.1
  have hu : uniform N = κ 0 :=
    huniq.unique ⟨fun _ => inv_nonneg.2 (pow_nonneg zero_le_two _), sum_uniform,
      uniform_vecMul hN⟩ (hκ 0)
  have huniq' : ∀ v : (Fin N → Bool) → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P 0 = v →
      v = κ 0 := fun v hv0 hv1 hvP => huniq.unique ⟨hv0, hv1, hvP⟩ (hκ 0)
  -- The stationary distribution tends to the uniform one.
  have hlim : Tendsto κ (𝓝 0) (𝓝 (uniform N)) := by
    rw [hu]
    exact MathlibExt.Probability.tendsto_stationary_of_unique
      (fun s t => (hasDerivAt_transitionMatrix_apply hdiff s t).continuousAt)
      (fun β => (hκ β).1) (fun β => (hκ β).2.1) (fun β => (hκ β).2.2) huniq'
  rw [← uniform_dotProduct_derivMatrix G hd hG a b e g, hasDerivAt_iff_tendsto_slope]
  have hslope (β : ℝ) : slope (fun β => averageAbundance (κ β)) 0 β =
      ∑ s, κ β s * ∑ t, slope (fun β => P β s t) 0 β * poissonFn g t := by
    have hβ := averageAbundance_sub_half (π := payoff G a b) (e := e) hN hg0 (hκ β).2.1
      (hκ β).2.2
    have h0 := averageAbundance_sub_half (π := payoff G a b) (e := e) hN hg0 (hκ 0).2.1
      (hκ 0).2.2
    rw [sub_self, zero_mulVec, dotProduct_zero] at h0
    simp only [slope_def_field, sub_zero]
    rw [show averageAbundance (κ β) - averageAbundance (κ 0) =
      κ β ⬝ᵥ ((P β - P 0) *ᵥ poissonFn g) by linarith]
    simp only [dotProduct, mulVec, Matrix.sub_apply, sum_div, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    ring
  refine Tendsto.congr (fun β => (hslope β).symm) ?_
  simp only [dotProduct, mulVec]
  refine tendsto_finsetSum _ fun s _ => ?_
  refine (((continuous_apply s).tendsto _).comp (hlim.mono_left nhdsWithin_le_nhds)).mul ?_
  refine tendsto_finsetSum _ fun t _ => ?_
  exact (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_transitionMatrix_apply hdiff s t)).mul_const _

/-- **Sigma rule of aspiration dynamics, independent of the aspirations.** Let `N ≥ 1`
individuals sit on a regular network `G` of degree `d - 1`, with `d ≥ 1`, and let the decision
functions `g i : ℝ → (0, 1)` be differentiable at `0`. There are coefficients `σ k` (`k < d`),
chosen before the payoff entries and the aspirations, with the following properties. For all
payoff entries `a k`, `b k` and aspirations `e i`, write `P_β` for the transition matrix
`transitionMatrix (payoff G a b) e g β` of the aspiration dynamics at selection intensity `β`,
and let `κ β` be a stationary distribution of `P_β` (`κ β ≥ 0`, `∑_s κ β s = 1`,
`κ β ᵥ* P_β = κ β`) for every real `β`. Then:

* `β ↦ ⟨x_A⟩(κ β) = averageAbundance (κ β)` has the derivative
  `∑_{k < d} σ_k (a_k - b_{d-1-k})` at `β = 0`;
* if `∑_{k < d} σ_k (a_k - b_{d-1-k}) > 0`, there is `β₀ > 0` with `⟨x_A⟩(κ β) > 1/2` for
  every `β` with `0 < β < β₀`;
* for aspirations `e i` and a homogeneous aspiration level `c`, and stationary distributions as
  above for each, the two derivatives of `β ↦ ⟨x_A⟩` at `β = 0` are equal.

Wu and Zhou assume that each `g_i` is differentiable on `ℝ` with `g_i' > 0` and `0 < g_i < 1`,
take `β ≥ 0`, and state the existence of `σ_k` that depend on neither the payoff entries nor the
aspirations and for which `∑_{k=0}^{d-1} σ_k (a_k - b_{d-1-k}) > 0` makes `A` more abundant than
`B` in the limit of weak selection.

Source: B. Wu and L. Zhou, *Individualised aspiration dynamics: Calculation by proofs*, PLoS
Comput. Biol. 14(9) (2018), e1006035, read in the PubMed Central full text (PMC6177198):
Theorem 1, with Lemma 1 and Eq. (2); the assumptions on `g_i` and `β` are in the Models
section. -/
theorem exists_sigma_rule (hN : 0 < N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hG : G.IsRegularOfDegree (d - 1)) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (hdiff : ∀ i, DifferentiableAt ℝ (g i) 0) :
    ∃ σ : ℕ → ℝ,
      (∀ (a b : ℕ → ℝ) (e : Fin N → ℝ) (κ : ℝ → (Fin N → Bool) → ℝ),
        (∀ β, (∀ s, 0 ≤ κ β s) ∧ ∑ s, κ β s = 1 ∧
          κ β ᵥ* transitionMatrix (payoff G a b) e g β = κ β) →
        HasDerivAt (fun β => averageAbundance (κ β))
            (∑ k ∈ range d, σ k * (a k - b (d - 1 - k))) 0 ∧
          (0 < ∑ k ∈ range d, σ k * (a k - b (d - 1 - k)) →
            ∃ β₀ > 0, ∀ β, 0 < β → β < β₀ → 1 / 2 < averageAbundance (κ β))) ∧
      ∀ (a b : ℕ → ℝ) (e : Fin N → ℝ) (c : ℝ) (κ κ' : ℝ → (Fin N → Bool) → ℝ),
        (∀ β, (∀ s, 0 ≤ κ β s) ∧ ∑ s, κ β s = 1 ∧
          κ β ᵥ* transitionMatrix (payoff G a b) e g β = κ β) →
        (∀ β, (∀ s, 0 ≤ κ' β s) ∧ ∑ s, κ' β s = 1 ∧
          κ' β ᵥ* transitionMatrix (payoff G a b) (fun _ => c) g β = κ' β) →
        deriv (fun β => averageAbundance (κ β)) 0 =
          deriv (fun β => averageAbundance (κ' β)) 0 := by
  refine ⟨sigmaCoeff G g, fun a b e κ hκ => ⟨?_, fun hpos => ?_⟩,
    fun a b e c κ κ' hκ hκ' => ?_⟩
  · exact hasDerivAt_averageAbundance hN G hd hG a b e g hg hdiff hκ
  · have hhalf : averageAbundance (κ 0) = 1 / 2 :=
      ((averageAbundance_eq_half hN G hG a b e g hg 0).2.2.2.2.2 (κ 0) (hκ 0).1 (hκ 0).2.1
        (hκ 0).2.2).1 rfl
    rw [← hhalf]
    obtain ⟨β₀, hβ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos
        (hasDerivAt_averageAbundance hN G hd hG a b e g hg hdiff hκ) hpos).1
    exact ⟨β₀, hβ₀, fun β h0 h1 => hsub ⟨h0, h1⟩⟩
  · rw [(hasDerivAt_averageAbundance hN G hd hG a b e g hg hdiff hκ).deriv,
      (hasDerivAt_averageAbundance hN G hd hG a b _ g hg hdiff hκ').deriv]

end Domains.Biology.Ecology.AspirationDynamics
