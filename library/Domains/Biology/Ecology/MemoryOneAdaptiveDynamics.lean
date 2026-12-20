/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MemoryNAdaptiveDynamics
public import Domains.Biology.Ecology.MemoryOneQuadraticRatio
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness

/-!
# Adaptive dynamics of memory-one strategies: counting strategies and time reversal

In a repeated game with stage payoffs `R, S, T, P` after the outcomes `CC, CD, DC, DD` (own move
first), a memory-one strategy is a vector `p = (p_CC, p_CD, p_DC, p_DD)` (`p 0, …, p 3`) of
cooperation probabilities after each outcome, and the long-run payoff of `p` against `p'` is
`longRunPayoff R S T P p p'`. Adaptive dynamics moves a homogeneous population up the selection
gradient: `adaptiveDynamics R S T P p` has component `k` the fitness gradient (`fitnessGradient`)
of the invasion fitness of mutants that differ from the resident `p` only in coordinate `k`.

LaPorte, Hilbe and Nowak show that the counting strategies `𝒞 = {p ∈ [0, 1]⁴ | p_CD = p_DC}`
(`countingSet`) form an invariant set of this dynamics, in every repeated `2 × 2` game, that in
the donation game `(R, S, T, P) = (b - c, -c, b, 0)` the difference `d = p_CD - p_DC` obeys an
explicit equation from which `𝒞` is not a local attractor, that the analogous conditions are
invariant for memory-n strategies, and that with equal gains from switching, `R + P = S + T`,
solutions come in pairs related by time reversal and the reflection
`p ↦ p̃ = (1 - p_DD, 1 - p_DC, 1 - p_CD, 1 - p_CC)` (`dualStrategy`). The theorem
`memoryOne_adaptiveDynamics_counting_timeReversal` states the planned page's statement, and the
declarations after it state the rest, in the forms given below.

## Main definitions

* `adaptiveDynamics R S T P p`: the adaptive dynamics vector field of memory-one strategies.

## Main results

* `memoryOne_adaptiveDynamics_counting_timeReversal`, for `b > c > 0`, the page's statement:
  (1) in every symmetric repeated `2 × 2` game, every solution in `(0, 1)⁴` on an interval that
  starts in `𝒞` at time `0` stays in `𝒞`; (2)–(4) in the donation game `(b - c, -c, b, 0)`, the
  equation for `d`, the decrease of `|d|` off `𝒞` exactly where `p_CC + p_DD > p_CD + p_DC`, and
  that `𝒞` is not a local attractor; (5) for memory-n strategies in every game, the invariance of
  `p_(C s; D s) = p_(D s; C s)`; (6)–(9) in the donation game, the time-reversal duality, the
  reflection `p ↦ p̃`, critical points and limit sets.
* `memoryOne_markovMatrix_stationary`: for interior strategies the outcome chain has exactly one
  stationary distribution, which gives the long-run payoff.
* Our derivations: `memoryOne_markovMatrix_isPrimitive` and
  `memoryOne_counting_distance_increases`.
* Our extensions of results the source states in a narrower form, which their docstrings cite:
  `memoryOne_counting_invariant_any_time`, `memoryOne_counting_not_attracting`,
  `memoryOne_criticalPoint_dual_equalGains`, `memoryOne_rescaledField_timeReversal`,
  `memoryOne_dualStrategy_reflection` and `memoryOne_dual_clusterPoints`.
* `memoryOne_timeReversal_equalGains`: the time-reversal duality in every game with
  `R + P = S + T`.

## Implementation notes

In the interior `(0, 1)⁴` (`IsInterior`) the outcome chain is primitive, so the long-run payoff is
the ratio of Glynatsi and Knight's quadratic forms (`MemoryOneQuadraticRatio`), whose denominator
does not vanish there (`payoffDenominator_ne_zero`). Differentiating the ratio gives the vector
field as an explicit rational function (`adaptiveDynamics_eq_div`) with denominator
`((1 - p_CD + p_DC) r(p))²`, `r` the polynomial of the source's Eq. (16) (`denominatorFactor`,
`payoffDenominator_self`). Polynomial identities then give `ṗ_CD - ṗ_DC = K(p) d` in every game
(`adaptiveDynamics_one_sub_two`), the source's Eq. (17) for the donation game
(`commonDenominator_mul_adaptiveDynamics`) and the reversed vector field at `p̃`
(`adaptiveDynamics_dual`, and `rescaledField_dual` for the rescaled field on all of `ℝ⁴`). The
invariance follows from the uniqueness of solutions of `d' = K d`
(`MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul`). The equalizers
`(1/2 + c/(b+c) + (b - c) η, 1/2 + b η, 1/2 - c η, 1/2 - c/(b+c))` are rest points, off `𝒞` for
`η ≠ 0`, which shows that `𝒞` is not attracting (`exists_solution_infDist_pos`). The memory-n
invariance is `MemoryNAdaptiveDynamics.apply_historyCD_eq_apply_historyDC`. The interior and the
selection gradient are `MemoryNAdaptiveDynamics.IsInterior` and
`MemoryNAdaptiveDynamics.selectionGradient`, shared with the memory-n model, of which the
memory-one model is the case of one round of memory: in the interior the long-run payoffs and the
adaptive dynamics agree (`longRunPayoff_comp_apply_zero`, `adaptiveDynamics_comp_apply_zero`).

## References

* P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
  repeated donation game", PLoS Computational Biology 19 (2023), e1010987: Eqs. (4)–(8), and in
  Methods Eqs. (15)–(22) and Propositions 1, 2, 6 and 7.
  https://doi.org/10.1371/journal.pcbi.1010987
* N. E. Glynatsi and V. A. Knight, "Using a theory of mind to find best responses to memory-one
  strategies", Scientific Reports 10 (2020), 17287, Theorem 1.
-/

@[expose] public section

namespace Domains.Biology.Ecology.MemoryOneAdaptiveDynamics

open Filter Matrix Set Topology
open scoped Pointwise
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
open Domains.Biology.Ecology.MemoryOneQuadraticRatio
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics
  (IsInterior isInterior_update selectionGradient selectionGradient_apply)
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-! ### The model -/

/-- **Adaptive dynamics of memory-one strategies.** For stage payoffs `R, S, T, P` and a vector
`p = (p_CC, p_CD, p_DC, p_DD)` (`p 0, …, p 3`), the adaptive dynamics vector field has component
`k` equal to the local fitness gradient (`fitnessGradient`) at `x = p_k` of the invasion fitness
`s(x, y) = A(p[k ↦ y], p[k ↦ x]) - A(p[k ↦ x], p[k ↦ x])`, where `A = longRunPayoff R S T P` and
`p[k ↦ y]` is `p` with the coordinate `k` replaced by `y`. The derivative in `fitnessGradient` is
`deriv`, which is `0` where the derivative does not exist, and `A` follows the conventions of
`longRunPayoff`.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (6);
writing each component as the fitness gradient of a one-coordinate invasion fitness is this
definition's. -/
noncomputable def adaptiveDynamics (R S T P : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  selectionGradient (longRunPayoff R S T P) p

/- An interior memory-one strategy is a memory-one strategy. -/
theorem isStrategy_of_isInterior {p : Fin 4 → ℝ} (hp : IsInterior p) : IsStrategy p :=
  fun i => Ioo_subset_Icc_self (hp i)

/-! ### Uniqueness of the stationary distribution in the interior -/

/- For interior strategies every entry of `M(p, q)` is positive. -/
theorem markovMatrix_pos {p q : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    (i j : Fin 4) : 0 < markovMatrix p q i j := by
  have hy : ∀ i, ![q 0, q 2, q 1, q 3] i ∈ Ioo (0 : ℝ) 1 := fun i => by
    fin_cases i <;> simpa using hq _
  rw [markovMatrix_apply]
  apply mul_pos
  · split
    · exact (hp i).1
    · exact sub_pos.mpr (hp i).2
  · split
    · exact (hy i).1
    · exact sub_pos.mpr (hy i).2

/- For interior strategies `M(p, q)` is primitive. -/
theorem markovMatrix_isPrimitive {p q : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    (markovMatrix p q).IsPrimitive :=
  ⟨fun i j => (markovMatrix_pos hp hq i j).le, 1, one_pos, fun i j => by
    simpa using markovMatrix_pos hp hq i j⟩

/- For interior strategies `M(p, q)` has exactly one stationary distribution. -/
theorem existsUnique_isStationary {p q : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    ∃! v, IsStationary (markovMatrix p q) v := by
  refine ⟨stationaryVector p q,
    isStationary_stationaryVector (isStrategy_of_isInterior hp) (isStrategy_of_isInterior hq),
    fun w hw => ?_⟩
  have hv := isStationary_stationaryVector (isStrategy_of_isInterior hp)
    (isStrategy_of_isInterior hq)
  exact (stationary_unique (markovMatrix_mem_rowStochastic_of_mem_Icc
    (isStrategy_of_isInterior hp) (isStrategy_of_isInterior hq))
    (markovMatrix_isPrimitive hp hq) hv.2.1 hv.2.2 hv.1 hw.2.2 hw.1).symm

/- For interior strategies the payoff denominator is nonzero. -/
theorem payoffDenominator_ne_zero {p q : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    payoffDenominator q p ≠ 0 :=
  (payoffDenominator_ne_zero_iff (isStrategy_of_isInterior hp)
    (isStrategy_of_isInterior hq)).2 (existsUnique_isStationary hp hq)

/-! ### The explicit vector field -/

-- The numerator `∂ₖN · D - N · ∂ₖD` of the component `k` of the adaptive dynamics at `q`, for
-- the numerator `N = payoffNumerator R S T P q` and denominator `D = payoffDenominator q` of the
-- long-run payoff against `q`, with `∂ₖ` the partial derivative in coordinate `k` of the
-- focal strategy, taken at the focal strategy `q`.
noncomputable def gradientNumerator (R S T P : ℝ) (q : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ((numeratorQ R S T P q *ᵥ q) k + numeratorC R S T P q k) * payoffDenominator q q -
    payoffNumerator R S T P q q * ((denominatorQ q *ᵥ q) k + denominatorC q k)

/- Hypotheses: `A` is symmetric. Along the coordinate line `y ↦ p[k ↦ y]`, the quadratic form
`½ p A pᵀ + b · p + c` has derivative `(A p)_k + b_k` at `y = p_k`. -/
private theorem hasDerivAt_quadraticForm_update {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm)
    (b : Fin 4 → ℝ) (c : ℝ) (p : Fin 4 → ℝ) (k : Fin 4) :
    HasDerivAt (fun y => quadraticForm A b c (Function.update p k y)) ((A *ᵥ p) k + b k)
      (p k) := by
  have hu : ∀ i, HasDerivAt (fun y => Function.update p k y i) (if i = k then 1 else 0) (p k) := by
    intro i
    rcases eq_or_ne i k with rfl | h
    · simpa using hasDerivAt_id' (p i)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (p k) (p i)
  have hq : HasDerivAt (fun y => quadraticForm A b c (Function.update p k y))
      (1 / 2 * ∑ i, ((if i = k then 1 else 0) * ∑ j, A i j * Function.update p k (p k) j +
        Function.update p k (p k) i * ∑ j, A i j * (if j = k then 1 else 0)) +
        ∑ i, b i * (if i = k then 1 else 0)) (p k) := by
    unfold quadraticForm
    simp only [dotProduct, mulVec]
    exact (((HasDerivAt.fun_sum fun i _ => (hu i).mul
      (HasDerivAt.fun_sum fun j _ => (hu j).const_mul (A i j))).const_mul (1 / 2)).add
      (HasDerivAt.fun_sum fun i _ => (hu i).const_mul (b i))).add_const c
  convert hq using 1
  simp only [Function.update_eq_self, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mulVec, dotProduct]
  have : ∑ i, p i * A i k = ∑ j, A k j * p j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.apply, mul_comm]
  rw [Finset.sum_add_distrib, this, Finset.sum_ite_eq' Finset.univ k (fun i => ∑ j, A i j * p j)]
  simp only [Finset.mem_univ, ite_true]
  ring

/- In the interior the adaptive dynamics is the ratio `∂ₖN · D - N · ∂ₖD` over `D²`. -/
theorem adaptiveDynamics_eq_div {R S T P : ℝ} {q : Fin 4 → ℝ} (hq : IsInterior q) (k : Fin 4) :
    adaptiveDynamics R S T P q k = gradientNumerator R S T P q k / payoffDenominator q q ^ 2 := by
  set u := Function.update q k
  have hN : HasDerivAt (fun y => payoffNumerator R S T P q (u y))
      ((numeratorQ R S T P q *ᵥ q) k + numeratorC R S T P q k) (q k) :=
    hasDerivAt_quadraticForm_update
      (IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl) _ _ q k
  have hD : HasDerivAt (fun y => payoffDenominator q (u y))
      ((denominatorQ q *ᵥ q) k + denominatorC q k) (q k) :=
    hasDerivAt_quadraticForm_update
      (IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl) _ _ q k
  have huq : u (q k) = q := Function.update_eq_self k q
  have hD0 : payoffDenominator q (u (q k)) ≠ 0 := by
    rw [huq]
    exact payoffDenominator_ne_zero hq hq
  have hratio := hN.fun_div hD hD0
  have hint : ∀ y ∈ Ioo (0 : ℝ) 1, IsInterior (u y) := fun y hy => isInterior_update hq k hy
  have hev : (fun y => longRunPayoff R S T P (u y) q) =ᶠ[𝓝 (q k)]
      fun y => payoffNumerator R S T P q (u y) / payoffDenominator q (u y) := by
    filter_upwards [Ioo_mem_nhds (hq k).1 (hq k).2] with y hy
    exact longRunPayoff_eq_div (isStrategy_of_isInterior (hint y hy))
      (isStrategy_of_isInterior hq) (payoffDenominator_ne_zero (hint y hy) hq)
  rw [adaptiveDynamics, selectionGradient_apply, hev.deriv_eq, hratio.deriv, huq,
    gradientNumerator]

/-! ### Polynomial identities -/

-- The factor `r(x, y, z, w)` of Eq. (16), at `p = (x, y, z, w)`.
def denominatorFactor (p : Fin 4 → ℝ) : ℝ :=
  p 3 ^ 2 * (-1 + 2 * p 0 - p 1 - p 2) + p 3 * (2 - 2 * p 0 ^ 2 + 2 * p 1 * p 2) +
    (-1 + p 0) * (-1 + p 1 + p 2 - 2 * p 1 * p 2 + p 0 * (-1 + p 1 + p 2))

/- On the diagonal the payoff denominator factors as `(1 - p_CD + p_DC) r(p)`. -/
theorem payoffDenominator_self (q : Fin 4 → ℝ) :
    payoffDenominator q q = (1 - q 1 + q 2) * denominatorFactor q := by
  simp only [payoffDenominator, quadraticForm, denominatorQ, denominatorC, denominatorA,
    denominatorFactor, dotProduct, mulVec, Fin.sum_univ_four]
  simp
  ring

-- The linear factor `L` of `ṗ_CD - ṗ_DC` for stage payoffs `R, S, T, P`.
def countingFactor (R S T P : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  2 * P * q 0 - P * q 1 - P * q 2 - P - 2 * R * q 3 + R * q 1 + R * q 2 - R + S * q 3 -
    S * q 0 + S + T * q 3 - T * q 0 + T

/- The numerators of `ṗ_CD` and `ṗ_DC` differ by a multiple of `p_CD - p_DC`. -/
theorem gradientNumerator_one_sub_two (R S T P : ℝ) (q : Fin 4 → ℝ) :
    gradientNumerator R S T P q 1 - gradientNumerator R S T P q 2 =
      q 3 * (1 - q 0) * (1 + q 0 - q 3) * countingFactor R S T P q * (1 - q 1 + q 2) ^ 2 *
        (q 1 - q 2) := by
  simp only [gradientNumerator, payoffNumerator, payoffDenominator, quadraticForm, numeratorQ,
    numeratorC, numeratorA, denominatorQ, denominatorC, denominatorA, countingFactor,
    dotProduct, mulVec, Fin.sum_univ_four]
  simp
  ring

/-! ### Duality -/

-- The strategy with cooperation and defection exchanged,
-- `p̃ = (1 - p_DD, 1 - p_DC, 1 - p_CD, 1 - p_CC)`.
def dualStrategy (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 - p 3, 1 - p 2, 1 - p 1, 1 - p 0]

/- Component `i` of `p̃` is `1 - p_(3 - i)`. -/
theorem dualStrategy_apply (p : Fin 4 → ℝ) (i : Fin 4) : dualStrategy p i = 1 - p (Fin.rev i) := by
  fin_cases i <;> rfl

/- For all real `p, q`, the payoff denominator is unchanged when both strategies are dualized. -/
theorem payoffDenominator_dual (p q : Fin 4 → ℝ) :
    payoffDenominator (dualStrategy q) (dualStrategy p) = payoffDenominator q p := by
  simp only [payoffDenominator, quadraticForm, denominatorQ, denominatorC, denominatorA,
    dualStrategy, dotProduct, mulVec, Fin.sum_univ_four]
  simp
  ring

/- Hypothesis: `R + P = S + T`. Dualizing both strategies turns the numerator `N` into
`(R + P) D - N`, for the denominator `D`. -/
theorem payoffNumerator_dual {R S T P : ℝ} (h : R + P = S + T) (p q : Fin 4 → ℝ) :
    payoffNumerator R S T P (dualStrategy q) (dualStrategy p) =
      (R + P) * payoffDenominator q p - payoffNumerator R S T P q p := by
  obtain rfl : T = R + P - S := by linarith
  simp only [payoffNumerator, payoffDenominator, quadraticForm, numeratorQ, numeratorC,
    numeratorA, denominatorQ, denominatorC, denominatorA, dualStrategy, dotProduct, mulVec,
    Fin.sum_univ_four]
  simp
  ring

/- Hypothesis: `R + P = S + T`. Component `3 - k` of the gradient numerator at `q̃` is component
`k` at `q`. -/
theorem gradientNumerator_dual {R S T P : ℝ} (h : R + P = S + T) (q : Fin 4 → ℝ) (k : Fin 4) :
    gradientNumerator R S T P (dualStrategy q) (Fin.rev k) = gradientNumerator R S T P q k := by
  obtain rfl : T = R + P - S := by linarith
  fin_cases k <;>
  · simp only [gradientNumerator, payoffNumerator, payoffDenominator, quadraticForm, numeratorQ,
      numeratorC, numeratorA, denominatorQ, denominatorC, denominatorA, dualStrategy,
      dotProduct, mulVec, Fin.sum_univ_four]
    simp
    ring

/- The dual of an interior strategy is interior. -/
theorem isInterior_dual {p : Fin 4 → ℝ} (hp : IsInterior p) : IsInterior (dualStrategy p) :=
  fun i => by
    rw [dualStrategy_apply]
    exact ⟨sub_pos.mpr (hp _).2, by linarith [(hp (Fin.rev i)).1]⟩

/- The dual of a memory-one strategy is a memory-one strategy. -/
theorem isStrategy_dual {p : Fin 4 → ℝ} (hp : IsStrategy p) : IsStrategy (dualStrategy p) :=
  fun i => by
    rw [dualStrategy_apply]
    exact ⟨sub_nonneg.mpr (hp _).2, by linarith [(hp (Fin.rev i)).1]⟩

/- `p ↦ p̃` is an involution of `ℝ⁴`. -/
theorem dualStrategy_dualStrategy (p : Fin 4 → ℝ) : dualStrategy (dualStrategy p) = p := by
  funext i
  simp [dualStrategy_apply, Fin.rev_rev]

/- `p ↦ p̃` is continuous. -/
theorem continuous_dualStrategy : Continuous dualStrategy := by
  have : dualStrategy = fun p i => 1 - p (Fin.rev i) := by
    funext p i
    exact dualStrategy_apply p i
  rw [this]
  exact continuous_pi fun i => continuous_const.sub (continuous_apply _)

/- With equal gains from switching, the dual of an interior strategy has the reversed vector
field. -/
theorem adaptiveDynamics_dual {R S T P : ℝ} (h : R + P = S + T) {q : Fin 4 → ℝ}
    (hq : IsInterior q) (k : Fin 4) :
    adaptiveDynamics R S T P (dualStrategy q) k = adaptiveDynamics R S T P q (Fin.rev k) := by
  rw [adaptiveDynamics_eq_div (isInterior_dual hq), adaptiveDynamics_eq_div hq,
    ← gradientNumerator_dual h q (Fin.rev k), Fin.rev_rev, payoffDenominator_dual]

/-! ### Invariance -/

-- The factor `K(q) = q_DD (1 - q_CC) (1 + q_CC - q_DD) L(q) / r(q)²` with
-- `ṗ_CD - ṗ_DC = K (p_CD - p_DC)`.
noncomputable def countingRateFactor (R S T P : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  q 3 * (1 - q 0) * (1 + q 0 - q 3) * countingFactor R S T P q / denominatorFactor q ^ 2

/- In the interior the factor `r` of Eq. (16) does not vanish. -/
theorem denominatorFactor_ne_zero {q : Fin 4 → ℝ} (hq : IsInterior q) :
    denominatorFactor q ≠ 0 := by
  have h := payoffDenominator_ne_zero hq hq
  rw [payoffDenominator_self] at h
  exact right_ne_zero_of_mul h

/- In the interior `1 - p_CD + p_DC > 0`. -/
theorem one_sub_add_pos {q : Fin 4 → ℝ} (hq : IsInterior q) : 0 < 1 - q 1 + q 2 := by
  linarith [(hq 1).2, (hq 2).1]

/- In the interior, `ṗ_CD - ṗ_DC = K(p) (p_CD - p_DC)`, for every game. -/
theorem adaptiveDynamics_one_sub_two {R S T P : ℝ} {q : Fin 4 → ℝ} (hq : IsInterior q) :
    adaptiveDynamics R S T P q 1 - adaptiveDynamics R S T P q 2 =
      countingRateFactor R S T P q * (q 1 - q 2) := by
  have hr := denominatorFactor_ne_zero hq
  have hl := (one_sub_add_pos hq).ne'
  rw [adaptiveDynamics_eq_div hq, adaptiveDynamics_eq_div hq, ← sub_div,
    gradientNumerator_one_sub_two, payoffDenominator_self, countingRateFactor]
  field_simp

/- The factor `K` is continuous at interior points. -/
theorem continuousAt_countingRateFactor {R S T P : ℝ} {q : Fin 4 → ℝ} (hq : IsInterior q) :
    ContinuousAt (countingRateFactor R S T P) q := by
  have hr := denominatorFactor_ne_zero hq
  unfold countingRateFactor countingFactor
  refine ContinuousAt.div (by fun_prop) ?_ (pow_ne_zero 2 hr)
  unfold denominatorFactor
  fun_prop

/- In every game, an interior solution with `p_CD = p_DC` at one time of a preconnected set
keeps it there. -/
theorem apply_one_eq_apply_two {R S T P : ℝ} {I : Set ℝ} (hIc : IsPreconnected I)
    {p : ℝ → Fin 4 → ℝ}
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : p t₀ 1 = p t₀ 2) : ∀ t ∈ I, p t 1 = p t 2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun s => p s 1 - p s 2)
      (countingRateFactor R S T P (p t) * (p t 1 - p t 2)) t := fun t ht => by
    rw [← adaptiveDynamics_one_sub_two (hp t ht).1]
    exact (hasDerivAt_pi.1 (hp t ht).2 1).sub (hasDerivAt_pi.1 (hp t ht).2 2)
  have hg : ContinuousOn (fun t => countingRateFactor R S T P (p t)) I := fun t ht =>
    ((continuousAt_countingRateFactor (hp t ht).1).comp
      (hp t ht).2.continuousAt).continuousWithinAt
  intro t ht
  exact sub_eq_zero.mp
    (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul hIc hg hd ht₀ (sub_eq_zero.mpr h0) t ht)

/-! ### The donation game -/

-- The common denominator `(1 - p_CD + p_DC) r(p)²` of the adaptive dynamics (Eq. (17)).
noncomputable def commonDenominator (p : Fin 4 → ℝ) : ℝ :=
  (1 - p 1 + p 2) * denominatorFactor p ^ 2

/- In the interior the common denominator is positive. -/
theorem commonDenominator_pos {q : Fin 4 → ℝ} (hq : IsInterior q) : 0 < commonDenominator q := by
  have hr := denominatorFactor_ne_zero hq
  exact mul_pos (one_sub_add_pos hq) (by positivity)

/- In the interior `Φ(p) = -p_DD (1 - p_DD + p_CC) (1 - p_CC) / ((1 - p_CD + p_DC) r(p)²) < 0`. -/
theorem neg_div_commonDenominator_neg {q : Fin 4 → ℝ} (hq : IsInterior q) :
    -(q 3 * (1 - q 3 + q 0) * (1 - q 0)) / commonDenominator q < 0 := by
  have h3 := (hq 3).1
  have h0 := (hq 0).2
  have h3' := (hq 3).2
  have h0' := (hq 0).1
  refine div_neg_of_neg_of_pos ?_ (commonDenominator_pos hq)
  have : 0 < q 3 * (1 - q 3 + q 0) * (1 - q 0) :=
    mul_pos (mul_pos h3 (by linarith)) (by linarith)
  linarith

/- In the donation game, `ḋ = Φ(p) (b - c) (1 - p_CD + p_DC) d (p_CC - p_CD - p_DC + p_DD)`. -/
theorem adaptiveDynamics_one_sub_two_donation {b c : ℝ} {q : Fin 4 → ℝ} (hq : IsInterior q) :
    adaptiveDynamics (b - c) (-c) b 0 q 1 - adaptiveDynamics (b - c) (-c) b 0 q 2 =
      -(q 3 * (1 - q 3 + q 0) * (1 - q 0)) / commonDenominator q * (b - c) * (1 - q 1 + q 2) *
        (q 1 - q 2) * (q 0 - q 1 - q 2 + q 3) := by
  have hr := denominatorFactor_ne_zero hq
  have hl := (one_sub_add_pos hq).ne'
  rw [adaptiveDynamics_one_sub_two hq, countingRateFactor, commonDenominator, countingFactor]
  field_simp
  ring

-- The polynomials `f₁, g₁, h₁, f₂, g₂, h₂` of Eq. (18).
def coefF₁ {K : Type*} [CommRing K] (y z w : K) : K :=
  w * (2 * y * z + w - y * w - z * w)

def coefG₁ {K : Type*} [CommRing K] (x y z w : K) : K :=
  -w + w * x - w ^ 2 * x + x ^ 2 + w * x ^ 2 + w ^ 2 * y - x * y - w * x * y - x ^ 2 * y +
    x * y ^ 2 + z - x * z + w * x * z - w * y * z + x * y * z - y ^ 2 * z - x * z ^ 2 + y * z ^ 2

def coefH₁ {K : Type*} [CommRing K] (x y z w : K) : K :=
  -1 - w + w ^ 2 - w * x - w ^ 2 * x + w * x ^ 2 + y + x * y + w * x * y - x * y ^ 2 +
    w ^ 2 * z + x * z - w * x * z - x ^ 2 * z - 2 * y * z - w * y * z + x * y * z + y ^ 2 * z +
    x * z ^ 2 - y * z ^ 2

def coefF₂ {K : Type*} [CommRing K] (x w : K) : K :=
  -w * (1 - w + x) * (1 - x)

def coefG₂ {K : Type*} [CommRing K] (x y z w : K) : K :=
  w + w ^ 2 * x - w * x ^ 2 - w ^ 2 * y - z - w * z - x * z + x ^ 2 * z + y * z + 2 * w * y * z +
    z ^ 2 - w * z ^ 2 - x * z ^ 2 - y * z ^ 2 + z ^ 3

def coefH₂ {K : Type*} [CommRing K] (x y z w : K) : K :=
  1 + w - w ^ 2 + w ^ 2 * x - x ^ 2 - w * x ^ 2 - y + x ^ 2 * y + w * z - w ^ 2 * z + x * z +
    y * z - 2 * x * y * z - z ^ 2 + w * z ^ 2 + x * z ^ 2 + y * z ^ 2 - z ^ 3

-- The rescaled vector field `fᵢ (b gᵢ + c hᵢ)` of Eq. (17) at `(x, y, z, w)`, with
-- `f₃, g₃, h₃, f₄, g₄, h₄` obtained from the others as in Eq. (18); `g₄` is
-- `g₁(1 - w, 1 - z, 1 - y, 1 - x)`.
def rescaledField {K : Type*} [CommRing K] (b c x y z w : K) : Fin 4 → K :=
  ![coefF₁ y z w * (b * coefG₁ x y z w + c * coefH₁ x y z w),
    coefF₂ x w * (b * coefG₂ x y z w + c * coefH₂ x y z w),
    coefF₂ (1 - w) (1 - x) * (b * coefG₂ (1 - w) (1 - z) (1 - y) (1 - x) +
      c * coefH₂ (1 - w) (1 - z) (1 - y) (1 - x)),
    coefF₁ (1 - z) (1 - y) (1 - x) * (b * coefG₁ (1 - w) (1 - z) (1 - y) (1 - x) +
      c * coefH₁ (1 - w) (1 - z) (1 - y) (1 - x))]

/- For all real `q`, in the donation game the gradient numerator is `(1 - q_CD + q_DC)` times the
rescaled field of Eq. (17). -/
theorem gradientNumerator_donation (b c : ℝ) (q : Fin 4 → ℝ) (k : Fin 4) :
    gradientNumerator (b - c) (-c) b 0 q k =
      (1 - q 1 + q 2) * rescaledField b c (q 0) (q 1) (q 2) (q 3) k := by
  fin_cases k <;>
  · simp only [gradientNumerator, payoffNumerator, payoffDenominator, quadraticForm, numeratorQ,
      numeratorC, numeratorA, denominatorQ, denominatorC, denominatorA, rescaledField, coefF₁,
      coefG₁, coefH₁, coefF₂, coefG₂, coefH₂, dotProduct, mulVec, Fin.sum_univ_four]
    simp
    ring

/- In the donation game, the common denominator times the adaptive dynamics is the polynomial
vector field of Eq. (17). -/
theorem commonDenominator_mul_adaptiveDynamics {b c : ℝ} {q : Fin 4 → ℝ} (hq : IsInterior q)
    (k : Fin 4) :
    commonDenominator q * adaptiveDynamics (b - c) (-c) b 0 q k =
      rescaledField b c (q 0) (q 1) (q 2) (q 3) k := by
  have hr := denominatorFactor_ne_zero hq
  have hl := (one_sub_add_pos hq).ne'
  rw [adaptiveDynamics_eq_div hq, gradientNumerator_donation, payoffDenominator_self,
    commonDenominator]
  field_simp

/- The source's Eqs. (20)–(21) for the rescaled field:
`F_CD - F_DC = f₂(x, w) (b - c) (1 - y + z) (y - z) (x - y - z + w)`. -/
theorem rescaledField_one_sub_two (b c x y z w : ℝ) :
    rescaledField b c x y z w 1 - rescaledField b c x y z w 2 =
      coefF₂ x w * (b - c) * (1 - y + z) * (y - z) * (x - y - z + w) := by
  change coefF₂ x w * (b * coefG₂ x y z w + c * coefH₂ x y z w) -
      coefF₂ (1 - w) (1 - x) * (b * coefG₂ (1 - w) (1 - z) (1 - y) (1 - x) +
        c * coefH₂ (1 - w) (1 - z) (1 - y) (1 - x)) = _
  simp only [coefF₂, coefG₂, coefH₂]
  ring

/- For the rescaled polynomial system of the donation game, every solution in `ℝ⁴` with
`p_CD = p_DC` at one time of a preconnected set keeps it there. -/
theorem apply_one_eq_apply_two_of_rescaledField {b c : ℝ} {I : Set ℝ} (hIc : IsPreconnected I)
    {p : ℝ → Fin 4 → ℝ}
    (hp : ∀ t ∈ I, HasDerivAt p (rescaledField b c (p t 0) (p t 1) (p t 2) (p t 3)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : p t₀ 1 = p t₀ 2) : ∀ t ∈ I, p t 1 = p t 2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun s => p s 1 - p s 2)
      (coefF₂ (p t 0) (p t 3) * (b - c) * (1 - p t 1 + p t 2) * (p t 0 - p t 1 - p t 2 + p t 3) *
        (p t 1 - p t 2)) t := fun t ht => by
    have h := (hasDerivAt_pi.1 (hp t ht) 1).sub (hasDerivAt_pi.1 (hp t ht) 2)
    rw [rescaledField_one_sub_two] at h
    exact h.congr_deriv (by ring)
  have hc : ∀ t ∈ I, ContinuousAt p t := fun t ht => (hp t ht).continuousAt
  have hg : ContinuousOn (fun t => coefF₂ (p t 0) (p t 3) * (b - c) * (1 - p t 1 + p t 2) *
      (p t 0 - p t 1 - p t 2 + p t 3)) I := fun t ht => by
    have h0 := (continuous_apply 0).continuousAt.comp (hc t ht)
    have h1 := (continuous_apply 1).continuousAt.comp (hc t ht)
    have h2 := (continuous_apply 2).continuousAt.comp (hc t ht)
    have h3 := (continuous_apply 3).continuousAt.comp (hc t ht)
    simp only [Function.comp_def] at h0 h1 h2 h3
    unfold coefF₂
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  intro t ht
  exact sub_eq_zero.mp
    (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul hIc hg hd ht₀ (sub_eq_zero.mpr h0) t ht)

/- For all real `b, c, p`, the rescaled field of the donation game at `p̃` is the rescaled field at
`p` with its components reversed (the source's proof of Proposition 2). -/
theorem rescaledField_dual (b c : ℝ) (p : Fin 4 → ℝ) (k : Fin 4) :
    rescaledField b c (dualStrategy p 0) (dualStrategy p 1) (dualStrategy p 2) (dualStrategy p 3)
        k = rescaledField b c (p 0) (p 1) (p 2) (p 3) (Fin.rev k) := by
  fin_cases k <;> simp [rescaledField, dualStrategy]

/- For all real `b, c`: if `p` solves the rescaled system `ṗ = F(p)` of the donation game at every
time of `I`, in `ℝ⁴`, then `t ↦ p̃(-t)` solves it at every time of `-I`. -/
theorem hasDerivAt_dualStrategy_neg_rescaled {b c : ℝ} {I : Set ℝ} {p : ℝ → Fin 4 → ℝ}
    (hp : ∀ t ∈ I, HasDerivAt p (rescaledField b c (p t 0) (p t 1) (p t 2) (p t 3)) t) :
    ∀ t ∈ -I, HasDerivAt (fun s => dualStrategy (p (-s)))
      (rescaledField b c (dualStrategy (p (-t)) 0) (dualStrategy (p (-t)) 1)
        (dualStrategy (p (-t)) 2) (dualStrategy (p (-t)) 3)) t := by
  intro t ht
  refine hasDerivAt_pi.2 fun j => ?_
  have hcomp := ((hasDerivAt_pi.1 (hp (-t) (Set.mem_neg.mp ht)) (Fin.rev j)).comp t
    (hasDerivAt_neg t)).const_sub 1
  rw [rescaledField_dual]
  convert hcomp using 1
  · funext s
    simp [dualStrategy_apply]
  · ring

/- Along a solution, off `𝒞`, `|d|` decreases exactly where `p_CC + p_DD > p_CD + p_DC`. -/
theorem hasDerivAt_abs_sub_donation {b c : ℝ} (hcb : c < b) {I : Set ℝ} {p : ℝ → Fin 4 → ℝ}
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t)
    {t : ℝ} (ht : t ∈ I) (hd : p t 1 ≠ p t 2) :
    ∃ r, HasDerivAt (fun s => |p s 1 - p s 2|) r t ∧
      (r < 0 ↔ p t 1 + p t 2 < p t 0 + p t 3) ∧ (0 < r ↔ p t 0 + p t 3 < p t 1 + p t 2) := by
  obtain ⟨hint, hder⟩ := hp t ht
  have hd' : p t 1 - p t 2 ≠ 0 := sub_ne_zero.mpr hd
  have hderiv : HasDerivAt (fun s => p s 1 - p s 2)
      (adaptiveDynamics (b - c) (-c) b 0 (p t) 1 - adaptiveDynamics (b - c) (-c) b 0 (p t) 2) t :=
    (hasDerivAt_pi.1 hder 1).sub (hasDerivAt_pi.1 hder 2)
  have habs : HasDerivAt (fun s => |p s 1 - p s 2|) ((SignType.sign (p t 1 - p t 2) : ℝ) *
      (adaptiveDynamics (b - c) (-c) b 0 (p t) 1 - adaptiveDynamics (b - c) (-c) b 0 (p t) 2)) t :=
    HasDerivAt.comp (h₂ := fun x : ℝ => |x|) t (hasDerivAt_abs hd') hderiv
  refine ⟨_, habs, ?_⟩
  rw [adaptiveDynamics_one_sub_two_donation hint]
  set Φ := -(p t 3 * (1 - p t 3 + p t 0) * (1 - p t 0)) / commonDenominator (p t)
  have hΦ : Φ < 0 := neg_div_commonDenominator_neg hint
  have hbc : 0 < b - c := sub_pos.mpr hcb
  have hl := one_sub_add_pos hint
  -- `sign(d) d = |d| > 0`
  have key : (SignType.sign (p t 1 - p t 2) : ℝ) * (Φ * (b - c) * (1 - p t 1 + p t 2) *
      (p t 1 - p t 2) * (p t 0 - p t 1 - p t 2 + p t 3)) =
      |p t 1 - p t 2| * (Φ * (b - c) * (1 - p t 1 + p t 2)) *
        (p t 0 - p t 1 - p t 2 + p t 3) := by
    rcases lt_or_gt_of_ne hd' with h | h
    · rw [sign_neg h, abs_of_neg h, SignType.coe_neg, SignType.coe_one]
      ring
    · rw [sign_pos h, abs_of_pos h, SignType.coe_one]
      ring
  rw [key]
  have hneg : |p t 1 - p t 2| * (Φ * (b - c) * (1 - p t 1 + p t 2)) < 0 :=
    mul_neg_of_pos_of_neg (abs_pos.mpr hd') (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hΦ hbc) hl)
  constructor
  · rw [mul_neg_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact absurd h1 (not_lt.mpr hneg.le)
      · linarith
    · intro h
      exact Or.inr ⟨hneg, by linarith⟩
  · rw [mul_pos_iff]
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact absurd h1 (not_lt.mpr hneg.le)
      · linarith
    · intro h
      exact Or.inr ⟨hneg, by linarith⟩

/-! ### Time reversal -/

/- With equal gains from switching, the time-reversed dual of a solution is a solution. -/
theorem hasDerivAt_dualStrategy_neg {R S T P : ℝ} (h : R + P = S + T) {I : Set ℝ}
    {p : ℝ → Fin 4 → ℝ}
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t) :
    ∀ t ∈ -I, IsInterior (dualStrategy (p (-t))) ∧
      HasDerivAt (fun s => dualStrategy (p (-s)))
        (adaptiveDynamics R S T P (dualStrategy (p (-t)))) t := by
  intro t ht
  obtain ⟨hint, hder⟩ := hp (-t) (Set.mem_neg.mp ht)
  refine ⟨isInterior_dual hint, hasDerivAt_pi.2 fun j => ?_⟩
  have hcomp := ((hasDerivAt_pi.1 hder (Fin.rev j)).comp t (hasDerivAt_neg t)).const_sub 1
  rw [adaptiveDynamics_dual h hint]
  convert hcomp using 1
  · funext s
    simp [dualStrategy_apply]
  · ring

/- Time reversal and duality exchange the cluster points of a curve along `l` and along the
reflected filter. -/
theorem mapClusterPt_dual_iff {p : ℝ → Fin 4 → ℝ} {l : Filter ℝ} {x : Fin 4 → ℝ} :
    MapClusterPt (dualStrategy x) (map Neg.neg l) (fun t => dualStrategy (p (-t))) ↔
      MapClusterPt x l p := by
  rw [← mapClusterPt_comp]
  have hc : ((fun t => dualStrategy (p (-t))) ∘ Neg.neg) = dualStrategy ∘ p := by
    funext t
    simp
  rw [hc]
  constructor
  · intro hx
    have := hx.continuousAt_comp continuous_dualStrategy.continuousAt
    simpa [Function.comp_def, dualStrategy_dualStrategy] using this
  · intro hx
    exact hx.continuousAt_comp continuous_dualStrategy.continuousAt

/- For every curve `p`, `p ↦ p̃` maps the cluster points of `p` as `t → ∞` onto those of
`t ↦ p̃(-t)` as `t → -∞`, and those as `t → -∞` onto those as `t → ∞`. -/
theorem image_dual_forwardLimit (p : ℝ → Fin 4 → ℝ) :
    dualStrategy '' {x | MapClusterPt x atTop p} =
        {y | MapClusterPt y atBot (fun t => dualStrategy (p (-t)))} ∧
      dualStrategy '' {x | MapClusterPt x atBot p} =
        {y | MapClusterPt y atTop (fun t => dualStrategy (p (-t)))} := by
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← Filter.map_neg_atTop]
      exact mapClusterPt_dual_iff.2 hx
    · intro hy
      refine ⟨dualStrategy y, ?_, dualStrategy_dualStrategy y⟩
      rw [← Filter.map_neg_atTop, ← dualStrategy_dualStrategy y] at hy
      exact mapClusterPt_dual_iff.1 hy
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← Filter.map_neg_atBot]
      exact mapClusterPt_dual_iff.2 hx
    · intro hy
      refine ⟨dualStrategy y, ?_, dualStrategy_dualStrategy y⟩
      rw [← Filter.map_neg_atBot, ← dualStrategy_dualStrategy y] at hy
      exact mapClusterPt_dual_iff.1 hy

/- The dual of an interior critical point is a critical point. -/
theorem adaptiveDynamics_dual_eq_zero {R S T P : ℝ} (h : R + P = S + T) {q : Fin 4 → ℝ}
    (hq : IsInterior q) (h0 : adaptiveDynamics R S T P q = 0) :
    adaptiveDynamics R S T P (dualStrategy q) = 0 := by
  funext k
  rw [adaptiveDynamics_dual h hq, h0, Pi.zero_apply, Pi.zero_apply]

/- `p ↦ p̃` is the reflection through the plane `p_CC + p_DD = 1, p_CD + p_DC = 1`. -/
theorem dualStrategy_eq_self_iff (p : Fin 4 → ℝ) :
    dualStrategy p = p ↔ p 0 + p 3 = 1 ∧ p 1 + p 2 = 1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [dualStrategy] at h0 h1
    constructor <;> linarith
  · rintro ⟨h03, h12⟩
    funext i
    fin_cases i <;> simp [dualStrategy] <;> linarith

/- For every `p ∈ ℝ⁴`, the midpoint of `p` and `p̃` lies on the plane `p_CC + p_DD = 1`,
`p_CD + p_DC = 1`, and `p - p̃` is orthogonal to that plane's directions. -/
theorem dualStrategy_reflection (p : Fin 4 → ℝ) :
    ((1 / 2 : ℝ) • (p + dualStrategy p)) 0 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 3 = 1 ∧
      ((1 / 2 : ℝ) • (p + dualStrategy p)) 1 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 2 = 1 ∧
      ∀ v : Fin 4 → ℝ, v 0 + v 3 = 0 → v 1 + v 2 = 0 → (p - dualStrategy p) ⬝ᵥ v = 0 := by
  refine ⟨?_, ?_, fun v h03 h12 => ?_⟩
  · change (1 / 2 : ℝ) * (p 0 + (1 - p 3)) + (1 / 2 : ℝ) * (p 3 + (1 - p 0)) = 1
    ring
  · change (1 / 2 : ℝ) * (p 1 + (1 - p 2)) + (1 / 2 : ℝ) * (p 2 + (1 - p 1)) = 1
    ring
  simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, dualStrategy]
  simp
  linear_combination (p 0 + p 3 - 1) * h03 + (p 1 + p 2 - 1) * h12

/-! ### Counting strategies are not attracting -/

-- The set `𝒞 = {p ∈ [0, 1]⁴ | p_CD = p_DC}` of counting strategies.
def countingSet : Set (Fin 4 → ℝ) :=
  {p | IsStrategy p ∧ p 1 = p 2}

/- The set of counting strategies is closed. -/
theorem isClosed_countingSet : IsClosed countingSet := by
  have h1 : IsClosed {p : Fin 4 → ℝ | IsStrategy p} := by
    have : {p : Fin 4 → ℝ | IsStrategy p} = Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
      ext p
      simp only [mem_ofPred_eq, mem_univ_pi, IsStrategy]
    rw [this]
    exact isClosed_set_pi fun _ _ => isClosed_Icc
  exact h1.inter (isClosed_eq (continuous_apply 1) (continuous_apply 2))

/- The interior `(0, 1)⁴` is open. -/
theorem isOpen_setOf_isInterior : IsOpen {p : Fin 4 → ℝ | IsInterior p} := by
  have : {p : Fin 4 → ℝ | IsInterior p} = Set.pi univ fun _ => Ioo (0 : ℝ) 1 := by
    ext p
    simp only [mem_ofPred_eq, mem_univ_pi, IsInterior]
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

-- The points `(1/2 + s + (b - c) η, 1/2 + b η, 1/2 - c η, 1/2 - s)`, `s = c / (b + c)`, which
-- satisfy the source's Eq. (27); in `𝒞` exactly when `η = 0`.
private noncomputable def restPoint (b c η : ℝ) : Fin 4 → ℝ :=
  ![1 / 2 + c / (b + c) + (b - c) * η, 1 / 2 + b * η, 1 / 2 - c * η, 1 / 2 - c / (b + c)]

/- Hypothesis: `b + c ≠ 0`. The rescaled field of the donation game vanishes at `restPoint b c η`
for every `η`. -/
private theorem rescaledField_restPoint {b c : ℝ} (hbc : b + c ≠ 0) (η : ℝ) (k : Fin 4) :
    rescaledField b c (restPoint b c η 0) (restPoint b c η 1) (restPoint b c η 2)
      (restPoint b c η 3) k = 0 := by
  change rescaledField b c (1 / 2 + c / (b + c) + (b - c) * η) (1 / 2 + b * η) (1 / 2 - c * η)
    (1 / 2 - c / (b + c)) k = 0
  fin_cases k
  · change coefF₁ _ _ _ * (b * coefG₁ _ _ _ _ + c * coefH₁ _ _ _ _) = 0
    simp only [coefF₁, coefG₁, coefH₁]
    field_simp
    ring
  · change coefF₂ _ _ * (b * coefG₂ _ _ _ _ + c * coefH₂ _ _ _ _) = 0
    simp only [coefF₂, coefG₂, coefH₂]
    field_simp
    ring
  · change coefF₂ _ _ * (b * coefG₂ _ _ _ _ + c * coefH₂ _ _ _ _) = 0
    simp only [coefF₂, coefG₂, coefH₂]
    field_simp
    ring
  · change coefF₁ _ _ _ * (b * coefG₁ _ _ _ _ + c * coefH₁ _ _ _ _) = 0
    simp only [coefF₁, coefG₁, coefH₁]
    field_simp
    ring

/- No hypotheses: `η ↦ restPoint b c η` is continuous. -/
private theorem continuous_restPoint (b c : ℝ) : Continuous (restPoint b c) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun η => 1 / 2 + c / (b + c) + (b - c) * η
    fun_prop
  · change Continuous fun η => 1 / 2 + b * η
    fun_prop
  · change Continuous fun η => 1 / 2 - c * η
    fun_prop
  · exact continuous_const

/- In the donation game every neighbourhood of `𝒞` holds a rest point off `𝒞`, whose constant
solution stays at a positive distance from `𝒞`. -/
theorem exists_solution_infDist_pos {b c : ℝ} (hc : 0 < c) (hcb : c < b) {U : Set (Fin 4 → ℝ)}
    (hU : U ∈ 𝓝ˢ countingSet) :
    ∃ p : ℝ → Fin 4 → ℝ,
      (∀ t, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) ∧
        (∀ t, p t ∈ U) ∧ ∃ δ > 0, ∀ t, δ ≤ Metric.infDist (p t) countingSet := by
  have hbc : 0 < b + c := by linarith
  have hs0 : 0 < c / (b + c) := div_pos hc hbc
  have hs1 : c / (b + c) < 1 / 2 := by
    rw [div_lt_iff₀ hbc]
    linarith
  have h0int : IsInterior (restPoint b c 0) := by
    intro i
    fin_cases i
    · change 1 / 2 + c / (b + c) + (b - c) * 0 ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith
    · change 1 / 2 + b * 0 ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith
    · change 1 / 2 - c * 0 ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith
    · change 1 / 2 - c / (b + c) ∈ Ioo (0 : ℝ) 1
      constructor <;> linarith
  have h0C : restPoint b c 0 ∈ countingSet := by
    refine ⟨isStrategy_of_isInterior h0int, ?_⟩
    change 1 / 2 + b * 0 = 1 / 2 - c * 0
    ring
  have hU0 : U ∈ 𝓝 (restPoint b c 0) := mem_nhdsSet_iff_forall.1 hU _ h0C
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), restPoint b c η ∈ U ∩ {p | IsInterior p} :=
    (continuous_restPoint b c).continuousAt.preimage_mem_nhds
      (inter_mem hU0 (isOpen_setOf_isInterior.mem_nhds h0int))
  obtain ⟨η, ⟨hηU, hηint⟩, hηpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hrest : adaptiveDynamics (b - c) (-c) b 0 (restPoint b c η) = 0 := by
    funext k
    have hr := denominatorFactor_ne_zero hηint
    have hl := (one_sub_add_pos hηint).ne'
    have := commonDenominator_mul_adaptiveDynamics (b := b) (c := c) hηint k
    rw [rescaledField_restPoint hbc.ne'] at this
    exact (mul_eq_zero.mp this).resolve_left (commonDenominator_pos hηint).ne'
  have hnot : restPoint b c η ∉ countingSet := by
    rintro ⟨-, h12⟩
    change 1 / 2 + b * η = 1 / 2 - c * η at h12
    have hη : 0 < η := hηpos
    nlinarith
  refine ⟨fun _ => restPoint b c η, fun t => ⟨hηint, ?_⟩, fun t => hηU,
    Metric.infDist (restPoint b c η) countingSet,
    (isClosed_countingSet.notMem_iff_infDist_pos ⟨_, h0C⟩).1 hnot, fun t => le_rfl⟩
  rw [hrest]
  exact hasDerivAt_const t _

/-! ### The ergodic chain -/

/- For interior strategies the outcome chain is primitive, has exactly one stationary
distribution, and the long-run payoff is the payoff of that distribution. -/
theorem stationary_of_isInterior (R S T P : ℝ) {p p' : Fin 4 → ℝ} (hp : IsInterior p)
    (hp' : IsInterior p') :
    (markovMatrix p p').IsPrimitive ∧ (∃! v, IsStationary (markovMatrix p p') v) ∧
      ∀ v, IsStationary (markovMatrix p p') v →
        longRunPayoff R S T P p p' = v ⬝ᵥ payoffX R S T P := by
  refine ⟨markovMatrix_isPrimitive hp hp', existsUnique_isStationary hp hp', fun v hv => ?_⟩
  obtain ⟨w, -, hw⟩ := existsUnique_isStationary hp hp'
  have h1 := hw v hv
  have h2 := hw _ (isStationary_stationaryVector (isStrategy_of_isInterior hp)
    (isStrategy_of_isInterior hp'))
  rw [longRunPayoff, h2, h1]

/-! ### One round of memory -/

-- The histories of one round of memory are its outcomes: `x ↦ x 0`.
private def historyZeroEquiv : MemoryNAdaptiveDynamics.History 0 ≃ Fin 4 where
  toFun x := x 0
  invFun o _ := o
  left_inv x := funext fun i => by rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

/- For interior memory-one strategies `p, q`, the long-run payoff of the memory-n model with one
round of memory (`n = 0`), for the strategies `x ↦ p (x 0)` and `x ↦ q (x 0)`, is the memory-one
long-run payoff `longRunPayoff R S T P p q`. -/
theorem longRunPayoff_comp_apply_zero (R S T P : ℝ) {p q : Fin 4 → ℝ} (hp : IsInterior p)
    (hq : IsInterior q) :
    MemoryNAdaptiveDynamics.longRunPayoff R S T P (fun x : MemoryNAdaptiveDynamics.History 0 =>
      p (x 0)) (fun x => q (x 0)) = longRunPayoff R S T P p q := by
  obtain ⟨hvM, -, hv1⟩ :=
    isStationary_stationaryVector (isStrategy_of_isInterior hp) (isStrategy_of_isInterior hq)
  set v := stationaryVector p q
  have hP : IsInterior fun x : MemoryNAdaptiveDynamics.History 0 => p (x 0) := fun x => hp (x 0)
  have hQ : IsInterior fun x : MemoryNAdaptiveDynamics.History 0 => q (x 0) := fun x => hq (x 0)
  have hw1 : ∑ x : MemoryNAdaptiveDynamics.History 0, v (x 0) = 1 := by
    rw [← hv1]
    exact historyZeroEquiv.sum_comp v
  have hw : (fun x : MemoryNAdaptiveDynamics.History 0 => v (x 0)) ᵥ*
      MemoryNAdaptiveDynamics.transition (fun x => p (x 0)) (fun x => q (x 0)) =
        fun x => v (x 0) := by
    funext x'
    simp only [vecMul, dotProduct, MemoryNAdaptiveDynamics.transition_comp_apply_zero]
    refine (historyZeroEquiv.sum_comp fun o => v o * markovMatrix p q o (x' 0)).trans ?_
    simpa [vecMul, dotProduct] using congrFun hvM (x' 0)
  rw [MemoryNAdaptiveDynamics.longRunPayoff,
    ← MemoryNAdaptiveDynamics.eq_stationaryVector hP hQ hw1 hw, longRunPayoff]
  simp only [dotProduct, MemoryNAdaptiveDynamics.lastPayoff]
  exact historyZeroEquiv.sum_comp fun o => v o * payoffX R S T P o

/- For an interior memory-one strategy `p`, the adaptive dynamics of the memory-n model with one
round of memory (`n = 0`), at `x ↦ p (x 0)`, has component `h` equal to the memory-one adaptive
dynamics `adaptiveDynamics R S T P p` at the outcome `h 0`. -/
theorem adaptiveDynamics_comp_apply_zero (R S T P : ℝ) {p : Fin 4 → ℝ} (hp : IsInterior p)
    (h : MemoryNAdaptiveDynamics.History 0) :
    MemoryNAdaptiveDynamics.adaptiveDynamics R S T P (fun x => p (x 0)) h =
      adaptiveDynamics R S T P p (h 0) := by
  have hupd : ∀ y, Function.update (fun x : MemoryNAdaptiveDynamics.History 0 => p (x 0)) h y =
      fun x => Function.update p (h 0) y (x 0) := fun y => by
    funext x
    by_cases hx : x = h
    · subst hx
      simp
    · have h0 : x 0 ≠ h 0 := fun h0 => hx (historyZeroEquiv.injective h0)
      simp [Function.update_of_ne hx, Function.update_of_ne h0]
  rw [MemoryNAdaptiveDynamics.adaptiveDynamics, adaptiveDynamics, selectionGradient_apply,
    selectionGradient_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds (hp (h 0)).1 (hp (h 0)).2] with y hy
  rw [hupd]
  exact longRunPayoff_comp_apply_zero R S T P (isInterior_update hp (h 0) hy) hp

/-! ### The page's statement -/

/-- **Counting strategies and time reversal in memory-one adaptive dynamics.** Let `b > c > 0`.
Write `A = longRunPayoff R S T P` for the long-run payoff and `ṗ = adaptiveDynamics R S T P p` for
the adaptive dynamics of memory-one strategies `p = (p_CC, p_CD, p_DC, p_DD)` (`p 0, …, p 3`), and
call the donation game the game `(R, S, T, P) = (b - c, -c, b, 0)`. A solution on a set `I ⊆ ℝ` of
times is a curve `p` with `p(t) ∈ (0, 1)⁴` (`IsInterior`), where the dynamics is defined, and
derivative `ṗ(t)` at every `t ∈ I`. Let `𝒞 = {p ∈ [0, 1]⁴ | p_CD = p_DC}` (`countingSet`),
`d = p_CD - p_DC`, `r(p)` the polynomial of the source's Eq. (16) (`denominatorFactor`),
`D(p) = (1 - p_CD + p_DC) r(p)²` (`commonDenominator`), `F` the polynomial vector field
`fᵢ (b gᵢ + c hᵢ)` of the source's Eqs. (17)–(18) (`rescaledField b c`), and
`p̃ = (1 - p_DD, 1 - p_DC, 1 - p_CD, 1 - p_CC)` (`dualStrategy`).

1. *Counting strategies are invariant.* For all payoffs `R, S, T, P` and every solution on a
   preconnected set `I` (an interval) containing `0`, if `p(0) ∈ 𝒞` then `p(t) ∈ 𝒞` for all
   `t ∈ I`.
2. *The equation for `d`* in the donation game: for `p ∈ (0, 1)⁴`, the common denominator `D(p)`
   of the dynamics is positive and `D(p) ṗ = F(p)`; `Φ(p) = -p_DD (1 - p_DD + p_CC) (1 - p_CC) /
   D(p)` is negative, and `ḋ = Φ(p) (b - c) (1 - p_CD + p_DC) d (p_CC - p_CD - p_DC + p_DD)`.
3. *Off `𝒞`, `|d|` decreases exactly where `p_CC + p_DD > p_CD + p_DC`.* Along every solution of
   the donation game, at every time `t` with `d(t) ≠ 0`, `|d|` has a derivative `r` at `t`, and
   `r < 0` exactly when `p_CC + p_DD > p_CD + p_DC`.
4. *`𝒞` is not a local attractor* of the donation game: no neighbourhood `U` of `𝒞` is such that
   every solution on `[0, ∞)` with `p(0) ∈ U` approaches `𝒞`, its distance to `𝒞` tending to `0`
   as `t → ∞`.
5. *Memory-n strategies.* For all `n`, all payoffs and every sequence `s` of `n` moves, every
   solution `p` of the memory-`(n + 1)` adaptive dynamics (`MemoryNAdaptiveDynamics`) on a
   preconnected set `I`, with all coordinates in `(0, 1)`, that has
   `p_(C s; D s) = p_(D s; C s)` (`historyCD s`, `historyDC s`: in the oldest remembered round
   the player cooperated and the co-player defected, respectively the reverse, and in each later
   round both players made the move `sᵢ`) at one time of `I` has it at every time of `I`.
6. *Time reversal* in the donation game: if `p` is a solution on `(a', b')`, then `t ↦ p̃(-t)` is
   a solution on `(-b', -a')`.
7. *The involution.* For `p ∈ [0, 1]⁴`, `p̃ ∈ [0, 1]⁴` and the dual of `p̃` is `p`, and `p̃` is the
   reflection of `p` through the plane `p_CC + p_DD = 1, p_CD + p_DC = 1`: the midpoint
   `(p + p̃) / 2` lies on the plane and `p - p̃` is orthogonal to every vector `v` with
   `v_CC + v_DD = 0` and `v_CD + v_DC = 0`.
8. *Critical points.* If `p ∈ (0, 1)⁴` is a critical point of the donation game, `ṗ = 0`, then so
   is `p̃`.
9. *Limit sets.* For every solution `p` of the donation game on all of `ℝ`, `p ↦ p̃` maps the
   forward limit set of `p`, its cluster points as `t → ∞`, onto the backward limit set of
   `t ↦ p̃(-t)`, its cluster points as `t → -∞`, and the backward limit set of `p` onto the
   forward limit set of `t ↦ p̃(-t)`.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987: Results, "Structural properties
of adaptive dynamics", and in Methods, Propositions 1 and 6 (item 1); Eqs. (15)–(21), the
positivity of the common denominator stated before Eq. (17) (item 2; the printed `g₄` of
Eq. (18) should read `g₁(1 - w, 1 - z, 1 - y, 1 - x)`, the form used here); the paragraph after
the proof of Proposition 1, whose sentence on the decrease of `d` holds off `𝒞` (items 3 and 4);
Proposition 7, Eq. (42) and the notation before Proposition 7 (item 5); Results, "Structural
properties of adaptive dynamics", before Eq. (7) (item 6), and Proposition 2 and Eq. (22) with the
paragraph after it (items 6–9). -/
theorem memoryOne_adaptiveDynamics_counting_timeReversal {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (∀ (R S T P : ℝ) (I : Set ℝ) (p : ℝ → Fin 4 → ℝ), IsPreconnected I → 0 ∈ I →
      (∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t) →
        p 0 ∈ countingSet → ∀ t ∈ I, p t ∈ countingSet) ∧
    (∀ q : Fin 4 → ℝ, IsInterior q →
      0 < commonDenominator q ∧
      (∀ k, commonDenominator q * adaptiveDynamics (b - c) (-c) b 0 q k =
        rescaledField b c (q 0) (q 1) (q 2) (q 3) k) ∧
      -(q 3 * (1 - q 3 + q 0) * (1 - q 0)) / commonDenominator q < 0 ∧
      adaptiveDynamics (b - c) (-c) b 0 q 1 - adaptiveDynamics (b - c) (-c) b 0 q 2 =
        -(q 3 * (1 - q 3 + q 0) * (1 - q 0)) / commonDenominator q * (b - c) *
          (1 - q 1 + q 2) * (q 1 - q 2) * (q 0 - q 1 - q 2 + q 3)) ∧
    (∀ (I : Set ℝ) (p : ℝ → Fin 4 → ℝ),
      (∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) →
        ∀ t ∈ I, p t 1 ≠ p t 2 → ∃ r, HasDerivAt (fun s => |p s 1 - p s 2|) r t ∧
          (r < 0 ↔ p t 1 + p t 2 < p t 0 + p t 3)) ∧
    (¬ ∃ U ∈ 𝓝ˢ countingSet, ∀ p : ℝ → Fin 4 → ℝ,
      (∀ t, 0 ≤ t → IsInterior (p t) ∧
        HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) →
      p 0 ∈ U → Tendsto (fun t => Metric.infDist (p t) countingSet) atTop (𝓝 0)) ∧
    (∀ (n : ℕ) (R S T P : ℝ) (s : Fin n → Bool) (I : Set ℝ)
      (p : ℝ → MemoryNAdaptiveDynamics.History n → ℝ), IsPreconnected I →
      (∀ t ∈ I, IsInterior (p t) ∧
        HasDerivAt p (MemoryNAdaptiveDynamics.adaptiveDynamics R S T P (p t)) t) →
      ∀ t₀ ∈ I, p t₀ (MemoryNAdaptiveDynamics.historyCD s) =
          p t₀ (MemoryNAdaptiveDynamics.historyDC s) →
        ∀ t ∈ I, p t (MemoryNAdaptiveDynamics.historyCD s) =
          p t (MemoryNAdaptiveDynamics.historyDC s)) ∧
    (∀ (a' b' : ℝ) (p : ℝ → Fin 4 → ℝ),
      (∀ t ∈ Ioo a' b', IsInterior (p t) ∧
        HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) →
      ∀ t ∈ Ioo (-b') (-a'), IsInterior (dualStrategy (p (-t))) ∧
        HasDerivAt (fun s => dualStrategy (p (-s)))
          (adaptiveDynamics (b - c) (-c) b 0 (dualStrategy (p (-t)))) t) ∧
    (∀ p : Fin 4 → ℝ, IsStrategy p →
      IsStrategy (dualStrategy p) ∧ dualStrategy (dualStrategy p) = p ∧
      ((1 / 2 : ℝ) • (p + dualStrategy p)) 0 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 3 = 1 ∧
      ((1 / 2 : ℝ) • (p + dualStrategy p)) 1 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 2 = 1 ∧
      ∀ v : Fin 4 → ℝ, v 0 + v 3 = 0 → v 1 + v 2 = 0 → (p - dualStrategy p) ⬝ᵥ v = 0) ∧
    (∀ q : Fin 4 → ℝ, IsInterior q → adaptiveDynamics (b - c) (-c) b 0 q = 0 →
      adaptiveDynamics (b - c) (-c) b 0 (dualStrategy q) = 0) ∧
    ∀ p : ℝ → Fin 4 → ℝ,
      (∀ t, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) →
      dualStrategy '' {x | MapClusterPt x atTop p} =
          {y | MapClusterPt y atBot fun t => dualStrategy (p (-t))} ∧
        dualStrategy '' {x | MapClusterPt x atBot p} =
          {y | MapClusterPt y atTop fun t => dualStrategy (p (-t))} := by
  have hgain : (b - c) + 0 = -c + b := by ring
  refine ⟨fun R S T P I p hI h0I hp h0 t ht =>
      ⟨isStrategy_of_isInterior (hp t ht).1, apply_one_eq_apply_two hI hp h0I h0.2 t ht⟩,
    fun q hq => ⟨commonDenominator_pos hq, commonDenominator_mul_adaptiveDynamics hq,
      neg_div_commonDenominator_neg hq, adaptiveDynamics_one_sub_two_donation hq⟩,
    fun I p hp t ht hd => ?_, ?_,
    fun n R S T P s I p hI hp t₀ ht₀ h0 =>
      MemoryNAdaptiveDynamics.apply_historyCD_eq_apply_historyDC s hI hp ht₀ h0,
    fun a' b' p hp t ht => ?_,
    fun p hp => ⟨isStrategy_dual hp, dualStrategy_dualStrategy p, dualStrategy_reflection p⟩,
    fun q hq h0 => adaptiveDynamics_dual_eq_zero hgain hq h0,
    fun p _ => image_dual_forwardLimit p⟩
  · obtain ⟨r, hr, hneg, -⟩ := hasDerivAt_abs_sub_donation hcb hp ht hd
    exact ⟨r, hr, hneg⟩
  · rintro ⟨U, hU, hatt⟩
    obtain ⟨p, hp, hpU, δ, hδ, hdist⟩ := exists_solution_infDist_pos hc hcb hU
    have hlim := hatt p (fun t _ => hp t) (hpU 0)
    have hev : ∀ᶠ t in atTop, Metric.infDist (p t) countingSet < δ :=
      hlim.eventually (gt_mem_nhds hδ)
    obtain ⟨t, ht⟩ := hev.exists
    exact absurd (hdist t) (not_le.2 ht)
  · have hI : Ioo (-b') (-a') = -Ioo a' b' := by simp [Set.neg_Ioo]
    rw [hI] at ht
    exact hasDerivAt_dualStrategy_neg hgain hp t ht

/-- **The outcome chain of two interior memory-one strategies.** For all stage payoffs
`R, S, T, P` and memory-one strategies `p, p' ∈ (0, 1)⁴` (`IsInterior`), the outcome chain
`M(p, p')` (`markovMatrix`) has exactly one stationary distribution `v`, and the long-run payoff
is `A(p, p') = v · (R, S, T, P)` (`longRunPayoff`, `payoffX`).

Source: P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987, Model: the paragraph after
Eq. (4) and Eq. (5). -/
theorem memoryOne_markovMatrix_stationary (R S T P : ℝ) {p p' : Fin 4 → ℝ} (hp : IsInterior p)
    (hp' : IsInterior p') :
    (∃! v, IsStationary (markovMatrix p p') v) ∧
      ∀ v, IsStationary (markovMatrix p p') v →
        longRunPayoff R S T P p p' = v ⬝ᵥ payoffX R S T P :=
  (stationary_of_isInterior R S T P hp hp').2

/-- **The outcome chain of two interior memory-one strategies is primitive.** For memory-one
strategies `p, p' ∈ (0, 1)⁴` (`IsInterior`), the outcome chain `M(p, p')` (`markovMatrix`) is
primitive (`Matrix.IsPrimitive`).

This is derived here, not the source's. -/
theorem memoryOne_markovMatrix_isPrimitive {p p' : Fin 4 → ℝ} (hp : IsInterior p)
    (hp' : IsInterior p') : (markovMatrix p p').IsPrimitive :=
  markovMatrix_isPrimitive hp hp'

/-- **Invariance of the counting strategies from any time, and for the rescaled system.** In the
setting of `memoryOne_adaptiveDynamics_counting_timeReversal`: for all payoffs `R, S, T, P`, every
solution on a preconnected set `I` (an interval) with `p(t₀) ∈ 𝒞` at some `t₀ ∈ I` stays in `𝒞`
on `I`; and, for all real `b, c`, every curve in `ℝ⁴` that solves the rescaled polynomial system
`ṗ = F(p)` of the donation game (`rescaledField b c`) at every time of such an `I`, and has
`p_CD = p_DC` at one time of `I`, has it at every time of `I`.

The source states the invariance of `𝒞` in every repeated `2 × 2` game (Proposition 6) and,
for the rescaled system of the donation game with `b > c > 0`, from time `0` (Proposition 1)
(P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987, Methods, Propositions 1
and 6); the forms from any time of a preconnected set of times and, for the rescaled system,
for curves in all of `ℝ⁴` and all real `b, c` are derived here. -/
theorem memoryOne_counting_invariant_any_time :
    (∀ (R S T P : ℝ) (I : Set ℝ) (p : ℝ → Fin 4 → ℝ), IsPreconnected I →
      (∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t) →
        ∀ t₀ ∈ I, p t₀ ∈ countingSet → ∀ t ∈ I, p t ∈ countingSet) ∧
    ∀ (b c : ℝ) (I : Set ℝ) (p : ℝ → Fin 4 → ℝ), IsPreconnected I →
      (∀ t ∈ I, HasDerivAt p (rescaledField b c (p t 0) (p t 1) (p t 2) (p t 3)) t) →
        ∀ t₀ ∈ I, p t₀ 1 = p t₀ 2 → ∀ t ∈ I, p t 1 = p t 2 :=
  ⟨fun _ _ _ _ _ _ hI hp _ ht₀ h0 t ht =>
      ⟨isStrategy_of_isInterior (hp t ht).1, apply_one_eq_apply_two hI hp ht₀ h0.2 t ht⟩,
    fun _ _ _ _ hI hp _ ht₀ h0 => apply_one_eq_apply_two_of_rescaledField hI hp ht₀ h0⟩

/-- **Where the distance to the counting strategies increases.** In the donation game
`(R, S, T, P) = (b - c, -c, b, 0)` with `b > c`, along every solution `p` in `(0, 1)⁴` of the
memory-one adaptive dynamics, at every time `t` with `d(t) = p_CD(t) - p_DC(t) ≠ 0`, `|d|` has a
derivative `r` at `t`, and `r > 0` exactly when `p_CC + p_DD < p_CD + p_DC`.

This is derived here, not the source's. -/
theorem memoryOne_counting_distance_increases {b c : ℝ} (hcb : c < b) (I : Set ℝ)
    (p : ℝ → Fin 4 → ℝ)
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t)
    (t : ℝ) (ht : t ∈ I) (hd : p t 1 ≠ p t 2) :
    ∃ r, HasDerivAt (fun s => |p s 1 - p s 2|) r t ∧ (0 < r ↔ p t 0 + p t 3 < p t 1 + p t 2) := by
  obtain ⟨r, hr, -, hpos⟩ := hasDerivAt_abs_sub_donation hcb hp ht hd
  exact ⟨r, hr, hpos⟩

/-- **Counting strategies are not attracting, in a strong form.** In the donation game
`(R, S, T, P) = (b - c, -c, b, 0)` with `b > c > 0`, every neighbourhood `U` of the counting
strategies `𝒞` (`countingSet`) contains a solution of the memory-one adaptive dynamics defined for
all times, in `(0, 1)⁴`, that stays in `U` and at distance at least some `δ > 0` from `𝒞`.

The source states that `𝒞` is not a local attractor (P. LaPorte, C. Hilbe and M. A. Nowak,
"Adaptive dynamics of memory-one strategies in the repeated donation game", PLoS Comput.
Biol. 19 (2023), e1010987, Methods, the paragraph after the proof of Proposition 1); this form
is derived here. -/
theorem memoryOne_counting_not_attracting {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∀ U ∈ 𝓝ˢ countingSet, ∃ p : ℝ → Fin 4 → ℝ,
      (∀ t, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics (b - c) (-c) b 0 (p t)) t) ∧
        (∀ t, p t ∈ U) ∧ ∃ δ > 0, ∀ t, δ ≤ Metric.infDist (p t) countingSet :=
  fun _ hU => exists_solution_infDist_pos hc hcb hU

/-- **Time reversal with equal gains from switching.** For all stage payoffs with
`R + P = S + T`, if `p` solves the memory-one adaptive dynamics in `(0, 1)⁴` at every time of a set
`I` of times, then `t ↦ p̃(-t)` (`dualStrategy`) solves it at every time of `-I`.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987, Results, "Structural properties
of adaptive dynamics", Eqs. (7) and (8), stated there for an interval of times. -/
theorem memoryOne_timeReversal_equalGains {R S T P : ℝ} (h : R + P = S + T) (I : Set ℝ)
    (p : ℝ → Fin 4 → ℝ)
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t) :
    ∀ t ∈ -I, IsInterior (dualStrategy (p (-t))) ∧
      HasDerivAt (fun s => dualStrategy (p (-s)))
        (adaptiveDynamics R S T P (dualStrategy (p (-t)))) t :=
  hasDerivAt_dualStrategy_neg h hp

/-- **Critical points with equal gains from switching.** For all stage payoffs with
`R + P = S + T`, if `p ∈ (0, 1)⁴` is a critical point of the memory-one adaptive dynamics,
`ṗ = 0`, then so is `p̃` (`dualStrategy`).

The source states that `p ↦ p̃` maps critical points to critical points in the donation game
(P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987, Methods, the paragraph after
Proposition 2); the form for every game with `R + P = S + T` is derived here. -/
theorem memoryOne_criticalPoint_dual_equalGains {R S T P : ℝ} (h : R + P = S + T)
    {q : Fin 4 → ℝ} (hq : IsInterior q) (h0 : adaptiveDynamics R S T P q = 0) :
    adaptiveDynamics R S T P (dualStrategy q) = 0 :=
  adaptiveDynamics_dual_eq_zero h hq h0

/-- **Time reversal for the rescaled system on all of `ℝ⁴`.** For all real `b, c`, if a curve `p`
in `ℝ⁴` solves the rescaled polynomial system `ṗ = F(p)` of the donation game
(`rescaledField b c`) at every time of a set `I`, then `t ↦ p̃(-t)` (`dualStrategy`) solves it at
every time of `-I`; and if `F(p) = 0` then `F(p̃) = 0`.

The source states, for `b > c > 0`, that a solution of the rescaled system on an interval
`(a', b')` gives the solution `t ↦ p̃(-t)` on `(-b', -a')` (Proposition 2), and that
`p ↦ p̃` maps critical points to critical points (the paragraph after Proposition 2)
(P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987, Methods); the forms for
curves in all of `ℝ⁴`, on any set of times, and for all real `b, c` are derived here. -/
theorem memoryOne_rescaledField_timeReversal (b c : ℝ) :
    (∀ (I : Set ℝ) (p : ℝ → Fin 4 → ℝ),
      (∀ t ∈ I, HasDerivAt p (rescaledField b c (p t 0) (p t 1) (p t 2) (p t 3)) t) →
        ∀ t ∈ -I, HasDerivAt (fun s => dualStrategy (p (-s)))
          (rescaledField b c (dualStrategy (p (-t)) 0) (dualStrategy (p (-t)) 1)
            (dualStrategy (p (-t)) 2) (dualStrategy (p (-t)) 3)) t) ∧
    ∀ q : Fin 4 → ℝ, (∀ k, rescaledField b c (q 0) (q 1) (q 2) (q 3) k = 0) →
      ∀ k, rescaledField b c (dualStrategy q 0) (dualStrategy q 1) (dualStrategy q 2)
        (dualStrategy q 3) k = 0 :=
  ⟨fun I p hp => hasDerivAt_dualStrategy_neg_rescaled hp,
    fun q h0 k => by rw [rescaledField_dual, h0]⟩

/-- **The involution `p ↦ p̃` on all of `ℝ⁴`.** For every `p ∈ ℝ⁴`, the dual (`dualStrategy`) of
`p̃ = (1 - p_DD, 1 - p_DC, 1 - p_CD, 1 - p_CC)` is `p`; `p̃ ∈ [0, 1]⁴` if `p ∈ [0, 1]⁴`; `p̃ = p`
exactly when `p_CC + p_DD = 1` and `p_CD + p_DC = 1`; the midpoint `(p + p̃) / 2` lies on that
plane, and `p - p̃` is orthogonal to every vector `v` with `v_CC + v_DD = 0` and
`v_CD + v_DC = 0`.

On `[0, 1]⁴` the source states that `p ↦ p̃` reflects through that plane, fixes exactly its
points and is an involution (P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of
memory-one strategies in the repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987,
Methods, the paragraph after Proposition 2, Eq. (22)); the forms on all of `ℝ⁴` are derived
here. -/
theorem memoryOne_dualStrategy_reflection (p : Fin 4 → ℝ) :
    dualStrategy (dualStrategy p) = p ∧ (IsStrategy p → IsStrategy (dualStrategy p)) ∧
      (dualStrategy p = p ↔ p 0 + p 3 = 1 ∧ p 1 + p 2 = 1) ∧
      ((1 / 2 : ℝ) • (p + dualStrategy p)) 0 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 3 = 1 ∧
      ((1 / 2 : ℝ) • (p + dualStrategy p)) 1 + ((1 / 2 : ℝ) • (p + dualStrategy p)) 2 = 1 ∧
      ∀ v : Fin 4 → ℝ, v 0 + v 3 = 0 → v 1 + v 2 = 0 → (p - dualStrategy p) ⬝ᵥ v = 0 :=
  ⟨dualStrategy_dualStrategy p, isStrategy_dual, dualStrategy_eq_self_iff p,
    dualStrategy_reflection p⟩

/-- **Cluster points of time-reversed duals.** For every curve `p : ℝ → ℝ⁴`, `p ↦ p̃`
(`dualStrategy`) maps the cluster points of `p` as `t → ∞` onto those of `t ↦ p̃(-t)` as
`t → -∞`, and those as `t → -∞` onto those as `t → ∞`; more generally, for every filter `l` on
`ℝ`, `x` is a cluster point of `p` along `l` exactly when `x̃` is a cluster point of
`t ↦ p̃(-t)` along the image of `l` under `t ↦ -t`.

The source states that `p ↦ p̃` exchanges the limits forward and backward in time of the
solutions of the donation game (P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of
memory-one strategies in the repeated donation game", PLoS Comput. Biol. 19 (2023), e1010987,
Methods, the paragraph after Proposition 2); the forms for every curve and along every filter
are derived here. -/
theorem memoryOne_dual_clusterPoints (p : ℝ → Fin 4 → ℝ) :
    dualStrategy '' {x | MapClusterPt x atTop p} =
        {y | MapClusterPt y atBot fun t => dualStrategy (p (-t))} ∧
      dualStrategy '' {x | MapClusterPt x atBot p} =
        {y | MapClusterPt y atTop fun t => dualStrategy (p (-t))} ∧
      ∀ (l : Filter ℝ) (x : Fin 4 → ℝ), MapClusterPt x l p ↔
        MapClusterPt (dualStrategy x) (map Neg.neg l) fun t => dualStrategy (p (-t)) :=
  ⟨(image_dual_forwardLimit p).1, (image_dual_forwardLimit p).2,
    fun _ _ => mapClusterPt_dual_iff.symm⟩

end Domains.Biology.Ecology.MemoryOneAdaptiveDynamics
