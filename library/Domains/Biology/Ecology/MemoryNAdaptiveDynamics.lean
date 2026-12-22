/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness

/-!
# Adaptive dynamics of memory-n strategies

A memory-`(n + 1)` strategy is a vector `p` of cooperation probabilities indexed by the histories
of the last `n + 1` rounds (`History n`: functions `Fin (n + 1) → Fin 4`, the oldest outcome first,
with the outcomes `CC, CD, DC, DD`, own move first, numbered `0, 1, 2, 3`). Two such strategies `p`
and `q` play the Markov chain `transition p q` on histories: after the history `h` the focal player
cooperates with probability `p h` and the co-player with probability `q h̄`, independently, where
`h̄` (`swapOutcomes h`) is `h` seen by the co-player, with `CD` and `DC` exchanged; the new outcome
is appended and the oldest one dropped. The long-run payoff `longRunPayoff R S T P p q` is the
stage payoff of the latest outcome averaged over a stationary distribution of the chain, and the
adaptive dynamics `adaptiveDynamics R S T P p` is the selection gradient, whose component `h` is the
fitness gradient of the invasion fitness of mutants that differ from the resident only after `h`.

For a sequence `s` of `n` moves (`true` for `C`), let `(C s; D s)` (`historyCD s`) be the history
whose oldest outcome is `CD` and whose later outcomes are `s₁s₁, …, sₙsₙ`, both players making the
same moves, and `(D s; C s)` (`historyDC s`) the same history with oldest outcome `DC`. LaPorte,
Hilbe and Nowak's Proposition 7 says that adaptive dynamics keeps `p_(C s; D s) = p_(D s; C s)`, in
every repeated `2 × 2` game: `apply_historyCD_eq_apply_historyDC`.

## Main definitions

* `transition p q`: the outcome chain of two memory-`(n + 1)` strategies.
* `longRunPayoff R S T P p q`: the long-run payoff of `p` against `q`.
* `adaptiveDynamics R S T P p`: the adaptive dynamics vector field.

## Main results

* `apply_historyCD_eq_apply_historyDC`: in every repeated `2 × 2` game (any stage payoffs
  `R, S, T, P`), along every solution of the adaptive dynamics on an interval whose coordinates all
  lie in `(0, 1)`, the condition `p_(C s; D s) = p_(D s; C s)` holds at every time once it holds at
  one time.

## Implementation notes

The selection gradient `selectionGradient A p` of any payoff function `A` on strategies indexed by
a type `ι`, whose component `k` is the fitness gradient (`fitnessGradient`) of the invasion fitness
of mutants that differ from the resident `p` only in coordinate `k`, and the interior `IsInterior`
of `[0, 1]^ι` are stated once here; `adaptiveDynamics` here and
`MemoryOneAdaptiveDynamics.adaptiveDynamics` are both `selectionGradient` of their long-run payoff.
With one round of memory (`n = 0`) the chain is `markovMatrix` on the single outcome of each
history (`transition_comp_apply_zero`).

In the interior, where every coordinate lies in `(0, 1)`, every history follows every other one
within `n + 1` rounds with positive probability (`transition_isPrimitive`), so the stationary
distribution is unique (`eq_stationaryVector`) and is the solution of a linear system whose matrix
`systemMatrix p q` is invertible there (`stationaryVector_eq_vecMul_inv`). Moving one coordinate `h`
of the focal strategy moves that matrix by a rank-one matrix (`systemMatrix_update`), which gives
the stationary distribution along the coordinate line in closed form (`stationaryVector_update`)
and hence `ṗ_h = π_h (w_h ⬝ f)` (`adaptiveDynamics_eq`). At `p = q` the stationary distribution is
symmetric under exchanging the players (`stationaryVector_swapOutcomes`), and from `(C s; D s)` and
`(D s; C s)` the chain moves to the same histories, so
`ṗ_(C s; D s) - ṗ_(D s; C s) = K(p) (p_(D s; C s) - p_(C s; D s))` with `K` continuous in the
interior (`adaptiveDynamics_sub`, `continuousAt_invarianceFactor`), and
`MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul` gives the invariance.

## References

* P. LaPorte, C. Hilbe and M. A. Nowak, "Adaptive dynamics of memory-one strategies in the
  repeated donation game", PLoS Computational Biology 19 (2023), e1010987, Methods, "Extensions
  of the invariance result": Proposition 7 and Eqs. (40)–(44).
  https://doi.org/10.1371/journal.pcbi.1010987
-/

@[expose] public section

namespace Domains.Biology.Ecology.MemoryNAdaptiveDynamics

open Filter Matrix Set Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-! ### The selection gradient -/

section SelectionGradient

variable {ι : Type*}

-- `p` is an interior strategy: every component lies in `(0, 1)`.
def IsInterior (p : ι → ℝ) : Prop :=
  ∀ i, p i ∈ Ioo (0 : ℝ) 1

/- An interior strategy has every component in `[0, 1]`. -/
theorem mem_Icc_of_isInterior {p : ι → ℝ} (hp : IsInterior p) (i : ι) :
    p i ∈ Icc (0 : ℝ) 1 :=
  Ioo_subset_Icc_self (hp i)

variable [DecidableEq ι]

/- Hypotheses: `p` is interior and `y ∈ (0, 1)`. Then `p` with coordinate `k` replaced by `y` is
interior. -/
theorem isInterior_update {p : ι → ℝ} (hp : IsInterior p) (k : ι) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : IsInterior (Function.update p k y) := fun i => by
  rcases eq_or_ne i k with rfl | h
  · simpa using hy
  · simpa [Function.update_of_ne h] using hp i

-- The invasion fitness `s(x, y) = A(p[k ↦ y], p[k ↦ x]) - A(p[k ↦ x], p[k ↦ x])` for a payoff
-- function `A` (`A q r` is the payoff of `q` against `r`): mutants whose coordinate `k` is `y` in a
-- resident population whose coordinate `k` is `x`, all other coordinates being those of `p`.
noncomputable def coordinateInvasionFitness (A : (ι → ℝ) → (ι → ℝ) → ℝ) (p : ι → ℝ) (k : ι)
    (x y : ℝ) : ℝ :=
  A (Function.update p k y) (Function.update p k x) -
    A (Function.update p k x) (Function.update p k x)

-- The selection gradient of a payoff function `A` at `p`: component `k` is the fitness gradient
-- (`fitnessGradient`) of `coordinateInvasionFitness A p k` at `x = p_k`.
noncomputable def selectionGradient (A : (ι → ℝ) → (ι → ℝ) → ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun k => fitnessGradient (coordinateInvasionFitness A p k) (p k)

/- Component `k` of the selection gradient is the derivative of `y ↦ A(p[k ↦ y], p)` at
`y = p_k`. -/
theorem selectionGradient_apply (A : (ι → ℝ) → (ι → ℝ) → ℝ) (p : ι → ℝ) (k : ι) :
    selectionGradient A p k = deriv (fun y => A (Function.update p k y) p) (p k) := by
  simp only [selectionGradient, fitnessGradient, coordinateInvasionFitness,
    Function.update_eq_self]
  exact deriv_sub_const _

end SelectionGradient

variable {n : ℕ}

/-! ### The model -/

-- A history of the last `n + 1` outcomes, oldest first; the outcomes `CC, CD, DC, DD` (own move
-- first) are `0, 1, 2, 3`.
abbrev History (n : ℕ) := Fin (n + 1) → Fin 4

-- The co-player's view of an outcome: `CD` and `DC` exchanged.
def swapOutcome (o : Fin 4) : Fin 4 :=
  ![0, 2, 1, 3] o

-- The co-player's view of a sequence of outcomes.
def swapOutcomes {m : ℕ} (h : Fin m → Fin 4) : Fin m → Fin 4 :=
  fun i => swapOutcome (h i)

-- The probability that a player who cooperates with probability `x` makes the own move of the
-- outcome `o`.
def ownFactor (x : ℝ) (o : Fin 4) : ℝ :=
  if o = 0 ∨ o = 1 then x else 1 - x

-- The probability that a co-player who cooperates with probability `y` makes the co-player's move
-- of the outcome `o`.
def coFactor (y : ℝ) (o : Fin 4) : ℝ :=
  if o = 0 ∨ o = 2 then y else 1 - y

/-- **Outcome chain of two memory-n strategies.** For vectors `p, q` indexed by the histories of
the last `n + 1` outcomes (oldest first; `0, 1, 2, 3` are `CC, CD, DC, DD`, own move first), the
matrix on histories has entry `x · y` at `(h, h')` when `h'` is `h` with its oldest outcome dropped
and a new outcome `o` appended (`Fin.init h' = Fin.tail h`), and `0` otherwise. Here `x` is `p h`
if the own move of `o` is `C` and `1 - p h` if it is `D`, and `y` is `q h̄` if the co-player's move
of `o` is `C` and `1 - q h̄` if it is `D`, where `h̄` is `h` with `CD` and `DC` exchanged in every
outcome (the co-player's view of `h`).

Source: P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (4)
(memory one) and Methods, proof of Proposition 7 (memory `n`). -/
def transition (p q : History n → ℝ) : Matrix (History n) (History n) ℝ :=
  Matrix.of fun h h' =>
    if Fin.init h' = Fin.tail h then
      ownFactor (p h) (h' (Fin.last n)) * coFactor (q (swapOutcomes h)) (h' (Fin.last n))
    else 0

/- Exchanging the players twice gives back the outcome. -/
theorem swapOutcome_swapOutcome (o : Fin 4) : swapOutcome (swapOutcome o) = o := by
  fin_cases o <;> rfl

/- Exchanging the players twice gives back the sequence of outcomes. -/
theorem swapOutcomes_swapOutcomes {m : ℕ} (h : Fin m → Fin 4) :
    swapOutcomes (swapOutcomes h) = h := by
  funext i
  exact swapOutcome_swapOutcome (h i)

/- The focal player's factor of the mirrored outcome is the co-player's factor of the outcome. -/
theorem ownFactor_swapOutcome (x : ℝ) (o : Fin 4) : ownFactor x (swapOutcome o) = coFactor x o := by
  fin_cases o <;> simp [ownFactor, coFactor, swapOutcome]

/- The co-player's factor of the mirrored outcome is the focal player's factor of the outcome. -/
theorem coFactor_swapOutcome (x : ℝ) (o : Fin 4) : coFactor x (swapOutcome o) = ownFactor x o := by
  fin_cases o <;> simp [ownFactor, coFactor, swapOutcome]

/- The four outcomes have total probability one. -/
theorem sum_ownFactor_mul_coFactor (x y : ℝ) : ∑ o : Fin 4, ownFactor x o * coFactor y o = 1 := by
  simp [Fin.sum_univ_four, ownFactor, coFactor]
  ring

/- Summing over the histories that follow `h` is summing over the new outcome. -/
private theorem sum_ite_init_eq_tail (h : History n) (g : Fin 4 → ℝ) :
    ∑ h' : History n, (if Fin.init h' = Fin.tail h then g (h' (Fin.last n)) else 0) =
      ∑ o, g o := by
  rw [← (Fin.snocEquiv fun _ => Fin 4).sum_comp]
  simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last, Fintype.sum_prod_type]
  simp

/- Hypotheses: the entries of `p` and `q` lie in `[0, 1]`. Then the chain is row-stochastic. -/
theorem transition_mem_rowStochastic {p q : History n → ℝ} (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) : transition p q ∈ rowStochastic ℝ (History n) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun h h' => ?_, fun h => ?_⟩
  · simp only [transition, of_apply]
    split
    · apply mul_nonneg
      · unfold ownFactor
        split
        · exact (hp h).1
        · exact sub_nonneg.mpr (hp h).2
      · unfold coFactor
        split
        · exact (hq _).1
        · exact sub_nonneg.mpr (hq _).2
    · exact le_rfl
  · simp only [transition, of_apply]
    rw [sum_ite_init_eq_tail h fun o => ownFactor (p h) o * coFactor (q (swapOutcomes h)) o]
    exact sum_ownFactor_mul_coFactor _ _

/-! ### Primitivity in the interior -/

theorem transition_nonneg {p q : History n → ℝ} (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (h h' : History n) : 0 ≤ transition p q h h' :=
  (mem_rowStochastic.mp (transition_mem_rowStochastic hp hq)).1 h h'

/- Hypotheses: `p` and `q` are interior. Every allowed step has positive probability. -/
theorem transition_pos {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    {h h' : History n} (hh : Fin.init h' = Fin.tail h) : 0 < transition p q h h' := by
  simp only [transition, of_apply, hh, ite_true]
  apply mul_pos
  · unfold ownFactor
    split
    · exact (hp h).1
    · exact sub_pos.mpr (hp h).2
  · unfold coFactor
    split
    · exact (hq _).1
    · exact sub_pos.mpr (hq _).2

/- After `k ≤ n + 1` rounds every history whose first `n + 1 - k` outcomes are the last
`n + 1 - k` outcomes of `h` is reached from `h` with positive probability. -/
theorem pow_transition_pos {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    (k : ℕ) (hk : k ≤ n + 1) (h h' : History n)
    (hov : ∀ (i : Fin (n + 1)) (hi : i.val + k < n + 1), h' i = h ⟨i.val + k, hi⟩) :
    0 < (transition p q ^ k) h h' := by
  induction k generalizing h' with
  | zero =>
    have : h' = h := funext fun i => by simpa using hov i (by have := i.isLt; omega)
    subst this
    have h0 : transition p q ^ 0 = (1 : Matrix (History n) (History n) ℝ) := pow_zero _
    rw [h0, Matrix.one_apply_eq]
    exact one_pos
  | succ k ih =>
    let g : History n := Fin.cons (h ⟨k, by omega⟩) (Fin.init h')
    have hg : ∀ (i : Fin (n + 1)) (hi : i.val + k < n + 1), g i = h ⟨i.val + k, hi⟩ := by
      intro i hi
      cases i using Fin.cases with
      | zero => simp [g]
      | succ j =>
        have hi' : j.val + 1 + k < n + 1 := by simpa [Fin.val_succ] using hi
        simp only [g, Fin.cons_succ, Fin.init]
        rw [hov (Fin.castSucc j) (by simp only [Fin.val_castSucc]; omega)]
        congr 1
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
    have h1 := ih (by omega) g hg
    have h2 : 0 < transition p q g h' := transition_pos hp hq (by simp [g])
    have hpow : transition p q ^ (k + 1) = transition p q ^ k * transition p q := pow_succ _ _
    rw [hpow, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (Finset.single_le_sum (f := fun x => (transition p q ^ k) h x * transition p q x h')
        (fun x _ => mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem
          (transition_mem_rowStochastic (mem_Icc_of_isInterior hp) (mem_Icc_of_isInterior hq)) k))
          (transition_nonneg (mem_Icc_of_isInterior hp) (mem_Icc_of_isInterior hq) x h'))
        (Finset.mem_univ g))

/- Hypotheses: `p` and `q` are interior. Then the chain is primitive. -/
theorem transition_isPrimitive {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    (transition p q).IsPrimitive :=
  ⟨transition_nonneg (mem_Icc_of_isInterior hp) (mem_Icc_of_isInterior hq), n + 1, by omega,
    fun h h' => pow_transition_pos hp hq (n + 1) le_rfl h h' fun i hi => by omega⟩

/- With one round of memory (`n = 0`), the chain of `p ∘ (· 0)` against `q ∘ (· 0)` is the
memory-one outcome chain `markovMatrix p q` on the single outcome of each history. -/
theorem transition_comp_apply_zero (p q : Fin 4 → ℝ) (h h' : History 0) :
    transition (fun x => p (x 0)) (fun x => q (x 0)) h h' = markovMatrix p q (h 0) (h' 0) := by
  have hinit : Fin.init h' = Fin.tail h := funext fun i => i.elim0
  have hlast : Fin.last 0 = 0 := rfl
  simp only [transition, Matrix.of_apply, hinit, ite_true, hlast, swapOutcomes]
  generalize h 0 = o
  generalize h' 0 = o'
  fin_cases o <;> fin_cases o' <;> rfl

/-! ### Stationary distributions, payoffs and the dynamics -/

open scoped Classical in
-- A stationary distribution of the chain of `p` against `q`, chosen with `Classical.choose`
-- when `p` and `q` take values in `[0, 1]` (one exists, `exists_stationary`), and `0` otherwise.
noncomputable def stationaryVector (p q : History n → ℝ) : History n → ℝ :=
  if h : (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, q x ∈ Icc (0 : ℝ) 1 then
    Classical.choose (exists_stationary (transition_mem_rowStochastic h.1 h.2))
  else 0

/- Hypotheses: the entries of `p` and `q` lie in `[0, 1]`. Then the chosen vector is a stationary
distribution. -/
theorem stationaryVector_spec {p q : History n → ℝ} (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) :
    (∀ y, 0 ≤ stationaryVector p q y) ∧ ∑ y, stationaryVector p q y = 1 ∧
      stationaryVector p q ᵥ* transition p q = stationaryVector p q := by
  rw [stationaryVector, dite_eq_left ⟨hp, hq⟩]
  exact Classical.choose_spec (exists_stationary (transition_mem_rowStochastic hp hq))

/- In the interior, every fixed vector of total mass one is the chosen stationary
distribution. -/
theorem eq_stationaryVector {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    {v : History n → ℝ} (hv1 : ∑ y, v y = 1) (hv : v ᵥ* transition p q = v) :
    v = stationaryVector p q := by
  obtain ⟨h0, h1, h2⟩ := stationaryVector_spec (mem_Icc_of_isInterior hp)
    (mem_Icc_of_isInterior hq)
  exact (stationary_unique (transition_mem_rowStochastic (mem_Icc_of_isInterior hp)
    (mem_Icc_of_isInterior hq)) (transition_isPrimitive hp hq) h0 h1 h2 hv1 hv).symm

-- The stage payoff `(R, S, T, P)` of the most recent outcome of a history.
def lastPayoff (R S T P : ℝ) (h : History n) : ℝ :=
  payoffX R S T P (h (Fin.last n))

/-- **Long-run payoff of memory-n strategies.** For stage payoffs `R, S, T, P` after the outcomes
`CC, CD, DC, DD` and vectors `p, q` indexed by histories, the long-run payoff of `p` against `q` is
`∑ₕ vₕ f(h)`, where `f(h)` is the stage payoff of the latest outcome of `h` and `v` is a stationary
distribution of `transition p q` (`v ≥ 0`, `∑ v = 1`, `v M = v`), chosen with `Classical.choose`
when the entries of `p` and `q` lie in `[0, 1]` (any one of them when there are several), and
`v = 0` otherwise.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (5)
(memory one) and Methods, proof of Proposition 7 (`A = π(v)`); the choice among several stationary
distributions and the value outside `[0, 1]` are conventions of this definition. -/
noncomputable def longRunPayoff (R S T P : ℝ) (p q : History n → ℝ) : ℝ :=
  stationaryVector p q ⬝ᵥ lastPayoff R S T P

/-- **Adaptive dynamics of memory-n strategies.** For stage payoffs `R, S, T, P` and a vector `p`
indexed by histories, the adaptive dynamics vector field has component `h` equal to the local
fitness gradient (`fitnessGradient`) at `x = p_h` of the invasion fitness
`s(x, y) = A(p[h ↦ y], p[h ↦ x]) - A(p[h ↦ x], p[h ↦ x])`, where `A = longRunPayoff R S T P` and
`p[h ↦ y]` is `p` with the coordinate `h` replaced by `y`. The derivative in `fitnessGradient` is
`deriv`, which is `0` where the derivative does not exist, and `A` follows the conventions of
`longRunPayoff`.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (6)
(memory one) and Methods, "Extensions of the invariance result" (memory `n`); writing each
component as the fitness gradient of a one-coordinate invasion fitness is this definition's. -/
noncomputable def adaptiveDynamics (R S T P : ℝ) (p : History n → ℝ) : History n → ℝ :=
  selectionGradient (longRunPayoff R S T P) p

/-! ### The stationary distribution as the solution of a linear system -/

-- The history whose outcomes are all `CC`.
def refHistory : History n :=
  fun _ => 0

-- The matrix `I - M(p, q)` with the column of `refHistory` replaced by ones (for row-stochastic
-- `M`, `v (I - M) = 0` and `∑ v = 1` exactly when `v` times this matrix is the indicator of
-- `refHistory`).
noncomputable def systemMatrix (p q : History n → ℝ) : Matrix (History n) (History n) ℝ :=
  (1 - transition p q).updateCol refHistory fun _ => 1

/- For every `v`, `v` times the system matrix is `v - v M` with its entry at `refHistory` replaced
by `∑ v`. -/
theorem vecMul_systemMatrix (p q : History n → ℝ) (v : History n → ℝ) :
    v ᵥ* systemMatrix p q = Function.update (v - v ᵥ* transition p q) refHistory (∑ y, v y) := by
  rw [systemMatrix, vecMul_updateCol, Matrix.vecMul_sub, Matrix.vecMul_one]
  congr 1
  simp [dotProduct]

/- The entries of `v (I - M)` sum to zero. -/
theorem sum_sub_vecMul_transition {p q : History n → ℝ} (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (v : History n → ℝ) :
    ∑ y, (v - v ᵥ* transition p q) y = 0 := by
  have : ∑ y, (v ᵥ* transition p q) y = ∑ y, v y := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, sum_row_of_mem_rowStochastic (transition_mem_rowStochastic hp hq) x,
      mul_one]
  simp [Finset.sum_sub_distrib, this]

/- Hypotheses: `p` and `q` are interior. Then the system matrix is invertible. -/
theorem det_systemMatrix_ne_zero {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    (systemMatrix p q).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  rw [vecMul_systemMatrix] at hv
  have hsum : ∑ y, v y = 0 := by simpa using congrFun hv refHistory
  have hfix : v - v ᵥ* transition p q = 0 := by
    funext j
    by_cases hj : j = refHistory
    · subst hj
      have hs := sum_sub_vecMul_transition (mem_Icc_of_isInterior hp) (mem_Icc_of_isInterior hq) v
      rw [Finset.sum_eq_single_of_mem refHistory (Finset.mem_univ _) fun y _ hy => by
        simpa [Function.update_of_ne hy] using congrFun hv y] at hs
      exact hs
    · simpa [Function.update_of_ne hj] using congrFun hv j
  obtain ⟨h0, h1, h2⟩ := stationaryVector_spec (mem_Icc_of_isInterior hp)
    (mem_Icc_of_isInterior hq)
  have hw := eq_stationaryVector hp hq (v := stationaryVector p q + v)
    (by simp [Finset.sum_add_distrib, h1, hsum])
    (by rw [Matrix.add_vecMul, h2, (sub_eq_zero.mp hfix).symm])
  apply hv0
  simpa using hw

/- Hypotheses: `p` and `q` are interior. Then the determinant of the system matrix is a unit. -/
theorem isUnit_det_systemMatrix {p q : History n → ℝ} (hp : IsInterior p) (hq : IsInterior q) :
    IsUnit (systemMatrix p q).det :=
  isUnit_iff_ne_zero.mpr (det_systemMatrix_ne_zero hp hq)

/- In the interior, the stationary distribution is the indicator of `refHistory` times the
inverse of the system matrix. -/
theorem stationaryVector_eq_vecMul_inv {p q : History n → ℝ} (hp : IsInterior p)
    (hq : IsInterior q) :
    stationaryVector p q = Pi.single refHistory 1 ᵥ* (systemMatrix p q)⁻¹ := by
  obtain ⟨-, h1, h2⟩ := stationaryVector_spec (mem_Icc_of_isInterior hp)
    (mem_Icc_of_isInterior hq)
  have hB : stationaryVector p q ᵥ* systemMatrix p q = Pi.single refHistory 1 := by
    rw [vecMul_systemMatrix, h2, sub_self, h1]
    funext j
    by_cases hj : j = refHistory
    · subst hj
      simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [← hB, Matrix.vecMul_vecMul, mul_nonsing_inv _ (isUnit_det_systemMatrix hp hq),
    Matrix.vecMul_one]

/-! ### Moving one coordinate -/

-- The sign of the own move of an outcome: `1` for `C`, `-1` for `D`.
def ownSign (o : Fin 4) : ℝ :=
  if o = 0 ∨ o = 1 then 1 else -1

-- The sign of the co-player's move of an outcome: `1` for `C`, `-1` for `D`.
def coSign (o : Fin 4) : ℝ :=
  if o = 0 ∨ o = 2 then 1 else -1

/- The focal player's factor is affine in the cooperation probability, with slope `ownSign o`. -/
theorem ownFactor_eq_add (x y : ℝ) (o : Fin 4) :
    ownFactor y o = ownFactor x o + (y - x) * ownSign o := by
  unfold ownFactor ownSign
  split <;> ring

/- The co-player's factor is affine in the cooperation probability, with slope `coSign o`. -/
theorem coFactor_sub_coFactor (x y : ℝ) (o : Fin 4) :
    coFactor y o - coFactor x o = (y - x) * coSign o := by
  unfold coFactor coSign
  split <;> ring

-- The derivative of the row `h` of `M(p, q)` in `p_h`, with its entry at `refHistory` set to
-- `0`.
def rowDerivative (q : History n → ℝ) (h : History n) : History n → ℝ :=
  Function.update (fun j => if Fin.init j = Fin.tail h then
    ownSign (j (Fin.last n)) * coFactor (q (swapOutcomes h)) (j (Fin.last n)) else 0)
    refHistory 0

/- Moving the coordinate `h` of the focal strategy from `q_h` to `y` moves the system matrix by a
rank-one matrix. -/
theorem systemMatrix_update (q : History n → ℝ) (h : History n) (y : ℝ) :
    systemMatrix (Function.update q h y) q =
      systemMatrix q q - (y - q h) • vecMulVec (Pi.single h 1) (rowDerivative q h) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  simp only [systemMatrix, Matrix.updateCol_apply]
  by_cases hj : j = refHistory
  · simp [hj, rowDerivative]
  · simp only [hj, ite_false, rowDerivative, Function.update_of_ne hj, Matrix.sub_apply,
      transition, Matrix.of_apply]
    by_cases hi : i = h
    · subst hi
      simp only [Function.update_self, Pi.single_eq_same, one_mul]
      split
      · rw [ownFactor_eq_add (q i) y]
        ring
      · ring
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

/- Along a coordinate line through an interior strategy, the stationary distribution against that
strategy is an explicit rational function of the coordinate. -/
theorem stationaryVector_update {q : History n → ℝ} (hq : IsInterior q) (h : History n) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1)
    (hden : 1 - (y - q h) * (rowDerivative q h ᵥ* (systemMatrix q q)⁻¹) h ≠ 0) :
    stationaryVector (Function.update q h y) q = stationaryVector q q +
      ((y - q h) * stationaryVector q q h /
        (1 - (y - q h) * (rowDerivative q h ᵥ* (systemMatrix q q)⁻¹) h)) •
        (rowDerivative q h ᵥ* (systemMatrix q q)⁻¹) := by
  set π := stationaryVector q q with hπ
  set w := rowDerivative q h ᵥ* (systemMatrix q q)⁻¹ with hw
  set σ := (y - q h) * π h / (1 - (y - q h) * w h) with hσ
  have hint : IsInterior (Function.update q h y) := isInterior_update hq h hy
  have hπB : π ᵥ* systemMatrix q q = Pi.single refHistory 1 := by
    rw [hπ, stationaryVector_eq_vecMul_inv hq hq, Matrix.vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_det_systemMatrix hq hq), Matrix.vecMul_one]
  have hwB : w ᵥ* systemMatrix q q = rowDerivative q h := by
    rw [hw, Matrix.vecMul_vecMul, nonsing_inv_mul _ (isUnit_det_systemMatrix hq hq),
      Matrix.vecMul_one]
  have hσeq : σ * (1 - (y - q h) * w h) = (y - q h) * π h := by
    rw [hσ]
    field_simp
  have hc : (π + σ • w) ᵥ* systemMatrix (Function.update q h y) q = Pi.single refHistory 1 := by
    rw [systemMatrix_update, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec,
      dotProduct_single, mul_one,
      Matrix.add_vecMul, Matrix.smul_vecMul, hπB, hwB]
    have hcoef : σ - (y - q h) * (π + σ • w) h = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hσeq
    rw [smul_smul, add_sub_assoc, ← sub_smul, hcoef, zero_smul, add_zero]
  rw [stationaryVector_eq_vecMul_inv hint hq, ← hc, Matrix.vecMul_vecMul,
    mul_nonsing_inv _ (isUnit_det_systemMatrix hint hq), Matrix.vecMul_one]

/- In the interior, the component `h` of the adaptive dynamics is `π_h (w ⬝ f)`, for the stationary
distribution `π` of `M(q, q)`, the solution `w` of the system with right-hand side the row
derivative, and the payoffs `f` of the last outcome. -/
theorem adaptiveDynamics_eq {R S T P : ℝ} {q : History n → ℝ} (hq : IsInterior q)
    (h : History n) :
    adaptiveDynamics R S T P q h = stationaryVector q q h *
      ((rowDerivative q h ᵥ* (systemMatrix q q)⁻¹) ⬝ᵥ lastPayoff R S T P) := by
  set π := stationaryVector q q
  set w := rowDerivative q h ᵥ* (systemMatrix q q)⁻¹
  set σ : ℝ → ℝ := fun y => (y - q h) * π h / (1 - (y - q h) * w h) with hσ
  have hden : ∀ᶠ y in 𝓝 (q h), 1 - (y - q h) * w h ≠ 0 := by
    have hc : ContinuousAt (fun y => 1 - (y - q h) * w h) (q h) := by fun_prop
    exact hc.eventually_ne (by simp)
  have hev : (fun y => longRunPayoff R S T P (Function.update q h y) q) =ᶠ[𝓝 (q h)]
      fun y => π ⬝ᵥ lastPayoff R S T P + σ y * (w ⬝ᵥ lastPayoff R S T P) := by
    filter_upwards [hden, Ioo_mem_nhds (hq h).1 (hq h).2] with y hy hy'
    rw [longRunPayoff, stationaryVector_update hq h hy' hy, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  have hσd : HasDerivAt σ (π h) (q h) := by
    have hnum : HasDerivAt (fun y => (y - q h) * π h) (1 * π h) (q h) :=
      ((hasDerivAt_id' (q h)).sub_const (q h)).mul_const (π h)
    have hdenom : HasDerivAt (fun y => 1 - (y - q h) * w h) (-(1 * w h)) (q h) :=
      (((hasDerivAt_id' (q h)).sub_const (q h)).mul_const (w h)).const_sub 1
    convert hnum.fun_div hdenom (by simp) using 1
    simp
  have hd := ((hσd.mul_const (w ⬝ᵥ lastPayoff R S T P)).const_add
    (π ⬝ᵥ lastPayoff R S T P))
  rw [adaptiveDynamics, selectionGradient_apply, hev.deriv_eq, hd.deriv]

/-! ### Symmetry between the players -/

theorem init_swapOutcomes (h : History n) : Fin.init (swapOutcomes h) = swapOutcomes (Fin.init h) :=
  rfl

/- Exchanging the players commutes with dropping the oldest outcome. -/
theorem tail_swapOutcomes (h : History n) : Fin.tail (swapOutcomes h) = swapOutcomes (Fin.tail h) :=
  rfl

/- Exchanging the players is injective on sequences of outcomes. -/
theorem swapOutcomes_injective {m : ℕ} : Function.Injective (swapOutcomes (m := m)) :=
  fun h h' hh => by
    rw [← swapOutcomes_swapOutcomes h, hh, swapOutcomes_swapOutcomes]

/- Exchanging the players maps the chain of `q` against itself to itself. -/
theorem transition_swapOutcomes (q : History n → ℝ) (x x' : History n) :
    transition q q (swapOutcomes x) (swapOutcomes x') = transition q q x x' := by
  simp only [transition, Matrix.of_apply, init_swapOutcomes, tail_swapOutcomes,
    swapOutcomes_injective.eq_iff, swapOutcomes_swapOutcomes]
  split
  · change ownFactor _ (swapOutcome _) * coFactor _ (swapOutcome _) = _
    rw [ownFactor_swapOutcome, coFactor_swapOutcome, mul_comm]
  · rfl

-- The exchange of the players as a permutation of the histories.
def swapPerm : Equiv.Perm (History n) :=
  Function.Involutive.toPerm swapOutcomes swapOutcomes_swapOutcomes

/- At `p = q` the stationary distribution gives equal weight to a history and its mirror image. -/
theorem stationaryVector_swapOutcomes {q : History n → ℝ} (hq : IsInterior q) (x : History n) :
    stationaryVector q q (swapOutcomes x) = stationaryVector q q x := by
  obtain ⟨-, h1, h2⟩ := stationaryVector_spec (mem_Icc_of_isInterior hq) (mem_Icc_of_isInterior hq)
  have hsum : ∑ y, stationaryVector q q (swapOutcomes y) = 1 := by
    rw [← h1]
    exact Equiv.sum_comp swapPerm (stationaryVector q q)
  have hfix : (fun y => stationaryVector q q (swapOutcomes y)) ᵥ* transition q q =
      fun y => stationaryVector q q (swapOutcomes y) := by
    funext j
    have := congrFun h2 (swapOutcomes j)
    simp only [vecMul, dotProduct] at this ⊢
    rw [← this, ← Equiv.sum_comp swapPerm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change stationaryVector q q (swapOutcomes (swapOutcomes y)) *
        transition q q (swapOutcomes y) j =
      stationaryVector q q y * transition q q y (swapOutcomes j)
    rw [swapOutcomes_swapOutcomes, ← transition_swapOutcomes q y (swapOutcomes j),
      swapOutcomes_swapOutcomes]
  have := eq_stationaryVector hq hq hsum hfix
  exact congrFun this x

/-! ### Invariance -/

-- The outcome `CC` when both players cooperate (`true`), `DD` when both defect.
def diagonalOutcome (c : Bool) : Fin 4 :=
  if c then 0 else 3

-- The history `(C s; D s)`: the oldest outcome is `CD` and the later ones are those of the
-- sequence `s` of moves made by both players.
def historyCD (s : Fin n → Bool) : History n :=
  Fin.cons 1 fun i => diagonalOutcome (s i)

-- The history `(D s; C s)`: the oldest outcome is `DC`, the later ones as in `historyCD s`.
def historyDC (s : Fin n → Bool) : History n :=
  Fin.cons 2 fun i => diagonalOutcome (s i)

/- The co-player sees `(C s; D s)` as `(D s; C s)`. -/
theorem swapOutcomes_historyCD (s : Fin n → Bool) : swapOutcomes (historyCD s) = historyDC s := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [swapOutcomes, historyCD, historyDC, Fin.cons_succ, diagonalOutcome]
    cases s j <;> rfl

/- The co-player sees `(D s; C s)` as `(C s; D s)`. -/
theorem swapOutcomes_historyDC (s : Fin n → Bool) : swapOutcomes (historyDC s) = historyCD s := by
  rw [← swapOutcomes_historyCD, swapOutcomes_swapOutcomes]

/- `(C s; D s)` and `(D s; C s)` agree after their oldest outcome. -/
theorem tail_historyDC (s : Fin n → Bool) : Fin.tail (historyDC s) = Fin.tail (historyCD s) := by
  simp [historyCD, historyDC]

-- The pattern `±1` of `C` and `D` moves on the histories that follow `historyCD s`, with its entry
-- at `refHistory` set to `0`.
def signPattern (s : Fin n → Bool) : History n → ℝ :=
  Function.update (fun j => if Fin.init j = Fin.tail (historyCD s) then
    ownSign (j (Fin.last n)) * coSign (j (Fin.last n)) else 0) refHistory 0

/- For all `q`, the row derivatives at `(C s; D s)` and `(D s; C s)` differ by
`(q_(D s; C s) - q_(C s; D s))` times the sign pattern. -/
theorem rowDerivative_sub (q : History n → ℝ) (s : Fin n → Bool) :
    rowDerivative q (historyCD s) - rowDerivative q (historyDC s) =
      (q (historyDC s) - q (historyCD s)) • signPattern s := by
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rowDerivative, signPattern,
    swapOutcomes_historyCD, swapOutcomes_historyDC, tail_historyDC]
  by_cases hj : j = refHistory
  · subst hj
    simp
  · simp only [Function.update_of_ne hj]
    split
    · rw [← mul_sub, coFactor_sub_coFactor]
      ring
    · ring

-- The factor `K(q) = (e B(q)⁻¹)_a ((ω B(q)⁻¹) ⬝ f)` with `ṗ_a - ṗ_b = K (q_b - q_a)`, for
-- `a = historyCD s`, `b = historyDC s`, the indicator `e` of `refHistory`, the system matrix
-- `B(q)`, the pattern `ω = signPattern s` and the payoffs `f` of the last outcome.
noncomputable def invarianceFactor (R S T P : ℝ) (s : Fin n → Bool) (q : History n → ℝ) : ℝ :=
  (Pi.single refHistory 1 ᵥ* (systemMatrix q q)⁻¹) (historyCD s) *
    ((signPattern s ᵥ* (systemMatrix q q)⁻¹) ⬝ᵥ lastPayoff R S T P)

/- Hypothesis: `q` is interior. Then
`ṗ_(C s; D s) - ṗ_(D s; C s) = K(q) (q_(D s; C s) - q_(C s; D s))`. -/
theorem adaptiveDynamics_sub {R S T P : ℝ} (s : Fin n → Bool) {q : History n → ℝ}
    (hq : IsInterior q) :
    adaptiveDynamics R S T P q (historyCD s) - adaptiveDynamics R S T P q (historyDC s) =
      invarianceFactor R S T P s q * (q (historyDC s) - q (historyCD s)) := by
  rw [adaptiveDynamics_eq hq, adaptiveDynamics_eq hq, ← swapOutcomes_historyCD,
    stationaryVector_swapOutcomes hq, swapOutcomes_historyCD, ← mul_sub, ← sub_dotProduct,
    ← Matrix.sub_vecMul, rowDerivative_sub, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul,
    invarianceFactor, ← stationaryVector_eq_vecMul_inv hq hq]
  ring

/- `q ↦ M(q, q)` is continuous. -/
theorem continuous_transition_self : Continuous fun q : History n → ℝ => transition q q := by
  refine continuous_matrix fun i j => ?_
  simp only [transition, Matrix.of_apply]
  split
  · unfold ownFactor coFactor
    split_ifs <;> fun_prop
  · exact continuous_const

/- `q ↦ B(q, q)`, the system matrix, is continuous. -/
theorem continuous_systemMatrix_self : Continuous fun q : History n → ℝ => systemMatrix q q := by
  refine continuous_matrix fun i j => ?_
  simp only [systemMatrix, Matrix.updateCol_apply]
  split
  · exact continuous_const
  · simp only [Matrix.sub_apply]
    exact continuous_const.sub (continuous_transition_self.matrix_elem i j)

/- Hypothesis: `q` is interior. Then the factor `K` is continuous at `q`. -/
theorem continuousAt_invarianceFactor (R S T P : ℝ) (s : Fin n → Bool) {q : History n → ℝ}
    (hq : IsInterior q) : ContinuousAt (invarianceFactor R S T P s) q := by
  have hinv : ContinuousAt (fun q : History n → ℝ => (systemMatrix q q)⁻¹) q := by
    refine ContinuousAt.comp (g := Inv.inv) ?_ continuous_systemMatrix_self.continuousAt
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_systemMatrix_ne_zero hq hq)
  have hvec : ∀ v : History n → ℝ,
      ContinuousAt (fun q : History n → ℝ => v ᵥ* (systemMatrix q q)⁻¹) q := fun v =>
    ContinuousAt.comp (g := fun B : Matrix (History n) (History n) ℝ => v ᵥ* B)
      (continuous_const.matrix_vecMul continuous_id).continuousAt hinv
  unfold invarianceFactor
  exact ((continuous_apply (historyCD s)).continuousAt.comp (hvec _)).mul
    (ContinuousAt.comp (g := fun v : History n → ℝ => v ⬝ᵥ lastPayoff R S T P)
      (continuous_id.dotProduct continuous_const).continuousAt (hvec _))

/-- **Invariance of mirror-image responses under memory-n adaptive dynamics.** Let `R, S, T, P`
be any stage payoffs, `s` a sequence of `n` moves (`true` for `C`, `false` for `D`), and
`a = (C s; D s)`, `b = (D s; C s)` the histories of `n + 1` outcomes whose oldest outcome is `CD`,
respectively `DC`, and whose later outcomes are `s₁s₁, …, sₙsₙ`. Let `p` solve
`ṗ = adaptiveDynamics R S T P p` at every time of a preconnected set `I ⊆ ℝ` (an interval), with
every coordinate of `p(t)` in `(0, 1)`. If `p_a(t₀) = p_b(t₀)` at some `t₀ ∈ I`, then
`p_a(t) = p_b(t)` for every `t ∈ I`.

Source: P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Methods,
Proposition 7 and Eqs. (40)–(44), for memory-`(n + 1)` strategies. The source shows that the
first-order change of the payoff along `e_a - e_b` vanishes where `p_a = p_b`; the closed form of
the stationary distribution along coordinate lines, the resulting factorization of `ṗ_a - ṗ_b` and
the uniqueness argument are derived here. -/
theorem apply_historyCD_eq_apply_historyDC {R S T P : ℝ} (s : Fin n → Bool) {I : Set ℝ}
    (hIc : IsPreconnected I) {p : ℝ → History n → ℝ}
    (hp : ∀ t ∈ I, IsInterior (p t) ∧ HasDerivAt p (adaptiveDynamics R S T P (p t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : p t₀ (historyCD s) = p t₀ (historyDC s)) :
    ∀ t ∈ I, p t (historyCD s) = p t (historyDC s) := by
  have hd : ∀ t ∈ I, HasDerivAt (fun u => p u (historyCD s) - p u (historyDC s))
      (-invarianceFactor R S T P s (p t) * (p t (historyCD s) - p t (historyDC s))) t :=
    fun t ht => by
      have h := (hasDerivAt_pi.1 (hp t ht).2 (historyCD s)).sub
        (hasDerivAt_pi.1 (hp t ht).2 (historyDC s))
      rw [adaptiveDynamics_sub s (hp t ht).1] at h
      exact h.congr_deriv (by ring)
  have hg : ContinuousOn (fun t => -invarianceFactor R S T P s (p t)) I := fun t ht =>
    ((continuousAt_invarianceFactor R S T P s (hp t ht).1).comp
      (hp t ht).2.continuousAt).neg.continuousWithinAt
  intro t ht
  exact sub_eq_zero.mp
    (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul hIc hg hd ht₀ (sub_eq_zero.mpr h0) t ht)

end Domains.Biology.Ecology.MemoryNAdaptiveDynamics
