/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.ScoreSignificance.SingleSequence
public import MathlibExt.Probability.MarkovChain.AbsorptionPath
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.LinearAlgebra.Matrix.PrimitivePerron
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import MathlibExt.Probability.MarkovChain.AbsorptionProbability

/-!
# Local score p-values by Markov chain imbedding

A chain with transient states and one absorbing state has a transition matrix in block form
`Π = [[R, v], [0, 1]]`, whose powers carry the absorption probabilities in their last column:
`Πⁿ = [[Rⁿ, ∑_{j<n} Rʲ v], [0, 1]]`. For integer scores and an integer threshold `a ≥ 1`, the
local score (the best segment sum) reaches `a` exactly when a chain on `{0, …, a}` built from
Lindley's recursion has been absorbed. When the scores are moreover independent, identically
distributed and measurable, this chain is a Markov chain and the probability that the local score
reaches `a` is an entry of `∑_{j<n} Rʲ v`, computed by a vector recurrence. When, in addition, `R`
is diagonalizable over `ℂ` with an eigenvalue `0 < λ < 1` such that every other complex eigenvalue
has modulus at most some `0 ≤ ν < λ`, the probability that the local score stays below `a` is
`O(λⁿ)`, and computing the first `α` steps exactly leaves an error of order `νᵅ`.

## Main results

* `localScore_markovChainImbedding`: the block powers, the absorption probabilities of a finite
  Markov chain started at a transient state, the vector recurrence, the local score as the best
  segment sum and as the maximum of Lindley's recursion, the imbedding of `{Hₙ ≥ a}` into the
  absorption of a Markov chain on `{0, …, a}` with the exact formula for `P(Hₙ ≥ a)`, for
  independent, identically distributed, measurable integer scores and an integer `a ≥ 1`, and the
  geometric asymptotics of `Rⁱ` and of `P(Hₙ < a)` for a matrix diagonalizable over `ℂ` with an
  eigenvalue `0 < λ < 1` and a spectral gap `0 ≤ ν < λ`, without which `Rⁱ / λⁱ` need not
  converge, even for the transient block of an absorbing stochastic matrix. A primitive matrix on a
  nonempty index type has an eigenvalue `λ > 0` with such a gap `0 ≤ ν < λ`; `λ < 1` and
  diagonalizability are separate assumptions of the asymptotics. In the time-counting monad
  `Cslib.Algorithms.Lean.TimeM`, Kadane's algorithm returns, for `n ≥ 1` scores, the largest sum
  `m` of a nonempty run of consecutive scores at a charge of `3 (n - 1)` operations; the local
  score is `max(0, m)`, and that final comparison is outside the charge. `n` steps of the vector
  recurrence on an `a × a` block cost `n (a² + a)` operations.

## Implementation notes

The local score and Lindley's recursion are `maxSegScore` and `lindley` of
`Cslib.Bioinformatics.Alignment.ScoreSignificance.SingleSequence`; that module characterizes the
local score by `walkMax_nonneg`, `walkMax_le_maxSegScore`, `sum_le_maxSegScore_of_infix` and
`exists_infix_sum_eq_maxSegScore`, and relates the two by `maxSegScore_eq_max_lindley`. Markov
chains are `MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain`, on the states
`0, …, M` with the absorbing state last; their absorption probabilities come from
`IsFiniteMarkovChain.measureReal_eq_matPow` and `IsFiniteMarkovChain.ae_stay_of_prob_eq_one`. For
independent, identically distributed, measurable integer scores and an integer `a ≥ 1`, the
local-score chain is a Markov chain for the filtration of the scores already read. The Perron root
of a primitive matrix on a nonempty index type and its spectral gap come from
`Matrix.IsPrimitive.exists_perron_projection`.

Times are counted from `0`: the chain `X₁, X₂, …` started at `s` is `X 0, X 1, …` with
`X 0 = s` almost surely, and the scores `S₁, …, Sₙ` are `S 0, …, S (n - 1)`. The largest
eigenvalue `λ` and the second largest eigenvalue modulus `ν < λ` are read with complex
eigenvalues: `λ` is an eigenvalue and every other eigenvalue has modulus at most `ν`. The error
of order `νᵅ` after `α` exact steps is read as the bound `C νᵅ λⁿ⁻ᵅ` on
`|P(Hₙ < a) - λⁿ⁻ᵅ P(H_α < a)|`, with a constant `C` that is not made explicit. The block powers
hold for every `n`, `n = 0` included. Rounding errors are outside the model.

## References

* [G. Nuel, *Effective p-value computations using Finite Markov Chain Imbedding (FMCI):
  application to local score and to pattern statistics* (not read; unverified)][nuel2006effective]
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Bioinformatics.Alignment.ScoreSignificance.MarkovChainImbedding

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open Cslib.Bioinformatics.Alignment.ScoreSignificance.SingleSequence
open MathlibExt.Probability.FiniteMarkovChain

/-! ## The chain of a local score -/

-- One step of the local-score chain on `{0, …, a}`: the state `a` is absorbing; from `u < a` the
-- Lindley value `max 0 (u + x)` is kept when it is below `a` and recorded as `a` otherwise.
def lumpedStep (a : ℕ) (u : Fin (a + 1)) (x : ℤ) : Fin (a + 1) :=
  if h : u = Fin.last a ∨ (a : ℤ) ≤ max 0 ((u : ℤ) + x) then Fin.last a
  else ⟨(max 0 ((u : ℤ) + x)).toNat, by omega⟩

-- The local-score chain driven by the scores `S 0, S 1, …`: it starts at `0` and takes one
-- `lumpedStep` per score.
def lumpedChain {Ω : Type*} (a : ℕ) (S : ℕ → Ω → ℤ) : ℕ → Ω → Fin (a + 1)
  | 0, _ => 0
  | k + 1, ω => lumpedStep a (lumpedChain a S k ω) (S k ω)

-- The transition matrix of the local-score chain for scores distributed as `X` under `μ`: the
-- probability that one step leads from `u` to `w`.
noncomputable def lumpedMatrix {Ω : Type*} [MeasurableSpace Ω] (a : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℤ) (hX : Measurable X) : StochasticMatrix a where
  prob u w := μ.real {ω | lumpedStep a u (X ω) = w}
  nonneg _ _ := measureReal_nonneg
  row_sum u := by
    have hf : Measurable fun ω => lumpedStep a u (X ω) :=
      (measurable_of_countable (lumpedStep a u)).comp hX
    have h := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ : Finset (Fin (a + 1)))
      (f := fun ω => lumpedStep a u (X ω)) fun y _ => hf (measurableSet_singleton y)
    rw [Finset.coe_univ, Set.preimage_univ, probReal_univ] at h
    exact h

/-! ## Transient block, diagonalizability and spectral gap -/

-- The transient block `R` of a transition matrix on `{0, …, M}` whose last state `M` absorbs:
-- the transition probabilities among the states `0, …, M - 1`.
def transientBlock {M : ℕ} (P : StochasticMatrix M) : Matrix (Fin M) (Fin M) ℝ :=
  fun s t => P.prob s.castSucc t.castSucc

-- The absorption column `v`: the probability of a step from a state `s < M` into `M`.
def absorptionColumn {M : ℕ} (P : StochasticMatrix M) : Fin M → ℝ :=
  fun s => P.prob s.castSucc (Fin.last M)

-- `R` is diagonalizable over `ℂ`: it is similar to a diagonal matrix by an invertible matrix.
def IsComplexDiagonalizable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) :
    Prop :=
  ∃ (Q : Matrix ι ι ℂ) (d : ι → ℂ), IsUnit Q ∧ R.map (algebraMap ℝ ℂ) = Q * diagonal d * Q⁻¹

-- `lam` is a complex eigenvalue of `R`, and every other complex eigenvalue has modulus at most
-- `ν`.
def HasEigenvalueGap {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (lam ν : ℝ) : Prop :=
  (lam : ℂ) ∈ spectrum ℂ (R.map (algebraMap ℝ ℂ)) ∧
    ∀ z ∈ spectrum ℂ (R.map (algebraMap ℝ ℂ)), z ≠ lam → ‖z‖ ≤ ν

/-- **The vector recurrence with an operation count.** Let $\iota$ be a finite index set with
$k$ elements, $R$ a real $\iota \times \iota$ matrix, $w$ a real vector indexed by $\iota$, and
$n$ a natural number. Write $x_0 = w$ and $x_{j+1} = R x_j$. The computation runs $n$ steps of
this recurrence and returns the pair $(x_n, x_0 + x_1 + \dots + x_{n-1})$, the empty sum being
the zero vector. Each step computes the product $R x_j$ and adds $x_j$ to the sum, and is charged
$k^2 + k$ operations: one for each entry of $R$ and one for each entry of $x_j$. Nothing else is
charged.

The cost model is CSLib's tick counting in `Cslib.Algorithms.Lean.TimeM`. -/
@[no_expose] def timedRecurrence {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (w : ι → ℝ) : ℕ → Cslib.Algorithms.Lean.TimeM ℕ ((ι → ℝ) × (ι → ℝ))
  | 0 => pure (w, 0)
  | n + 1 => do
      let p ← timedRecurrence R w n
      Cslib.Algorithms.Lean.TimeM.tick (Fintype.card ι ^ 2 + Fintype.card ι)
      pure (R *ᵥ p.1, p.2 + p.1)

attribute [nolint docBlame] lumpedStep lumpedChain lumpedMatrix transientBlock
  absorptionColumn IsComplexDiagonalizable HasEigenvalueGap

/-! ## Block powers and absorption -/

private theorem fromBlocks_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (v : ι → ℝ) (n : ℕ) :
    fromBlocks R (replicateCol Unit v) (0 : Matrix Unit ι ℝ) (1 : Matrix Unit Unit ℝ) ^ n =
      fromBlocks (R ^ n) (replicateCol Unit (∑ j ∈ range n, R ^ j *ᵥ v)) 0 1 := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sum_range_zero, ← fromBlocks_one]
    congr 1
  | succ n ih =>
    rw [pow_succ, ih, fromBlocks_multiply]
    congr 1
    · simp [pow_succ]
    · ext i j
      simp [sum_range_succ, Matrix.mul_apply, mulVec, dotProduct, add_comm]
    · simp
    · simp

-- the rows of `Pⁿ` at the transient states, in terms of the transient block
private theorem toMatrix_pow_castSucc {M : ℕ} {P : StochasticMatrix M}
    (hP : P.prob (Fin.last M) (Fin.last M) = 1) (n : ℕ) (s : Fin M) :
    (∀ t : Fin M, (P.toMatrix ^ n) s.castSucc t.castSucc = (transientBlock P ^ n) s t) ∧
      (P.toMatrix ^ n) s.castSucc (Fin.last M) =
        (∑ j ∈ range n, transientBlock P ^ j *ᵥ absorptionColumn P) s := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun t => ?_, ?_⟩
    · simp [Matrix.one_apply, Fin.castSucc_inj]
    · simp [Fin.castSucc_ne_last]
  | succ n ih =>
    have hT : ∀ i j, P.toMatrix i j = P.prob i j := fun _ _ => rfl
    -- an absorbing last state is never left
    have hlast : ∀ t : Fin M, P.prob (Fin.last M) t.castSucc = 0 := fun t => by
      simpa [Fin.castSucc_ne_last, StochasticMatrix.toMatrix] using
        Matrix.apply_of_absorbing P.toMatrix_mem_rowStochastic hP t.castSucc
    refine ⟨fun t => ?_, ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, pow_succ, Matrix.mul_apply]
      simp only [(ih s).1, hT, hlast, mul_zero, add_zero]
      rfl
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, (ih s).2, sum_range_succ]
      simp only [(ih s).1, hT, hP, mul_one, Finset.sum_apply]
      rw [add_comm]
      simp [mulVec, dotProduct, absorptionColumn]

private theorem absorption_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {M : ℕ} (P : StochasticMatrix M) (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → Fin (M + 1)) (hX : IsFiniteMarkovChain X P ℱ μ)
    (hP : P.prob (Fin.last M) (Fin.last M) = 1) (s : Fin M)
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = s.castSucc) (n : ℕ) (hn : 1 ≤ n) :
    μ.real {ω | ∃ t < n, X t ω = Fin.last M} =
        (∑ j ∈ range (n - 1), transientBlock P ^ j *ᵥ absorptionColumn P) s ∧
      μ.real {ω | ∀ t < n, X t ω ≠ Fin.last M} = (transientBlock P ^ (n - 1) *ᵥ 1) s := by
  have hmeas : ∀ t, Measurable (X t) := fun t => (hX.adapted t).mono (ℱ.le t) le_rfl
  -- once at `M` the chain stays there, so absorption by time `n` is `X (n - 1) = M`
  have hstay : ∀ᵐ ω ∂μ, ∀ t, X t ω = Fin.last M → X (t + 1) ω = Fin.last M :=
    ae_all_iff.2 fun t => hX.ae_stay_of_prob_eq_one hP t
  have hset : {ω | ∃ t < n, X t ω = Fin.last M} =ᵐ[μ] {ω | X (n - 1) ω = Fin.last M} := by
    filter_upwards [hstay] with ω hω
    constructor
    · rintro ⟨t, ht, hXt⟩
      obtain ⟨k, hk⟩ : ∃ k, n - 1 = t + k := ⟨n - 1 - t, by omega⟩
      rw [hk]
      clear hk
      induction k with
      | zero => exact hXt
      | succ k ihk => exact hω _ ihk
    · intro h
      exact ⟨n - 1, by omega, h⟩
  have hA : MeasurableSet {ω | ∃ t < n, X t ω = Fin.last M} := by
    have h : {ω | ∃ t < n, X t ω = Fin.last M} =
        ⋃ t ∈ Finset.range n, {ω | X t ω = Fin.last M} := by
      ext ω
      simp
    rw [h]
    exact Finset.measurableSet_biUnion _ fun t _ => hmeas t (measurableSet_singleton _)
  have habs : μ.real {ω | ∃ t < n, X t ω = Fin.last M} =
      (∑ j ∈ range (n - 1), transientBlock P ^ j *ᵥ absorptionColumn P) s := by
    rw [measureReal_congr hset, hX.measureReal_eq_matPow h0, StochasticMatrix.matPow_eq_pow]
    exact (toMatrix_pow_castSucc hP (n - 1) s).2
  refine ⟨habs, ?_⟩
  have hcompl : {ω | ∀ t < n, X t ω ≠ Fin.last M} = {ω | ∃ t < n, X t ω = Fin.last M}ᶜ := by
    ext ω
    simp
  rw [hcompl, measureReal_compl hA, probReal_univ, habs]
  have hrow : ∑ k, (P.toMatrix ^ (n - 1)) s.castSucc k = 1 := by
    have := StochasticMatrix.matPow_row_sum P (n - 1) s.castSucc
    simpa [StochasticMatrix.matPow_eq_pow] using this
  rw [Fin.sum_univ_castSucc, (toMatrix_pow_castSucc hP (n - 1) s).2] at hrow
  simp only [(toMatrix_pow_castSucc hP (n - 1) s).1] at hrow
  rw [← hrow]
  simp [mulVec, dotProduct]

private theorem mulVec_pow_of_rec {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (w : ι → ℝ) (x : ℕ → ι → ℝ) (h0 : x 0 = w) (hs : ∀ j, x (j + 1) = R *ᵥ x j) :
    ∀ j, x j = R ^ j *ᵥ w := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih => rw [hs, ih, mulVec_mulVec, pow_succ']

/-! ## The local score and its chain -/

-- a sequence obeying Lindley's recursion along `l` is the reflected walk of the prefixes of `l`
private theorem eq_lindley_take (l : List ℝ) (U : ℕ → ℝ) (h0 : U 0 = 0)
    (hs : ∀ j (hj : j < l.length), U (j + 1) = max 0 (U j + l[j])) :
    ∀ j ≤ l.length, U j = lindley (l.take j) := by
  intro j hj
  induction j with
  | zero => simp [h0, lindley]
  | succ j ih =>
    have hj' : j < l.length := by omega
    rw [hs j hj', ih hj'.le, ← List.take_concat_get hj', List.concat_eq_append, lindley, lindley,
      ProbabilityTheory.ReflectedWalk.endpoint_concat]

private theorem lindley_rec_max (l : List ℝ) (U : ℕ → ℝ) (h0 : U 0 = 0)
    (hs : ∀ j (hj : j < l.length), U (j + 1) = max 0 (U j + l[j])) :
    (∀ j ≤ l.length, U j ≤ maxSegScore l) ∧ ∃ j ≤ l.length, U j = maxSegScore l := by
  have hU := eq_lindley_take l U h0 hs
  obtain ⟨hle, p, hp, hpeq⟩ := maxSegScore_eq_max_lindley l
  refine ⟨fun j hj => ?_, p.length, hp.length_le, ?_⟩
  · rw [hU j hj]
    exact hle _ (List.take_prefix j l)
  · rw [hU _ hp.length_le, ← List.prefix_iff_eq_take.1 hp, hpeq]

-- the local score of the first `n` scores is the largest reflected-walk value up to `n`
private theorem maxSegScore_range (g : ℕ → ℝ) (n : ℕ) :
    (∀ j ≤ n, lindley ((List.range j).map g) ≤ maxSegScore ((List.range n).map g)) ∧
      ∃ j ≤ n, lindley ((List.range j).map g) = maxSegScore ((List.range n).map g) := by
  have h := lindley_rec_max ((List.range n).map g) (fun j => lindley ((List.range j).map g))
    (by simp [lindley]) (fun j hj => by
      simpa [List.range_succ, lindley] using
        ProbabilityTheory.ReflectedWalk.endpoint_concat ((List.range j).map g) (g j))
  simpa using h

-- the chain is the reflected walk, frozen at `a` once the walk has reached `a`
private theorem lumpedChain_val {Ω : Type*} (a : ℕ) (ha : 0 < a) (S : ℕ → Ω → ℤ) (ω : Ω)
    (n : ℕ) :
    ((lumpedChain a S n ω : ℕ) : ℝ) =
      if ∃ j ≤ n, (a : ℝ) ≤ lindley ((List.range j).map fun k => (S k ω : ℝ)) then (a : ℝ)
      else lindley ((List.range n).map fun k => (S k ω : ℝ)) := by
  set g : ℕ → ℝ := fun k => (S k ω : ℝ)
  induction n with
  | zero =>
    have hc : ¬ ∃ j ≤ 0, (a : ℝ) ≤ lindley ((List.range j).map g) := by
      rintro ⟨j, hj, h⟩
      obtain rfl : j = 0 := by omega
      have : (a : ℝ) ≤ 0 := by simpa [lindley] using h
      have : (0 : ℝ) < a := by exact_mod_cast ha
      linarith
    rw [ite_eq_right hc]
    simp [lumpedChain, lindley]
  | succ n ih =>
    by_cases hc : ∃ j ≤ n, (a : ℝ) ≤ lindley ((List.range j).map g)
    · rw [ite_eq_left hc] at ih
      have hlast : lumpedChain a S n ω = Fin.last a := Fin.ext (by exact_mod_cast ih)
      obtain ⟨j, hj, h⟩ := hc
      rw [ite_eq_left ⟨j, by omega, h⟩]
      simp [lumpedChain, lumpedStep, hlast]
    · rw [ite_eq_right hc] at ih
      have hlt : lindley ((List.range n).map g) < a := by
        by_contra h
        exact hc ⟨n, le_rfl, not_lt.1 h⟩
      set u := lumpedChain a S n ω with hu
      have hne : u ≠ Fin.last a := by
        intro h
        rw [h, Fin.val_last] at ih
        linarith
      have hcast : (((max 0 ((u : ℤ) + S n ω) : ℤ)) : ℝ) =
          lindley ((List.range (n + 1)).map g) := by
        have hU : lindley ((List.range (n + 1)).map g) =
            max 0 (lindley ((List.range n).map g) + g n) := by
          simpa [List.range_succ, lindley] using
            ProbabilityTheory.ReflectedWalk.endpoint_concat ((List.range n).map g) (g n)
        rw [hU, ← ih]
        push_cast
        rfl
      by_cases hle : (a : ℤ) ≤ max 0 ((u : ℤ) + S n ω)
      · have hc' : ∃ j ≤ n + 1, (a : ℝ) ≤ lindley ((List.range j).map g) :=
          ⟨n + 1, le_rfl, by rw [← hcast]; exact_mod_cast hle⟩
        rw [ite_eq_left hc']
        have : lumpedChain a S (n + 1) ω = Fin.last a := by
          simp only [lumpedChain, ← hu, lumpedStep, hle, or_true, dite_true]
        rw [this, Fin.val_last]
      · have hc' : ¬ ∃ j ≤ n + 1, (a : ℝ) ≤ lindley ((List.range j).map g) := by
          rintro ⟨j, hj, h⟩
          rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
          · exact hc ⟨j, by omega, h⟩
          · obtain rfl : j = n + 1 := by omega
            rw [← hcast] at h
            exact hle (by exact_mod_cast h)
        rw [ite_eq_right hc', ← hcast]
        have hval : ((lumpedChain a S (n + 1) ω : ℕ) : ℤ) = max 0 ((u : ℤ) + S n ω) := by
          simp only [lumpedChain, ← hu, lumpedStep, hne, hle, or_self, dite_false]
          exact Int.toNat_of_nonneg (le_max_left _ _)
        rw [← hval]
        push_cast
        rfl

private theorem le_maxSegScore_iff {Ω : Type*} (a : ℕ) (ha : 0 < a) (S : ℕ → Ω → ℤ) (ω : Ω)
    (n : ℕ) :
    (a : ℝ) ≤ maxSegScore ((List.range n).map fun k => (S k ω : ℝ)) ↔
      lumpedChain a S n ω = Fin.last a := by
  have hv := lumpedChain_val a ha S ω n
  obtain ⟨hle, j, hj, hjeq⟩ := maxSegScore_range (fun k => (S k ω : ℝ)) n
  constructor
  · intro h
    have hc : ∃ j ≤ n, (a : ℝ) ≤ lindley ((List.range j).map fun k => (S k ω : ℝ)) :=
      ⟨j, hj, hjeq ▸ h⟩
    rw [ite_eq_left hc] at hv
    exact Fin.ext (by exact_mod_cast hv)
  · intro h
    rw [h, Fin.val_last] at hv
    by_cases hc : ∃ j ≤ n, (a : ℝ) ≤ lindley ((List.range j).map fun k => (S k ω : ℝ))
    · obtain ⟨i, hi, hia⟩ := hc
      exact hia.trans (hle i hi)
    · rw [ite_eq_right hc] at hv
      exact (hc ⟨n, le_rfl, hv.le⟩).elim

-- the chain never leaves `a`
private theorem lumpedChain_stays {Ω : Type*} (a : ℕ) (S : ℕ → Ω → ℤ) (ω : Ω) {t n : ℕ}
    (htn : t ≤ n) (ht : lumpedChain a S t ω = Fin.last a) : lumpedChain a S n ω = Fin.last a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htn
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [← add_assoc]
    simp [lumpedChain, lumpedStep, ih (by omega)]

private theorem lumpedChain_isFiniteMarkovChain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Ω → ℤ) (hS : ∀ i, Measurable (S i))
    (hind : iIndepFun S μ) (hid : ∀ i, IdentDistrib (S i) (S 0) μ μ) (a : ℕ) :
    ∃ ℱ : Filtration ℕ mΩ,
      IsFiniteMarkovChain (lumpedChain a S) (lumpedMatrix a μ (S 0) (hS 0)) ℱ μ := by
  -- the σ-algebra of the scores read before time `n`
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n => ⨆ k ∈ Set.Iio n, MeasurableSpace.comap (S k) inferInstance
      mono' := fun i j hij => biSup_mono fun k hk => lt_of_lt_of_le hk hij
      le' := fun n => iSup₂_le fun k _ => (hS k).comap_le }
  have hSmeas : ∀ n, Measurable[ℱ (n + 1)] (S n) := fun n =>
    measurable_iff_comap_le.2 (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
  have hadapted : ∀ n, Measurable[ℱ n] (lumpedChain a S n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hpair : Measurable[ℱ (n + 1)] fun ω => (lumpedChain a S n ω, S n ω) :=
        (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl).prodMk (hSmeas n)
      exact (measurable_of_countable fun p : Fin (a + 1) × ℤ => lumpedStep a p.1 p.2).comp hpair
  have hmeasV : ∀ n, Measurable (lumpedChain a S n) := fun n =>
    (hadapted n).mono (ℱ.le n) le_rfl
  refine ⟨ℱ, hadapted, fun n j => ?_⟩
  -- the past is independent of the next score
  have hindep : Indep (ℱ n) (MeasurableSpace.comap (S n) inferInstance) μ := by
    have h := indep_iSup_of_disjoint (m := fun k => MeasurableSpace.comap (S k) inferInstance)
      (fun k => (hS k).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
      (S := Set.Iio n) (T := {n}) (Set.disjoint_singleton_right.2 (lt_irrefl n))
    have e : (⨆ k ∈ ({n} : Set ℕ),
        MeasurableSpace.comap (S k) (inferInstance : MeasurableSpace ℤ)) =
        MeasurableSpace.comap (S n) inferInstance := by simp
    rw [e] at h
    exact h
  set P := lumpedMatrix a μ (S 0) (hS 0)
  set V := lumpedChain a S
  have hVsucc : ∀ ω, V (n + 1) ω = lumpedStep a (V n ω) (S n ω) := fun _ => rfl
  -- the scores that take one step from `u` to `j`
  set B : Fin (a + 1) → Set ℤ := fun u => {x | lumpedStep a u x = j}
  have hB : ∀ u, MeasurableSet (B u) := fun u => (Set.to_countable _).measurableSet
  have hstep : ∀ A : Set Ω, MeasurableSet[ℱ n] A → ∀ u,
      μ.real (A ∩ {ω | V n ω = u} ∩ S n ⁻¹' B u) =
        μ.real (A ∩ {ω | V n ω = u}) * P.prob u j := by
    intro A hA u
    have hAu : MeasurableSet[ℱ n] (A ∩ {ω | V n ω = u}) :=
      hA.inter (hadapted n (measurableSet_singleton u))
    have hSB : MeasurableSet[MeasurableSpace.comap (S n) inferInstance] (S n ⁻¹' B u) :=
      ⟨B u, hB u, rfl⟩
    have h1 := (Indep_iff _ _ μ).1 hindep _ _ hAu hSB
    have h2 : μ (S n ⁻¹' B u) = μ (S 0 ⁻¹' B u) := (hid n).measure_mem_eq (hB u)
    simp only [measureReal_def, h1, h2, ENNReal.toReal_mul]
    rfl
  have hprob_le : ∀ u, P.prob u j ≤ 1 := fun u =>
    (P.row_sum u) ▸ Finset.single_le_sum (fun w _ => P.nonneg u w) (Finset.mem_univ j)
  have hg_meas : Measurable[ℱ n] fun ω => P.prob (V n ω) j :=
    (measurable_of_countable fun u => P.prob u j).comp (hadapted n)
  have hf_meas : Measurable fun ω => if V (n + 1) ω = j then (1 : ℝ) else 0 :=
    (measurable_of_countable fun u : Fin (a + 1) => if u = j then (1 : ℝ) else 0).comp
      (hmeasV (n + 1))
  have hf_int : Integrable (fun ω => if V (n + 1) ω = j then (1 : ℝ) else 0) μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    split_ifs <;> simp
  have hg_int : Integrable (fun ω => P.prob (V n ω) j) μ := by
    refine Integrable.of_bound (hg_meas.mono (ℱ.le n) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (P.nonneg _ _)]
    exact hprob_le _
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) hf_int
    (fun _ _ _ => hg_int.integrableOn) (fun A hA _ => ?_)
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  have hA' : MeasurableSet A := ℱ.le n A hA
  have hVu : ∀ u, MeasurableSet {ω | V n ω = u} := fun u =>
    hmeasV n (measurableSet_singleton u)
  -- the right side is the probability of `A ∩ {V (n + 1) = j}`
  have hright : ∫ ω in A, (if V (n + 1) ω = j then (1 : ℝ) else 0) ∂μ =
      μ.real (A ∩ {ω | V (n + 1) ω = j}) := by
    have : (fun ω => if V (n + 1) ω = j then (1 : ℝ) else 0) =
        Set.indicator {ω | V (n + 1) ω = j} fun _ => 1 := by
      funext ω
      simp [Set.indicator_apply]
    have hE : MeasurableSet {ω | V (n + 1) ω = j} := hmeasV (n + 1) (measurableSet_singleton j)
    rw [this, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  -- the left side, split by the value of `V n`
  have hleft : ∫ ω in A, P.prob (V n ω) j ∂μ =
      ∑ u, μ.real (A ∩ {ω | V n ω = u}) * P.prob u j := by
    have : (fun ω => P.prob (V n ω) j) =
        fun ω => ∑ u, Set.indicator {ω | V n ω = u} (fun _ => P.prob u j) ω := by
      funext ω
      simp [Set.indicator_apply]
    rw [this, integral_finsetSum _ fun u _ =>
      ((integrable_const _).indicator (hVu u)).integrableOn]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [setIntegral_indicator (hVu u), setIntegral_const, smul_eq_mul]
  rw [hleft, hright]
  have hunion : A ∩ {ω | V (n + 1) ω = j} =
      ⋃ u ∈ (Finset.univ : Finset (Fin (a + 1))), A ∩ {ω | V n ω = u} ∩ S n ⁻¹' B u := by
    ext ω
    simp [hVsucc, B]
  rw [hunion, measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun u _ => (hstep A hA u).symm
  · intro u _ u' _ huu'
    refine Set.disjoint_left.2 fun ω hω hω' => huu' ?_
    exact hω.1.2.symm.trans hω'.1.2
  · exact fun u _ => (hA'.inter (hVu u)).inter ((hS n) (hB u))

/-! ## Spectral asymptotics -/

private theorem pow_asymptotics {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (lam ν : ℝ) (hR : IsComplexDiagonalizable R) (hlam : 0 < lam) (hν : 0 ≤ ν) (hνlam : ν < lam)
    (hgap : HasEigenvalueGap R lam ν) :
    ∃ Rinf : Matrix ι ι ℝ, Tendsto (fun i : ℕ => (lam ^ i)⁻¹ • R ^ i) atTop (𝓝 Rinf) ∧
      ∃ C, ∀ i s t, |(R ^ i - lam ^ i • Rinf) s t| ≤ C * ν ^ i := by
  obtain ⟨Q, d, hQ, hRQ⟩ := hR
  -- the eigenvalues are the diagonal entries, and the powers are conjugate to diagonal ones
  have hspec : spectrum ℂ (Q * diagonal d * Q⁻¹) = Set.range d := by
    simpa [Matrix.coe_units_inv] using
      spectrum.units_conjugate (R := ℂ) (a := diagonal d) (u := hQ.unit)
  have hconj : ∀ i : ℕ, (Q * diagonal d * Q⁻¹) ^ i = Q * diagonal (d ^ i) * Q⁻¹ := fun i => by
    simpa [Matrix.diagonal_pow, Matrix.coe_units_inv] using Units.conj_pow hQ.unit (diagonal d) i
  have hd : ∀ k, d k ≠ lam → ‖d k‖ ≤ ν := fun k hk =>
    hgap.2 _ (by rw [hRQ, hspec]; exact ⟨k, rfl⟩) hk
  set e : ι → ℂ := fun k => if d k = lam then 1 else 0 with he
  set RinfC : Matrix ι ι ℂ := Q * diagonal e * Q⁻¹ with hRinfC
  set C : ℝ := ∑ s, ∑ t, ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t‖ with hC
  have hpow : ∀ i, (R ^ i).map (algebraMap ℝ ℂ) = Q * diagonal (d ^ i) * Q⁻¹ := fun i => by
    rw [Matrix.map_pow, hRQ, hconj]
  -- the complex error matrix, entry by entry
  have hdiffC : ∀ i s t, ((R ^ i) s t : ℂ) - (lam : ℂ) ^ i * RinfC s t =
      ∑ k, Q s k * (if d k = lam then 0 else d k ^ i) * Q⁻¹ k t := by
    intro i s t
    have h1 : ((R ^ i) s t : ℂ) = (Q * diagonal (d ^ i) * Q⁻¹) s t := by
      rw [← hpow]
      rfl
    -- an entry of `Q * diagonal f * Q⁻¹`
    have hentry (f : ι → ℂ) : (Q * diagonal f * Q⁻¹) s t = ∑ k, Q s k * f k * Q⁻¹ k t := by
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    rw [h1, hRinfC, hentry, hentry, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : d k = lam
    · simp only [he, ite_eq_left hk, Pi.pow_apply]
      rw [hk]
      ring
    · simp only [he, ite_eq_right hk, Pi.pow_apply]
      ring
  have hCst : ∀ s t, ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t‖ ≤ C := fun s t => by
    have h1 : ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t‖ ≤ ∑ t', ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t'‖ :=
      Finset.single_le_sum (f := fun t' => ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t'‖)
        (fun t' _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ t)
    have h2 : ∑ t', ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t'‖ ≤ C :=
      Finset.single_le_sum (f := fun s' => ∑ t', ∑ k, ‖Q s' k‖ * ‖Q⁻¹ k t'‖)
        (fun s' _ => Finset.sum_nonneg fun t' _ => Finset.sum_nonneg fun k _ => by positivity)
        (Finset.mem_univ s)
    exact h1.trans h2
  have hboundC : ∀ i s t, ‖((R ^ i) s t : ℂ) - (lam : ℂ) ^ i * RinfC s t‖ ≤ C * ν ^ i := by
    intro i s t
    rw [hdiffC]
    calc ‖∑ k, Q s k * (if d k = lam then 0 else d k ^ i) * Q⁻¹ k t‖
        ≤ ∑ k, ‖Q s k * (if d k = lam then 0 else d k ^ i) * Q⁻¹ k t‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖Q s k‖ * ‖Q⁻¹ k t‖ * ν ^ i := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul]
        have hk : ‖(if d k = lam then 0 else d k ^ i : ℂ)‖ ≤ ν ^ i := by
          split_ifs with h
          · simp only [norm_zero]
            positivity
          · rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hd k h) i
        calc ‖Q s k‖ * ‖(if d k = lam then 0 else d k ^ i : ℂ)‖ * ‖Q⁻¹ k t‖
            ≤ ‖Q s k‖ * ν ^ i * ‖Q⁻¹ k t‖ := by gcongr
          _ = ‖Q s k‖ * ‖Q⁻¹ k t‖ * ν ^ i := by ring
      _ = (∑ k, ‖Q s k‖ * ‖Q⁻¹ k t‖) * ν ^ i := by rw [Finset.sum_mul]
      _ ≤ C * ν ^ i := by gcongr; exact hCst s t
  set Rinf : Matrix ι ι ℝ := RinfC.map Complex.re with hRinf
  have hbound : ∀ i s t, |(R ^ i - lam ^ i • Rinf) s t| ≤ C * ν ^ i := by
    intro i s t
    have : (R ^ i - lam ^ i • Rinf) s t =
        (((R ^ i) s t : ℂ) - (lam : ℂ) ^ i * RinfC s t).re := by
      simp [hRinf, Complex.sub_re, Complex.mul_re, ← Complex.ofReal_pow]
    rw [this]
    exact (Complex.abs_re_le_norm _).trans (hboundC i s t)
  refine ⟨Rinf, ?_, C, hbound⟩
  -- `Rⁱ / lamⁱ - Rinf` is at most `C (ν / lam)ⁱ` entrywise
  refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun t => ?_
  have hq : Tendsto (fun i : ℕ => C * (ν / lam) ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hν hlam.le)
      ((div_lt_one hlam).2 hνlam)).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hq)
  have hlami : 0 < lam ^ i := pow_pos hlam i
  have heq : ((lam ^ i)⁻¹ • R ^ i) s t - Rinf s t =
      (lam ^ i)⁻¹ * (R ^ i - lam ^ i • Rinf) s t := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
  rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos (inv_pos.2 hlami), div_pow]
  calc (lam ^ i)⁻¹ * |(R ^ i - lam ^ i • Rinf) s t| ≤ (lam ^ i)⁻¹ * (C * ν ^ i) := by
        gcongr; exact hbound i s t
    _ = C * (ν ^ i / lam ^ i) := by ring

-- a primitive matrix on a nonempty index type has a positive eigenvalue that strictly dominates
-- the moduli of the others
private theorem primitive_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R : Matrix ι ι ℝ) (hR : R.IsPrimitive) :
    ∃ lam ν : ℝ, 0 < lam ∧ 0 ≤ ν ∧ ν < lam ∧ HasEigenvalueGap R lam ν := by
  obtain ⟨r, u, -, hr, -, hu, -, hRu, -, -, -, -, hgap, -⟩ := hR.exists_perron_projection
  set R' := R.map (algebraMap ℝ ℂ)
  -- `r` is an eigenvalue, with the positive eigenvector `u`
  have hmem : (r : ℂ) ∈ spectrum ℂ R' := by
    rw [spectrum.mem_iff]
    intro h
    set u' : ι → ℂ := fun i => (u i : ℂ)
    have hker : (algebraMap ℂ (Matrix ι ι ℂ) r - R') *ᵥ u' = 0 := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero]
      ext i
      have hi := congrFun hRu i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
      simp only [R', u', Matrix.map_apply, Complex.coe_algebraMap]
      exact_mod_cast hi.symm
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h0 : u' = 0 := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).1 h
      have := congrArg (fun w => (algebraMap ℂ (Matrix ι ι ℂ) r - R')⁻¹ *ᵥ w) hker
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have := congrFun h0 i
    simp only [u', Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (hu i).ne' this
  -- the other eigenvalues are finitely many, each of modulus below `r`
  set T : Finset ℂ := (Matrix.finite_spectrum R').toFinset.filter (· ≠ (r : ℂ))
  set ν : NNReal := T.sup fun z => ‖z‖₊
  refine ⟨r, ν, hr, ν.2, ?_, hmem, fun z hz hzr => ?_⟩
  · have hlt : ν < r.toNNReal := by
      refine (Finset.sup_lt_iff (by simpa using hr)).2 fun z hz => ?_
      have hz' := Finset.mem_filter.1 hz
      have := hgap z ((Set.Finite.mem_toFinset _).1 hz'.1) hz'.2
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.le]
      exact this
    calc (ν : ℝ) < (r.toNNReal : ℝ) := NNReal.coe_lt_coe.2 hlt
      _ = r := Real.coe_toNNReal _ hr.le
  · have hzT : z ∈ T := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hz, hzr⟩
    exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun z => ‖z‖₊) hzT)

-- The absorbing stochastic matrix on `{0, 1, 2}` that moves from `0` or `1` to the other transient
-- state or to the absorbing state `2`, each with probability `1/2`.
private noncomputable def swapMatrix : StochasticMatrix 2 where
  prob := ![![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2], ![0, 0, 1]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

-- without a gap the normalized powers can oscillate: the transient block `R = [[0, 1/2], [1/2, 0]]`
-- of `swapMatrix`, with `lam = 1/2`, has `(2 R)² = 1` but `2 R ≠ 1`
private theorem no_gap_counterexample :
    ∃ P : StochasticMatrix 2, P.prob (Fin.last 2) (Fin.last 2) = 1 ∧
      transientBlock P = !![0, 1 / 2; 1 / 2, 0] ∧ absorptionColumn P = ![1 / 2, 1 / 2] ∧
      IsComplexDiagonalizable (transientBlock P) ∧
      HasEigenvalueGap (transientBlock P) (1 / 2) (1 / 2) ∧
      ((2 : ℝ) • transientBlock P) ^ 2 = 1 ∧ (2 : ℝ) • transientBlock P ≠ 1 ∧
      ¬ ∃ L, Tendsto (fun i : ℕ => ((1 / 2 : ℝ) ^ i)⁻¹ • transientBlock P ^ i) atTop (𝓝 L) := by
  have hR : transientBlock swapMatrix = !![0, 1 / 2; 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsq : ((2 : ℝ) • transientBlock swapMatrix) ^ 2 = 1 := by
    rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : (2 : ℝ) • transientBlock swapMatrix ≠ 1 := by
    rw [hR]
    intro h
    simpa using congrFun (congrFun h 0) 0
  -- the complex eigenvalues are `1/2` and `-1/2`
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ ((transientBlock swapMatrix).map (algebraMap ℝ ℂ)) ↔
      z = 1 / 2 ∨ z = -1 / 2 := by
    intro z
    have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
        (transientBlock swapMatrix).map (algebraMap ℝ ℂ)).det = (z - 1 / 2) * (z + 1 / 2) := by
      rw [hR, Matrix.det_fin_two]
      simp [Matrix.algebraMap_eq_diagonal, Complex.coe_algebraMap]
      ring
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    norm_num
  refine ⟨swapMatrix, rfl, hR, ?_, ?_, ?_, hsq, hne, ?_⟩
  · ext i
    fin_cases i <;> rfl
  · -- `R = Q diag (1/2, -1/2) Q⁻¹` with `Q = [[1, 1], [1, -1]]`
    set Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    set Qi : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    have hQi : Qi * Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Qi, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨Q, ![1 / 2, -1 / 2], (Matrix.isUnit_iff_isUnit_det Q).2
      (Matrix.isUnit_det_of_left_inverse hQi), ?_⟩
    rw [Matrix.inv_eq_left_inv hQi, hR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qi, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal,
        Complex.coe_algebraMap] <;> norm_num
  · refine ⟨(hspec _).2 (Or.inl (by norm_num)), fun z hz hz' => ?_⟩
    rcases (hspec z).1 hz with rfl | rfl
    · exact absurd (by norm_num) hz'
    · norm_num
  · rintro ⟨L, hL⟩
    -- the normalized powers are `(2 R)ⁱ`, which alternate between `1` and `2 R`
    have hpow : ∀ i : ℕ, ((1 / 2 : ℝ) ^ i)⁻¹ • transientBlock swapMatrix ^ i =
        ((2 : ℝ) • transientBlock swapMatrix) ^ i := fun i => by
      rw [smul_pow, one_div, inv_pow, inv_inv]
    have heven : ∀ k : ℕ, ((2 : ℝ) • transientBlock swapMatrix) ^ (2 * k) = 1 := fun k => by
      rw [pow_mul, hsq, one_pow]
    have h00 : Tendsto (fun i : ℕ => (((2 : ℝ) • transientBlock swapMatrix) ^ i) 0 0) atTop
        (𝓝 (L 0 0)) :=
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL 0) 0).congr fun i => by rw [hpow]
    have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
    have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩
    have h1 : L 0 0 = 1 :=
      tendsto_nhds_unique ((h00.comp hev).congr fun k => by simp [heven]) tendsto_const_nhds
    have h0 : L 0 0 = 0 := by
      refine tendsto_nhds_unique ((h00.comp hod).congr fun k => ?_) tendsto_const_nhds
      change (((2 : ℝ) • transientBlock swapMatrix) ^ (2 * k + 1)) 0 0 = 0
      rw [pow_succ, heven, one_mul, hR]
      simp
    rw [h1] at h0
    exact one_ne_zero h0

-- the vector recurrence in the time-counting monad returns `Rⁿ w` and `∑_{j<n} Rʲ w`, at a charge
-- of `|ι|² + |ι|` operations per step
private theorem timedRecurrence_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (w : ι → ℝ) (n : ℕ) :
    (timedRecurrence R w n).ret = (R ^ n *ᵥ w, ∑ j ∈ range n, R ^ j *ᵥ w) ∧
      (timedRecurrence R w n).time = n * (Fintype.card ι ^ 2 + Fintype.card ι) := by
  induction n with
  | zero => simp [timedRecurrence]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [timedRecurrence, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure, Cslib.Algorithms.Lean.TimeM.time_tick, h1, h2]
    refine ⟨?_, by ring⟩
    rw [pow_succ', ← Matrix.mulVec_mulVec, sum_range_succ]

/-! ## The theorem -/

/-- **Local score p-values by Markov chain imbedding.**

*Block powers.* For a square matrix $R$ on the transient states and a column $v$, the block matrix
$\Pi = \begin{pmatrix} R & v \\ 0 & 1 \end{pmatrix}$ has the powers
$\Pi^n = \begin{pmatrix} R^n & \sum_{j=0}^{n-1} R^j v \\ 0 & 1 \end{pmatrix}$ for every $n$.

*Absorption.* Let $X$ be a Markov chain on $\{0, \dots, M\}$ (`IsFiniteMarkovChain`) whose state
$M$ is absorbing, so that its transition matrix has the block form above, with the transient block
$R$ (`transientBlock`) and the absorption column $v$ (`absorptionColumn`), and let $X$ start at a
state $s < M$. For $n \ge 1$, the probability that one of $X_0, \dots, X_{n-1}$ is $M$ is the
$s$-th entry of $\sum_{j=0}^{n-2} R^j v$, and the probability that none is $M$ is the $s$-th entry
of $R^{n-1} \mathbf 1$. A sequence with $x_0 = w$ and $x_{j+1} = R x_j$ is $x_j = R^j w$, so both
vectors come from this recurrence, started at $w = v$ and at $w = \mathbf 1$.

*Local score.* The local score `maxSegScore l` of real scores $l = (S_1, \dots, S_n)$ is the
largest sum of consecutive scores, the empty run (sum $0$) allowed, so it is nonnegative. If
$U_0 = 0$ and $U_j = \max(0, U_{j-1} + S_j)$ for $1 \le j \le n$, it is
$\max_{0 \le j \le n} U_j$.

*Imbedding.* Let $S_0, S_1, \dots$ be independent, measurable integer scores with a common law,
$a \ge 1$ an integer, $H_n$ the local score of $S_0, \dots, S_{n-1}$ and $U_n$ their Lindley
value (`lindley`). The chain $V$ (`lumpedChain`) on $\{0, \dots, a\}$ follows $U$ until $U$ first
reaches $a$ or more, and stays at $a$ from then on: $V_n = a$ if $U_j \ge a$ for some $j \le n$, and
$V_n = U_n$ otherwise. Then $H_n \ge a$ exactly when $V_n = a$; $V$ is a Markov chain with
transition matrix $P$ (`lumpedMatrix`), in which $a$ is absorbing; and, with the transient block
$R$ and the absorption column $v$ of $P$, $\mathbb P(H_n \ge a)$ is the $0$-th entry of
$\sum_{j=0}^{n-1} R^j v$ and $\mathbb P(H_n < a)$ the $0$-th entry of $R^n \mathbf 1$. At most
$a^2$ entries of $R$ are nonzero.

*Cost.* Costs are counted in the time-counting monad `Cslib.Algorithms.Lean.TimeM`. On scores
$S_1, \dots, S_n$ with $n \ge 1$, Kadane's algorithm `Cslib.Algorithms.Lean.TimeM.maxSubarraySum`
returns a value $m$ with local score $\max(0, m)$, at a charge of $3(n-1)$ operations. For a real
square matrix $R$ on an index set $\iota$ and a vector $w$, `timedRecurrence` runs $n$ steps of
the recurrence $x_{j+1} = R x_j$ from $x_0 = w$ and returns $R^n w$ and $\sum_{j=0}^{n-1} R^j w$,
at a charge of one operation per entry of $R$ in each product and one per entry of $x_j$ in each
sum, $n(|\iota|^2 + |\iota|)$ in total. For the transient block of the local-score chain,
$|\iota| = a$: started at $w = v$ and at $w = \mathbf 1$, it returns the vectors that give
$\mathbb P(H_n \ge a)$ and $\mathbb P(H_n < a)$, at a charge of $n(a^2 + a)$ operations each.

*Asymptotics.* Let $R$ be a real square matrix that is diagonalizable over $\mathbb C$
(`IsComplexDiagonalizable`), with an eigenvalue $0 < \lambda < 1$ such that every other complex
eigenvalue has modulus at most $\nu$, where $0 \le \nu < \lambda$ (`HasEigenvalueGap`). Then
$R^i / \lambda^i$ converges to a matrix $R_\infty$, and for some $C$ every entry of
$R^i - \lambda^i R_\infty$ has absolute value at most $C \nu^i$, for all $i$. When $R$ is the
transient block of the local-score chain of the imbedding above, for some $C$,
$\mathbb P(H_n < a) \le C \lambda^n$ for all $n$, and the first $\alpha$ steps give
$\mathbb P(H_n < a)$ up to an error of order $\nu^\alpha$: for $\alpha \le n$,
$\mathbb P(H_n < a)$ differs from $\lambda^{n-\alpha} \mathbb P(H_\alpha < a)$ by at most
$C \nu^\alpha \lambda^{n-\alpha}$. The hypothesis $\lambda < 1$ (`_hlamlt`) makes these bounds
decay; the inequalities themselves do not use it. A primitive matrix (`Matrix.IsPrimitive`) on a
nonempty index type has an eigenvalue $\lambda > 0$ and some $0 \le \nu < \lambda$ such that
every other complex eigenvalue has modulus at most $\nu$; $\lambda < 1$ and diagonalizability
over $\mathbb C$ are separate assumptions of the asymptotics. The gap cannot be dropped, even for
a transient block: some stochastic matrix $P$ on $\{0, 1, 2\}$ in which $2$ is absorbing has the
transient block $R$ with rows $(0, 1/2)$ and $(1/2, 0)$ and the absorption column
$v = (1/2, 1/2)$; $R$ is diagonalizable over $\mathbb C$, its eigenvalue $\lambda = 1/2$ has no
other eigenvalue of modulus above $1/2$, and $(2R)^2 = I$ but $2R \ne I$, so $R^i / \lambda^i$
does not converge. Nuel's Proposition 4 states the asymptotics without the gap (not read;
unverified).

Source: [G. Nuel, *Effective p-value computations using Finite Markov Chain Imbedding (FMCI):
application to local score and to pattern statistics* (Section 2 (Proposition 1,
Corollaries 2–3), Section 3 (Eq. (10), Proposition 4, Corollary 5) and Appendix A
(Proposition 14, Corollary 15)) (not read; unverified)][nuel2006effective]. -/
theorem localScore_markovChainImbedding :
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (v : ι → ℝ) (n : ℕ),
      fromBlocks R (replicateCol Unit v) (0 : Matrix Unit ι ℝ) (1 : Matrix Unit Unit ℝ) ^ n =
        fromBlocks (R ^ n) (replicateCol Unit (∑ j ∈ range n, R ^ j *ᵥ v)) 0 1) ∧
    (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ}
      (P : StochasticMatrix M) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin (M + 1)),
      IsFiniteMarkovChain X P ℱ μ → P.prob (Fin.last M) (Fin.last M) = 1 →
      ∀ s : Fin M, (∀ᵐ ω ∂μ, X 0 ω = s.castSucc) → ∀ n, 1 ≤ n →
        μ.real {ω | ∃ t < n, X t ω = Fin.last M} =
            (∑ j ∈ range (n - 1), transientBlock P ^ j *ᵥ absorptionColumn P) s ∧
          μ.real {ω | ∀ t < n, X t ω ≠ Fin.last M} = (transientBlock P ^ (n - 1) *ᵥ 1) s) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (w : ι → ℝ) (x : ℕ → ι → ℝ),
      x 0 = w → (∀ j, x (j + 1) = R *ᵥ x j) → ∀ j, x j = R ^ j *ᵥ w) ∧
    (∀ l : List ℝ, 0 ≤ maxSegScore l ∧ (∀ s, s <:+: l → s.sum ≤ maxSegScore l) ∧
      ∃ s, s <:+: l ∧ s.sum = maxSegScore l) ∧
    (∀ (l : List ℝ) (U : ℕ → ℝ), U 0 = 0 →
      (∀ j (hj : j < l.length), U (j + 1) = max 0 (U j + l[j])) →
      (∀ j ≤ l.length, U j ≤ maxSegScore l) ∧ ∃ j ≤ l.length, U j = maxSegScore l) ∧
    (∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
      (S : ℕ → Ω → ℤ) (hS : ∀ i, Measurable (S i)), iIndepFun S μ →
      (∀ i, IdentDistrib (S i) (S 0) μ μ) → ∀ (a : ℕ) (ha : 0 < a),
      let H : ℕ → Ω → ℝ := fun n ω => maxSegScore ((List.range n).map fun k => (S k ω : ℝ))
      let U : ℕ → Ω → ℝ := fun j ω => lindley ((List.range j).map fun k => (S k ω : ℝ))
      let P := lumpedMatrix a μ (S 0) (hS 0)
      let R := transientBlock P
      (∀ n ω, ((lumpedChain a S n ω : ℕ) : ℝ) =
        if ∃ j ≤ n, (a : ℝ) ≤ U j ω then (a : ℝ) else U n ω) ∧
      (∀ n ω, (a : ℝ) ≤ H n ω ↔ lumpedChain a S n ω = Fin.last a) ∧
      P.prob (Fin.last a) (Fin.last a) = 1 ∧
      (∃ ℱ : Filtration ℕ mΩ, IsFiniteMarkovChain (lumpedChain a S) P ℱ μ) ∧
      (∀ n, μ.real {ω | (a : ℝ) ≤ H n ω} =
          (∑ j ∈ range n, R ^ j *ᵥ absorptionColumn P) ⟨0, ha⟩ ∧
        μ.real {ω | H n ω < a} = (R ^ n *ᵥ 1) ⟨0, ha⟩) ∧
      (univ.filter fun p : Fin a × Fin a => R p.1 p.2 ≠ 0).card ≤ a ^ 2 ∧
      ∀ lam ν : ℝ, IsComplexDiagonalizable R → 0 < lam → ∀ _hlamlt : lam < 1, 0 ≤ ν → ν < lam →
        HasEigenvalueGap R lam ν →
        (∃ C, ∀ n, μ.real {ω | H n ω < a} ≤ C * lam ^ n) ∧
        ∃ C, ∀ α n, α ≤ n →
          |μ.real {ω | H n ω < a} - lam ^ (n - α) * μ.real {ω | H α ω < a}| ≤
            C * ν ^ α * lam ^ (n - α)) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (lam ν : ℝ),
      IsComplexDiagonalizable R → 0 < lam → ∀ _hlamlt : lam < 1, 0 ≤ ν → ν < lam →
      HasEigenvalueGap R lam ν →
      ∃ Rinf : Matrix ι ι ℝ, Tendsto (fun i : ℕ => (lam ^ i)⁻¹ • R ^ i) atTop (𝓝 Rinf) ∧
        ∃ C, ∀ i s t, |(R ^ i - lam ^ i • Rinf) s t| ≤ C * ν ^ i) ∧
    (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : Matrix ι ι ℝ), R.IsPrimitive →
      ∃ lam ν : ℝ, 0 < lam ∧ 0 ≤ ν ∧ ν < lam ∧ HasEigenvalueGap R lam ν) ∧
    (∃ P : StochasticMatrix 2, P.prob (Fin.last 2) (Fin.last 2) = 1 ∧
      transientBlock P = !![0, 1 / 2; 1 / 2, 0] ∧ absorptionColumn P = ![1 / 2, 1 / 2] ∧
      IsComplexDiagonalizable (transientBlock P) ∧
      HasEigenvalueGap (transientBlock P) (1 / 2) (1 / 2) ∧
      ((2 : ℝ) • transientBlock P) ^ 2 = 1 ∧ (2 : ℝ) • transientBlock P ≠ 1 ∧
      ¬ ∃ L, Tendsto (fun i : ℕ => ((1 / 2 : ℝ) ^ i)⁻¹ • transientBlock P ^ i) atTop (𝓝 L)) ∧
    (∀ l : List ℝ, l ≠ [] → ∃ m, (Cslib.Algorithms.Lean.TimeM.maxSubarraySum l).ret = some m ∧
      maxSegScore l = max 0 m ∧
        (Cslib.Algorithms.Lean.TimeM.maxSubarraySum l).time = 3 * (l.length - 1)) ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ) (w : ι → ℝ) (n : ℕ),
      (timedRecurrence R w n).ret = (R ^ n *ᵥ w, ∑ j ∈ range n, R ^ j *ᵥ w) ∧
        (timedRecurrence R w n).time = n * (Fintype.card ι ^ 2 + Fintype.card ι) := by
  refine ⟨fun R v n => fromBlocks_pow R v n,
    fun μ _ _ P ℱ X hX hP s h0 n hn => absorption_eq μ P ℱ X hX hP s h0 n hn,
    fun R w x h0 hs => mulVec_pow_of_rec R w x h0 hs,
    fun l => ⟨(walkMax_nonneg l).trans (walkMax_le_maxSegScore l),
      fun s hs => sum_le_maxSegScore_of_infix hs,
      exists_infix_sum_eq_maxSegScore l⟩,
    fun l U h0 hs => lindley_rec_max l U h0 hs, ?_,
    fun R lam ν hR hlam _hlamlt hν hνlam hgap => pow_asymptotics R lam ν hR hlam hν hνlam hgap,
    fun R hR => primitive_gap R hR, no_gap_counterexample, fun l hl => ?_,
    fun R w n => timedRecurrence_eq R w n⟩
  rotate_left
  · -- the local score from Kadane's algorithm
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
      (mt (Cslib.Algorithms.Lean.TimeM.maxSubarraySum_ret_eq_none_iff l).1 hl)
    exact ⟨m, hm, maxSegScore_eq_max_zero
      ((Cslib.Algorithms.Lean.TimeM.maxSubarraySum_ret_eq_some_iff l m).1 hm),
      Cslib.Algorithms.Lean.TimeM.maxSubarraySum_time l⟩
  intro Ω mΩ μ _ S hS hind hid a ha H U P R
  have hH : ∀ n ω, (a : ℝ) ≤ H n ω ↔ lumpedChain a S n ω = Fin.last a := fun n ω =>
    le_maxSegScore_iff a ha S ω n
  have hPlast : P.prob (Fin.last a) (Fin.last a) = 1 := by
    have : {ω | lumpedStep a (Fin.last a) (S 0 ω) = Fin.last a} = Set.univ := by
      ext ω
      simp [lumpedStep]
    change μ.real {ω | lumpedStep a (Fin.last a) (S 0 ω) = Fin.last a} = 1
    rw [this, probReal_univ]
  obtain ⟨ℱ, hMC⟩ := lumpedChain_isFiniteMarkovChain μ S hS hind hid a
  have hprob : ∀ n, μ.real {ω | (a : ℝ) ≤ H n ω} =
        (∑ j ∈ range n, R ^ j *ᵥ absorptionColumn P) ⟨0, ha⟩ ∧
      μ.real {ω | H n ω < a} = (R ^ n *ᵥ 1) ⟨0, ha⟩ := by
    intro n
    have h0 : ∀ᵐ ω ∂μ, lumpedChain a S 0 ω = (⟨0, ha⟩ : Fin a).castSucc :=
      Eventually.of_forall fun ω => rfl
    obtain ⟨h1, h2⟩ := absorption_eq μ P ℱ (lumpedChain a S) hMC hPlast ⟨0, ha⟩ h0 (n + 1)
      (by omega)
    have e1 : {ω | (a : ℝ) ≤ H n ω} = {ω | ∃ t < n + 1, lumpedChain a S t ω = Fin.last a} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hH]
      constructor
      · intro h
        exact ⟨n, by omega, h⟩
      · rintro ⟨t, ht, h⟩
        exact lumpedChain_stays a S ω (by omega) h
    have e2 : {ω | H n ω < a} = {ω | ∀ t < n + 1, lumpedChain a S t ω ≠ Fin.last a} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [← not_le, hH]
      constructor
      · intro h t ht ht'
        exact h (lumpedChain_stays a S ω (by omega) ht')
      · intro h h'
        exact h n (by omega) h'
    rw [e1, e2, h1, h2, Nat.add_sub_cancel]
    exact ⟨rfl, rfl⟩
  refine ⟨fun n ω => lumpedChain_val a ha S ω n, hH, hPlast, ⟨ℱ, hMC⟩, hprob, ?_, ?_⟩
  · calc (univ.filter fun p : Fin a × Fin a => R p.1 p.2 ≠ 0).card
        ≤ (univ : Finset (Fin a × Fin a)).card := Finset.card_filter_le _ _
      _ = a ^ 2 := by simp [sq]
  -- the asymptotics of `P(Hₙ < a)` from those of `Rⁿ`
  intro lam ν hR hlam _hlamlt hν hνlam hgap
  obtain ⟨Rinf, -, C, hC⟩ := pow_asymptotics R lam ν hR hlam hν hνlam hgap
  set z : Fin a := ⟨0, ha⟩
  have hsmall : ∀ n, μ.real {ω | H n ω < a} = ∑ t, (R ^ n) z t := fun n => by
    rw [(hprob n).2]
    simp [mulVec, dotProduct]
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 z z)
    simpa using this
  have hνlam' : ∀ n, ν ^ n ≤ lam ^ n := fun n => pow_le_pow_left₀ hν hνlam.le n
  have herr : ∀ i t, |(R ^ i) z t - lam ^ i * Rinf z t| ≤ C * ν ^ i := fun i t => by
    have := hC i z t
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using this
  refine ⟨⟨∑ t, (|Rinf z t| + C), fun n => ?_⟩, ⟨2 * a * C, fun α n hαn => ?_⟩⟩
  · rw [hsmall, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := (abs_le.1 (herr n t)).2
    have h2 : lam ^ n * Rinf z t ≤ lam ^ n * |Rinf z t| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hlam.le n)
    have h3 : C * ν ^ n ≤ C * lam ^ n := mul_le_mul_of_nonneg_left (hνlam' n) hC0
    nlinarith
  · rw [hsmall, hsmall, Finset.mul_sum, ← Finset.sum_sub_distrib]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hαn
    rw [Nat.add_sub_cancel_left]
    have hν' : ν ^ (α + k) ≤ ν ^ α * lam ^ k := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hν hνlam.le k) (pow_nonneg hν α)
    calc |∑ t, ((R ^ (α + k)) z t - lam ^ k * (R ^ α) z t)|
        ≤ ∑ t, |(R ^ (α + k)) z t - lam ^ k * (R ^ α) z t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin a, 2 * C * ν ^ α * lam ^ k := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hsplit : (R ^ (α + k)) z t - lam ^ k * (R ^ α) z t =
            ((R ^ (α + k)) z t - lam ^ (α + k) * Rinf z t) -
              lam ^ k * ((R ^ α) z t - lam ^ α * Rinf z t) := by
          rw [pow_add]
          ring
        rw [hsplit]
        calc |((R ^ (α + k)) z t - lam ^ (α + k) * Rinf z t) -
              lam ^ k * ((R ^ α) z t - lam ^ α * Rinf z t)|
            ≤ |(R ^ (α + k)) z t - lam ^ (α + k) * Rinf z t| +
              |lam ^ k * ((R ^ α) z t - lam ^ α * Rinf z t)| := abs_sub _ _
          _ ≤ C * ν ^ (α + k) + lam ^ k * (C * ν ^ α) := by
            rw [abs_mul, abs_of_pos (pow_pos hlam k)]
            gcongr
            · exact herr _ t
            · exact herr _ t
          _ ≤ C * (ν ^ α * lam ^ k) + lam ^ k * (C * ν ^ α) := by gcongr
          _ = 2 * C * ν ^ α * lam ^ k := by ring
      _ = 2 * a * C * ν ^ α * lam ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Cslib.Bioinformatics.Alignment.ScoreSignificance.MarkovChainImbedding
