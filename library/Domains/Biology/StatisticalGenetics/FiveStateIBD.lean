/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.HaploidDosageState
public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Logic.Relation
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# Five-state IBD inference and segment calling

The hidden Markov model that detects identity-by-descent (IBD) segments shared by two
individuals has five hidden states: the non-IBD state `none` and the four phased IBD pairs
`some (i, j)`. Between consecutive markers it moves with the matrix exponential of a rate
generator scaled by their genetic distance, and every marker carries emission likelihoods.
Forward–backward gives the posterior weights of the hidden states, and segments are called from
runs of markers whose non-IBD posterior is low.

The generator is a rate matrix, so its matrix exponentials are the transition functions
`ProbabilityTheory.ctmcTransition` of a continuous-time Markov chain: their entries are
nonnegative and their rows sum to `1`. The evidence and posterior identities are the
forward–backward identities of `MathlibExt.Probability.InhomogeneousPathSums`, and the calling
clauses unfold the definitions.

## Main results

* `fiveStateIBD_forwardBackward_calling`: the generator's entries and row sums, the stochasticity
  of the transition matrices, the forward–backward identities for the evidence and the
  posteriors, and the membership conditions of the called segments.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted

open WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted
open MathlibExt.Probability.InhomogeneousPathSums
open scoped Matrix

/-- **Five-state IBD rate generator.** The matrix on the prerequisite's non-IBD state `none` and
its four phased IBD pairs whose off-diagonal entries are `ibdIn` from `none` into each pair,
`ibdOut` from each pair into `none`, and `ibdSwitch` between distinct pairs, with diagonal
entries `-(4 * ibdIn)` at `none` and `-(ibdOut + 3 * ibdSwitch)` at each pair; rates are in
inverse Morgans. -/
def generator (ibdIn ibdOut ibdSwitch : ℝ) : Matrix State State ℝ :=
  fun s t => if s = t then
    match s with
    | none => -(4 * ibdIn)
    | some _ => -(ibdOut + 3 * ibdSwitch)
  else match s, t with
    | none, _ => ibdIn
    | _, none => ibdOut
    | some _, some _ => ibdSwitch

/-- **Five-state IBD transition matrix.** The matrix exponential
`exp (r • generator ibdIn ibdOut ibdSwitch)`, for a genetic distance `r` in Morgans. -/
noncomputable def transition (ibdIn ibdOut ibdSwitch r : ℝ) : Matrix State State ℝ :=
  NormedSpace.exp (r • generator ibdIn ibdOut ibdSwitch)

/-- The initial weights `μ(s) · E₀(s)`, the initial weight of each state times its emission at the
first marker. -/
def initialWeights (n : ℕ) (μ : State → ℝ) (E : Fin (n + 1) → State → ℝ) : State → ℝ :=
  fun s => μ s * E 0 s

/-- The step weights `A_t(s, s') · E_{t+1}(s')` for `t < n`, the transition times the destination
marker's emission, and `0` for `t ≥ n`. -/
def stepWeights (n : ℕ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) : ℕ → State → State → ℝ :=
  fun t s s' => if h : t < n then A ⟨t, h⟩ s s' * E (Fin.succ ⟨t, h⟩) s' else 0

/-- The sum, over all hidden paths, of the path weights built from the initial and step weights
(the observation likelihood when the initial weights, transitions and emissions are
probabilities). -/
noncomputable def evidence (n : ℕ) (μ : State → ℝ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) : ℝ :=
  ∑ x : Fin (n + 1) → State,
    pathWeight (initialWeights n μ E) (stepWeights n A E) n x

/-- The forward–backward ratio `α_l(s) β_l(s) / ∑_t α_l(t) β_l(t)` at marker `l`, where `α` is the
forward vector of the initial and step weights and `β` the backward vector with terminal
weight `1`. -/
noncomputable def posterior (n : ℕ) (μ : State → ℝ) (A : Fin n → Matrix State State ℝ)
    (E : Fin (n + 1) → State → ℝ) (l : Fin (n + 1)) (s : State) : ℝ :=
  let α := forwardVec (initialWeights n μ E) (stepWeights n A E) l.val
  let β := backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val
  α s * β s / ∑ t, α t * β t

/-- Inclusive marker endpoints of a segment. -/
abbrev Segment (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- The genetic length `pos(end) - pos(start)` of a segment, in Morgans. -/
def geneticLength (n : ℕ) (pos : Fin (n + 1) → ℝ) (a : Segment n) : ℝ :=
  pos a.2 - pos a.1

/-- Parameters for calling and postprocessing; lengths and gaps are in Morgans and density
is the number of markers per Morgan. No numerical defaults are imposed. -/
structure CallingParameters where
  /-- Call markers with non-IBD posterior strictly below this value. -/
  posteriorThreshold : ℝ
  /-- Retain runs whose endpoint distance strictly exceeds this value. -/
  minimumLength : ℝ
  /-- Both runs must strictly exceed this length to be eligible for merging. -/
  mergeLength : ℝ
  /-- Merge across endpoint distances strictly smaller than this value. -/
  maximumGap : ℝ
  /-- Retain final intervals with at least this many markers per Morgan. -/
  minimumDensity : ℝ

/-- A maximal consecutive run of markers, with inclusive endpoints `start ≤ end`, at which the
sequence `p0` is strictly below `threshold`. -/
def maximalRun (n : ℕ) (p0 : Fin (n + 1) → ℝ) (threshold : ℝ) (a : Segment n) : Prop :=
  a.1 ≤ a.2 ∧
    (∀ l, a.1 ≤ l → l ≤ a.2 → p0 l < threshold) ∧
    (∀ l, l.val + 1 = a.1.val → threshold ≤ p0 l) ∧
    (∀ l, a.2.val + 1 = l.val → threshold ≤ p0 l)

/-- Maximal runs passing the minimum genetic-length cutoff. -/
noncomputable def longRuns (n : ℕ) (pos p0 : Fin (n + 1) → ℝ)
    (c : CallingParameters) : Finset (Segment n) := by
  classical
  exact Finset.univ.filter fun a =>
    maximalRun n p0 c.posteriorThreshold a ∧ c.minimumLength < geneticLength n pos a

/-- An eligible link between consecutive retained runs. Gap length is the distance from the
left run's last marker to the right run's first marker. -/
def mergeNext (n : ℕ) (pos : Fin (n + 1) → ℝ) (c : CallingParameters)
    (runs : Finset (Segment n)) (a b : Segment n) : Prop :=
  a ∈ runs ∧ b ∈ runs ∧ a.2 < b.1 ∧
    (∀ d ∈ runs, ¬ (a.2 < d.1 ∧ d.2 < b.1)) ∧
    c.mergeLength < geneticLength n pos a ∧ c.mergeLength < geneticLength n pos b ∧
    pos b.1 - pos a.2 < c.maximumGap

/-- Hulls of maximal chains of eligible merge links; isolated runs are singleton chains. -/
noncomputable def mergedRuns (n : ℕ) (pos : Fin (n + 1) → ℝ) (c : CallingParameters)
    (runs : Finset (Segment n)) : Finset (Segment n) := by
  classical
  exact Finset.univ.filter fun a => ∃ u ∈ runs, ∃ v ∈ runs,
    a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
      (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
      (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)

/-- The number of markers in the inclusive interval, including markers in merged gaps, divided
by its genetic length (with the conventions that the count is `1` when `start > end` and the
density is `0` when the genetic length is `0`). -/
noncomputable def markerDensity (n : ℕ) (pos : Fin (n + 1) → ℝ) (a : Segment n) : ℝ :=
  ((a.2.val - a.1.val + 1 : ℕ) : ℝ) / geneticLength n pos a

/-- Call maximal runs, apply the length cutoff, merge, and then filter by marker density. -/
noncomputable def calledSegments (n : ℕ) (pos p0 : Fin (n + 1) → ℝ)
    (c : CallingParameters) : Finset (Segment n) := by
  classical
  exact (mergedRuns n pos c (longRuns n pos p0 c)).filter fun a =>
    c.minimumDensity ≤ markerDensity n pos a

/-! ### The generator -/

section Generator

variable {ibdIn ibdOut ibdSwitch : ℝ}

private theorem generator_none_some (j : Bool × Bool) :
    generator ibdIn ibdOut ibdSwitch none (some j) = ibdIn := by
  simp [generator]

private theorem generator_some_none (j : Bool × Bool) :
    generator ibdIn ibdOut ibdSwitch (some j) none = ibdOut := by
  simp [generator]

private theorem generator_some_some (j k : Bool × Bool) :
    generator ibdIn ibdOut ibdSwitch (some j) (some k) =
      if j = k then -(ibdOut + 3 * ibdSwitch) else ibdSwitch := by
  by_cases h : j = k
  · subst h
    simp [generator]
  · simp [generator, h]

/-- The rows of the generator sum to `0`. -/
private theorem sum_generator (s : State) : ∑ t, generator ibdIn ibdOut ibdSwitch s t = 0 := by
  rcases s with _ | ⟨a, b⟩
  · simp only [Fintype.sum_option, generator_none_some]
    simp [generator]
  · simp only [Fintype.sum_option, generator_some_none, generator_some_some,
      Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> simp <;> ring

/-- With nonnegative rates the generator is a rate matrix. -/
private theorem isRateMatrix_generator (hin : 0 ≤ ibdIn) (hout : 0 ≤ ibdOut)
    (hswitch : 0 ≤ ibdSwitch) : ProbabilityTheory.IsRateMatrix (generator ibdIn ibdOut ibdSwitch)
    where
  nonneg_of_ne := by
    rintro (_ | j) (_ | k) h
    · exact absurd rfl h
    · rw [generator_none_some]
      exact hin
    · rw [generator_some_none]
      exact hout
    · rw [generator_some_some, ite_eq_right fun e => h (congrArg some e)]
      exact hswitch
  sum_row := sum_generator

end Generator

/-! ### Path weights -/

private theorem stepWeights_nonneg {n : ℕ} {A : Fin n → Matrix State State ℝ}
    {E : Fin (n + 1) → State → ℝ} (hA : ∀ l s t, 0 ≤ A l s t) (hE : ∀ l s, 0 ≤ E l s)
    (t : ℕ) (s s' : State) : 0 ≤ stepWeights n A E t s s' := by
  unfold stepWeights
  split_ifs
  · exact mul_nonneg (hA _ _ _) (hE _ _)
  · exact le_rfl

private theorem pathWeight_nonneg {μ' : State → ℝ} {K : ℕ → State → State → ℝ}
    (hμ : ∀ s, 0 ≤ μ' s) (hK : ∀ t s s', 0 ≤ K t s s') (n : ℕ) (x : Fin (n + 1) → State) :
    0 ≤ pathWeight μ' K n x :=
  mul_nonneg (hμ _) (Finset.prod_nonneg fun _ _ => hK _ _ _)

/-! ### The model -/

/-- **Five-state IBD forward–backward and segment calling for nonnegative initial weights**

Let $n \in \mathbb{N}$ and let $x_0 \le x_1 \le \dots \le x_n$ be the genetic positions, in
Morgans, of $n + 1$ markers. The five hidden states are the non-IBD state `none` and the four
phased IBD pairs `some (i, j)` with $i, j \in \{\mathrm{true}, \mathrm{false}\}$. Let
$a, b, w \ge 0$ be the entry, exit and switch rates, $Q$ the generator `generator a b w`, and
$A_l = \exp((x_{l+1} - x_l) Q)$ the transition matrix between markers $l$ and $l + 1$ for
$l < n$. Let $\mu$ be nonnegative initial weights on the states, not necessarily summing to $1$,
let $E_l(s) \ge 0$ be the emission weight of state $s$ at marker $l$, and let $c$ be calling
parameters (`CallingParameters`). Then $Q$ has the entry $a$ from `none` to each pair, the entry
$b$ from each pair to `none` and the entry $w$ between distinct pairs; each diagonal entry of $Q$
is minus the sum of the other entries of its row, and each row of $Q$ sums to $0$. For $l < n$,
$x_{l+1} - x_l \ge 0$, $A_l = \exp((x_{l+1} - x_l) Q)$, and $A_l$ has nonnegative entries and
rows summing to $1$.

Suppose moreover that the evidence $Z$ (`evidence`), the total weight of all hidden paths, is
positive. For every marker $l$ let $\alpha_l$ be the forward vector of the initial weights
$\mu(s) E_0(s)$ and the step weights $A_t(s, s') E_{t+1}(s')$, and $\beta_l$ the backward vector
of the step weights with terminal weight $1$ (`initialWeights`, `stepWeights`). Then
$Z = \sum_t \alpha_l(t) \beta_l(t)$; the posterior (`posterior`) of each state $s$ at $l$ is the
total weight of the hidden paths through $s$ at marker $l$ divided by $Z$, lies in $[0, 1]$, and
the posteriors at $l$ sum to $1$. Finally, for the non-IBD posteriors $p_0(l)$, a segment is a
long run (`longRuns`) exactly when it is a maximal run of markers with $p_0$ below the posterior
threshold (`maximalRun`) whose genetic length exceeds the minimum length, and it is a called
segment (`calledSegments`) exactly when it is the hull of a maximal chain of eligible merge links
(`mergeNext`) between long runs and its marker density (`markerDensity`) is at least the minimum
density.

Source: derived here, for the model of `fiveStateIBD_forwardBackward_calling`. -/
public theorem fiveStateIBD_forwardBackward_calling_of_nonneg
    (n : ℕ) (pos : Fin (n + 1) → ℝ) (hpos : Monotone pos)
    (ibdIn ibdOut ibdSwitch : ℝ) (hin : 0 ≤ ibdIn) (hout : 0 ≤ ibdOut)
    (hswitch : 0 ≤ ibdSwitch)
    (μ : State → ℝ) (hμ0 : ∀ s, 0 ≤ μ s)
    (E : Fin (n + 1) → State → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (c : CallingParameters) :
    let Q := generator ibdIn ibdOut ibdSwitch
    let A := fun l : Fin n =>
      transition ibdIn ibdOut ibdSwitch (pos l.succ - pos l.castSucc)
    (∀ j : Bool × Bool, Q none (some j) = ibdIn ∧ Q (some j) none = ibdOut) ∧
    (∀ j k : Bool × Bool, j ≠ k → Q (some j) (some k) = ibdSwitch) ∧
    (∀ s, Q s s = -∑ t : State, if t = s then 0 else Q s t) ∧
    (∀ s, ∑ t, Q s t = 0) ∧
    (∀ l : Fin n, 0 ≤ pos l.succ - pos l.castSucc ∧
      A l = NormedSpace.exp ((pos l.succ - pos l.castSucc) • Q) ∧
      (∀ s t, 0 ≤ A l s t) ∧ (∀ s, ∑ t, A l s t = 1)) ∧
    (0 < evidence n μ A E →
      (∀ l : Fin (n + 1),
        evidence n μ A E = ∑ s,
          forwardVec (initialWeights n μ E) (stepWeights n A E) l.val s *
            backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val s) ∧
      (∀ l s, posterior n μ A E l s =
        (∑ z : Fin (n + 1) → State, if z l = s then
          pathWeight (initialWeights n μ E) (stepWeights n A E) n z else 0) /
            evidence n μ A E) ∧
      (∀ l s, posterior n μ A E l s ∈ Set.Icc 0 1) ∧
      (∀ l, ∑ s, posterior n μ A E l s = 1) ∧
      let p0 := fun l => posterior n μ A E l none
      let runs := longRuns n pos p0 c
      (∀ a, a ∈ runs ↔ maximalRun n p0 c.posteriorThreshold a ∧
        c.minimumLength < geneticLength n pos a) ∧
      (∀ a, a ∈ calledSegments n pos p0 c ↔
        (∃ u ∈ runs, ∃ v ∈ runs,
          a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)) ∧
        c.minimumDensity ≤ markerDensity n pos a)) := by
  classical
  intro Q A
  have hQ : ProbabilityTheory.IsRateMatrix Q := isRateMatrix_generator hin hout hswitch
  have hdiag : ∀ s, Q s s = -∑ t : State, if t = s then 0 else Q s t := fun s => by
    rw [hQ.diag_eq s, ← Finset.filter_ne', Finset.sum_filter]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun t _ => ?_)
    split_ifs <;> simp_all
  have hd : ∀ l : Fin n, 0 ≤ pos l.succ - pos l.castSucc := fun l =>
    sub_nonneg.mpr (hpos Fin.castSucc_lt_succ.le)
  have hA : ∀ l s t, 0 ≤ A l s t := fun l s t => hQ.ctmcTransition_nonneg (hd l) s t
  have hw : ∀ x, 0 ≤ pathWeight (initialWeights n μ E) (stepWeights n A E) n x :=
    pathWeight_nonneg (fun s => mul_nonneg (hμ0 s) (hE 0 s)) (stepWeights_nonneg hA hE) n
  have hev : ∀ l : Fin (n + 1), evidence n μ A E = ∑ s,
      forwardVec (initialWeights n μ E) (stepWeights n A E) l.val s *
        backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val s := by
    intro l
    have h := sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec (initialWeights n μ E)
      (stepWeights n A E) (fun _ => (1 : ℝ)) (Nat.le_of_lt_succ l.isLt)
    simp only [mul_one] at h
    exact h
  have hpost : ∀ l s, posterior n μ A E l s =
      (∑ z : Fin (n + 1) → State, if z l = s then
        pathWeight (initialWeights n μ E) (stepWeights n A E) n z else 0) /
          evidence n μ A E := by
    intro l s
    have h := sum_ite_pathWeight_mul (initialWeights n μ E) (stepWeights n A E)
      (fun _ => (1 : ℝ)) (Nat.le_of_lt_succ l.isLt) s
    simp only [mul_one, Fin.eta] at h
    rw [h, hev l]
    rfl
  refine ⟨fun j => ⟨generator_none_some j, generator_some_none j⟩,
    fun j k hjk => (generator_some_some j k).trans (ite_eq_right hjk), hdiag, sum_generator,
    fun l => ⟨hd l, rfl, hA l, fun s => hQ.sum_ctmcTransition _ s⟩, fun hev0 => ?_⟩
  refine ⟨hev, hpost, fun l s => ?_, fun l => ?_, ?_⟩
  · rw [hpost]
    refine ⟨div_nonneg (Finset.sum_nonneg fun z _ => ?_) hev0.le, (div_le_one hev0).2 ?_⟩
    · split_ifs
      · exact hw z
      · exact le_rfl
    · refine Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · exact le_rfl
      · exact hw z
  · simp_rw [hpost]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact div_self hev0.ne'
  · intro p0 runs
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp only [runs, longRuns, Finset.mem_filter, Finset.mem_univ, true_and]
    · simp only [calledSegments, mergedRuns, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl

-- The general form is `fiveStateIBD_forwardBackward_calling_of_nonneg`, which does not need
-- `hμ1`.
set_option linter.unusedVariables false in
/-- **Five-state IBD hidden Markov model with phase switching.** The nonempty sequence has
`n + 1` biallelic markers at nondecreasing genetic positions in Morgans. The prerequisite's
`State` labels non-IBD by `none` and the four phased pairs by `some (i, j)`, with `true`
selecting haplotype A and `false` selecting B in each individual. Nonnegative entry, exit and
switch rates give the row generator below and stochastic matrix-exponential transitions.
Given generic nonnegative marker-specific emission likelihoods, initial probability weights,
and positive total evidence, forward–backward computes normalized hidden-path marginals,
in particular the non-IBD posterior used for calling.

Postprocessing uses inclusive marker endpoints and strict posterior, minimum-length,
merge-length and gap comparisons. Retained runs are merged along maximal chains of consecutive
eligible runs, with both constituent runs longer than `mergeLength`; density filtering follows
merging and counts every marker inside the resulting hull. These explicit conventions
parameterize the page's qualitative cutoffs; no numerical defaults, cutoff ranges, or relation
between the calling and merging length cutoffs are imposed.

Source: H. Ringbauer, Y. Huang, A. Akbari, S. Mallick, I. Olalde, N. Patterson and D. Reich,
"Accurate detection of identity-by-descent segments in human ancient DNA", Nature Genetics 56
(2024), Methods, "The HMM", "Transition probabilities", Equation 1, and
"Postprocessing: calling IBD segments", DOI: 10.1038/s41588-023-01582-w,
PMCID: PMC10786714. -/
@[nolint unusedArguments]
public theorem fiveStateIBD_forwardBackward_calling
    (n : ℕ) (pos : Fin (n + 1) → ℝ) (hpos : Monotone pos)
    (ibdIn ibdOut ibdSwitch : ℝ) (hin : 0 ≤ ibdIn) (hout : 0 ≤ ibdOut)
    (hswitch : 0 ≤ ibdSwitch)
    (μ : State → ℝ) (hμ0 : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    (E : Fin (n + 1) → State → ℝ) (hE : ∀ l s, 0 ≤ E l s)
    (c : CallingParameters) :
    let Q := generator ibdIn ibdOut ibdSwitch
    let A := fun l : Fin n =>
      transition ibdIn ibdOut ibdSwitch (pos l.succ - pos l.castSucc)
    (∀ j : Bool × Bool, Q none (some j) = ibdIn ∧ Q (some j) none = ibdOut) ∧
    (∀ j k : Bool × Bool, j ≠ k → Q (some j) (some k) = ibdSwitch) ∧
    (∀ s, Q s s = -∑ t : State, if t = s then 0 else Q s t) ∧
    (∀ s, ∑ t, Q s t = 0) ∧
    (∀ l : Fin n, 0 ≤ pos l.succ - pos l.castSucc ∧
      A l = NormedSpace.exp ((pos l.succ - pos l.castSucc) • Q) ∧
      (∀ s t, 0 ≤ A l s t) ∧ (∀ s, ∑ t, A l s t = 1)) ∧
    (0 < evidence n μ A E →
      (∀ l : Fin (n + 1),
        evidence n μ A E = ∑ s,
          forwardVec (initialWeights n μ E) (stepWeights n A E) l.val s *
            backwardVec (stepWeights n A E) (fun _ => (1 : ℝ)) (n - l.val) l.val s) ∧
      (∀ l s, posterior n μ A E l s =
        (∑ z : Fin (n + 1) → State, if z l = s then
          pathWeight (initialWeights n μ E) (stepWeights n A E) n z else 0) /
            evidence n μ A E) ∧
      (∀ l s, posterior n μ A E l s ∈ Set.Icc 0 1) ∧
      (∀ l, ∑ s, posterior n μ A E l s = 1) ∧
      let p0 := fun l => posterior n μ A E l none
      let runs := longRuns n pos p0 c
      (∀ a, a ∈ runs ↔ maximalRun n p0 c.posteriorThreshold a ∧
        c.minimumLength < geneticLength n pos a) ∧
      (∀ a, a ∈ calledSegments n pos p0 c ↔
        (∃ u ∈ runs, ∃ v ∈ runs,
          a = (u.1, v.2) ∧ Relation.ReflTransGen (mergeNext n pos c runs) u v ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs d u) ∧
            (∀ d ∈ runs, ¬ mergeNext n pos c runs v d)) ∧
        c.minimumDensity ≤ markerDensity n pos a)) :=
  fiveStateIBD_forwardBackward_calling_of_nonneg n pos hpos ibdIn ibdOut ibdSwitch hin hout
    hswitch μ hμ0 E hE c

end WantedExt.Biology.StatisticalGenetics.FiveStateIBDWanted
