/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Inbreeding under repeated full-sib mating

The two parents at each generation contribute one copy each to each of their two offspring.
Copies with the same label are identical by descent relative to the fixed base population.
-/

@[expose] public section

namespace WantedExt.Biology.FullSibInbreedingWanted

open Filter ProbabilityTheory
open scoped Topology

-- The four base-population labels of the two copies of each member of a mating pair.
-- The first index selects the female (`0`) or male (`1`); the second selects a copy.
@[nolint docBlame]
abbrev Copies (α : Type*) := Fin 2 × Fin 2 → α

-- Law of the mating pair at generation `t`. At each step, each of the two offspring
-- independently draws a uniform copy from each of the two parents; there is no selection.
@[nolint docBlame]
noncomputable def pairLaw {α : Type*} (founders : PMF (Copies α)) : ℕ → PMF (Copies α)
  | 0 => founders
  | t + 1 => (pairLaw founders t).bind fun p =>
      (uniformOn (Set.univ : Set (Copies (Fin 2)))).toPMF.map fun draw q => p (q.2, draw q)

-- The panmictic index `1 - F`, where `F` is the probability that the two copies of one
-- uniformly sampled member of the pair are identical by descent.
@[nolint docBlame]
noncomputable def panmicticIndex {α : Type*} (p : PMF (Copies α)) : ℝ :=
  let withinPair := p.bind fun x =>
    (uniformOn (Set.univ : Set (Fin 2))).toPMF.map fun i => (x (i, 0), x (i, 1))
  1 - (withinPair.toOuterMeasure {z | z.1 = z.2}).toReal

-- The probability of nonidentity by descent for independently sampled uniform copies,
-- one from each member of the mating pair.
@[nolint docBlame]
noncomputable def betweenNonidentity {α : Type*} (p : PMF (Copies α)) : ℝ :=
  let acrossPair := p.bind fun x =>
    (uniformOn (Set.univ : Set (Fin 2 × Fin 2))).toPMF.map fun ij => (x (0, ij.1), x (1, ij.2))
  (acrossPair.toOuterMeasure {z | z.1 ≠ z.2}).toReal

/-- **Nonidentity by descent in a line of full siblings.** Each generation's female and male
produce the next pair with no selection. Each offspring inherits a uniformly drawn copy from
each parent, with all four draws independent. Two copies are identical by descent when their
labels in the fixed base population agree. For a uniformly selected member of generation $t$,
let $F_t$ be the probability that its two copies are identical by descent and $h_t = 1 - F_t$ its
panmictic index. Let $k_t$ be the nonidentity probability for independent uniform draws of one
female copy and one male copy. The founding pair has a given joint law of its four labels, with
$h_0,k_0 \in [0,1]$.

Felsenstein gives $h_{t+1}=k_t$ and $k_{t+1}=h_t/4+k_t/2$ for $t\ge 0$, so
$k_{t+2}=k_{t+1}/2+k_t/4$. The roots of
$\lambda^2-\lambda/2-1/4=0$ are $\lambda_\pm=(1\pm\sqrt{5})/4$. For all $t\ge 0$,
$k_t=A\lambda_+^t+B\lambda_-^t$, where $A=(k_1-\lambda_-k_0)/(\lambda_+-\lambda_-)$
and $B=(\lambda_+k_0-k_1)/(\lambda_+-\lambda_-)$, with $k_1=h_0/4+k_0/2$ by the recurrence.
If the two founder probabilities are not both zero, then $A>0$, $k_t/\lambda_+^t\to A$,
$h_t/\lambda_+^t\to A/\lambda_+$ and $h_t\to 0$. The positive root rounds to $0.809$.
The index need not decrease at the first step: when the two founders each carry two copies
with the same label but the two labels differ across founders, $h_0=0$, $k_0=1$ and $h_1=1$.
If the founders are non-inbred and unrelated (the four labels are distinct almost surely),
then $h_0=k_0=1$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of
Washington, version of December 2019), Section V.10, equations (V-26)–(V-31), pp. 234–236
(not read; unverified). -/
theorem_wanted fullSibInbreeding {α : Type*} (founders : PMF (Copies α)) :
    let h := fun t => panmicticIndex (pairLaw founders t)
    let k := fun t => betweenNonidentity (pairLaw founders t)
    let rPlus := (1 + Real.sqrt 5) / 4
    let rMinus := (1 - Real.sqrt 5) / 4
    let A := (k 1 - rMinus * k 0) / (rPlus - rMinus)
    let B := (rPlus * k 0 - k 1) / (rPlus - rMinus)
    let exampleFounders := PMF.pure (Prod.fst : Copies (Fin 2))
    h 0 ∈ Set.Icc 0 1 ∧ k 0 ∈ Set.Icc 0 1 ∧
    (∀ t : ℕ, h (t + 1) = k t ∧ k (t + 1) = h t / 4 + k t / 2) ∧
    (∀ t : ℕ, k (t + 2) = k (t + 1) / 2 + k t / 4) ∧
    (∀ r : ℝ, r ^ 2 - r / 2 - 1 / 4 = 0 ↔ r = rPlus ∨ r = rMinus) ∧
    (∀ t : ℕ, k t = A * rPlus ^ t + B * rMinus ^ t) ∧
    |rPlus - 0.809| < 0.0005 ∧
    ((h 0 ≠ 0 ∨ k 0 ≠ 0) → 0 < A ∧
      Tendsto (fun t : ℕ => k t / rPlus ^ t) atTop (𝓝 A) ∧
      Tendsto (fun t : ℕ => h t / rPlus ^ t) atTop (𝓝 (A / rPlus)) ∧
      Tendsto h atTop (𝓝 0)) ∧
    panmicticIndex (pairLaw exampleFounders 0) = 0 ∧
    betweenNonidentity (pairLaw exampleFounders 0) = 1 ∧
    panmicticIndex (pairLaw exampleFounders 1) = 1 ∧
    ((∀ x ∈ founders.support, Function.Injective x) → h 0 = 1 ∧ k 0 = 1)

end WantedExt.Biology.FullSibInbreedingWanted
