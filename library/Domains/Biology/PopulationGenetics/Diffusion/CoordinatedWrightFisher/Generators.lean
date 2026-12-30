/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
public import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Events
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum

/-! # Forward and ancestral generators with distinct neutral endpoint conventions -/

open MeasureTheory Set
open scoped unitInterval ENNReal NNReal

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CoordinatedWrightFisher

/-- Parameters of the forward generator and the Bernstein chain. The selection and mutation
measures are used only on `(-1,1)` and have no atom at zero. Rates are nonnegative.
`true` indexes type a; `false` indexes type A.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1) and §2](https://arxiv.org/abs/2407.01242v2). -/
structure Model where
  /-- Neutral reproduction measure; it may charge either endpoint. -/
  reproduction : Measure I
  /-- Coordinated selection measure. -/
  environment : Measure ℝ
  /-- Coordinated mutation measure. -/
  mutation : Measure ℝ
  /-- The neutral reproduction measure is finite. -/
  finite_reproduction : IsFiniteMeasure reproduction
  /-- The coordinated selection measure is finite. -/
  finite_environment : IsFiniteMeasure environment
  /-- The coordinated mutation measure is finite. -/
  finite_mutation : IsFiniteMeasure mutation
  /-- No mass at the origin of the selection measure. -/
  environment_zero : environment {0} = 0
  /-- No mass at the origin of the mutation measure. -/
  mutation_zero : mutation {0} = 0
  /-- Maximal selective family size. -/
  kappa : ℕ
  /-- At least two potential parents can be selected. -/
  kappa_gt : 1 < kappa
  /-- Selection rate for each family size. -/
  beta : ℕ → ℝ≥0
  /-- Type-a probabilities indexed by family size and number of type-a parents. -/
  color : ℕ → ℕ → I
  /-- An all-type-A family produces type A. -/
  color_zero : ∀ l, color l 0 = 0
  /-- An all-type-a family produces type a for admissible family sizes. -/
  color_full : ∀ l, 2 ≤ l → l ≤ kappa → color l l = 1
  /-- Individual mutation rates keyed by the target type. -/
  theta : Bool → ℝ≥0

/-- Frequency-dependent drift in the Bernstein representation of the selection rule.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §2(b)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def selectionDrift (P : Model) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 P.kappa, (P.beta l : ℝ) * ∑ i ∈ Finset.range (l + 1),
    basis l i x * ((P.color l i : ℝ) - (i : ℝ) / l)

/-- The neutral event averaged over the parent's type, before multiplication by the
jump intensity `z⁻²`. The two first-order terms cancel in this combination.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1) and §4.2](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def neutralChange (f : ℝ → ℝ) (x z : ℝ) : ℝ :=
  x * (f (x + z * (1 - x)) - f x) + (1 - x) * (f ((1 - z) * x) - f x)

/-- Coordinated selection moves the frequency by the signed increment `z*x*(1-x)`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def environmentUpdate (x z : ℝ) : ℝ := x + z * x * (1 - x)

/-- Positive marks move toward type a, negative marks toward type A. The zero mark is
the identity; its zero-denominator value is never used as a physical rate.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def mutationUpdate (x z : ℝ) : ℝ :=
  if 0 ≤ z then x + z * (1 - x) else (1 + z) * x

/-- Generator of the forward jump diffusion on twice differentiable tests. The atom
at zero is Brownian resampling. The neutral jump integral includes one but excludes
zero, and each of the other jump integrals uses marks strictly between minus one and one.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1) and §4.2](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def forwardGenerator (P : Model) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.reproduction.real {0} / 2 * x * (1 - x) * deriv (deriv f) x +
    (∫ z in {z : I | z ≠ 0}, neutralChange f x (z : ℝ) / (z : ℝ) ^ 2 ∂P.reproduction) +
    (selectionDrift P x + (P.theta true : ℝ) * (1 - x) - (P.theta false : ℝ) * x) * deriv f x +
    (∫ z in Ioo (-1 : ℝ) 1, (f (environmentUpdate x z) - f x) / |z| ∂P.environment) +
    ∫ z in Ioo (-1 : ℝ) 1, (f (mutationUpdate x z) - f x) / |z| ∂P.mutation

/-- The signed `k`-line mutation or selection rate before multiplying by `choose(n,k)`.
Integrate over the open half-interval, with exponent `k-1`, not the neutral `k-2`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equations (2.8)–(2.9)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def signedRate (Q : Measure ℝ) (toward_a : Bool) (n k : ℕ) : ℝ :=
  ∫ z in (if toward_a then Ioo (0 : ℝ) 1 else Ioo (-1 : ℝ) 0),
    |z| ^ (k - 1) * (1 - |z|) ^ (n - k) ∂Q

/-- Event labels distinguish the four ancestral maps. The index denotes the number
of merging, mutating or affected lines, or the selective family size.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definitions 2.1 and 3.2](https://arxiv.org/abs/2407.01242v2). -/
inductive Event
  | coal (k : ℕ)
  | select (l : ℕ)
  | force (toward_a : Bool) (k : ℕ)
  | pair (toward_a : Bool) (k : ℕ)
  deriving DecidableEq

/-- Finite set of candidate events at degree `n`, before dropping events of zero rate.
At degree zero there are no events, including no selective branching.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 2.1](https://arxiv.org/abs/2407.01242v2). -/
def events (P : Model) (n : ℕ) : Finset Event :=
  if n = 0 then ∅ else
    (Finset.Icc 2 n).image Event.coal ∪ (Finset.Icc 2 P.kappa).image Event.select ∪
      (Finset.univ : Finset Bool).biUnion (fun b =>
        (Finset.Icc 1 n).image (Event.force b) ∪ (Finset.Icc 1 n).image (Event.pair b))

/-- An ancestral move, using the parameters of the particular selective family size.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def applyEvent (P : Model) (v : Coeff) : Event → Coeff
  | .coal k => coalesce k v
  | .select l => branch l (fun i => P.color l i) v
  | .force b k => mutate b k v
  | .pair b k => coordinated b k v

/-- Rates from (2.7)–(2.9). Only the first-order mutation event receives an extra
individual mutation contribution. The neutral rate reuses the existing Λ-coalescent rate.
The formula is used only for events in `events P n`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 2.1](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def eventRate (P : Model) (n : ℕ) (e : Event) : ℝ := by
  letI := P.finite_reproduction
  exact match e with
  | .coal k => (n.choose k : ℝ) *
      MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate
        P.reproduction n k
  | .select l => n * (P.beta l : ℝ)
  | .force b k => (n.choose k : ℝ) * signedRate P.mutation b n k +
      (if k = 1 then n * (P.theta b : ℝ) else 0)
  | .pair b k => (n.choose k : ℝ) * signedRate P.environment b n k

/-- Rate operator of the Bernstein chain, with coincident destinations counted once per
event label. A self-event contributes zero to this operator.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 2.1 and §4.2](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def dualGenerator (P : Model) (g : Coeff → ℝ) (v : Coeff) : ℝ :=
  ∑ e ∈ events P v.1, eventRate P v.1 e * (g (applyEvent P v e) - g v)

/-- Scalars have no outgoing events, even under selection or nonzero mutation rates.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.5](https://arxiv.org/abs/2407.01242v2).

The result is the empty event sum at degree zero. -/
theorem dualGenerator_scalar (P : Model) (g : Coeff → ℝ) (u : ℝ) :
    dualGenerator P g (scalar u) = 0 := by simp [dualGenerator, events, scalar]

/-- A pure neutral atom at one merges all lines at once, not just a pair. This is the
rate before multiplying by the number of possible merging subsets (one full subset).

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.7)](https://arxiv.org/abs/2407.01242v2).

The formula evaluates the existing Λ-coalescent rate at a unit point mass. -/
theorem mergerRate_dirac_one (n k : ℕ) :
    MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate
      (Measure.dirac (1 : I)) n k = if k = n ∧ 2 ≤ n then 1 else 0 := by
  by_cases hk : 2 ≤ k ∧ k ≤ n
  · rw [MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate_of_le
      _ hk.1 hk.2, integral_dirac]
    by_cases he : k = n
    · subst k
      simp [hk.1]
    · have hne : n - k ≠ 0 := by omega
      simp [he, zero_pow hne]
  · have he : ¬ (k = n ∧ 2 ≤ n) := by omega
    simp [MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent.mergerRate, hk, he]

end Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
