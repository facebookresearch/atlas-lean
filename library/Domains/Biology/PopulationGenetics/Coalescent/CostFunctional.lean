/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Order.Cadlag

/-!
# Costs of the finite-alleles Kingman jump chain

We use the event labels in the transition rule of §3.1. A silent mutation increments the
entry for its own type in the mutation matrix. Costs depend on the displacement, so all silent
mutations have the same one-step cost at a given state.

## References

* [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under the
  coalescent* (§§2–3, arXiv:2412.06004v2)][faveroKoskela2026costs].
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Domains.Biology.PopulationGenetics.Coalescent.CostFunctional

noncomputable section

variable {d : ℕ}

/-- Event labels: `inl j` merges two lineages of type `j`; `inr (i,j)` changes a lineage from
`j` to `i` going backwards in time, including when `i = j`.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (§3.1, transition rule before (3.4))][faveroKoskela2026costs]. -/
abbrev Mark (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

/-- Given unordered sample probabilities `p`, the conditional type weight after counts `x` is
`π[i | x] = (xᵢ + 1) p(x + eᵢ) / ((∑ⱼ xⱼ + 1) p(x))`. Division by zero is zero.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definition 2.2, display after (2.2))][faveroKoskela2026costs]. -/
def conditionalType (p : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) (i : Fin d) : ℝ :=
  ((x i : ℝ) + 1) / ((∑ l, (x l : ℝ)) + 1) * (p (x + Pi.single i 1) / p x)

/-- Backward step weights at counts `x`, with mutation rate `θ/2` and forward matrix `P`.
For total `m ≥ 2`, put `D = m(m-1+θ)` and `rᵢ = π[i | x - eⱼ]` using `conditionalType p` for
the removed type `j`. A merger has weight `xⱼ(xⱼ-1)/(D rⱼ)`, a mutation from `j` to `i` has
weight `θ Pᵢⱼ xⱼ rᵢ/(D rⱼ)`, and padding has weight zero. Removing an absent type has weight
zero (natural subtraction truncates). At one lineage or the unused empty state only padding
`none` has positive weight, namely one. Division by zero is zero.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (§2.1, stopping rule and Definition 2.2; §3.1, (3.4))][faveroKoskela2026costs]. -/
def backwardProb (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (x : Fin d → ℕ) (e : Option (Mark d)) : ℝ :=
  let m := ∑ i, x i
  let den := (m : ℝ) * (m - 1 + θ : ℝ)
  if m ≤ 1 then if e = none then 1 else 0
  else match e with
    | none => 0
    | some (.inl j) =>
      (x j : ℝ) * (x j - 1 : ℝ) / den / conditionalType p (x - Pi.single j 1) j
    | some (.inr (i, j)) =>
      let r := conditionalType p (x - Pi.single j 1)
      θ * P i j * x j / den * (r i / r j)

/-- Sampling equations for the stationary model. Nonempty configurations have positive mass;
the singleton probabilities form a stationary probability vector for `P`. At each larger sample
the two families of backward probabilities together sum to one. This last equation writes the
sampling recursion by normalizing (2.2); the value of `p` at the empty configuration is unused.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (§2.1, ancestral distribution and Definition 2.2)][faveroKoskela2026costs]. -/
def IsSamplingLaw (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ) : Prop :=
  (∀ x, x ≠ 0 → 0 < p x) ∧
  (∑ i, p (Pi.single i 1)) = 1 ∧
  (∀ j, ∑ i, p (Pi.single i 1) * P i j = p (Pi.single j 1)) ∧
  ∀ x, 2 ≤ ∑ i, x i → ∑ e, backwardProb θ P p x e = 1

/-- Counts after the first `k` events of `w` starting at `x`. Padding leaves the state fixed.
Subtraction in each coordinate truncates at zero; removing an absent type has weight zero.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (§2.1, Definition 2.2)][faveroKoskela2026costs]. -/
def counts (x : Fin d → ℕ) (w : ℕ → Option (Mark d)) : ℕ → Fin d → ℕ
  | 0 => x
  | k + 1 =>
    let h := counts x w k
    match w k with
    | none => h
    | some (.inl j) => h - Pi.single j 1
    | some (.inr (i, j)) => h - Pi.single j 1 + Pi.single i 1

/-- Counts `x` divided by the scaling parameter `n` (zero for the unused index `n = 0`).

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definition 2.4)][faveroKoskela2026costs]. -/
def scaled (n : ℕ) (x : Fin d → ℕ) : Fin d → ℝ := fun i => (x i : ℝ) / n

/-- The signed vector removed in a backward step. The diagonal labels all give zero.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definitions 2.2 and 2.6)][faveroKoskela2026costs]. -/
def displacement : Mark d → (Fin d → ℤ)
  | .inl j => Pi.single j 1
  | .inr (i, j) => Pi.single j 1 - Pi.single i 1

/-- Paths on `[0,t]` of a real cost, `d` scaled counts and a matrix of mutation counts, before
imposing any regularity or range constraints.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Theorem 3.3)][faveroKoskela2026costs]. -/
abbrev JointPath (d : ℕ) (t : ℝ) :=
  Icc (0 : ℝ) t → ℝ × (Fin d → ℝ) × (Fin d × Fin d → ℕ)

/-- At `s` take the first `⌊sn⌋` events from `x`. Multiply their costs `c n v y` at the pre-step
scaled counts `y` and signed displacement `v`, scale the final counts, and count each mutation
label separately. Padding has unit cost and contributes no mutation. The initial product is one.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definitions 2.4–2.6, Theorem 3.3 and §3.1)][faveroKoskela2026costs]. -/
def samplePath (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (n : ℕ) (x : Fin d → ℕ)
    (w : ℕ → Option (Mark d)) (t : ℝ) : JointPath d t := fun s =>
  let k := ⌊s.val * n⌋₊
  let y := fun r => scaled n (counts x w r)
  (∏ r ∈ Finset.range k, (w r).elim 1 (fun e => c n (displacement e) (y r)),
   y k, fun ij => ∑ r ∈ Finset.range k, if w r = some (.inr ij) then 1 else 0)

/-- Finite sum for the expectation of `g` on the joint path, starting at `x`, under the true
backward law when `p` satisfies the sampling equations. Each word of length `⌊tn⌋` is weighted by
the product of its successive conditional probabilities. After absorption there is only one
continuation of positive weight, namely padding with `none`.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definition 2.2, Theorem 3.3 and §3.1)][faveroKoskela2026costs]. -/
def sampleExpectation (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (n : ℕ) (x : Fin d → ℕ)
    {t : ℝ} (g : JointPath d t → ℝ) : ℝ :=
  let k := ⌊t * n⌋₊
  ∑ word : Fin k → Option (Mark d),
    let w := fun r => if h : r < k then word ⟨r, h⟩ else none
    (∏ r ∈ Finset.range k, backwardProb θ P p (counts x w r) (w r)) * g (samplePath c n x w t)

/-- For `n > 0` the costs `c n v z` are positive for all step displacements `v` and nonzero
lattice states `z = x/n`. On the strictly positive orthant the functions `aⱼ` and `bᵢⱼ` are
continuous and `bᵢⱼ ≥ 1`. For every `δ > 0`, `n(c n eⱼ z - 1)` converges to `aⱼ(z)` and
`c n (eⱼ - eᵢ) z` to `bᵢⱼ(z)` uniformly over all labels and lattice points with every coordinate
at least `δ`, with no upper bound on those coordinates.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Definition 2.6 and Assumption 3.2)][faveroKoskela2026costs]. -/
def HasCostLimits (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ)
    (a : Fin d → (Fin d → ℝ) → ℝ) (b : Fin d × Fin d → (Fin d → ℝ) → ℝ) : Prop :=
  let interior := {y : Fin d → ℝ | ∀ i, 0 < y i}
  (∀ n : ℕ, 0 < n → ∀ x : Fin d → ℕ, x ≠ 0 → ∀ e, 0 < c n (displacement e) (scaled n x)) ∧
  (∀ j, ContinuousOn (a j) interior) ∧
  (∀ ij, ContinuousOn (b ij) interior ∧ ∀ y ∈ interior, 1 ≤ b ij y) ∧
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ x : Fin d → ℕ,
    (∀ i, δ ≤ scaled n x i) →
    (∀ j, |n * (c n (displacement (.inl j)) (scaled n x) - 1) - a j (scaled n x)| < ε) ∧
    (∀ ij, |c n (displacement (.inr ij)) (scaled n x) - b ij (scaled n x)| < ε)

/-- Bounded continuous tests for joint Skorokhod `J₁` convergence. Only values on càdlàg paths
of positive cost and nonnegative, nonzero scaled count vector matter. Continuity allows one
increasing bijection of the time interval, close to the identity, for **all** coordinates at once.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Theorem 3.3 and the weak convergence display, p. 9)][faveroKoskela2026costs]. -/
def IsJointTest {t : ℝ} (g : JointPath d t → ℝ) : Prop :=
  let E := {z : ℝ × (Fin d → ℝ) × (Fin d × Fin d → ℕ) |
    0 < z.1 ∧ 0 ≤ z.2.1 ∧ z.2.1 ≠ 0}
  let D := {x : JointPath d t | ∃ hx : ∀ s, x s ∈ E, IsCadlag (fun s => (⟨x s, hx s⟩ : E))}
  (∃ B : ℝ, ∀ x ∈ D, |g x| ≤ B) ∧
  ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ D,
    ∀ φ : Icc (0 : ℝ) t ≃o Icc (0 : ℝ) t,
      (∀ s, dist (φ s) s < δ ∧ dist (x s) (y (φ s)) < δ) → dist (g x) (g y) < ε

/-- Canonical space of matrices of nondecreasing, càdlàg, natural-valued paths on `[0,t]`
starting at zero, with the σ-algebra generated by the evaluations.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Theorem 3.3, mutation component)][faveroKoskela2026costs]. -/
abbrev MutationPaths (d : ℕ) (t : ℝ) :=
  Fin d × Fin d → {m : Icc (0 : ℝ) t → ℕ // Monotone m ∧ IsCadlag m ∧ ∀ s, s.val = 0 → m s = 0}

/-- `μ` is a probability measure under which the coordinate processes are independent, each with
independent increments. The increment for label `(i,j)` over `(s,r]` is Poisson with mean the
integral of `θ Pᵢⱼ yᵢ / (1-u)` from `s` to `r`. This is converted to a nonnegative real (zero
for a negative or undefined integral). Natural subtraction agrees with counting increments
because the paths are monotone.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Theorem 3.3, intensities following (3.2))][faveroKoskela2026costs]. -/
def IsMutationLaw (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ)
    {t : ℝ} (μ : Measure (MutationPaths d t)) : Prop :=
  IsProbabilityMeasure μ ∧ iIndepFun (fun ij ω => (ω ij).val) μ ∧
  ∀ ij, HasIndepIncrements (fun s ω => (ω ij).val s) μ ∧
    ∀ s r : Icc (0 : ℝ) t, s ≤ r →
      HasLaw (fun ω => (ω ij).val r - (ω ij).val s)
        (poissonMeasure (Real.toNNReal (∫ u in s.val..r.val, θ * P ij.1 ij.2 * y ij.1 / (1 - u)))) μ

/-- The limiting triple at `s`: follow the ray `Y(u) = (1-u)y`, use the mutation counts `ω` at
`s`, and multiply the exponential of `∑ᵢ yᵢ ∫₀ˢ aᵢ(Y(u)) du` by `bᵢⱼ(Y(τ))` at each arrival `τ`
of label `(i,j)` up to and including `s`. The zero-based product index `k` uses the first time
the count reaches at least `k+1`. The interval integral is zero for nonintegrable inputs.

Source: [M. Favero and J. Koskela, *Large-sample analysis of cost functionals for inference under
the coalescent* (Theorem 3.3, (3.2)–(3.3))][faveroKoskela2026costs]. -/
def limitPath (y : Fin d → ℝ) (a : Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d × Fin d → (Fin d → ℝ) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω : MutationPaths d t) : JointPath d t := fun s =>
  letI : Fact (0 ≤ t) := ⟨ht⟩
  let start : Icc (0 : ℝ) t := ⟨0, le_rfl, ht⟩
  let Y := fun u : ℝ => (1 - u) • y
  let M := fun ij => (ω ij).val s
  let τ := fun ij k => hittingBtwn (fun r (w : MutationPaths d t) => (w ij).val r)
    (Ici (k + 1)) start s ω
  (Real.exp (∑ i, y i * ∫ u in (0 : ℝ)..s.val, a i (Y u)) *
      ∏ ij, ∏ k ∈ Finset.range (M ij), b ij (Y (τ ij k).val),
   Y s.val, M)

/- Equations for computing finite observations and evaluating the limiting path. -/

lemma conditionalType_def (p : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) (i : Fin d) :
    conditionalType p x i =
      ((x i : ℝ) + 1) / ((∑ l, (x l : ℝ)) + 1) * (p (x + Pi.single i 1) / p x) := by rfl

lemma backwardProb_none (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (x : Fin d → ℕ) : backwardProb θ P p x none = if ∑ i, x i ≤ 1 then 1 else 0 := by
  simp [backwardProb]

lemma backwardProb_merge (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (x : Fin d → ℕ) (j : Fin d) :
    backwardProb θ P p x (some (.inl j)) =
      let m := ∑ i, x i
      if m ≤ 1 then 0 else
        (x j : ℝ) * (x j - 1 : ℝ) / (m * (m - 1 + θ) : ℝ) /
          conditionalType p (x - Pi.single j 1) j := by
  simp [backwardProb]

lemma backwardProb_mutation (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (x : Fin d → ℕ) (i j : Fin d) :
    backwardProb θ P p x (some (.inr (i, j))) =
      let m := ∑ l, x l
      let r := conditionalType p (x - Pi.single j 1)
      if m ≤ 1 then 0 else θ * P i j * x j / (m * (m - 1 + θ) : ℝ) * (r i / r j) := by
  simp [backwardProb]

lemma isSamplingLaw_iff (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ) :
    IsSamplingLaw θ P p ↔
      (∀ x, x ≠ 0 → 0 < p x) ∧
      (∑ i, p (Pi.single i 1)) = 1 ∧
      (∀ j, ∑ i, p (Pi.single i 1) * P i j = p (Pi.single j 1)) ∧
      ∀ x, 2 ≤ ∑ i, x i → ∑ e, backwardProb θ P p x e = 1 := Iff.rfl

lemma counts_zero (x : Fin d → ℕ) (w : ℕ → Option (Mark d)) : counts x w 0 = x := by rfl

lemma counts_succ (x : Fin d → ℕ) (w : ℕ → Option (Mark d)) (k : ℕ) :
    counts x w (k + 1) =
      match w k with
      | none => counts x w k
      | some (.inl j) => counts x w k - Pi.single j 1
      | some (.inr (i, j)) => counts x w k - Pi.single j 1 + Pi.single i 1 := by
  rw [counts]
  cases w k with
  | none => rfl
  | some e => cases e <;> rfl

lemma scaled_apply (n : ℕ) (x : Fin d → ℕ) (i : Fin d) :
    scaled n x i = (x i : ℝ) / n := by rfl

lemma displacement_merge (j : Fin d) : displacement (.inl j) = Pi.single j 1 := by rfl

lemma displacement_mutation (i j : Fin d) :
    displacement (.inr (i, j)) = Pi.single j 1 - Pi.single i 1 := by rfl

lemma samplePath_apply (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (n : ℕ) (x : Fin d → ℕ)
    (w : ℕ → Option (Mark d)) (t : ℝ) (s : Icc (0 : ℝ) t) :
    samplePath c n x w t s =
      let k := ⌊s.val * n⌋₊
      let y := fun r => scaled n (counts x w r)
      (∏ r ∈ Finset.range k, (w r).elim 1 (fun e => c n (displacement e) (y r)),
       y k, fun ij => ∑ r ∈ Finset.range k, if w r = some (.inr ij) then 1 else 0) := by rfl

lemma sampleExpectation_def (θ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (p : (Fin d → ℕ) → ℝ)
    (c : ℕ → (Fin d → ℤ) → (Fin d → ℝ) → ℝ) (n : ℕ) (x : Fin d → ℕ)
    {t : ℝ} (g : JointPath d t → ℝ) :
    sampleExpectation θ P p c n x g =
      let k := ⌊t * n⌋₊
      ∑ word : Fin k → Option (Mark d),
        let w := fun r => if h : r < k then word ⟨r, h⟩ else none
        (∏ r ∈ Finset.range k, backwardProb θ P p (counts x w r) (w r)) *
          g (samplePath c n x w t) := by rfl

lemma limitPath_zero (y : Fin d → ℝ) (a : Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d × Fin d → (Fin d → ℝ) → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : MutationPaths d t) :
    limitPath y a b ht ω ⟨0, le_rfl, ht⟩ = (1, y, 0) := by
  have hz : ∀ ij, (ω ij).val ⟨0, le_rfl, ht⟩ = 0 := fun ij => (ω ij).property.2.2 _ rfl
  simp [limitPath, hz, Pi.zero_def]

end

end Domains.Biology.PopulationGenetics.Coalescent.CostFunctional
