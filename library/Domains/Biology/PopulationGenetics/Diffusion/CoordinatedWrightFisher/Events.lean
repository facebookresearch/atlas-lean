/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bernstein coefficients and their four ancestral operations -/

open scoped BigOperators

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CoordinatedWrightFisher

/-- A vector has degree label `n` and exactly `n+1` entries. The label need not equal
the degree of the polynomial it represents.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §2.1 and equation (2.10)](https://arxiv.org/abs/2407.01242v2). -/
abbrev Coeff := Σ n : ℕ, Fin (n + 1) → ℝ

/-- The coordinate at a natural-number index, with zero extension outside the vector.
Every positive-probability term of an ancestral operation uses a valid coordinate.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2](https://arxiv.org/abs/2407.01242v2). -/
def entry (v : Coeff) (i : ℕ) : ℝ := if h : i < v.1 + 1 then v.2 ⟨i, h⟩ else 0

/-- The binomial probability polynomial for `i` successes in `n` trials.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.10)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def basis (n i : ℕ) (x : ℝ) : ℝ := (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

/-- Bernstein duality function: pair each coefficient with its binomial probability.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.10)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def evaluate (x : ℝ) (v : Coeff) : ℝ :=
  ∑ i ∈ Finset.range (v.1 + 1), entry v i * basis v.1 i x

/-- Vector supported on the last coordinate, used to extract the `n`th power moment.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Theorem 2.6](https://arxiv.org/abs/2407.01242v2). -/
def momentVector (n : ℕ) : Coeff := ⟨n, fun i => if i.val = n then 1 else 0⟩

/-- Evaluating a moment vector gives `x^n`, including the unit constant for `n=0`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Theorem 2.6 and equation (2.10)](https://arxiv.org/abs/2407.01242v2).

The identity follows by keeping the last term of the Bernstein sum. -/
theorem evaluate_momentVector (n : ℕ) (x : ℝ) : evaluate x (momentVector n) = x ^ n := by
  unfold evaluate
  rw [Finset.sum_eq_single n]
  · simp [momentVector, entry, basis]
  · intro i hi hn
    simp [momentVector, entry, hn]
  · simp [momentVector]

/-- A scalar coefficient vector; no event acts on a vector of this degree.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.5](https://arxiv.org/abs/2407.01242v2). -/
def scalar (u : ℝ) : Coeff := ⟨0, fun _ => u⟩

/-- Evaluating a scalar vector always returns its unique coefficient.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.5 and §5.3](https://arxiv.org/abs/2407.01242v2).

This is the one-term Bernstein sum. -/
theorem evaluate_scalar (x u : ℝ) : evaluate x (scalar u) = u := by
  simp [evaluate, scalar, entry, basis]

/-- Two coefficients with specified values at `x=0` and `x=1`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.3](https://arxiv.org/abs/2407.01242v2). -/
def linear (u w : ℝ) : Coeff := ⟨1, fun i => if i.val = 0 then u else w⟩

/-- Coalescence of `k` lines, for `2 ≤ k ≤ n`. The merged block's type is chosen
with probability `i/(n-k+1)` conditional on the reduced sample having `i` type-a lines.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(a)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def coalesce (k : ℕ) (v : Coeff) : Coeff :=
  ⟨v.1 - k + 1, fun i =>
    let p := (i.val : ℝ) / (v.1 - k + 1 : ℕ)
    p * entry v (i.val + k - 1) + (1 - p) * entry v i.val⟩

/-- Hypergeometric mass: among `b` sampled objects from `N` with `i` marked, exactly
`j` are marked. Only indices `j ≤ b` are used below.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §1.1 and Definition 3.2(b)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def hyperMass (N i b j : ℕ) : ℝ :=
  (i.choose j : ℝ) * ((N - i).choose (b - j) : ℝ) / (N.choose b : ℝ)

/-- A selective branching of size `l` chooses `l` possible parents. The replacement
is of type a with probability `p j` if `j` chosen parents have that type. This map is
used at positive rate only when there is a line to branch and `l ≥ 2`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(b)](https://arxiv.org/abs/2407.01242v2). -/
noncomputable def branch (l : ℕ) (p : ℕ → ℝ) (v : Coeff) : Coeff :=
  ⟨v.1 + l - 1, fun i => ∑ j ∈ Finset.range (l + 1),
    hyperMass (v.1 + l - 1) i.val l j *
      (p j * entry v (i.val + 1 - j) + (1 - p j) * entry v (i.val - j))⟩

/-- Force `k` lines to the mutated type. `true` means type a (so the old index gains
`k`); `false` means type A (so the old index is unchanged).

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(d,e)](https://arxiv.org/abs/2407.01242v2). -/
def mutate (toA : Bool) (k : ℕ) (v : Coeff) : Coeff :=
  ⟨v.1 - k, fun i => entry v (if toA then i.val + k else i.val)⟩

/-- Place the `k` pairs in the first `2k` positions of the new sample. The remainder
are unpaired. A pair transmits type a if either member has that type for `toA=true`,
and only if both do for `toA=false`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §3.3(c) and Definition 3.2(c)](https://arxiv.org/abs/2407.01242v2). -/
def pairTally (toA : Bool) (n k : ℕ) (marked : Finset ℕ) : ℕ :=
  ((Finset.range k).filter fun i =>
    if toA then 2 * i ∈ marked ∨ 2 * i + 1 ∈ marked
    else 2 * i ∈ marked ∧ 2 * i + 1 ∈ marked).card +
  ((Finset.range (n - k)).filter fun i => 2 * k + i ∈ marked).card

/-- Coordinated branching of `k` lines, using the exact uniform `i`-subset form of
the paper's paired hypergeometric law. It has `n+k+1` coefficients.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(c)](https://arxiv.org/abs/2407.01242v2).

Averaging over `i`-subsets realizes the paired law directly. -/
noncomputable def coordinated (toA : Bool) (k : ℕ) (v : Coeff) : Coeff :=
  ⟨v.1 + k, fun i =>
    (∑ J ∈ (Finset.range (v.1 + k)).powersetCard i.val,
      entry v (pairTally toA v.1 k J)) / ((v.1 + k).choose i.val : ℝ)⟩

end Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
