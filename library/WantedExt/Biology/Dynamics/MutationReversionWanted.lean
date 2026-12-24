/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MutationReversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Split counts and conditional type statistics with mutation and reversion

`Domains.Biology.Dynamics.MutationReversion` gives the discrete finite-shape probabilities,
including their Catalan sum and conditional uniformity, and counts splits on a tree with
prescribed lifetimes. The discrete generating function uses only finite masses, even if the
tree can be infinite. The two conditional expectations exclude the root from both counts.

## References

* [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
  (author manuscript dated 31 December 2025,
  §§2.1–2.2, 3.1 and Appendix A)][huangPrivault2026binary] (not read; unverified)
-/

public section

namespace WantedExt.Biology.Dynamics.MutationReversionWanted

open BinaryTree Domains.Biology.Dynamics.MutationReversion MeasureTheory ProbabilityTheory

/-- For split probability `0 ≤ p ≤ 1`, `q = 1-p` and real `δ` with `4pq|δ| ≤ 1`, the generating
series of the finite split masses converges to `2q/(1 + √(1 - 4pqδ))`. For every real `δ` the
sum is `1` at `p = 0` and `0` at `p = 1`. No term is assigned to an infinite tree.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Proposition 2.1, (2.2)–(2.3))][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted hasSum_splitMass_mul_pow (p δ : ℝ) :
    let q := 1 - p
    p ∈ Set.Icc 0 1 → 4 * p * q * |δ| ≤ 1 →
      HasSum (fun n => splitMass p n * δ ^ n) (2 * q / (1 + Real.sqrt (1 - 4 * p * q * δ)))

/-- For `0 ≤ p ≤ 1`, the tree is finite almost surely (the probabilities of all finite split
counts sum to one) if and only if `p ≤ 1/2`, including the critical case.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Proposition 2.1 and Appendix A, p. 20)][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted hasSum_splitMass_one_iff (p : ℝ) :
    p ∈ Set.Icc 0 1 → (HasSum (splitMass p) 1 ↔ p ≤ 1 / 2)

/-- For `0 ≤ p < 1/2` and `q = 1-p`, the mean number of splits, equivalently the mean number
of non-root individuals of positive type, is `p/(q-p)`.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Proposition 2.1, (2.4))][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted hasSum_meanSplits (p : ℝ) :
    p ∈ Set.Ico 0 (1 / 2) → HasSum (fun n : ℕ => (n : ℝ) * splitMass p n) (p / (1 - p - p))

/-- Start with one individual of any type and give all binary addresses independent
exponential lifetimes of rate `r > 0`. At `t ≥ 0` the number of splits strictly before `t`,
equivalently the count of non-root individuals of positive type, has mass `a (1-a)^m` at each
`m ≥ 0`, where `a = exp(-rt)`. At time zero the mass is concentrated at zero.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(§3.1, Proposition 3.1, (3.1))][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted measureReal_yuleCount_eq (r t : ℝ) (hr : 0 < r) (m : ℕ) :
    have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    let μ := Measure.infinitePi (fun _ : List Bool => expMeasure r)
    0 ≤ t → μ.real {τ | yuleCount t τ = m} = Real.exp (-r * t) * (1 - Real.exp (-r * t)) ^ m

/-- For split probability `0 < p < 1`, initial type `j ≥ 0` and `l,m ≥ 1`, condition on `m`
splits. The mean number of type-`l` individuals other than the root is the sum of two terms
divided by `Cₘ`: for `0 < d = l-j ≤ m` take `(d+1)/(m+1)` times `choose(2m-d,m)`, and for
`l ≤ m` take `choose(2m-l,m+1)`. Each term is zero outside its stated range.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Corollary 2.3, (2.7))][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted conditional_mean_typeCount (p : ℝ) (j l m : ℕ) :
    p ∈ Set.Ioo 0 1 → 1 ≤ l → 1 ≤ m →
      (∑ t ∈ treesOfNumNodesEq m, shapeWeight p t * typeCount l j t) / splitMass p m =
        ((if j < l ∧ l - j ≤ m then
            ((↑(l - j) : ℝ) + 1) / (m + 1 : ℝ) * Nat.choose (2 * m - (l - j)) m
          else 0) +
          (if l ≤ m then (Nat.choose (2 * m - l) (m + 1) : ℝ) else 0)) / catalan m

/-- For `0 < p < 1/2`, `q = 1-p`, root type `j ≥ 0` and `k ≥ 1`, the mean fraction of
positive-type non-root individuals of type `k`, given at least one split, is `q/p` times
`B(p;k+1,-1)` plus, only for `d = k-j > 0`, `q/p` times `((d+1) B(p;d,0) - p^d/q)`.
Here `B` denotes the incomplete beta integral.

Source: [Q. Huang and N. Privault, *Binary Galton–Watson trees with mutations*
(Corollary 2.4, (2.10), Appendix A, pp. 25–26)][huangPrivault2026binary] (not read; unverified) -/
public theorem_wanted hasSum_typeProportion (p : ℝ) (j k : ℕ) :
    let q := 1 - p
    p ∈ Set.Ioo 0 (1 / 2) → 1 ≤ k →
      HasSum (fun n : ℕ => ∑ t ∈ treesOfNumNodesEq (n + 1),
        shapeWeight p t / p * ((typeCount k j t : ℝ) / (n + 1 : ℝ)))
        (q / p * (∫ u in (0 : ℝ)..p, u ^ k / (1 - u) ^ 2) +
          if j < k then
            q / p * (((↑(k - j) : ℝ) + 1) * (∫ u in (0 : ℝ)..p, u ^ (k - j - 1) / (1 - u)) -
              p ^ (k - j) / q)
          else 0)

end WantedExt.Biology.Dynamics.MutationReversionWanted
