/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HypercubeVirusCTLNested
public import WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted

/-!
# The hypercube virus–CTL network: cycles and the nested reduction

The page's two theorems for the hypercube specialization of the virus–CTL network of
`WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted`, with the combinatorics of
`Domains.Biology.Epidemiology.HypercubeVirusCTLNested`: variants forming a cycle that spans a
subcube cannot all be positive at an equilibrium when their alternating sum of reproduction
numbers is nonzero, and under uniform escape costs with a strict immunodominance hierarchy the
surviving repertoire is the nested chain along the escape path.

The first statement is the page's **correction** of the source: the source states the cycle
result for every simple `2^j`-cycle, but its proof treats the cycle as an embedded `Q_j`, and
the page exhibits an `8`-cycle of `Q_4` — `0000, 0100, 0110, 1110, 1111, 1011, 1001, 1000` —
that admits an equilibrium with all eight variants positive although its alternating sum is
`2`. The statement below is therefore restricted to cycles spanning a subcube.

## Main definitions

* `hypercubeParams`: the general model's parameters specialized to a hypercube network, with
  `a i j = a j · [j ∈ Λ i]`.

## References

* Cameron J. Browne and Hal L. Smith, "Dynamics of virus and immune response in multi-epitope
  network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
  <https://doi.org/10.1007/s00285-018-1224-z>; numbering as in arXiv:1705.01188v2, Section 5.
-/

open Filter Finset Set
open scoped Topology

open WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted
open WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted.Params
open Domains.Biology.Epidemiology.HypercubeVirusCTLNested

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HypercubeVirusCTLNestedWanted

/-- **The parameters of a hypercube network**: the general model's killing rates specialize to
`a i j = a j` when variant `i` is susceptible at epitope `j`, and `0` otherwise.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2); the page records this as the general network with
`a i j = a j · [j ∈ Λ i]`. -/
noncomputable def hypercubeParams {m n : ℕ} (variant : Fin m → Variant n) (R : Fin m → ℝ)
    (a : Fin n → ℝ) (γ : Fin m → ℝ) (σ ρ : Fin n → ℝ) : Params m n where
  R := R
  a := fun i j => if j ∈ susceptible (variant i) then a j else 0
  γ := γ
  σ := σ
  ρ := ρ

/-- **No equilibrium carries a whole subcube cycle.** If the variants indexed around a cycle
spanning a subcube have a nonzero alternating sum of reproduction numbers, no equilibrium of
the hypercube network has all of them positive. In particular, since every `4`-cycle of the
hypercube spans a square face, four variants forming a square generically do not coexist.

This is the page's correction of the source, which states the result for every simple
`2^j`-cycle: the page's `8`-cycle of `Q_4` has alternating sum `2` and yet admits an
equilibrium with all eight variants positive, so the hypothesis that the cycle spans a
subcube cannot be dropped.

Source: C. J. Browne and H. L. Smith, "Dynamics of virus and immune response in multi-epitope
network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
https://doi.org/10.1007/s00285-018-1224-z, Section 5 (numbering as in arXiv:1705.01188v2),
as corrected by the page. -/
theorem_wanted not_positive_of_subcubeCycle {m n d : ℕ} {variant : Fin m → Variant n}
    {R : Fin m → ℝ} {a : Fin n → ℝ} {γ : Fin m → ℝ} {σ ρ : Fin n → ℝ}
    (hP : (hypercubeParams variant R a γ σ ρ).Admissible)
    {free : Finset (Fin n)} {base : Variant n} {c : Fin (2 ^ d) → Variant n}
    (hc : IsSubcubeCycle d free base c) {idx : Fin (2 ^ d) → Fin m}
    (hidx : ∀ k, variant (idx k) = c k)
    (hsum : alternatingSum variant R idx ≠ 0)
    {e : State m n} (he : IsEquilibrium (hypercubeParams variant R a γ σ ρ) e)
    (hx : 0 < e.1) :
    ¬ ∀ k, 0 < e.2.1 (idx k)

/-- **Uniform costs give a nested network.** With a uniform escape cost and a strict
immunodominance hierarchy, index the escape path so that `path i` is the variant that has
escaped the `i` most dominant responses, and set `Rpath (i + 1) = R (path i)` (so the page's
`y_i`, `R_i` are `path (i - 1)`, `Rpath i`). Let `k` be the largest index in `[1, n]` whose
reproduction number exceeds its threshold, or `0`. Then the variants `path i` and the
responses `j` with `i, j < k` are **uniformly persistent** (one `ε` for all positive initial
data), the next variant `path k` persists exactly when its reproduction number exceeds the
`k`-th threshold, and every other variant and every response `j ≥ k` vanishes — in particular
every variant off the escape path.

Source: C. J. Browne and H. L. Smith, "Dynamics of virus and immune response in multi-epitope
network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
https://doi.org/10.1007/s00285-018-1224-z, Section 5, the uniform-cost theorem (numbering as
in arXiv:1705.01188v2). -/
theorem_wanted tendsto_zero_of_uniformCost {m n : ℕ} (hn : 0 < n) {variant : Fin m → Variant n}
    (hvar : Function.Injective variant) {R : Fin m → ℝ} {a : Fin n → ℝ} {γ : Fin m → ℝ}
    {σ ρ : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (hP : (hypercubeParams variant R a γ σ ρ).Admissible)
    {f R₁ : ℝ} (hcost : IsUniformCost variant R f R₁)
    (hhier : IsStrictHierarchy fun j => immunodominanceThreshold a ρ j)
    {path : ℕ → Fin m} (hpath : ∀ i ≤ n, variant (path i) = nestedVariant n i)
    {s Rpath : ℕ → ℝ}
    (hs : ∀ i : Fin n, s (i + 1) = immunodominanceThreshold a ρ i) (hs0 : s 0 = 0)
    (hRpath : ∀ i, i ≤ n → Rpath (i + 1) = R (path i))
    {k : ℕ} (hk : k ≤ n)
    (hkcond : k = 0 ∨ threshold s Rpath k < Rpath k)
    (hkmax : ∀ l, k < l → l ≤ n → Rpath l ≤ threshold s Rpath l)
    :
    (∃ ε > 0, ∀ x : ℝ → State m n, IsSolution (hypercubeParams variant R a γ σ ρ) x →
        (∀ t, Positive (x t)) →
        (∀ i, i < k → ε ≤ liminf (fun t => (x t).2.1 (path i)) atTop) ∧
        ∀ j : Fin n, (j : ℕ) < k → ε ≤ liminf (fun t => (x t).2.2 j) atTop) ∧
      (threshold s Rpath k < Rpath (k + 1) →
        ∃ ε > 0, ∀ x : ℝ → State m n, IsSolution (hypercubeParams variant R a γ σ ρ) x →
          (∀ t, Positive (x t)) →
          ε ≤ liminf (fun t => (x t).2.1 (path k)) atTop) ∧
      ∀ x : ℝ → State m n, IsSolution (hypercubeParams variant R a γ σ ρ) x →
        (∀ t, Positive (x t)) →
        (Rpath (k + 1) ≤ threshold s Rpath k →
          Tendsto (fun t => (x t).2.1 (path k)) atTop (𝓝 0)) ∧
        (∀ i : Fin m, (∀ l ≤ k, i ≠ path l) →
          Tendsto (fun t => (x t).2.1 i) atTop (𝓝 0)) ∧
        ∀ j : Fin n, k ≤ (j : ℕ) → Tendsto (fun t => (x t).2.2 j) atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.HypercubeVirusCTLNestedWanted
