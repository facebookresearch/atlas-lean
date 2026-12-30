/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.YuleMutationalBurden
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption

/-!
# Mutation counts and extinction in a discrete birth–death tumour

The pure-birth process uses the cell lineages of `YuleMutationalBurden`. The extinction
probability concerns only population size, with one transition per division or death.
-/

namespace WantedExt.Biology.CancerGenomics.DiscreteBirthDeathTumourWanted

open Domains.Biology.CancerGenomics.YuleMutationalBurden
open MathlibExt.Probability MeasureTheory Filter
open scoped Asymptotics NNReal Topology

/-- **Expected mutation counts and mean burden under pure birth.** Let `P` be a measure on a
measurable space `Ω`. Start with one mutation-free cell. At step `j ≥ 0`, cell `X j`, chosen
uniformly from the `j + 1` living cells, divides. Each daughter `b ∈ {0, 1}` inherits the mother's
mutations and acquires `U (j, b)` new mutations, all at distinct sites. These counts have
Poisson law of mean `μ ≥ 0`. The choices and counts are measurable and mutually independent
under `P` (`IsYuleModel P μ X U`).

After `i ≥ 0` steps let `Mᵢ` count each mutation present in the living lineages once, and `Cᵢ`
count it once per carrier. With `Hₙ = ∑_{k=1}^n 1/k`, `E[Mᵢ] = 2μi`,
`E[Cᵢ] = 2μ(i + 1)(H_{i+1} - 1)` and the expected mean burden `E[Cᵢ/(i + 1)]` is
`2μ(H_{i+1} - 1)`, asymptotically equivalent to `2μ log i` as `i → ∞`. Equivalence means
that the difference is little-o of the latter function, including when `μ = 0`.

Source: [C. Morison, D. Stark and W. Huang, *Single-cell mutational burden distributions in
birth-death processes* (arXiv:2309.06355v3, 2024, Model, pp. 3–5, Eq. (1); Results, pp. 6–7, 10;
Supplementary Proposition S7, p. 26)][morison2024burden]. The source describes logarithmic
growth but does not separately prove the asymptotic equivalence. -/
public theorem_wanted expected_mutations_and_mean_burden {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ℝ≥0} {X : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}
    (h : IsYuleModel P μ X U) :
    let L (i : ℕ) (ω : Ω) := lineage i fun j => X j ω
    let M (i : ℕ) (ω : Ω) := ∑ s ∈ Finset.univ.biUnion (fun k => (L i ω k).toFinset), U s ω
    let C (i : ℕ) (ω : Ω) := ∑ k : Fin (i + 1), burden (fun s => U s ω) (L i ω k)
    let mean (i : ℕ) := ∫ ω, (C i ω : ℝ) / (i + 1 : ℝ) ∂P
    (∀ i : ℕ, (∫ ω, (M i ω : ℝ) ∂P) = 2 * (μ : ℝ) * i ∧
      (∫ ω, (C i ω : ℝ) ∂P) = 2 * (μ : ℝ) * (i + 1) * ((harmonic (i + 1) : ℝ) - 1) ∧
      mean i = 2 * (μ : ℝ) * ((harmonic (i + 1) : ℝ) - 1)) ∧
    mean ~[atTop] (fun i : ℕ => 2 * (μ : ℝ) * Real.log i)

/-- **Extinction with an absorbing population cap.** Let `0 ≤ δ < β` and `β + δ = 1`. For a
positive integer cap `N`, the population size chain on `{0, …, N}` stays at either endpoint
once reached. At an interior size a uniformly chosen cell divides with probability `β` or dies
with probability `δ`, increasing or decreasing the size by one. From any `0 ≤ z ≤ N` the
probability of absorption at zero, the limit of the `z, 0` entry of the transition matrix
powers, is `γ(N) = (r^N - r^z)/(r^N - 1)` for `r = δ/β`. For fixed `z` this tends to `r^z`
as `N → ∞`, with `0^0 = 1`.

Source: [C. Morison, D. Stark and W. Huang, *Single-cell mutational burden distributions in
birth-death processes* (arXiv:2309.06355v3, 2024, Fig. 1a, p. 3; Supplementary Proposition S1,
Eq. (S1) and following remark, p. 16; transition matrix in the proof of Proposition S2,
p. 17)][morison2024burden]. -/
public theorem_wanted extinction_probability {β δ : ℝ} (hδ : 0 ≤ δ) (hβδ : δ < β)
    (hsum : β + δ = 1) (z : ℕ) :
    let T (N : ℕ) := Matrix.of (BirthDeathChain.prob
      (fun j => if 0 < j ∧ j < N then β else 0)
      (fun j => if 0 < j ∧ j < N then δ else 0) N)
    let r := δ / β
    let γ (N : ℕ) := (r ^ N - r ^ z) / (r ^ N - 1)
    (∀ N : ℕ, 0 < N → ∀ hz : z ≤ N,
      Tendsto (fun n : ℕ => (T N ^ n) ⟨z, Nat.lt_succ_of_le hz⟩ 0) atTop (𝓝 (γ N))) ∧
    Tendsto γ atTop (𝓝 (r ^ z))

end WantedExt.Biology.CancerGenomics.DiscreteBirthDeathTumourWanted
