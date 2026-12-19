/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integrals of the site frequency spectrum of the Bolthausen–Sznitman coalescent

Kersting, Siri-Jégousse and Wences express the moments of the site frequency spectrum of the
Bolthausen–Sznitman coalescent through Gamma-function integrals over `p ∈ (0, 1)`, where
`p = e^{-t}` stands for the time `t` (Section 3 of the source). In the source:

* `L₁ n b`: by Theorem 3.1, for `1 ≤ b ≤ n - 1` the expected length `E[ℓ_{n,b}]` of the
  branches that subtend `b` of `n` genes is `n L₁(n, b)`;
* `L₂ n b₁ b₂`, `L₃ n b₁ b₂`: in the proof of Theorem 3.1, the contributions to
  `E[ℓ_{n,b₁} ℓ_{n,b₂}]` of a block of size `b₁` at an earlier time inside a block of size `b₂`
  at a later time, and of a pair of disjoint blocks;
* `f₁ u`: by Theorem 3.4 (iii), the limit of `n E[SFS_{n,b}] / μ` when `b / n → u ∈ (0, 1)`;
  by Theorem 2.1, `∫_I f₁(u) du` is the expected total length of the branches of the coalescent
  of an infinite population whose families have asymptotic frequencies in `I ⊆ (0, 1)`;
* `G x = (1 + e^x) / (π² + x²)`: the function of the limit law of the lengths of the families
  larger than `n / 2` (Corollary 4.2).

This module only defines these functions and proves none of these results. Theorem 3.1,
Theorem 3.4 (iii) and Corollary 4.2 are stated, without proof, in the wanted theorem
`siteFrequencySpectrum_bolthausenSznitman` of
`WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFSWanted`, which corrects the
`L₂` term of the second moments on the diagonal `b₁ = b₂` by a factor `2`; the source's
decomposition of the second moments into the `L₂` and `L₃` terms, and its Theorem 2.1, are not
stated in this library.

Where a mutation rate appears below, `μ` is the mutation rate per lineage per unit time: the
source's `θ`, and `θ / 2` in the convention `θ = 4Nu` of `Domains/Biology/README.md`.

The arguments `n`, `b`, `b₁`, `b₂` are natural numbers, cast to `ℝ` inside the integrands. The
integrals are interval integrals, with Lean's conventions `x / 0 = 0` and `Real.Gamma` vanishing
at the nonpositive integers; these affect the integrands only on null sets (finitely many points,
or the diagonal `p₁ = p₂`) in the ranges where the source uses them, `1 ≤ b ≤ n - 1` and
`1 ≤ b₁ ≤ b₂ ≤ n - 1`, and `L₃` only where `b₁ + b₂ ≤ n`.

## Main definitions

* `L₁ n b`, `L₂ n b₁ b₂`, `L₃ n b₁ b₂`: the integrals of the source's moment formulas.
* `f₁ u`: the function of the source's asymptotic spectrum.
* `G x`: the function of the source's limit law for large families.

## References

* G. Kersting, A. Siri-Jégousse and A. H. Wences, *Site frequency spectrum of the
  Bolthausen-Sznitman coalescent*, arXiv:1910.01732v1 (2019): Section 3 (`L₁`, `L₂`, `L₃` before
  Theorem 3.1), equation (2) of the introduction (`f₁`), Corollary 4.2 (`G`). Published in ALEA
  Lat. Am. J. Probab. Math. Stat. 18 (2021), 1483–1505, doi:10.30757/alea.v18-53, where `L₁`,
  `L₂`, `L₃` are called `F₁`, `F₂`, `F₃` and `f₁` is (1.2).
-/

@[expose] public section

open Real

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS

/-- **The integral `L₁`** of Kersting, Siri-Jégousse and Wences (Section 3):
`L₁(n, b) = ∫₀¹ Γ(b - p) / Γ(b + 1) · Γ(n - b + p) / Γ(n - b + 1) · dp / (Γ(1 - p) Γ(1 + p))`,
with `n` and `b` cast to `ℝ`. By Theorem 3.1 of the source (stated, not proved, in the wanted
theorem `siteFrequencySpectrum_bolthausenSznitman`), for `1 ≤ b ≤ n - 1` the expected total length
of the branches of the Bolthausen–Sznitman `n`-coalescent that subtend exactly `b` genes is
`n L₁(n, b)`. For these `b`, the only point of `[0, 1]` where Lean's conventions change the
integrand is `p = 1`, where Lean reads `Γ(0)` as `0`: a null set. -/
def L₁ (n b : ℕ) : ℝ :=
  ∫ p in (0 : ℝ)..1, Gamma (b - p) / Gamma (b + 1) * (Gamma (n - b + p) / Gamma (n - b + 1)) /
    (Gamma (1 - p) * Gamma (1 + p))

/-- **The integral `L₂`** of Kersting, Siri-Jégousse and Wences (Section 3):
`L₂(n, b₁, b₂) = ∫₀¹ ∫₀^{p₁} Γ(b₁ - p₁) / Γ(b₁ + 1) · Γ(b₂ - b₁ + p₁ - p₂) / Γ(b₂ - b₁ + 1) ·
Γ(n - b₂ + p₂) / Γ(n - b₂ + 1) · dp₂ dp₁ / (p₁ Γ(1 - p₁) Γ(p₁ - p₂) Γ(p₂ + 1))`, with `n`, `b₁`,
`b₂` cast to `ℝ`: the inner integral runs over `p₂ ∈ (0, p₁)` and the outer one over
`p₁ ∈ (0, 1)`. In the source's proof of Theorem 3.1 (not proved here), for
`1 ≤ b₁ ≤ b₂ ≤ n - 1`, `n L₂(n, b₁, b₂)` is the part of `E[ℓ_{n,b₁} ℓ_{n,b₂}]` from a block of
size `b₁` at a time `t₁` inside a block of size `b₂` at a time `t₂ ≥ t₁` (`p_i = e^{-t_i}`); for
`b₁ = b₂` the times `t₂ < t₁` contribute as much again, which the source misses (also not proved
here; the wanted theorem `siteFrequencySpectrum_bolthausenSznitman` states the second moments with
this factor `2`). For `b₁ = b₂` the factor `Γ(p₁ - p₂) / Γ(1)` of the integrand cancels against
`Γ(p₁ - p₂)` for `p₂ < p₁`. -/
def L₂ (n b₁ b₂ : ℕ) : ℝ :=
  ∫ p₁ in (0 : ℝ)..1, ∫ p₂ in (0 : ℝ)..p₁,
    Gamma (b₁ - p₁) / Gamma (b₁ + 1) * (Gamma (b₂ - b₁ + p₁ - p₂) / Gamma (b₂ - b₁ + 1)) *
      (Gamma (n - b₂ + p₂) / Gamma (n - b₂ + 1)) /
      (p₁ * Gamma (1 - p₁) * Gamma (p₁ - p₂) * Gamma (p₂ + 1))

/-- **The integral `L₃`** of Kersting, Siri-Jégousse and Wences (Section 3):
`L₃(n, b₁, b₂) = ∫₀¹ ∫₀¹ Γ(b₁ - p₁) / Γ(b₁ + 1) · Γ(b₂ - p₂) / Γ(b₂ + 1) ·
Γ(n - b₁ - b₂ + p₁ + p₂) / Γ(n - b₁ - b₂ + 1) · dp₂ dp₁ /
(Γ(1 - p₁) Γ(1 - p₂) (p₁ ∨ p₂) Γ(p₁ + p₂))`, with `n`, `b₁`, `b₂` cast to `ℝ` and `p₁ ∨ p₂` the
maximum. In the source's proof of Theorem 3.1 (not proved here), for `1 ≤ b₁ ≤ b₂ ≤ n - 1` with
`b₁ + b₂ ≤ n`, `n L₃(n, b₁, b₂)` is the part of `E[ℓ_{n,b₁} ℓ_{n,b₂}]` from two disjoint blocks of
sizes `b₁` and `b₂`. For `b₁ + b₂ > n` no two disjoint blocks have these sizes and the source uses
no `L₃`; Lean then reads `Γ(n - b₁ - b₂ + 1)`, at a nonpositive integer, as `0`. -/
def L₃ (n b₁ b₂ : ℕ) : ℝ :=
  ∫ p₁ in (0 : ℝ)..1, ∫ p₂ in (0 : ℝ)..1,
    Gamma (b₁ - p₁) / Gamma (b₁ + 1) * (Gamma (b₂ - p₂) / Gamma (b₂ + 1)) *
      (Gamma (n - b₁ - b₂ + p₁ + p₂) / Gamma (n - b₁ - b₂ + 1)) /
      (Gamma (1 - p₁) * Gamma (1 - p₂) * max p₁ p₂ * Gamma (p₁ + p₂))

/-- **The function `f₁`** of Kersting, Siri-Jégousse and Wences (equation (2) of the
introduction, (1.2) in the journal version):
`f₁(u) = ∫₀¹ u^{-1-p} (1 - u)^{p-1} sin(π p) / (π p) dp` for `u ∈ (0, 1)`, with real powers. By
Theorem 3.4 (iii) of the source (stated, not proved, in the wanted theorem
`siteFrequencySpectrum_bolthausenSznitman`), `n E[SFS_{n,b}] → μ f₁(u)` when `b / n → u ∈ (0, 1)`,
for mutations at rate `μ` per lineage per unit time. By Theorem 2.1 of the source (not proved
here), `∫_I f₁(u) du` is the expected total length of the branches of the coalescent of an infinite
population whose families have asymptotic frequencies in `I ⊆ (0, 1)`. The source uses `f₁` only
for `u ∈ (0, 1)`; at `p = 0`, where Lean reads `sin(π p) / (π p)` as `0`, the integrand is changed
on a null set only. -/
def f₁ (u : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, u ^ (-1 - p) * (1 - u) ^ (p - 1) * (sin (π * p) / (π * p))

/-- **The function `G`** of Kersting, Siri-Jégousse and Wences (Corollary 4.2):
`G(x) = (1 + e^x) / (π² + x²)`, which the source also writes as `∫₀¹ e^{p x} sin(π p) / π dp`; the
two agree by two integrations by parts (not proved here). -/
def G (x : ℝ) : ℝ :=
  (1 + exp x) / (π ^ 2 + x ^ 2)

end Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS
