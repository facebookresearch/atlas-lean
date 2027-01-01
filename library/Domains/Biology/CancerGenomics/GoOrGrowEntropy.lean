/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Classical
import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Equations

/-!
# Global weak solutions of a go-or-grow model with haptotaxis and repellence

Kolbe, Sfakianakis, Stinner, Surulescu and Lenz's global existence theorem for the go-or-grow
tumour invasion model of `Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis`, together with the
bounds on positive classical solutions of the regularized problem. The weak existence proof
uses discrete entropy estimates independently of the classical bounds.

## References

* N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple taxis:
  tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
  repellence", arXiv:2005.01444 (2020), Section 3: Theorem 3.2, Lemma 3.4 and the bounds
  (3.13)–(3.15).
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.GoOrGrowHaptotaxisWanted

/-- **Global weak solutions of the go-or-grow model under small repellence** (Kolbe,
Sfakianakis, Stinner, Surulescu and Lenz, Theorem 3.2 with Lemma 3.4). Let `1 ≤ n ≤ 3`, let
`Ω ⊆ ℝⁿ` be a bounded smooth domain with defining function `ρ` (`IsSmoothBoundedDomain`), let
`P` be positive parameters (`Parameters`), and let the diffusivity `D` satisfy assumption (3.5)
(`DiffusivityAssumption`). Let `m₀`, `p₀`, `v₀` be initial data (`InitialData`, hypothesis
(3.4)), let `θ > max {2, n}`, and let `m₀ε`, `p₀ε`, `v₀ε` be approximating families of these
data (`ApproxData`, (3.10)–(3.11)) whose values `p₀ε ε x` and `v₀ε ε x` (`ε ∈ (0, 1)`,
`x ∈ Ω`) and masses `∫_Ω m₀ε ε` (`ε ∈ (0, 1)`) form sets bounded above. Write
`A = pBound P Ω p₀ε`, `L = vBound Ω v₀ε` and `B = massBound P Ω p₀ε m₀ε`. Let `C₂ > 0` satisfy
`C₂ ≤ D m p v` for all `m ≥ 0`, `p ∈ [0, A]` and `v ∈ [0, L]`, and let `c₂ < 4γC₂/(μA²)`.
Then:

* there is a global weak solution `(m, p, v)` (`IsGlobalWeakSolution`, Definition 3.1) with
  `m ∈ L^∞((0, ∞); L¹(Ω))` (for some `K`, almost every `t > 0` has `m(·, t) ∈ L¹(Ω)` with
  `∫_Ω |m(·, t)| ≤ K`) and `p, v ∈ L^∞(Ω × (0, ∞))`;
* for every `ε ∈ (0, 1)`, every classical solution `(m, p, v)` of the regularized problem
  (3.9) with initial data `m₀ε ε`, `p₀ε ε`, `v₀ε ε` (`IsClassicalSolutionReg`, with exponent
  `θ` and regularization `ε`) that is positive on `Ω̄ × [0, ∞)` satisfies, for every `t ≥ 0`,
  `p(x, t) ≤ A` and `v(x, t) ≤ L` for all `x ∈ Ω̄`, and `∫_Ω m(·, t) ≤ B`.

Source: N. Kolbe, N. Sfakianakis, C. Stinner, C. Surulescu and J. Lenz, "Modeling multiple
taxis: tumor invasion with phenotypic heterogeneity, haptotaxis, and unilateral interspecies
repellence", arXiv:2005.01444 (2020), Section 3, Theorem 3.2 and Lemma 3.4 ((3.13)–(3.15)). -/
theorem exists_globalWeakSolution_of_small_repellence {n : ℕ} (hn1 : 1 ≤ n)
    (hn3 : n ≤ 3) {Ω : Set (E n)} {ρ : E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω ρ)
    (P : Parameters) {D : ℝ → ℝ → ℝ → ℝ} (hD : DiffusivityAssumption D)
    {m₀ p₀ v₀ : E n → ℝ} (h₀ : InitialData Ω m₀ p₀ v₀) {θ : ℝ} (hθ : max 2 (n : ℝ) < θ)
    {m₀ε p₀ε v₀ε : ℝ → E n → ℝ} (hε : ApproxData Ω ρ m₀ p₀ v₀ m₀ε p₀ε v₀ε)
    (hpb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, p₀ε ε x = y})
    (hvb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ω, v₀ε ε x = y})
    (hmb : BddAbove {y | ∃ ε ∈ Ioo (0 : ℝ) 1, ∫ x in Ω, m₀ε ε x = y})
    {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hDC₂ : ∀ m p v : ℝ, 0 ≤ m → p ∈ Icc 0 (pBound P Ω p₀ε) → v ∈ Icc 0 (vBound Ω v₀ε) →
      C₂ ≤ D m p v)
    (hc₂ : P.c₂ < 4 * P.γ * C₂ / (P.μ * pBound P Ω p₀ε ^ 2)) :
    (∃ m p v : E n → ℝ → ℝ, IsGlobalWeakSolution Ω P D m₀ p₀ v₀ m p v ∧
      (∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        MemLp (fun x => m x t) 1 (volume.restrict Ω) ∧ (∫ x in Ω, ‖m x t‖) ≤ K) ∧
      MemLp (fun z : E n × ℝ => p z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioi 0)) ∧
      MemLp (fun z : E n × ℝ => v z.1 z.2) ⊤ (volume.restrict (Ω ×ˢ Ioi 0))) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ m p v : E n → ℝ → ℝ,
      IsClassicalSolutionReg Ω ρ P D θ ε (m₀ε ε) (p₀ε ε) (v₀ε ε) m p v →
      (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → 0 < m x t ∧ 0 < p x t ∧ 0 < v x t) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ x ∈ closure Ω, p x t ≤ pBound P Ω p₀ε ∧ v x t ≤ vBound Ω v₀ε) ∧
          (∫ x in Ω, m x t) ≤ massBound P Ω p₀ε m₀ε := by
  -- Neither the lower dimension bound nor the size of the exponent is needed in this proof.
  let M : EntropyModel n := ⟨Ω, ρ, hΩ, P, D, hD, p₀ε, v₀ε, C₂, hC₂, hDC₂, hc₂⟩
  refine ⟨M.weak_existence hn3 h₀ hε hpb hvb, ?_⟩
  intro ε he m p v hs hpos t ht
  exact M.classical_bounds hpb hvb hmb he hs hpos ht

end WantedExt.Biology.CancerGenomics.GoOrGrowHaptotaxisWanted
