/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Stability
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Well-posedness of the nonlocal Cahn–Hilliard–nutrient tumour model

Frigeri, Lam and Rocca's results for the nonlocal Cahn–Hilliard–nutrient tumour model of
`Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient` with non-degenerate mobilities and
a regular potential: existence of a weak solution satisfying the energy inequality, its improved
time regularity and the energy equality for slowly growing proliferation functions (Theorem 2.1),
continuous dependence on the initial data in `(H¹)′` for constant mobilities (Theorem 2.2), and
the uniqueness of weak solutions that it gives.

## References

* S. Frigeri, K. F. Lam and E. Rocca, "On a diffuse interface model for tumour growth with
  non-local interactions and degenerate mobilities", preprint, arXiv:1703.03553v1 (2017),
  <https://arxiv.org/abs/1703.03553>, Section 2.1: Assumptions 2.1 and 2.2, Definition 2.1,
  Theorems 2.1 and 2.2, and the estimates (2.3), (2.5) and (2.6).
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Kernel
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.LowerBound
open Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Uniform
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardNutrientWanted

set_option maxHeartbeats 950000 in
-- The three clauses transport the graph and energy conclusions to spatial representatives.
/-- **Well-posedness of weak solutions of the nonlocal Cahn–Hilliard–nutrient tumour model**
(Frigeri, Lam and Rocca, Theorems 2.1 and 2.2). Let `p` be the data of the model (`Params`), with
domain `Ω` a bounded connected `C²` domain of `ℝ³` (`IsBoundedC2Domain`), constants `A > 0`,
`B > 0`, chemotaxis parameter `χ ≥ 0`, and a time horizon `T > 0`. The source states a bounded
domain; the `C²` boundary given by `IsBoundedC2Domain` is the regularity convention of this
statement. Write `Q = (0, T) × Ω`, `μ` for
the chemical potential and `S` for the source term of a weak solution (`Params.IsWeakSolution`),
`E` for the free energy (`Params.freeEnergy`) and `D` for the dissipation density
`m(φ) |∇μ|² + n(φ) |∇(σ + χ (1 - φ))|² + P(φ) (σ + χ (1 - φ) - μ)²` (`Params.dissipation`).

1. *Existence and energy inequality.* Let `q` be such that `p` satisfies (A1)–(A7) with growth
   exponent `q` (`Params.ExistenceHypotheses`), and let `φ₀, σ₀ ∈ L²(Ω)` with `Ψ(φ₀)` integrable
   on `Ω` (`Params.IsAdmissibleInitialData`). Then there is a weak solution `(φ, σ)` on `[0, T]`
   with initial data `(φ₀, σ₀)` and gradients `Dφ, Dσ, Dμ` such that `D` is integrable on `Q` and,
   for every `t ∈ (0, T]`, `Ψ(φ(t))` is integrable on `Ω` and
   `E(φ(t), σ(t)) + ∫_{(0,t) × Ω} D ≤ E(φ₀, σ₀)`. If moreover `q ≤ 4/3`, then the time derivatives
   `φ_t` and `σ_t`, which by the weak formulation are the functionals
   `ζ ↦ -∫_Ω (m(φ) ∇μ · ∇ζ - S ζ)` and `ζ ↦ -∫_Ω (n(φ) ∇(σ + χ (1 - φ)) · ∇ζ + S ζ)`, lie in
   `L²(0, T; (H¹(Ω))′)` (`IsL2DualFunctional`), `φ` and `σ` are continuous on `[0, T]` with values
   in `L²(Ω)` (`IsContinuousL2On`), and for every `t ∈ (0, T]` the energy inequality is an
   equality.
2. *Continuous dependence.* Let `r` be such that `p` satisfies (A3), (B1)–(B3) with exponent `r`
   (`Params.ContinuousDependenceHypotheses`: `J` as in (A3), `m = n = 1`, `P` Lipschitz and
   bounded, `Ψ` as in (A4) with `|Ψ'(s₁) - Ψ'(s₂)| ≤ c₆ (1 + |s₁|^r + |s₂|^r) |s₁ - s₂|`,
   `r ∈ [0, 4/3]`). For every bound `R` there is `C > 0` such that the following holds for any two
   admissible pairs of initial data `(φ₀ᵢ, σ₀ᵢ)` and any weak solutions `(φᵢ, σᵢ)` with these data
   whose norms `‖φᵢ‖²_{L^∞(0,T;L²)}`, `‖φᵢ‖²_{L²(0,T;H¹)}`, `‖σᵢ‖²_{L²(0,T;H¹)}` and
   `‖μᵢ‖²_{L²(0,T;H¹)}` are at most `R` (`Params.NormsLE`): for every `t ∈ (0, T]`,
   `‖φ₁(t) - φ₂(t)‖²_{(H¹)′} + ‖σ₁(t) - σ₂(t)‖²_{(H¹)′} + ∫_{(0,t) × Ω} ((φ₁ - φ₂)² + (σ₁ - σ₂)²)`
   is at most `C (‖φ₀₁ - φ₀₂‖²_{(H¹)′} + ‖σ₀₁ - σ₀₂‖²_{(H¹)′})`, and if moreover `r ≤ 2/3` then
   also `∫₀ᵗ ‖μ₁(s) - μ₂(s)‖²_{(H¹)′} ds` is at most the same bound (`h1DualNorm`).
3. *Uniqueness.* Under the hypotheses of part 2, for any exponent `r`, two weak solutions with the
   same admissible initial data `(φ₀, σ₀)` agree almost everywhere on `Ω` at every time
   `t ∈ [0, T]`.

Source: S. Frigeri, K. F. Lam and E. Rocca, arXiv:1703.03553v1, Section 2.1, Theorem 2.1 (energy
inequality (2.3), energy (2.4)) under Assumption 2.1 (A1)–(A8) and Theorem 2.2 (estimates (2.5)
and (2.6)) under (A3), Assumption 2.2 (B1)–(B3) and (A8). -/
theorem weakSolutions_wellPosed (p : Params) (T : ℝ) (hT : 0 < T)
    (hΩ : IsBoundedC2Domain p.Ω) (hA : 0 < p.A) (hB : 0 < p.B) (hχ : 0 ≤ p.χ) :
    (∀ q : ℝ, p.ExistenceHypotheses q → ∀ φ₀ σ₀ : E 3 → ℝ, p.IsAdmissibleInitialData φ₀ σ₀ →
      ∃ (φ σ : ℝ → E 3 → ℝ) (Dφ Dσ Dμ : Fin 3 → ℝ → E 3 → ℝ),
        p.IsWeakSolution T φ₀ σ₀ φ σ Dφ Dσ Dμ ∧
        IntegrableOn (p.dissipation φ σ Dφ Dσ Dμ) (Ioo 0 T ×ˢ p.Ω) ∧
        (∀ t ∈ Ioc 0 T, IntegrableOn (fun x => p.Ψ (φ t x)) p.Ω ∧
          p.freeEnergy (φ t) (σ t) + ∫ w in Ioo 0 t ×ˢ p.Ω, p.dissipation φ σ Dφ Dσ Dμ w ≤
            p.freeEnergy φ₀ σ₀) ∧
        (q ≤ 4 / 3 →
          IsL2DualFunctional p.Ω T (fun i t x => p.m (φ t x) * Dμ i t x)
            (fun t x => -p.source (φ t) (σ t) x) ∧
          IsL2DualFunctional p.Ω T (fun i t x => p.n (φ t x) * (Dσ i t x - p.χ * Dφ i t x))
            (fun t x => p.source (φ t) (σ t) x) ∧
          IsContinuousL2On p.Ω T φ ∧ IsContinuousL2On p.Ω T σ ∧
          ∀ t ∈ Ioc 0 T,
            p.freeEnergy (φ t) (σ t) + ∫ w in Ioo 0 t ×ˢ p.Ω, p.dissipation φ σ Dφ Dσ Dμ w =
              p.freeEnergy φ₀ σ₀)) ∧
    (∀ r : ℝ, p.ContinuousDependenceHypotheses r → ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (φ₀₁ σ₀₁ φ₀₂ σ₀₂ : E 3 → ℝ) (φ₁ σ₁ φ₂ σ₂ : ℝ → E 3 → ℝ)
        (Dφ₁ Dσ₁ Dμ₁ Dφ₂ Dσ₂ Dμ₂ : Fin 3 → ℝ → E 3 → ℝ),
        p.IsAdmissibleInitialData φ₀₁ σ₀₁ → p.IsAdmissibleInitialData φ₀₂ σ₀₂ →
        p.IsWeakSolution T φ₀₁ σ₀₁ φ₁ σ₁ Dφ₁ Dσ₁ Dμ₁ →
        p.IsWeakSolution T φ₀₂ σ₀₂ φ₂ σ₂ Dφ₂ Dσ₂ Dμ₂ →
        p.NormsLE T R φ₁ σ₁ Dφ₁ Dσ₁ Dμ₁ → p.NormsLE T R φ₂ σ₂ Dφ₂ Dσ₂ Dμ₂ →
        ∀ t ∈ Ioc 0 T,
          h1DualNorm p.Ω (φ₁ t - φ₂ t) ^ 2 + h1DualNorm p.Ω (σ₁ t - σ₂ t) ^ 2 +
              ∫ w in Ioo 0 t ×ˢ p.Ω,
                ((φ₁ w.1 w.2 - φ₂ w.1 w.2) ^ 2 + (σ₁ w.1 w.2 - σ₂ w.1 w.2) ^ 2) ≤
            C * (h1DualNorm p.Ω (φ₀₁ - φ₀₂) ^ 2 + h1DualNorm p.Ω (σ₀₁ - σ₀₂) ^ 2) ∧
          (r ≤ 2 / 3 →
            ∫ s in Ioo 0 t, h1DualNorm p.Ω
                (p.chemicalPotential (φ₁ s) (σ₁ s) - p.chemicalPotential (φ₂ s) (σ₂ s)) ^ 2 ≤
              C * (h1DualNorm p.Ω (φ₀₁ - φ₀₂) ^ 2 + h1DualNorm p.Ω (σ₀₁ - σ₀₂) ^ 2))) ∧
    (∀ r : ℝ, p.ContinuousDependenceHypotheses r →
      ∀ (φ₀ σ₀ : E 3 → ℝ) (φ₁ σ₁ φ₂ σ₂ : ℝ → E 3 → ℝ)
        (Dφ₁ Dσ₁ Dμ₁ Dφ₂ Dσ₂ Dμ₂ : Fin 3 → ℝ → E 3 → ℝ),
        p.IsAdmissibleInitialData φ₀ σ₀ →
        p.IsWeakSolution T φ₀ σ₀ φ₁ σ₁ Dφ₁ Dσ₁ Dμ₁ →
        p.IsWeakSolution T φ₀ σ₀ φ₂ σ₂ Dφ₂ Dσ₂ Dμ₂ →
        ∀ t ∈ Icc 0 T, φ₁ t =ᵐ[volume.restrict p.Ω] φ₂ t ∧ σ₁ t =ᵐ[volume.restrict p.Ω] σ₂ t) := by
  -- The estimates use absolute values of the coupling and hold for either sign.
  have _hχ := hχ
  constructor
  · intro q hq f g hfg
    obtain ⟨m⟩ := exists_model hΩ hA hB hq.kernel hq.convexity
    let z := pair (hfg.1.toLp f) (hfg.2.2.toLp g)
    have hf : ⇑(coord p.Ω 0 z) =ᵐ[volume.restrict p.Ω] f := by
      filter_upwards [coord_ae 0 z, pair_ae (hfg.1.toLp f) (hfg.2.2.toLp g), hfg.1.coeFn_toLp]
        with x hx hp he
      exact hx.trans (hp.1.trans he)
    have hg : ⇑(coord p.Ω 1 z) =ᵐ[volume.restrict p.Ω] g := by
      filter_upwards [coord_ae 1 z, pair_ae (hfg.1.toLp f) (hfg.2.2.toLp g), hfg.2.2.coeFn_toLp]
        with x hx hp he
      exact hx.trans (hp.2.trans he)
    have hz := (m.energy_eq z hf hg).1.2 hfg.2.1
    obtain ⟨F⟩ := family m hq hT z hz
    obtain ⟨e⟩ := evolution F hq hT
    obtain ⟨h⟩ := fluxes e hq
    let dφ := fun i t x => project (derivative p.Ω 0 i) e.Z (t, x)
    let dσ := fun i t x => project (derivative p.Ω 1 i) e.Z (t, x)
    let dμ := fun i t x => project (derivative p.Ω 0 i) e.Y (t, x)
    let D := p.dissipation (e.rep 0) (e.rep 1) dφ dσ dμ
    have he : D =ᵐ[cylinder p.Ω T] fun w => ∑ i, h.d i w ^ 2 := h.dissipation_eq hq
    have hs (t) (ht : t ≤ T) : (∫ w in Ioo 0 t ×ˢ p.Ω, D w) = h.spent t := by
      have sub : cylinder p.Ω t ≤ cylinder p.Ω T := by
        rw [← restrict_slab ht]; exact Measure.restrict_le_self
      rw [← cylinder_eq, integral_congr_ae (he.filter_mono (ae_mono sub)),
        integral_finsetSum _ (fun i _ => (Lp.memLp (h.d i)).integrable_sq.mono_measure sub)]
      rfl
    have he₀ := (m.energy_eq z hf hg).2 hz
    have ht (t) (h' : t ∈ Ioc 0 T) :=
      (m.energy_eq (e.u t) (e.slice 0 t) (e.slice 1 t)).2
        (h.decrease hq (Ioc_subset_Icc_self h')).1
    refine ⟨e.rep 0, e.rep 1, dφ, dσ, dμ, h.solution hq hf hg, ?_, ?_, ?_⟩
    · rw [IntegrableOn, ← cylinder_eq]
      exact (integrable_finsetSum _ (fun i _ => (Lp.memLp (h.d i)).integrable_sq)).congr he.symm
    · intro t ht'
      obtain ⟨hfin, hle⟩ := h.decrease hq (Ioc_subset_Icc_self ht')
      refine ⟨(m.energy_eq (e.u t) (e.slice 0 t) (e.slice 1 t)).1.1 hfin, ?_⟩
      rw [← ht t ht', hs _ ht'.2, ← he₀]
      exact hle
    · intro hq'
      obtain ⟨⟨k, hl⟩, h₁, h₂⟩ := Chain.dual h hq hq' hT
      have hc := Chain.continuous_state h hq hl
      refine ⟨h₁, h₂, Chain.continuous_rep e hc 0, Chain.continuous_rep e hc 1, ?_⟩
      intro t ht'
      rw [← ht t ht', hs _ ht'.2, ← he₀]
      exact Chain.equality h hq hl (Ioc_subset_Icc_self ht')
  constructor
  · intro r hr R
    obtain ⟨m⟩ := exists_model hΩ hA hB hr.kernel hr.convexity
    obtain ⟨C, hc, h⟩ := Stability.dependence m hr hT R
    refine ⟨C, hc, ?_⟩
    intro f g f' g' φ σ φ' σ' dφ dσ dμ dφ' dσ' dμ' _ _ h₁ h₂ hw hv t ht
    let w : Stability.Trace p T := ⟨f, g, φ, σ, dφ, dσ, dμ, h₁⟩
    let v : Stability.Trace p T := ⟨f', g', φ', σ', dφ', dσ', dμ', h₂⟩
    have h' := h w v hw hv t (Ioc_subset_Icc_self ht)
    have he : (∫ s in Ioc 0 t, ‖w.diff v s‖ ^ 2) = _ := (w.distance v).2 t ht.2
    rw [w.time_norm v hΩ (Ioc_subset_Icc_self ht), he, w.initial_norm v hΩ hT] at h'
    exact h'
  · intro r hr f g φ σ φ' σ' dφ dσ dμ dφ' dσ' dμ' _ h₁ h₂ t ht
    obtain ⟨m⟩ := exists_model hΩ hA hB hr.kernel hr.convexity
    exact Stability.unique m hr hT ⟨f, g, φ, σ, dφ, dσ, dμ, h₁⟩
      ⟨f, g, φ', σ', dφ', dσ', dμ', h₂⟩ rfl rfl ht

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardNutrientWanted
