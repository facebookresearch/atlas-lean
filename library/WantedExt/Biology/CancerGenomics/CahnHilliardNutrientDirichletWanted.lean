/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

/-!
# Well-posedness of the Cahn–Hilliard–nutrient tumour model with Dirichlet data

The page's two theorems for the system of
`Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet`: a weak solution exists and
obeys the energy estimate (2.3), whose constant does not depend on the nutrient relaxation
`κ`, and two weak solutions with the regularity of Theorem 2.4 depend continuously on their
data, so the solution is unique in that class.

## References

* H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
  conditions modeling tumor growth with chemotaxis", *Discrete Contin. Dyn. Syst.* 37(8)
  (2017), 4277–4308, <https://doi.org/10.3934/dcds.2017183>; preprint arXiv:1604.00287,
  <https://doi.org/10.48550/arXiv.1604.00287>. Theorem 2.2 with (2.3) (existence and the
  energy estimate) and Theorem 2.4 with Assumption 2 (continuous dependence); numbering of
  arXiv:1604.00287v2, the accepted version.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

open Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CahnHilliardNutrientDirichletWanted

/-- **Existence with the energy estimate (2.3).** For every datum the system has a weak
solution in the sense of Definition 2.1, and the two sides of (2.3) are related by a constant
that depends on the data but not on the nutrient relaxation `κ`: the constant is chosen before
`κ`.

Source: H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
conditions modeling tumor growth with chemotaxis", *Discrete Contin. Dyn. Syst.* 37(8) (2017),
4277–4308, https://doi.org/10.3934/dcds.2017183, Theorem 2.2 with (2.3) (numbering of
arXiv:1604.00287v2). -/
theorem_wanted exists_weakSolution_of_admissibleData {M : Model} (hM : Assumptions M)
    {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T)
    (muInf sigInf dtSigInf : ℝ → E 3 → ℝ) (φ₀ σ₀ sigInf0 : E 3 → ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ : ℝ, 0 < κ →
        IsAdmissibleData (M.withKappa κ) Ω T muInf sigInf dtSigInf φ₀ σ₀ sigInf0 →
        ∃ φ mu sig : ℝ → E 3 → ℝ,
          ∃ sol : WeakSolution (M.withKappa κ) Ω T muInf sigInf φ₀ σ₀ φ mu sig,
            estimateLhs (M.withKappa κ) Ω T φ sig sol.Dφ sol.Dmu sol.Dsig ≤
              ENNReal.ofReal C *
                estimateRhs (M.withKappa κ) Ω T sigInf dtSigInf σ₀ sigInf0

/-- **Continuous dependence and uniqueness (Theorem 2.4).** Under the source's second
assumption — constant mobility, Lipschitz interpolation and the polynomial bound on the
increments of `Ψ'` — two weak solutions whose `L²(0, T; H³)` and `L^∞(0, T; H¹)` phase-field
norms and `L^∞(0, T; L²)` nutrient norms are bounded by a finite `R` differ by at most a
constant `C(R)` times the difference of their data, in the norms of the source's estimate; in
particular the solution is unique in that class at almost every time. The suprema in time are
essential suprema, so neither side depends on the representatives.

Source: H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
conditions modeling tumor growth with chemotaxis", *Discrete Contin. Dyn. Syst.* 37(8) (2017),
4277–4308, https://doi.org/10.3934/dcds.2017183, Assumption 2 and Theorem 2.4 (numbering of
arXiv:1604.00287v2). -/
theorem_wanted continuousDependence_of_weakSolutions {M : Model} (hM : Assumptions M)
    {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T)
    (hD : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ y, M.D y = D₀)
    (hh : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z, |M.h y - M.h z| ≤ L * |y - z|)
    (hΨ : ∃ k₃ : ℝ, 0 ≤ k₃ ∧
      ∀ y z, |M.Ψ' y - M.Ψ' z| ≤ k₃ * (1 + |y| ^ 4 + |z| ^ 4) * |y - z|)
    (R : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ muInf₁ sigInf₁ dtSigInf₁ muInf₂ sigInf₂ dtSigInf₂ : ℝ → E 3 → ℝ,
      ∀ φ₀₁ σ₀₁ φ₀₂ σ₀₂ : E 3 → ℝ, ∀ φ₁ mu₁ sig₁ φ₂ mu₂ sig₂ : ℝ → E 3 → ℝ,
        WeakSolution M Ω T muInf₁ sigInf₁ φ₀₁ σ₀₁ φ₁ mu₁ sig₁ →
        WeakSolution M Ω T muInf₂ sigInf₂ φ₀₂ σ₀₂ φ₂ mu₂ sig₂ →
        IsWeakTimeDerivOn T Ω (fun t x => sigInf₁ t x - sigInf₂ t x)
          (fun t x => dtSigInf₁ t x - dtSigInf₂ t x) →
        lqSobolevNorm 2 3 2 T Ω φ₁ ≤ (R : ℝ≥0∞) → lqSobolevNorm 2 3 2 T Ω φ₂ ≤ (R : ℝ≥0∞) →
        essSup (fun t => sobolevNorm 1 2 Ω (φ₁ t)) (volume.restrict (Ioo (0 : ℝ) T)) ≤ R →
        essSup (fun t => sobolevNorm 1 2 Ω (φ₂ t)) (volume.restrict (Ioo (0 : ℝ) T)) ≤ R →
        essSup (fun t => eLpNorm (sig₁ t) 2 (volume.restrict Ω))
            (volume.restrict (Ioo (0 : ℝ) T)) ≤ R →
        essSup (fun t => eLpNorm (sig₂ t) 2 (volume.restrict Ω))
            (volume.restrict (Ioo (0 : ℝ) T)) ≤ R →
        (essSup (fun t => eLpNorm (fun x => φ₁ t x - φ₂ t x) 2 (volume.restrict Ω) ^ 2 +
              ENNReal.ofReal M.κ *
                eLpNorm (fun x => sig₁ t x - sig₂ t x) 2 (volume.restrict Ω) ^ 2)
            (volume.restrict (Ioo (0 : ℝ) T)) +
          lqSobolevNorm 2 0 2 T Ω (fun t x => mu₁ t x - mu₂ t x) ^ 2 +
          lqSobolevNorm 2 1 2 T Ω (fun t x => sig₁ t x - sig₂ t x) ^ 2 +
          lqSobolevNorm 2 1 2 T Ω (fun t x => φ₁ t x - φ₂ t x) ^ 2 ≤
            ENNReal.ofReal C *
              (eLpNorm (fun x => φ₀₁ x - φ₀₂ x) 2 (volume.restrict Ω) ^ 2 +
                ENNReal.ofReal M.κ *
                  eLpNorm (fun x => σ₀₁ x - σ₀₂ x) 2 (volume.restrict Ω) ^ 2 +
                lqSobolevNorm 2 1 2 T Ω (fun t x => muInf₁ t x - muInf₂ t x) ^ 2 +
                lqSobolevNorm 2 1 2 T Ω (fun t x => sigInf₁ t x - sigInf₂ t x) ^ 2 +
                ENNReal.ofReal M.κ *
                  essSup (fun t => eLpNorm (fun x => sigInf₁ t x - sigInf₂ t x) 2
                      (volume.restrict Ω)) (volume.restrict (Ioo (0 : ℝ) T)) ^ 2 +
                ENNReal.ofReal (M.κ ^ 2) *
                  lqSobolevNorm 2 0 2 T Ω
                    (fun t x => dtSigInf₁ t x - dtSigInf₂ t x) ^ 2)) ∧
        (muInf₁ = muInf₂ → sigInf₁ = sigInf₂ → φ₀₁ = φ₀₂ → σ₀₁ = σ₀₂ →
          ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
            (∀ᵐ x ∂volume.restrict Ω, φ₁ t x = φ₂ t x) ∧
            (∀ᵐ x ∂volume.restrict Ω, mu₁ t x = mu₂ t x) ∧
            ∀ᵐ x ∂volume.restrict Ω, sig₁ t x = sig₂ t x)

end WantedExt.Biology.CancerGenomics.CahnHilliardNutrientDirichletWanted
