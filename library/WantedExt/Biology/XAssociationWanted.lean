/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.AssociationTests.XAssociation
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import WantedExt.Biology.EffectiveSampleSizeWanted

/-!
# X-chromosome association tests with and without a sex interaction
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open MathlibExt.Biology.StatisticalGenetics.XAssociation
open WantedExt.Biology.EffectiveSampleSizeWanted (noncentralChiSquareOne)

namespace WantedExt.Biology.XAssociation

/-- **Stratified equivalence and single-variant power loss.**

For independent female and male responses with a common link $g$, take $p$ genetic columns
per sex. A predictor in each sex ranges over a specified domain with nonnegative measurable
densities relative to a σ-finite base, giving probability laws with integrable coordinates
and linked means equal to the predictor. Choose full and intercept-only maximum likelihood
fits with positive likelihood in each sex. The joint likelihood is the product on the product
predictor domain. In the stratified
design and in the design with intercept, sex indicator, genetic columns and their interactions
with sex, the corresponding full and restricted fits are maxima. Testing all $2p$ genetic
coefficients against zero gives the same Wald, score and likelihood-ratio statistics in both
designs, even after nonzero column rescalings within each sex in the interaction design.
The sex indicator is $0$ for females and $1$ for males.

The statistics use Fisher information at the full fit for Wald and at the restricted fit
for score, with singular inverses and undefined gradients or integrals set to zero. At regular
fits the joint triple is the sum of the two separate triples: regularity here means density
differentiability in the coefficients at the observation and almost surely under the fitted
law, a centered square-integrable score and nonsingular information, at both fits in each sex.
For a common nonzero dosage multiplier within each sex, the two upper tail sets of quadratic
genetic scores at the restricted fits are unchanged for arbitrary fixed weight matrices,
including squared burden and SKAT-type scores. This expresses coding invariance for combinations
of the two calibrated tails, not equality of uncalibrated kernel values.

Separately, in the one-additive-variant power model the correct and incorrect coding laws are
noncentral chi-squares with one degree of freedom and noncentralities $c_1 β^2$ and $c_2 β^2$,
where $0 < c_2 < c_1$. For $c_2 < a < c_1$ the level twice the standard normal tail at
$√a |β|$ is in $(0,1)$ for nonzero effect $β$ and has upper normal half-level quantile
$√a |β|$. For any such choice of level, the incorrect minus correct CDF at the central
chi-square upper critical value tends to one as $|β|$ tends to infinity.

Source: [Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and
rare variants*, J. Comput. Biol. (2026), Section 3 (Theorem 1, Appendix A) and Section 4
(Lemma 1 and Theorem 2), numbering of arXiv:2511.18948
(not read; unverified)][baiChen2026xChromosome].
The general rescalings, tail sets and conventions at singular fits are formal details derived
here, not claims about the scope of the source. -/
public theorem_wanted stratified_equivalence_and_power_loss :
    (∀ (nf nm p : ℕ) (g : ℝ → ℝ) (νf : Measure (Fin nf → ℝ)) (νm : Measure (Fin nm → ℝ))
      (f : (Fin nf → ℝ) → (Fin nf → ℝ) → ℝ) (m : (Fin nm → ℝ) → (Fin nm → ℝ) → ℝ)
      (Df : Set (Fin nf → ℝ)) (Dm : Set (Fin nm → ℝ))
      (Xf : Matrix (Fin nf) (Fin p) ℝ) (Xm : Matrix (Fin nm) (Fin p) ℝ)
      (yf : Fin nf → ℝ) (ym : Fin nm → ℝ) (bf bf₀ bm bm₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin p)),
      IsLinkedModel g νf f Df → IsLinkedModel g νm m Dm →
      IsFitPair f Df (stratumDesign Xf) yf bf bf₀ →
      IsFitPair m Dm (stratumDesign Xm) ym bm bm₀ →
      let left := fun v : Fin (nf + nm) → ℝ => v ∘ Fin.castAdd nm
      let right := fun v : Fin (nf + nm) → ℝ => v ∘ Fin.natAdd nf
      let ν := (νf.prod νm).map (fun z => Fin.append z.1 z.2)
      let d := fun η y => f (left η) (left y) * m (right η) (right y)
      let D := {η | left η ∈ Df ∧ right η ∈ Dm}
      let y := Fin.append yf ym
      let X := jointDesign false Xf Xm
      let b := jointCoefficients false bf bm
      let b₀ := jointCoefficients false bf₀ bm₀
      let T := testTriple ν d X y b b₀
      IsFitPair d D X y b b₀ ∧
      (∀ cf cm : Fin p → ℝ, (∀ j, cf j ≠ 0) → (∀ j, cm j ≠ 0) →
        let Z := jointDesign true (Xf * diagonal cf) (Xm * diagonal cm)
        let pack := fun u v => jointCoefficients true
          (recodeCoefficients cf u) (recodeCoefficients cm v)
        let a := pack bf bm
        let a₀ := pack bf₀ bm₀
        IsFitPair d D Z y a a₀ ∧ testTriple ν d Z y a a₀ = T) ∧
      (IsRegularFit νf f (stratumDesign Xf) yf bf →
        IsRegularFit νf f (stratumDesign Xf) yf bf₀ →
        IsRegularFit νm m (stratumDesign Xm) ym bm →
        IsRegularFit νm m (stratumDesign Xm) ym bm₀ →
        T = testTriple νf f (stratumDesign Xf) yf bf bf₀ +
          testTriple νm m (stratumDesign Xm) ym bm bm₀) ∧
      (∀ (r t : ℝ) (Kf Km : Matrix (Fin p) (Fin p) ℝ), r ≠ 0 → t ≠ 0 →
        scoreTailSet f (r • Xf) bf₀ Kf yf = scoreTailSet f Xf bf₀ Kf yf ∧
        scoreTailSet m (t • Xm) bm₀ Km ym = scoreTailSet m Xm bm₀ Km ym)) ∧
    (∀ c₁ c₂ a : ℝ, 0 < c₂ → c₂ < a → a < c₁ →
      let level := fun (β α : ℝ) => α ∈ Set.Ioo (0 : ℝ) 1 ∧
        cdfQuantile (gaussianReal 0 1) (1 - α / 2) = Real.sqrt a * |β|
      (∀ β : ℝ, β ≠ 0 → level β (2 * (1 - cdf (gaussianReal 0 1) (Real.sqrt a * |β|)))) ∧
      (∀ α : ℝ → ℝ, (∀ β : ℝ, β ≠ 0 → level β (α β)) →
        Tendsto (fun β =>
          let x := chiSquareCriticalValue 1 (α β)
          cdf (noncentralChiSquareOne (c₂ * β ^ 2)) x -
            cdf (noncentralChiSquareOne (c₁ * β ^ 2)) x)
          (comap (fun β : ℝ => |β|) atTop) (𝓝 1)))

end WantedExt.Biology.XAssociation
