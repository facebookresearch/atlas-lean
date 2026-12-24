/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.CovarianceBilinDual
import MathlibExt.Probability.LinearNonGaussianIdentifiability
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Kac–Bernstein characterization

Independence of two inputs and of their sum and difference forces Gaussian marginals with a
common covariance. No moment is assumed. The nonconstant real case specializes the existing
reversible linear additive-noise theorem; continuous linear observations give the Banach result.
-/

noncomputable section
open MeasureTheory
open scoped ProbabilityTheory NNReal
namespace ProbabilityTheory.KacBernstein

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma constant_of_self_indep {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {X : Ω → S} (hx : Measurable X) (h : IndepFun X X P) :
    ∃ c : S, X =ᵐ[P] fun _ ↦ c := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have : IsZeroOneMeasure (P.map X) := ⟨fun {s} hs => by
    rw [Measure.map_apply hx hs]
    exact measure_eq_zero_or_one_of_indepSet_self
      ((indepFun_iff_indepSet_preimage hx hx).mp h s s hs hs)⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map X)
  exact ⟨c, (show HasLaw X (.dirac c) P from ⟨hx.aemeasurable, hc⟩).ae_eq_of_dirac⟩

private lemma scalar_gaussian {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) (hs : IndepFun (X + Y) (X - Y) P) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P := by
  by_cases dx : ∃ c : ℝ, X =ᵐ[P] fun _ ↦ c
  · obtain ⟨c, hc⟩ := dx
    have same := hs.comp (show Measurable (fun x : ℝ ↦ x - c) by fun_prop)
      (show Measurable (fun x : ℝ ↦ c - x) by fun_prop)
    obtain ⟨d, hd⟩ := constant_of_self_indep hy (same.congr (by
      filter_upwards [hc] with ω hω; simp [hω]) (by
      filter_upwards [hc] with ω hω; simp [hω]))
    exact ⟨(hasLaw_dirac_of_ae_eq hc).hasGaussianLaw,(hasLaw_dirac_of_ae_eq hd).hasGaussianLaw⟩
  by_cases dy : ∃ c : ℝ, Y =ᵐ[P] fun _ ↦ c
  · obtain ⟨c, hc⟩ := dy
    have same := hs.comp (show Measurable (fun x : ℝ ↦ x - c) by fun_prop)
      (show Measurable (fun x : ℝ ↦ x + c) by fun_prop)
    obtain ⟨d, hd⟩ := constant_of_self_indep hx (same.congr (by
      filter_upwards [hc] with ω hω; simp [hω]) (by
      filter_upwards [hc] with ω hω; simp [hω]))
    exact ⟨(hasLaw_dirac_of_ae_eq hd).hasGaussianLaw,(hasLaw_dirac_of_ae_eq hc).hasGaussianLaw⟩
  -- At slopes 1 and 1/2 the backward residual is exactly half the difference.
  have back := hs.symm.comp (show Measurable (fun x : ℝ ↦ x / 2) by fun_prop) measurable_id
  have hres : (fun ω ↦ X ω - (1 / 2 : ℝ) * (1 * X ω + Y ω)) = (fun x : ℝ ↦ x / 2) ∘ (X - Y) := by
    funext ω; simp only [Function.comp_apply, Pi.sub_apply, one_mul]; ring
  obtain ⟨⟨m, v, _, ex⟩, ⟨n, w, _, ey⟩⟩ :=
    MathlibExt.ComputerScience.LinearNonGaussianIdentifiabilityWanted.gaussian_of_indepFun_backward
      hx hy hi (not_exists.1 dx) (not_exists.1 dy) (φ := 1) one_ne_zero (ψ := 1 / 2) (by
        rw [hres]; simpa only [one_mul, Function.id_comp, Pi.add_def] using back)
  exact ⟨(show HasLaw X (gaussianReal m v) P from ⟨hx.aemeasurable, ex⟩).hasGaussianLaw,
    (show HasLaw Y (gaussianReal n w) P from ⟨hy.aemeasurable, ey⟩).hasGaussianLaw⟩

private lemma cov_diff {X Y : Ω → ℝ} (mx : MemLp X 2 P) (my : MemLp Y 2 P) :
    cov[X + Y, X - Y; P] = Var[X; P] - Var[Y; P] := by
  rw [covariance_add_left mx my (mx.sub my), covariance_sub_right mx mx my,
    covariance_sub_right my mx my, covariance_self mx.aemeasurable, covariance_self my.aemeasurable,
    covariance_comm Y X]; ring

private def sums (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E × E :=
  let x := ContinuousLinearMap.fst ℝ E E; let y := ContinuousLinearMap.snd ℝ E E
  (x + y).prod (x - y)

/-- **Kac–Bernstein characterization of real Gaussian laws.** Suppose $X,Y$ are independent
real random variables. Their sum and difference are independent exactly when both laws are
Gaussian with the same variance. Their means can differ; zero variance is allowed. Neither
moments nor densities are assumed for the inputs.

Sources:
- The real characterization is due to [M. Kac (1939)](https://doi.org/10.2307/2371328) and S. N.
  Bernstein (1941), as recorded by Ryu and Kim,
  [Theorem 1, p. 1 and references 1 and 6, p. 4](https://arxiv.org/pdf/2202.06005v2#page=1), and
  Lukacs and King,
  [NBS Report 2545, §1](https://www.govinfo.gov/content/pkg/GOVPUB-C13-5ac99216f9c57a615ce3a2d999eea2ea/pdf/GOVPUB-C13-5ac99216f9c57a615ce3a2d999eea2ea.pdf#page=5).
  Ryu and Kim assume finite variances; Lukacs and King assume the relevant moments (second
  moments for two inputs).
- M. V. Myronyuk,
  [*On the Skitovich–Darmois theorem and Heyde theorem in a Banach space*](https://doi.org/10.1007/s11253-009-0142-z),
  [§2, Theorem A and proof, Ukrainian pp. 1236–1237](https://umj.imath.kiev.ua/index.php/umj/article/download/3239/3224#page=3),
  includes the moment-free real case with equal variances. The converse here follows by
  computing the covariance of the two jointly Gaussian forms. -/
public theorem indep_sum_sub_iff {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y P) : IndepFun (X + Y) (X - Y) P ↔
      HasGaussianLaw X P ∧ HasGaussianLaw Y P ∧ Var[X; P] = Var[Y; P] := by
  constructor
  · intro h; obtain ⟨gx, gy⟩ := scalar_gaussian hx hy hi h
    refine ⟨gx, gy, sub_eq_zero.1 ?_⟩
    rw [← cov_diff gx.memLp_two gy.memLp_two]
    exact h.covariance_eq_zero (gx.memLp_two.add gy.memLp_two) (gx.memLp_two.sub gy.memLp_two)
  · rintro ⟨gx, gy, he⟩
    have g : HasGaussianLaw (fun ω ↦ ((X + Y) ω,(X - Y) ω)) P :=
      (hi.hasGaussianLaw gx gy).map_fun (sums ℝ)
    apply g.indepFun_of_covariance_eq_zero; rw [cov_diff gx.memLp_two gy.memLp_two, he, sub_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [IsProbabilityMeasure P] [CompleteSpace E] [SecondCountableTopology E] in
private lemma lift_gaussian {X : Ω → E} (hx : Measurable X)
    (proj : ∀ L : StrongDual ℝ E, HasGaussianLaw (L ∘ X) P) : HasGaussianLaw X P := by
  refine ⟨hx.aemeasurable, isGaussian_of_map_eq_gaussianReal (fun L ↦ ?_)⟩
  rw [Measure.map_map L.continuous.measurable hx]
  exact ⟨_, _, (proj L).map_eq_gaussianReal⟩

private lemma cross_cov {X Y : Ω → E} (hx : Measurable X) (hy : Measurable Y)
    (gx : HasGaussianLaw X P) (gy : HasGaussianLaw Y P) (hi : IndepFun X Y P)
    (L M : StrongDual ℝ E) : cov[L ∘ (X + Y), M ∘ (X - Y); P] =
      covarianceBilinDual (P.map X) L M - covarianceBilinDual (P.map Y) L M := by
  have h₁ : L ∘ (X + Y) = L ∘ X + L ∘ Y := by ext; simp
  have h₂ : M ∘ (X - Y) = M ∘ X - M ∘ Y := by ext; simp
  have x (L : StrongDual ℝ E) := (gx.map L).memLp_two
  have y (L : StrongDual ℝ E) := (gy.map L).memLp_two
  have cross :=
    (hi.comp L.continuous.measurable M.continuous.measurable).covariance_eq_zero (x L) (y M)
  have cross' := (hi.symm.comp L.continuous.measurable M.continuous.measurable).covariance_eq_zero
    (y L) (x M)
  rw [h₁, h₂, covariance_add_left (x L) (y L) ((x M).sub (y M)),
    covariance_sub_right (x L) (x M) (y M), covariance_sub_right (y L) (x M) (y M), cross, cross',
    covarianceBilinDual_eq_covariance gx.isGaussian_map.memLp_two_id,
    covarianceBilinDual_eq_covariance gy.isGaussian_map.memLp_two_id,
    covariance_map (by fun_prop) (by fun_prop) hx.aemeasurable,
    covariance_map (by fun_prop) (by fun_prop) hy.aemeasurable]; ring

/-- **Kac–Bernstein on a separable real Banach space.** For independent measurable random
elements $X,Y$, the sum $X+Y$ and difference $X-Y$ are independent if and only if both
marginals are Gaussian and have equal covariance forms on the continuous dual. The form
may be singular or zero, and there is no equality-of-means or input-moment assumption.

Sources:
- M. V. Myronyuk,
  [*On the Skitovich–Darmois theorem and Heyde theorem in a Banach space*](https://doi.org/10.1007/s11253-009-0142-z),
  [§2, Theorem A and proof, Ukrainian pp. 1236–1237](https://umj.imath.kiev.ua/index.php/umj/article/download/3239/3224#page=3),
  proves Gaussianity and equality of the covariance operators with no input-moment assumption.
  The proof and
  [Remark 3, pp. 1237–1238](https://umj.imath.kiev.ua/index.php/umj/article/download/3239/3224#page=4)
  use the scalar characterization on continuous linear observations. Neither equal means nor
  nonsingular covariance is required.
- Here equality is expressed as equality of bilinear forms on the continuous dual. The converse
  follows by computing each cross-covariance and using independence of uncorrelated jointly
  Gaussian elements. -/
public theorem indep_sum_sub_iff_covarianceBilinDual {X Y : Ω → E} (hx : Measurable X)
    (hy : Measurable Y) (hi : IndepFun X Y P) : IndepFun (X + Y) (X - Y) P ↔
      HasGaussianLaw X P ∧ HasGaussianLaw Y P ∧
        covarianceBilinDual (P.map X) = covarianceBilinDual (P.map Y) := by
  constructor
  · intro hs
    have proj (L : StrongDual ℝ E) : HasGaussianLaw (L ∘ X) P ∧ HasGaussianLaw (L ∘ Y) P := by
      apply scalar_gaussian (L.continuous.measurable.comp hx) (L.continuous.measurable.comp hy)
        (hi.comp L.continuous.measurable L.continuous.measurable)
      convert hs.comp L.continuous.measurable L.continuous.measurable using 1 <;> ext <;> simp
    have gx := lift_gaussian hx (fun L ↦ (proj L).1)
    have gy := lift_gaussian hy (fun L ↦ (proj L).2)
    refine ⟨gx, gy, ?_⟩; ext L M; apply sub_eq_zero.1; rw [← cross_cov hx hy gx gy hi]
    apply (hs.comp L.continuous.measurable M.continuous.measurable).covariance_eq_zero
    · have h : L ∘ (X + Y) = L ∘ X + L ∘ Y := by ext; simp
      rw [h]; exact (gx.map L).memLp_two.add (gy.map L).memLp_two
    · have h : M ∘ (X - Y) = M ∘ X - M ∘ Y := by ext; simp
      rw [h]; exact (gx.map M).memLp_two.sub (gy.map M).memLp_two
  · rintro ⟨gx, gy, he⟩
    have g : HasGaussianLaw (fun ω ↦ ((X + Y) ω,(X - Y) ω)) P :=
      (hi.hasGaussianLaw gx gy).map_fun (sums E)
    apply g.indepFun_of_covariance_strongDual; intro L M
    rw [cross_cov hx hy gx gy hi, he, sub_self]

end ProbabilityTheory.KacBernstein
