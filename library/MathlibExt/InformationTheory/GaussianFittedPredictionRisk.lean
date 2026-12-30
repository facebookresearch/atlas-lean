/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection
public import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Module
open MathlibExt.Probability.Statistics.LinearModel

namespace InformationTheory

/-- **Gaussian least-squares prediction risk equals the design rank.**

For a finite real design $X$, a continuous least-squares coefficient rule exists.
For any rule choosing a least-squares minimizer at every response, any true
coefficient $\beta$, and $Y=X\beta+Z$ with standard Gaussian noise, the squared
prediction error $\|X\widehat\beta(Y)-X\beta\|_2^2$ is integrable with mean
$\operatorname{rank}X$. Its law is chi-square with that many degrees of freedom
at positive rank and the point mass at zero at rank zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Exercise VI.3(c), (VI.2), pp. 660–661, asks for the minimax prediction risk and
an attaining estimator. The least-squares risk and its distribution are derived
here; no lower bound over all estimators is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem gaussian_fitted_prediction_risk {m d : Type*}
    [Fintype m] [Fintype d] [DecidableEq d] (X : Matrix m d ℝ) :
    let A := X.toEuclideanLin
    let γ := stdGaussian (EuclideanSpace ℝ m)
    let LS := fun T : EuclideanSpace ℝ m → EuclideanSpace ℝ d =>
      ∀ y b, ‖y - A (T y)‖ ≤ ‖y - A b‖
    let err := fun (T : EuclideanSpace ℝ m → EuclideanSpace ℝ d)
        (β : EuclideanSpace ℝ d) (z : EuclideanSpace ℝ m) =>
      ‖A (T (A β + z)) - A β‖ ^ 2
    (∃ T, Continuous T ∧ LS T) ∧
      ∀ T, LS T → ∀ β,
        HasLaw (err T β)
          (if X.rank = 0 then Measure.dirac (0 : ℝ) else chiSquareMeasure X.rank) γ ∧
        Integrable (err T β) γ ∧ (∫ z, err T β z ∂γ) = (X.rank : ℝ) := by
  classical
  intro A γ LS err
  let K := A.range
  have fit (y : EuclideanSpace ℝ m) (b : EuclideanSpace ℝ d) :
      (∀ c, ‖y - A b‖ ≤ ‖y - A c‖) ↔ A b = K.starProjection y :=
    (least_squares_fitted_projection X y).1 b
  have fr : finrank ℝ K = X.rank := by
    change finrank ℝ X.toEuclideanLin.range = X.rank
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.rank_eq_finrank_range_toLin X _ _).symm
  constructor
  · -- Lift the fitted value through a linear section of the range restriction.
    obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    let project (y : EuclideanSpace ℝ m) : K :=
      ⟨K.starProjection y, K.starProjection_apply_mem y⟩
    have hc : Continuous project :=
      K.starProjection.continuous.subtype_mk _
    refine ⟨fun y => s (project y), s.continuous_of_finiteDimensional.comp hc, ?_⟩
    intro y
    apply (fit y _).2
    exact congrArg (fun u : K => (u : EuclideanSpace ℝ m))
      (LinearMap.congr_fun hs (project y))
  · intro T hT β
    have fixed : K.starProjection (A β) = A β :=
      Submodule.starProjection_eq_self_iff.mpr (show A β ∈ K from ⟨β, rfl⟩)
    have loss_eq : err T β = fun z => ‖K.starProjection z‖ ^ 2 := by
      funext z
      change ‖A (T (A β + z)) - A β‖ ^ 2 = _
      rw [(fit (A β + z) _).1 (hT _), map_add, fixed, add_sub_cancel_left]
    by_cases hz : X.rank = 0
    · have hbot : K = ⊥ := Submodule.finrank_eq_zero.mp (fr.trans hz)
      have proj_zero (z : EuclideanSpace ℝ m) : K.starProjection z = 0 :=
        by simpa using (hbot.le (K.starProjection_apply_mem z))
      have e0 : err T β = fun _ => (0 : ℝ) := by
        rw [loss_eq]
        funext z
        simp [proj_zero]
      rw [ite_eq_left hz, e0]
      refine ⟨⟨aemeasurable_const, ?_⟩, integrable_const _, ?_⟩
      · simp [γ, Measure.map_const]
      · simp [hz]
    · have hr : 0 < X.rank := Nat.pos_of_ne_zero hz
      have hk : 0 < finrank ℝ K := fr.symm ▸ hr
      have law : HasLaw (err T β) (chiSquareMeasure X.rank) γ := by
        rw [loss_eq]
        refine ⟨(K.starProjection.continuous.norm.pow 2).measurable.aemeasurable, ?_⟩
        simpa only [γ, fr] using stdGaussian_map_norm_sq_starProjection K hk
      have ha : 0 < (X.rank : ℝ) / 2 := by positivity
      have hb : 0 < (1 / 2 : ℝ) := by norm_num
      have lp : MemLp (err T β) 2 γ := by
        apply law.memLp
        rw [chiSquareMeasure]
        exact memLp_id_gammaMeasure ha hb
      rw [ite_eq_right hz]
      refine ⟨law, lp.integrable one_le_two, ?_⟩
      rw [law.integral_eq, chiSquareMeasure, integral_id_gammaMeasure ha hb]
      ring

end InformationTheory
