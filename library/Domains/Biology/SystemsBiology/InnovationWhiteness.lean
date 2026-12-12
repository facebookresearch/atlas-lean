/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanInnovations
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue

/-! # Innovation whiteness for a static sub-network on a finite time window -/

@[expose] public section

namespace WantedExt.Biology.InnovationWhitenessWanted

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- **Innovation whiteness test for sub-network switches.** For deterministic regressors `H`,
fixed sub-network parameters `θ`, and mutually independent centered Gaussian observation noises
with common positive definite covariance `R`, suppose `σ` is constant throughout the inclusive
window `[t₀, t₁]`. Restart the constant-parameter Kalman filter just before `t₀` with a measurable
estimate having law `N(θ (σ t₀), P₀)`, with `P₀` positive semidefinite, independent of the
entire subsequent noise sequence. The parameter is fixed; the restart estimate is random.

`b k` is the belief before observation `t₀ + k`, using the existing `predictedBelief` with
identity dynamics and zero process noise, hence the existing `update` and `gain`. The history
API takes the transpose of the observation-by-state regressor. Normalization uses the inverse
of the positive matrix square root, `(CFC.sqrt S)⁻¹ = S⁻¹/²`.

The normalized innovations are independent `N(0, I_m)` vectors, and their summed squared
Euclidean norms have chi-square law with `m * (t₁ - t₀ + 1)` degrees of freedom. For `0 < α < 1`,
the detector declares a switch when this sum exceeds `chiSquareCriticalValue (m * N) α`, the
upper-tail `α` critical value (confidence `1 - α`); under the hypotheses this event has
probability `α`.
Positive observation dimension and a nonempty window exclude the zero-degree case, for which
`chiSquareMeasure 0` is the zero measure. No assumption on regressors depending on observations
is covered, and the converse under an output-changing switch is a separate remark.

Sources: J. Xiong and T. Zhou, "A Kalman-filter based approach to identification of time-varying
gene regulatory networks", PLoS ONE 8(10) (2013), Theorem 1 and Corollaries 1–2,
https://doi.org/10.1371/journal.pone.0074571; R. E. Kalman, "A new approach to linear filtering
and prediction problems" (1960), https://doi.org/10.1115/1.3662552; B. D. O. Anderson and
J. B. Moore, *Optimal Filtering* (1979), §5.3, Theorem 3.1, and §5.4, Eq. (4.13),
https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF. -/
public theorem innovationWhiteness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m K : ℕ} (hm : 0 < m)
    (t₀ t₁ : ℕ) (hwindow : t₀ ≤ t₁)
    (H : ℕ → Matrix (Fin m) (Fin n) ℝ) (θ : Fin K → EuclideanSpace ℝ (Fin n))
    (σ : ℕ → Fin K) (hstatic : ∀ t ∈ Set.Icc t₀ t₁, σ t = σ t₀)
    (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, Measurable (v t))
    (hnoise : ∀ t, HasLaw (v t) (multivariateGaussian 0 R) μ)
    (hindNoise : iIndepFun v μ)
    (estimate : Ω → EuclideanSpace ℝ (Fin n)) (hestimate : Measurable estimate)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (hP₀ : P₀.PosSemidef)
    (hrestart : HasLaw estimate (multivariateGaussian (θ (σ t₀)) P₀) μ)
    (hindRestart : IndepFun estimate (fun ω (k : ℕ) => v (t₀ + k) ω) μ) :
    let N := t₁ - t₀ + 1
    let y := fun t ω => toEuclideanLin (H t) (θ (σ t)) + v t ω
    let b := fun k ω => predictedBelief
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0)
      (fun j => (H (t₀ + j))ᵀ) (fun _ => R) ⟨estimate ω, P₀⟩ k
      (fun i => y (t₀ + i) ω)
    let e := fun k ω => y (t₀ + k) ω - toEuclideanLin (H (t₀ + k)) (b k ω).mean
    let S := fun k ω => H (t₀ + k) * (b k ω).cov * (H (t₀ + k))ᵀ + R
    let ε := fun (i : Fin N) ω => toEuclideanLin ((CFC.sqrt (S i ω))⁻¹) (e i ω)
    let Q := fun ω => ∑ i : Fin N, ‖ε i ω‖ ^ 2
    iIndepFun ε μ ∧
      (∀ i, HasLaw (ε i) (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ) ∧
      HasLaw Q (chiSquareMeasure (m * N)) μ ∧
      ∀ α : ℝ, α ∈ Set.Ioo 0 1 →
        μ {ω | chiSquareCriticalValue (m * N) α < Q ω} = ENNReal.ofReal α := by
  classical
  intro N y b e S ε Q
  let u := θ (σ t₀)
  let A := fun k => H (t₀ + k)
  let w := fun k => v (t₀ + k)
  let x := fun k ω => u - (b k ω).mean
  let G (k : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) := C * (A k)ᵀ * (A k * C * (A k)ᵀ + R)⁻¹
  let C : ℕ → Matrix (Fin n) (Fin n) ℝ := Nat.rec P₀ (fun k c => (1 - G k c * A k) * c)
  have hb (k : ℕ) (ω : Ω) : b (k + 1) ω = update (A k) R (y (t₀ + k) ω) (b k ω) := by
    change predict 1 (0 * 0 * (0 : Matrix (Fin n) (Fin n) ℝ)ᵀ)
      (update (A k)ᵀᵀ R (y (t₀ + k) ω) (b k ω)) = _
    simp [predict]
  have hc (k : ℕ) (ω : Ω) : (b k ω).cov = C k := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [hb]
      change (1 - gain (A j) R (b j ω) * A j) * (b j ω).cov = (1 - G j (C j) * A j) * C j
      simp only [gain, ih, G]
  have he (k : ℕ) (hk : k < N) ω : e k ω = toEuclideanLin (A k) (x k ω) + w k ω := by
    have ht : t₀ + k ∈ Set.Icc t₀ t₁ := ⟨by omega, by dsimp [N] at hk; omega⟩
    change toEuclideanLin (A k) (θ (σ (t₀ + k))) + w k ω - toEuclideanLin (A k) (b k ω).mean =
      toEuclideanLin (A k) (u - (b k ω).mean) + w k ω
    rw [hstatic _ ht, map_sub]
    dsimp only [u]
    abel
  have hx (k : ℕ) (hk : k < N) ω : x (k + 1) ω =
      x k ω - toEuclideanLin (G k (C k)) (toEuclideanLin (A k) (x k ω) + w k ω) := by
    rw [← he k hk ω]
    change u - (b (k + 1) ω).mean = (u - (b k ω).mean) - toEuclideanLin (G k (C k)) (e k ω)
    rw [hb]
    simp only [update, gain, hc, G, e, A]
    abel
  -- Subtracting the independent, unbiased restart estimate leaves a centered Gaussian error.
  have hneg (z : EuclideanSpace ℝ (Fin n)) : toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) z =
      -z := by rw [map_neg, LinearMap.neg_apply, MetaMathlibExt.toEuclideanLin_one_apply]
  have h0 : HasLaw (x 0) (multivariateGaussian 0 P₀) μ := by
    refine ⟨(measurable_const.sub hestimate).aemeasurable, ?_⟩
    let L := toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ)
    have hm : Measurable L := (MetaMathlibExt.continuous_toEuclideanLin _).measurable
    have hrep : x 0 = (u + ·) ∘ (L ∘ estimate) := by
      funext ω
      change u - estimate ω = u + L (estimate ω)
      rw [show L (estimate ω) = -estimate ω from hneg _, sub_eq_add_neg]
    rw [hrep, ← Measure.map_map (by fun_prop) (hm.comp hestimate), ← Measure.map_map hm hestimate,
      hrestart.map_eq, MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ hP₀,
      MetaMathlibExt.map_add_multivariateGaussian, hneg]
    simp [u]
  have hind : iIndepFun (fun i : Fin N => w i) μ := by
    apply hindNoise.precomp (g := fun i : Fin N => t₀ + i)
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel hij)
  have hw : HasLaw (fun ω (i : Fin N) => w i ω)
      (Measure.pi fun _ => multivariateGaussian 0 R) μ := by
    have hm (i : Fin N) : Measurable (w i) := hv (t₀ + i)
    refine ⟨(measurable_pi_iff.2 hm).aemeasurable, ?_⟩
    rw [hind.map_fun_eq_pi_map (fun i : Fin N => (hm i).aemeasurable)]
    exact congrArg Measure.pi (funext fun i : Fin N => (hnoise (t₀ + i)).map_eq)
  have hxi : IndepFun (x 0) (fun ω (i : Fin N) => w i ω) μ :=
    hindRestart.comp (measurable_const.sub measurable_id)
      (measurable_pi_iff.2 fun i : Fin N => measurable_pi_apply (i : ℕ))
  have hz := hasLaw_normalizedInnovationPath N A hR C hP₀ x w (hxi.hasLaw_prod h0 hw)
    (fun _ _ => rfl) hx
  have hε : HasLaw (fun ω i => ε i ω)
      (Measure.pi fun _ => multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ := by
    apply hz.congr
    filter_upwards [] with ω
    funext i
    simp only [ε, S, hc, he i i.isLt, A]
  have hmarg (i : Fin N) : HasLaw (ε i)
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) μ :=
    (measurePreserving_eval _ i).fun_comp_hasLaw hε
  have hi := (iIndepFun_iff_hasLaw_pi_pi hmarg).2 hε
  have hn : 0 < N := Nat.succ_pos _
  have : NeZero N := ⟨hn.ne'⟩
  have hQ : HasLaw Q (chiSquareMeasure (m * N)) μ := by
    simpa only [Fintype.card_fin, Q] using hasLaw_sum_norm_sq_standardGaussian hm hmarg hi
  exact ⟨hi, hmarg, hQ, fun _ => measure_chiSquareCriticalValue_lt_of_hasLaw hQ (Nat.mul_pos hm hn)⟩

end WantedExt.Biology.InnovationWhitenessWanted
