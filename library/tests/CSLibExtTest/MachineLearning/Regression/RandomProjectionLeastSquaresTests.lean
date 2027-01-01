/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Regression.RandomProjectionLeastSquares
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tests for least squares after a random projection

* One feature ($D = 1$): in the well-specified case the expected error is at most
  $\sigma^2 M/N + 2\alpha^2 S/M$ with $S = \frac1N\sum_i x_i^2$.
* Random signs: entries with $A_{md}^2 = 1/M$ everywhere (values $\pm 1/\sqrt M$) satisfy the
  moment conditions, with fourth moment $1/M^2$, so the general bound holds for them.
* Pure noise ($f = 0$): the expected error is at most $\sigma^2 M/N$, the noise fitted in at most
  $M$ directions.
* All hypotheses at once: on the space $\{0, 1\}^{M \times D}$ with the product of uniform laws,
  with signs $\pm 1/\sqrt M$ read off the outcome and no noise, every hypothesis holds, a
  least-squares fit exists, and the expected error of every fit of $f$ is at most
  $\frac1N\sum_k(\langle\alpha, x_k\rangle - f_k)^2 +
  \frac1{MN}\sum_k(\|\alpha\|^2\|x_k\|^2 + \langle\alpha, x_k\rangle^2)$.
-/

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning

namespace CSLibExtTest.MachineLearning.Regression.RandomProjectionLeastSquares

variable {N M : ℕ} {σ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **One feature.** With $D = 1$ and $f_i = \alpha x_i$, the expected error of least squares on
the projected inputs $A x_i$ is at most $\sigma^2 M/N + 2\alpha^2 S/M$, where
$S = \frac1N\sum_i x_i^2$. -/
theorem one_feature (hM : 0 < M) (X : Matrix (Fin N) (Fin 1) ℝ) (α : Fin 1 → ℝ)
    {A : Ω → Fin M → Fin 1 → ℝ} {ξ : Ω → Fin N → ℝ}
    (hA : ∀ m d, Measurable fun ω => A ω m d)
    (hAind : iIndepFun (fun p : Fin M × Fin 1 => fun ω => A ω p.1 p.2) P)
    (hA0 : ∀ m d, ∫ ω, A ω m d ∂P = 0) (hA2 : ∀ m d, ∫ ω, A ω m d ^ 2 ∂P = 1 / M)
    (hA4 : ∀ m d, Integrable (fun ω => A ω m d ^ 4) P)
    (hA4le : ∀ m d, ∫ ω, A ω m d ^ 4 ∂P ≤ 3 / M ^ 2)
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξc : ∀ i j, i ≠ j → ∫ ω, ξ ω i * ξ ω j ∂P = 0) (hξ2 : ∀ i, ∫ ω, ξ ω i ^ 2 ∂P ≤ σ ^ 2)
    (hind : IndepFun A ξ P) {β : Ω → Fin M → ℝ}
    (hβ : ∀ ω, β ω ∈
      LeastSquares.rssMinimizers (X * (Matrix.of (A ω))ᵀ) (X *ᵥ α + ξ ω)) :
    ∫ ω, (∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - α 0 * X i 0) ^ 2) / N ∂P ≤
      σ ^ 2 * M / N + 2 * α 0 ^ 2 * ((∑ i, X i 0 ^ 2) / N) / M := by
  have h := (RandomProjectionLeastSquares.compressed_least_squares hM X (X *ᵥ α) hA hAind hA0
    hA2 hA4 hA4le hξ hξc hξ2 hind hβ α).2.1 rfl
  have e : ∀ i, (X *ᵥ α) i = α 0 * X i 0 := fun i => by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [e, Fin.sum_univ_one] at h
  exact h

/-- **Random signs.** If every entry satisfies $A_{md}^2 = 1/M$, as for random signs
$\pm 1/\sqrt M$, then $E[A_{md}^2] = 1/M$ and $E[A_{md}^4] = 1/M^2 \le 3/M^2$, and the general
bound holds: the expected error of least squares on the projected inputs is at most
$\sigma^2 M/N + \frac1N\sum_i(\langle\alpha, x_i\rangle - f_i)^2 +
\frac1{MN}\sum_i(\|\alpha\|^2\|x_i\|^2 + \langle\alpha, x_i\rangle^2)$. -/
theorem random_signs {D : ℕ} (hM : 0 < M) (X : Matrix (Fin N) (Fin D) ℝ) (f : Fin N → ℝ)
    (α : Fin D → ℝ) {A : Ω → Fin M → Fin D → ℝ} {ξ : Ω → Fin N → ℝ}
    (hA : ∀ m d, Measurable fun ω => A ω m d)
    (hAind : iIndepFun (fun p : Fin M × Fin D => fun ω => A ω p.1 p.2) P)
    (hA0 : ∀ m d, ∫ ω, A ω m d ∂P = 0) (hsign : ∀ ω m d, A ω m d ^ 2 = 1 / M)
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξc : ∀ i j, i ≠ j → ∫ ω, ξ ω i * ξ ω j ∂P = 0) (hξ2 : ∀ i, ∫ ω, ξ ω i ^ 2 ∂P ≤ σ ^ 2)
    (hind : IndepFun A ξ P) {β : Ω → Fin M → ℝ}
    (hβ : ∀ ω, β ω ∈ LeastSquares.rssMinimizers (X * (Matrix.of (A ω))ᵀ) (f + ξ ω)) :
    ∫ ω, (∑ i, (((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i - f i) ^ 2) / N ∂P ≤
      σ ^ 2 * M / N + (∑ i, ((X *ᵥ α) i - f i) ^ 2) / N +
        (∑ i, ((∑ d, α d ^ 2) * ∑ d, X i d ^ 2 + (X *ᵥ α) i ^ 2)) / (M * N) := by
  have := hAind.isProbabilityMeasure
  have h4 : ∀ ω m d, A ω m d ^ 4 = (1 / M) ^ 2 := fun ω m d => by
    rw [show A ω m d ^ 4 = (A ω m d ^ 2) ^ 2 by ring, hsign]
  have hA2 : ∀ m d, ∫ ω, A ω m d ^ 2 ∂P = 1 / M := fun m d => by
    simp_rw [hsign]
    simp
  have hA4 : ∀ m d, Integrable (fun ω => A ω m d ^ 4) P := fun m d => by
    simp_rw [h4]
    exact integrable_const _
  have hA4le : ∀ m d, ∫ ω, A ω m d ^ 4 ∂P ≤ 3 / M ^ 2 := fun m d => by
    simp_rw [h4]
    simp only [integral_const, probReal_univ, one_smul]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (RandomProjectionLeastSquares.compressed_least_squares hM X f hA hAind hA0 hA2 hA4 hA4le
    hξ hξc hξ2 hind hβ α).1

/-- **Pure noise.** With target $f = 0$, the expected error of least squares on the projected
inputs is at most $\sigma^2 M/N$: the fit follows the noise in at most $M$ directions. -/
theorem pure_noise {D : ℕ} (hM : 0 < M) (X : Matrix (Fin N) (Fin D) ℝ)
    {A : Ω → Fin M → Fin D → ℝ} {ξ : Ω → Fin N → ℝ}
    (hA : ∀ m d, Measurable fun ω => A ω m d)
    (hAind : iIndepFun (fun p : Fin M × Fin D => fun ω => A ω p.1 p.2) P)
    (hA0 : ∀ m d, ∫ ω, A ω m d ∂P = 0) (hA2 : ∀ m d, ∫ ω, A ω m d ^ 2 ∂P = 1 / M)
    (hA4 : ∀ m d, Integrable (fun ω => A ω m d ^ 4) P)
    (hA4le : ∀ m d, ∫ ω, A ω m d ^ 4 ∂P ≤ 3 / M ^ 2)
    (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (hξc : ∀ i j, i ≠ j → ∫ ω, ξ ω i * ξ ω j ∂P = 0) (hξ2 : ∀ i, ∫ ω, ξ ω i ^ 2 ∂P ≤ σ ^ 2)
    (hind : IndepFun A ξ P) {β : Ω → Fin M → ℝ}
    (hβ : ∀ ω, β ω ∈ LeastSquares.rssMinimizers (X * (Matrix.of (A ω))ᵀ) (0 + ξ ω)) :
    ∫ ω, (∑ i, ((X * (Matrix.of (A ω))ᵀ) *ᵥ β ω) i ^ 2) / N ∂P ≤ σ ^ 2 * M / N := by
  have h := (RandomProjectionLeastSquares.compressed_least_squares hM X 0 hA hAind hA0 hA2 hA4
    hA4le hξ hξc hξ2 hind hβ 0).1
  simpa using h

/-- The uniform law on `Bool`. -/
noncomputable abbrev coin : Measure Bool :=
  (PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)).toMeasure

/-- The random signs `±1/√M` read off an outcome `ω`: entry `(m, d)` is `1/√M` when `ω (m, d)` is
true and `-1/√M` otherwise. -/
noncomputable def signs (M D : ℕ) (ω : Fin M × Fin D → Bool) : Fin M → Fin D → ℝ :=
  fun m d => if ω (m, d) then 1 / √(M : ℝ) else -(1 / √(M : ℝ))

-- Under the product of uniform laws, `∫ g (ω p) = (g true + g false) / 2`.
private lemma integral_coin_eval {ι : Type*} [Fintype ι] (g : Bool → ℝ) (p : ι) :
    ∫ ω, g (ω p) ∂(Measure.pi fun _ : ι => coin) = (g true + g false) / 2 := by
  have h := (measurePreserving_eval (μ := fun _ : ι => coin) p).map_eq
  calc ∫ ω, g (ω p) ∂(Measure.pi fun _ : ι => coin)
      = ∫ b, g b ∂((Measure.pi fun _ : ι => coin).map (Function.eval p)) :=
        (integral_map (measurable_pi_apply p).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable).symm
    _ = ∫ b, g b ∂coin := by rw [h]
    _ = (g true + g false) / 2 := by
        rw [PMF.integral_eq_sum]
        simp [PMF.ofFintype_apply]
        ring

/-- **All hypotheses at once.** On the space of outcomes $\omega \in \{0, 1\}^{M \times D}$ with
the product of uniform laws, let the projection have entries $\pm 1/\sqrt M$ according to
$\omega(m, d)$, and let there be no noise. Then a least-squares fit of $f$ on the projected
inputs exists, and for every such fit and every $\alpha$ the expected error at the inputs is at
most $\frac1N\sum_k(\langle\alpha, x_k\rangle - f_k)^2 +
\frac1{MN}\sum_k(\|\alpha\|^2\|x_k\|^2 + \langle\alpha, x_k\rangle^2)$: every hypothesis of the
general bound is proved here, with $\sigma = 0$. -/
theorem random_signs_instance {D : ℕ} (hM : 0 < M) (X : Matrix (Fin N) (Fin D) ℝ)
    (f : Fin N → ℝ) (α : Fin D → ℝ) :
    (∃ β : (Fin M × Fin D → Bool) → Fin M → ℝ, ∀ ω,
      β ω ∈ LeastSquares.rssMinimizers (X * (Matrix.of (signs M D ω))ᵀ) f) ∧
    ∀ β : (Fin M × Fin D → Bool) → Fin M → ℝ,
      (∀ ω, β ω ∈ LeastSquares.rssMinimizers (X * (Matrix.of (signs M D ω))ᵀ) f) →
      ∫ ω, (∑ k, (((X * (Matrix.of (signs M D ω))ᵀ) *ᵥ β ω) k - f k) ^ 2) / N
          ∂(Measure.pi fun _ => coin) ≤
        (∑ k, ((X *ᵥ α) k - f k) ^ 2) / N +
          (∑ k, ((∑ d, α d ^ 2) * ∑ d, X k d ^ 2 + (X *ᵥ α) k ^ 2)) / (M * N) := by
  refine ⟨⟨fun ω => Classical.choose (LeastSquares.exists_rss_le _ f),
    fun ω => Classical.choose_spec (LeastSquares.exists_rss_le _ f)⟩, fun β hβ => ?_⟩
  set g : Bool → ℝ := fun b => if b then 1 / √(M : ℝ) else -(1 / √(M : ℝ)) with hg
  have hA : ∀ m d, Measurable fun ω : Fin M × Fin D → Bool => signs M D ω m d :=
    fun m d => (measurable_of_countable g).comp (measurable_pi_apply (m, d))
  have hAind : iIndepFun (fun p : Fin M × Fin D => fun ω => signs M D ω p.1 p.2)
      (Measure.pi fun _ => coin) :=
    iIndepFun_pi (X := fun _ => g) fun _ => (measurable_of_countable g).aemeasurable
  have hA0 : ∀ m d, ∫ ω, signs M D ω m d ∂(Measure.pi fun _ => coin) = 0 := fun m d =>
    (integral_coin_eval g (m, d)).trans (by simp [hg])
  have hsign : ∀ ω m d, signs M D ω m d ^ 2 = 1 / M := fun ω m d => by
    have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    simp only [signs]
    split_ifs <;> simp [Real.sq_sqrt hM']
  have h := random_signs (σ := 0) (ξ := fun _ => 0) hM X f α hA hAind hA0 hsign
    (fun _ => memLp_const 0) (fun _ _ _ => by simp) (fun _ => by simp)
    (indepFun_const_right _ _) (fun ω => by simpa using hβ ω)
  rw [show (0 : ℝ) ^ 2 * M / N = 0 by ring, zero_add] at h
  exact h

end CSLibExtTest.MachineLearning.Regression.RandomProjectionLeastSquares
