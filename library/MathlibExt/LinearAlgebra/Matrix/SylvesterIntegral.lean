/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Instances.Matrix
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integral solution of the Sylvester equation for Hurwitz matrices

Let $M$ and $N$ be real square matrices indexed by a finite type $\iota$ (for $\iota$ the type
$\{0, \dots, n - 1\}$, the real $n \times n$ matrices), both Hurwitz: every complex eigenvalue of
$M$ and every complex eigenvalue of $N$ has negative real part. Then the linear map
$X \mapsto MX + XN$ of the real $\iota \times \iota$ matrices into themselves is invertible.
Moreover, for every real matrix $Q$ of that size, every entry of $t \mapsto e^{tM} Q e^{tN}$ is
absolutely integrable on $(0, \infty)$, and the matrix
$P = -\int_0^\infty e^{tM} Q e^{tN} \, dt$, integrated entry by entry, is the unique real matrix
with $MP + PN = Q$.

## Main statements

* `Matrix.sylvester_integral_of_isHurwitz`: for Hurwitz $M$ and $N$, the map $X \mapsto MX + XN$
  is bijective, and for every $Q$ the integral converges absolutely entry by entry and gives the
  unique solution $P$ of $MP + PN = Q$.

## Implementation notes

The matrix exponential $e^{tM}$ is Mathlib's `NormedSpace.exp` of $tM$, and "Hurwitz" is
`Matrix.IsHurwitz`. Absolute convergence of an entry's integral is Lebesgue integrability on the
open half-line $(0, \infty)$ (`MeasureTheory.IntegrableOn` on `Set.Ioi 0`), and the $(i, j)$ entry
of $P$ is $-\int_{(0, \infty)} (e^{tM} Q e^{tN})_{ij} \, dt$; the open half-line gives the integral
$\int_0^\infty$, since the endpoint $0$ is a null set. Invertibility of the linear map
$X \mapsto MX + XN$ is stated as its bijectivity: a bijective linear map has a linear inverse.

For Hurwitz $A$, the entries of $e^{tA}$ decay like $C e^{-\alpha t}$ for some $C, \alpha > 0$, so
the entries of $F(t) = e^{tM} Q e^{tN}$ are integrable on $(0, \infty)$ and tend to $0$. Since
$F' = MF + FN$, integrating over $[0, T]$ and letting $T \to \infty$ gives
$M \left(\int_0^\infty F\right) + \left(\int_0^\infty F\right) N = -F(0) = -Q$, so $P$ solves the
equation. The map $X \mapsto MX + XN$ is therefore surjective, hence injective on the
finite-dimensional space of matrices, which gives uniqueness.

## References

* [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems* (§5.7,
  Lemma 5.7.18, p. 230; Definition C.5.2, p. 491)][sontag1998mathematical] (not read; unverified)
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integral solution of the Sylvester equation for Hurwitz matrices.** Let $M$ and $N$ be real
square matrices indexed by a finite type (for the type $\{0, \dots, n - 1\}$, real $n \times n$
matrices), both Hurwitz: every complex eigenvalue of $M$ and every complex eigenvalue of $N$ has
negative real part. Then the map $X \mapsto MX + XN$ of the real square matrices of that size into
themselves is bijective, so this linear map is invertible. Moreover, for every real square matrix
$Q$ of that size, every entry of $t \mapsto e^{tM} Q e^{tN}$ is Lebesgue integrable on the
half-line $(0, \infty)$, so the integral converges absolutely entry by entry, where $e^{tM}$ is the
matrix exponential. Finally, a real matrix $X$ satisfies $MX + XN = Q$ exactly when $X$ is the
matrix $P = -\int_0^\infty e^{tM} Q e^{tN} \, dt$, whose $(i, j)$ entry is
$-\int_{(0, \infty)} (e^{tM} Q e^{tN})_{ij} \, dt$; integrating over the open half-line gives the
same value as over $[0, \infty)$, since the endpoint $0$ has measure zero.

Source: [E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*
(§5.7, Lemma 5.7.18, p. 230; Definition C.5.2, p. 491)][sontag1998mathematical] (not read;
unverified). The proof is derived here. -/
theorem sylvester_integral_of_isHurwitz {M N : Matrix ι ι ℝ} (hM : M.IsHurwitz) (hN : N.IsHurwitz) :
    Function.Bijective (fun X : Matrix ι ι ℝ => M * X + X * N) ∧
      ∀ Q : Matrix ι ι ℝ,
        (∀ i j, IntegrableOn
          (fun t : ℝ => (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j) (Ioi 0)) ∧
        ∀ X : Matrix ι ι ℝ, M * X + X * N = Q ↔
          X = Matrix.of fun i j =>
            -∫ t in Ioi (0 : ℝ), (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j := by
  -- entrywise exponential decay of a Hurwitz semigroup
  have hdecay : ∀ {A : Matrix ι ι ℝ}, A.IsHurwitz → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i k, |NormedSpace.exp (t • A) i k| ≤ C * Real.exp (-(α * t)) := by
    intro A hA
    obtain ⟨C, α, hC, hα, h⟩ := hA.exists_norm_exp_smul_mulVec_le
    refine ⟨C, α, hC, hα, fun t ht i k => ?_⟩
    have h2 : (NormedSpace.exp (t • A) *ᵥ Pi.single k 1) i = NormedSpace.exp (t • A) i k := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h3 : ‖(Pi.single k (1 : ℝ) : ι → ℝ)‖ = 1 := by simp [Pi.norm_single]
    calc |NormedSpace.exp (t • A) i k|
        = ‖(NormedSpace.exp (t • A) *ᵥ Pi.single k 1) i‖ := by rw [h2, Real.norm_eq_abs]
      _ ≤ ‖NormedSpace.exp (t • A) *ᵥ Pi.single k 1‖ := norm_le_pi_norm _ i
      _ ≤ C * Real.exp (-(α * t)) * ‖(Pi.single k (1 : ℝ) : ι → ℝ)‖ := h t ht _
      _ = C * Real.exp (-(α * t)) := by rw [h3, mul_one]
  obtain ⟨C₁, α₁, hC₁, hα₁, hb₁⟩ := hdecay hM
  obtain ⟨C₂, α₂, hC₂, hα₂, hb₂⟩ := hdecay hN
  -- the derivative of an entry of the integrand
  have hderiv : ∀ (Q : Matrix ι ι ℝ) (t : ℝ) (i j : ι),
      HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • M) * Q * NormedSpace.exp (u • N)) i j)
        ((M * (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) +
          NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N) * N) i j) t := by
    intro Q t i j
    let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
    have h : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • M) * Q * NormedSpace.exp (u • N))
        (M * NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N) +
          NormedSpace.exp (t • M) * Q * (NormedSpace.exp (t • N) * N)) t :=
      ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t).mul_const Q).mul
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) N t)
    have hL : HasFDerivAt (fun B : Matrix ι ι ℝ => B i j)
        (Matrix.entryLinearMap ℝ ℝ i j |>.toContinuousLinearMap)
        (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt
    have e1 : M * (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) +
        NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N) * N =
        M * NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N) +
          NormedSpace.exp (t • M) * Q * (NormedSpace.exp (t • N) * N) := by
      simp only [Matrix.mul_assoc]
    rw [e1]
    exact hL.comp_hasDerivAt t h
  have hcont : ∀ (Q : Matrix ι ι ℝ) (i j : ι),
      Continuous fun u : ℝ => (NormedSpace.exp (u • M) * Q * NormedSpace.exp (u • N)) i j :=
    fun Q i j => continuous_iff_continuousAt.2 fun t => (hderiv Q t i j).continuousAt
  -- an exponential bound for the entries of the integrand
  have hbound : ∀ Q : Matrix ι ι ℝ, ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |(NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j| ≤
        K * Real.exp (-(α₁ + α₂) * t) := by
    intro Q
    refine ⟨∑ l : ι, ∑ k : ι, C₁ * |Q k l| * C₂, fun t ht i j => ?_⟩
    have hexp : Real.exp (-(α₁ + α₂) * t) = Real.exp (-(α₁ * t)) * Real.exp (-(α₂ * t)) := by
      rw [← Real.exp_add]
      ring_nf
    have hexpand : (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j =
        ∑ l, ∑ k, NormedSpace.exp (t • M) i k * Q k l * NormedSpace.exp (t • N) l j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hexpand, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul, hexp]
    have hk := hb₁ t ht i k
    have hl := hb₂ t ht l j
    calc |NormedSpace.exp (t • M) i k| * |Q k l| * |NormedSpace.exp (t • N) l j|
        ≤ C₁ * Real.exp (-(α₁ * t)) * |Q k l| * (C₂ * Real.exp (-(α₂ * t))) := by gcongr
      _ = C₁ * |Q k l| * C₂ * (Real.exp (-(α₁ * t)) * Real.exp (-(α₂ * t))) := by ring
  -- integrability of the entries
  have hint : ∀ (Q : Matrix ι ι ℝ) (i j : ι), IntegrableOn
      (fun u : ℝ => (NormedSpace.exp (u • M) * Q * NormedSpace.exp (u • N)) i j) (Ioi 0) := by
    intro Q i j
    obtain ⟨K, hK⟩ := hbound Q
    have hg : IntegrableOn (fun u : ℝ => K * Real.exp (-(α₁ + α₂) * u)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (add_pos hα₁ hα₂)).const_mul K
    refine hg.mono' (hcont Q i j).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact hK u (le_of_lt hu) i j
  -- for a decaying solution `G` of `G' = M G + G N`, the integral solves the equation
  have key : ∀ G : ℝ → Matrix ι ι ℝ,
      (∀ t i j, HasDerivAt (fun u => G u i j) ((M * G t + G t * N) i j) t) →
      (∀ i j, IntegrableOn (fun u => G u i j) (Ioi 0)) →
      (∀ i j, Tendsto (fun T => G T i j) atTop (𝓝 0)) →
      M * (Matrix.of fun i j => -∫ u in Ioi (0 : ℝ), G u i j) +
        (Matrix.of fun i j => -∫ u in Ioi (0 : ℝ), G u i j) * N = G 0 := by
    intro G hGd hGi hGt
    ext i j
    have hGc : ∀ k l, Continuous fun u => G u k l := fun k l =>
      continuous_iff_continuousAt.2 fun t => (hGd t k l).continuousAt
    have hsum : ∀ u, (M * G u + G u * N) i j =
        ∑ k, M i k * G u k j + ∑ k, G u i k * N k j := fun u => by
      simp only [Matrix.add_apply, Matrix.mul_apply]
    have hint1 : Integrable (fun u => ∑ k, M i k * G u k j) (volume.restrict (Ioi 0)) :=
      integrable_finsetSum _ fun k _ => (hGi k j).const_mul (M i k)
    have hint2 : Integrable (fun u => ∑ k, G u i k * N k j) (volume.restrict (Ioi 0)) :=
      integrable_finsetSum _ fun k _ => (hGi i k).mul_const (N k j)
    have hG'int : IntegrableOn (fun u => (M * G u + G u * N) i j) (Ioi 0) := by
      simp only [hsum]
      exact hint1.add hint2
    have hftc : ∀ T : ℝ, ∫ u in (0 : ℝ)..T, (M * G u + G u * N) i j = G T i j - G 0 i j := by
      intro T
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hGd x i j) ?_
      refine Continuous.intervalIntegrable ?_ _ _
      simp only [hsum]
      exact (continuous_finsetSum _ fun k _ => (hGc k j).const_mul (M i k)).add
        (continuous_finsetSum _ fun k _ => (hGc i k).mul_const (N k j))
    have hval : ∫ u in Ioi (0 : ℝ), (M * G u + G u * N) i j = -G 0 i j := by
      have h1 := intervalIntegral_tendsto_integral_Ioi 0 hG'int tendsto_id
      have h2 : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (M * G u + G u * N) i j) atTop
          (𝓝 (0 - G 0 i j)) := by
        simp_rw [hftc]
        exact (hGt i j).sub_const _
      rw [tendsto_nhds_unique h1 h2, zero_sub]
    have hlin : ∫ u in Ioi (0 : ℝ), (M * G u + G u * N) i j =
        ∑ k, M i k * (∫ u in Ioi (0 : ℝ), G u k j) +
          ∑ k, (∫ u in Ioi (0 : ℝ), G u i k) * N k j := by
      simp only [hsum]
      rw [integral_add hint1 hint2,
        integral_finsetSum _ fun k _ => (hGi k j).const_mul (M i k),
        integral_finsetSum _ fun k _ => (hGi i k).mul_const (N k j)]
      simp only [integral_const_mul, integral_mul_const]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    linarith [hval, hlin]
  have hsol : ∀ Q : Matrix ι ι ℝ,
      M * (Matrix.of fun i j =>
          -∫ t in Ioi (0 : ℝ), (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j) +
        (Matrix.of fun i j =>
          -∫ t in Ioi (0 : ℝ), (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j) * N =
        Q := by
    intro Q
    have hGt : ∀ i j, Tendsto
        (fun T : ℝ => (NormedSpace.exp (T • M) * Q * NormedSpace.exp (T • N)) i j)
        atTop (𝓝 0) := by
      intro i j
      obtain ⟨K, hK⟩ := hbound Q
      have hdec : Tendsto (fun T : ℝ => K * Real.exp (-(α₁ + α₂) * T)) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (add_pos hα₁ hα₂)))).const_mul K
        simpa [Function.comp] using this
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hdec
      filter_upwards [eventually_ge_atTop 0] with T hT
      rw [Real.norm_eq_abs]
      exact hK T hT i j
    have h := key (fun t => NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N))
      (fun t i j => hderiv Q t i j) (hint Q) hGt
    simpa [NormedSpace.exp_zero] using h
  -- invertibility and uniqueness
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ := LinearMap.mulLeft ℝ M + LinearMap.mulRight ℝ N
  have hL : ∀ X, L X = M * X + X * N := fun X => rfl
  have hsurj : Function.Surjective L := fun Q => ⟨_, (hL _).trans (hsol Q)⟩
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.2 hsurj
  refine ⟨⟨hinj, hsurj⟩, fun Q => ⟨hint Q, fun X => ⟨fun hX => hinj ?_, fun hX => hX ▸ hsol Q⟩⟩⟩
  rw [hL, hL, hX, hsol Q]


end Matrix
