/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Analysis.Calculus.MvPolynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import MathlibExt.Probability.Distributions.CochranTheorem

/-!
# Distance from steady-state outputs to data

Only the output coordinates contribute to the distance: the data variety leaves all parameters
and hidden states free. Dividing each output by its measurement standard deviation reduces the
weighted problem to ordinary Euclidean distance. The score takes values in `ℝ ∪ {+∞}` so a model
with no feasible triple ranks strictly worse than any feasible one. An actual minimum is identified
separately, without assuming that projecting a real variety preserves closedness.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped Topology

namespace SystemsBiology

/-- A polynomial steady-state model with `k` parameters, `n` states, `m` measured outputs and
`r` steady-state equations consists of residual polynomials in the parameters and states and
output polynomials in the states alone.

Sources: Gross, Davis, Ho, Bates and Harrington (2016), §2, equations (2.1)–(2.3),
https://doi.org/10.1098/rsif.2016.0256. -/
structure SteadyStateModel (k n m r : ℕ) where
  /-- The `r` polynomials in the `k` parameters and `n` states that must all vanish at steady state.

Sources: Gross et al. (2016), §2, equation (2.2), https://doi.org/10.1098/rsif.2016.0256. -/
  dynamics : Fin r → MvPolynomial (Fin k ⊕ Fin n) ℝ
  /-- The `m` observable polynomials, evaluated on the `n` states to give the predicted outputs.

Sources: Gross et al. (2016), §2, equation (2.3), https://doi.org/10.1098/rsif.2016.0256. -/
  observable : Fin m → MvPolynomial (Fin n) ℝ

namespace SteadyStateModel

variable {k n m r : ℕ}

/-- Real points `(a,x,y)` with `k` parameter, `n` state and `m` observable coordinates.

Sources: Gross et al. (2016), §2, https://doi.org/10.1098/rsif.2016.0256. -/
abbrev Point (k n m : ℕ) := ((Fin k ⊕ Fin n) ⊕ Fin m) → ℝ

/-- The real model variety is the set of triples satisfying every steady-state equation
`fⱼ(a,x) = 0` and all observable equations `yᵢ = gᵢ(x)` of the polynomial model `M`.

Sources: Gross et al. (2016), §2, equations (2.2)–(2.3),
https://doi.org/10.1098/rsif.2016.0256. -/
def modelVariety (M : SteadyStateModel k n m r) : Set (Point k n m) :=
  {z | (∀ j, eval (z ∘ Sum.inl) (M.dynamics j) = 0) ∧
    ∀ i, z (.inr i) = eval (fun j ↦ z (.inl (.inr j))) (M.observable i)}

/-- The data variety of a measured output `b` consists of triples with output `b`, with all
`k` parameter and `n` state coordinates free.

Sources: Gross et al. (2016), §2, following equation (2.3),
https://doi.org/10.1098/rsif.2016.0256. -/
def dataVariety (b : Fin m → ℝ) : Set (Point k n m) := {z | z ∘ Sum.inr = b}

/-- Scaling an output `y` by positive standard deviations `σᵢ` gives the Euclidean vector with
coordinates `yᵢ/σᵢ`.

Sources: Gross et al. (2016), §2.1, rescaling following equation (2.7),
https://doi.org/10.1098/rsif.2016.0256. -/
def scaled (σ : Fin m → Ioi (0 : ℝ)) (y : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ y i / (σ i : ℝ))

/-- The squared weighted residual of a prediction `y` and observation `b`, for strictly positive
standard deviations `σᵢ`, is `∑ᵢ (yᵢ − bᵢ)² / σᵢ²`.

Sources: Gross et al. (2016), §2.1, equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
def residualSq (σ : Fin m → Ioi (0 : ℝ)) (b y : Fin m → ℝ) : ℝ :=
  ∑ i, (y i - b i) ^ 2 / (σ i : ℝ) ^ 2

/-- For a fixed candidate triple `z`, data `b`, and positive measurement deviations `σᵢ`, the
least full squared distance to the affine data variety is precisely the output residual. The
parameter and state coordinates have unit weight and can be copied from `z`; the output
coordinates are fixed by `b` and have weights `1/σᵢ²`.

Sources: Gross et al. (2016), §§2–2.1, equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
theorem isLeast_distance_to_dataVariety (σ : Fin m → Ioi (0 : ℝ)) (b : Fin m → ℝ)
    (z : Point k n m) :
    IsLeast ((fun w : Point k n m ↦ (∑ j, (z (.inl j) - w (.inl j)) ^ 2) +
      residualSq σ (w ∘ Sum.inr) (z ∘ Sum.inr)) '' dataVariety b)
      (residualSq σ b (z ∘ Sum.inr)) := by
  constructor
  · refine ⟨Sum.elim (z ∘ Sum.inl) b, rfl, ?_⟩
    simp [Function.comp_def]
  · rintro _ ⟨w, hw, rfl⟩
    change w ∘ Sum.inr = b at hw
    dsimp only
    rw [hw]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem scaled_dist_sq (σ : Fin m → Ioi (0 : ℝ)) (b y : Fin m → ℝ) :
    dist (scaled σ b) (scaled σ y) ^ 2 = residualSq σ b y := by
  rw [dist_comm, EuclideanSpace.dist_sq_eq]
  unfold residualSq
  apply Finset.sum_congr rfl
  intro i _
  change dist (y i / (σ i : ℝ)) (b i / (σ i : ℝ)) ^ 2 = _
  rw [Real.dist_eq, sq_abs, ← sub_div, div_pow]

/-- For a polynomial model `M`, measurements `b` and positive standard deviations `σᵢ`, `d²`
is the infimum of the squared Euclidean distances from `(bᵢ/σᵢ)ᵢ` to the scaled outputs of all
real steady states. It equals the weighted residual of a minimizer when one exists. We take the
infimum in `ℝ ∪ {+∞}`: an infeasible model scores `+∞`, not zero.

Sources: Gross et al. (2016), §2.1, equation (2.7) (attained case),
https://doi.org/10.1098/rsif.2016.0256. The extended-infimum convention is used here. -/
def squaredDistance (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    (b : Fin m → ℝ) : WithTop ℝ :=
  sInf ((fun z : Point k n m ↦ ((dist (scaled σ b) (scaled σ (z ∘ Sum.inr)) ^ 2 : ℝ) :
    WithTop ℝ)) '' M.modelVariety)

/-- For positive standard deviations `σᵢ` and any observations `b`, every feasible triple `z`
of the real polynomial model `M` bounds `d²` above by its own finite squared weighted residual.

Sources: Gross et al. (2016), §2.1, equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
theorem squaredDistance_le_residualSq (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    (b : Fin m → ℝ) {z : Point k n m} (hz : z ∈ M.modelVariety) :
    M.squaredDistance σ b ≤ (residualSq σ b (z ∘ Sum.inr) : WithTop ℝ) := by
  rw [squaredDistance, ← scaled_dist_sq]
  refine csInf_le ⟨((0 : ℝ) : WithTop ℝ), ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact WithTop.coe_le_coe.mpr (sq_nonneg _)

/-- With arbitrary data `b` and positive standard deviations `σᵢ`, the extended distance score
of a polynomial model `M` is `+∞` exactly when its real steady-state variety is empty.

Sources: Derived here from the extended-infimum convention for Gross et al. (2016), §2.1,
equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
theorem squaredDistance_eq_top_iff (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    (b : Fin m → ℝ) : M.squaredDistance σ b = ⊤ ↔ M.modelVariety = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ((M.squaredDistance_le_residualSq σ b hz).trans_lt (WithTop.coe_lt_top _)).ne h
  · intro h
    simp [squaredDistance, h]

/-- If a feasible triple `z` minimizes the squared weighted residual on the real model variety,
with data `b` and positive standard deviations `σᵢ`, then its residual is exactly `d²`.

Sources: Gross et al. (2016), §§2.1–2.3, equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
theorem squaredDistance_eq_of_isMinOn (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    (b : Fin m → ℝ) {z : Point k n m} (hz : z ∈ M.modelVariety)
    (hmin : IsMinOn (fun w ↦ residualSq σ b (w ∘ Sum.inr)) M.modelVariety z) :
    M.squaredDistance σ b = (residualSq σ b (z ∘ Sum.inr) : WithTop ℝ) := by
  unfold squaredDistance
  simp_rw [scaled_dist_sq]
  apply IsLeast.csInf_eq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact WithTop.coe_le_coe.mpr (isMinOn_iff.mp hmin w hw)

/-- For strictly positive standard deviations, if the real model variety intersects the data
variety of `b`, then `d² = 0`. No converse is claimed without attainment.

Sources: Gross et al. (2016), §2.1, after equation (2.7), https://doi.org/10.1098/rsif.2016.0256. -/
theorem squaredDistance_zero_of_inter (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    {b : Fin m → ℝ} (h : (M.modelVariety ∩ dataVariety b).Nonempty) :
    M.squaredDistance σ b = 0 := by
  obtain ⟨z, hz, hb⟩ := h
  change z ∘ Sum.inr = b at hb
  have hzero : residualSq σ b (z ∘ Sum.inr) = 0 := by
    rw [hb]
    simp [residualSq]
  rw [M.squaredDistance_eq_of_isMinOn σ b hz ?_, hzero, WithTop.coe_zero]
  refine isMinOn_iff.mpr fun w _ ↦ ?_
  rw [hzero, ← scaled_dist_sq]
  exact sq_nonneg _

/-- With fixed observations `b` and known positive standard deviations `σᵢ`, a feasible candidate
maximizes the product of independent normal densities exactly when it minimizes the squared
weighted residual among real steady states. The parameter coordinates of such a triple thus
maximize the likelihood jointly with the hidden state and output coordinates.

Sources: Gross et al. (2016), §§2.1 and 2.3, equations (2.7)–(2.8),
https://doi.org/10.1098/rsif.2016.0256. -/
theorem isMaxOn_likelihood_iff_isMinOn (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    (b : Fin m → ℝ) (z : M.modelVariety) :
    IsMaxOn (fun w ↦ ∏ i, gaussianPDFReal (w (.inr i)) ⟨(σ i : ℝ) ^ 2, sq_nonneg _⟩ (b i))
      M.modelVariety z.val ↔
      IsMinOn (fun w ↦ residualSq σ b (w ∘ Sum.inr)) M.modelVariety z.val := by
  let C := ∏ i, (Real.sqrt (2 * Real.pi * (σ i : ℝ) ^ 2))⁻¹
  have hC : 0 < C := Finset.prod_pos fun i _ ↦ inv_pos.mpr (Real.sqrt_pos.2
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (σ i).2)))
  have hfac (w : Point k n m) :
      (∏ i, gaussianPDFReal (w (.inr i)) ⟨(σ i : ℝ) ^ 2, sq_nonneg _⟩ (b i)) =
        C * Real.exp (-(residualSq σ b (w ∘ Sum.inr)) / 2) := by
    simp only [gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum, C]
    congr 2
    rw [residualSq, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change -(b i - w (.inr i)) ^ 2 / (2 * (σ i : ℝ) ^ 2) =
      -((w (.inr i) - b i) ^ 2 / (σ i : ℝ) ^ 2) / 2
    ring
  simp only [isMaxOn_iff, isMinOn_iff, hfac, mul_le_mul_iff_right₀ hC, Real.exp_le_exp]
  constructor <;> intro h w hw <;> linarith [h w hw]

/-- For a true point `z` of the real model variety with `m > 0` outputs, suppose that the errors
`(bᵢ − yᵢ)/σᵢ` of the random measurements have the joint law of independent standard normals,
where every `σᵢ` is positive. At every real threshold `t`, the strict upper tail of the fitted
`d²` is bounded by the upper tail of a chi-square law on `m` degrees of freedom.

Sources: Gross et al. (2016), §2.1, following equation (2.8),
https://doi.org/10.1098/rsif.2016.0256. -/
theorem measure_squaredDistance_gt_le (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → Fin m → ℝ} {z : Point k n m}
    (hz : z ∈ M.modelVariety) (hm : 0 < m)
    (hnoise : HasLaw (fun ω i ↦ (b ω i - z (.inr i)) / (σ i : ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (t : ℝ) :
    P {ω | (t : WithTop ℝ) < M.squaredDistance σ (b ω)} ≤ chiSquareSurvival m t := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsq : HasLaw (fun e : Fin m → ℝ ↦ ∑ i, e i ^ 2) (chiSquareMeasure m)
      (Measure.pi fun _ ↦ gaussianReal 0 1) := by
    refine ⟨(Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).aemeasurable, ?_⟩
    simpa using pi_gaussianReal_map_sum_sq (s := (Finset.univ : Finset (Fin m)))
      Finset.univ_nonempty
  change P _ ≤ (chiSquareMeasure m) {x | t < x}
  rw [← (hsq.fun_comp hnoise).measure_eq (p := fun x ↦ t < x) measurableSet_Ioi]
  apply measure_mono
  intro ω hω
  apply (WithTop.coe_lt_coe.mp (lt_of_lt_of_le hω
    (M.squaredDistance_le_residualSq σ (b ω) hz))).trans_eq
  unfold residualSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, div_pow, sub_sq_comm]

/-- If `m > 0`, a true real steady state generates `m` measurements with independent centered
Gaussian errors of known positive standard deviations `σᵢ`, and `0 < α < 1`, then rejecting
when `d²` strictly exceeds the upper chi-square `α`-critical value has probability at most `α`.

Sources: Gross et al. (2016), §2.1, following equation (2.8),
https://doi.org/10.1098/rsif.2016.0256. -/
theorem rejection_probability_le (M : SteadyStateModel k n m r) (σ : Fin m → Ioi (0 : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → Fin m → ℝ} {z : Point k n m}
    (hz : z ∈ M.modelVariety) (hm : 0 < m)
    (hnoise : HasLaw (fun ω i ↦ (b ω i - z (.inr i)) / (σ i : ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    P {ω | (chiSquareCriticalValue m α : WithTop ℝ) < M.squaredDistance σ (b ω)} ≤
      ENNReal.ofReal α :=
  (M.measure_squaredDistance_gt_le σ hz hm hnoise _).trans_eq
    (chiSquareSurvival_chiSquareCriticalValue hm hα)

/-- At a point `z` of the real model variety, let finitely many real polynomials `qⱼ` cut out
that variety in a neighborhood of `z` (in particular, on a Zariski-open chart containing `z`).
Suppose their differentials at `z` are linearly independent and `z` locally minimizes the
unweighted sum of squared output residuals for measurements `b` on the variety. Then `qⱼ(z)=0`,
the output equations hold, and there are real multipliers with `∑ⱼ λⱼ ∇qⱼ + (0,y−b) = 0`.
The last equality is stated on arbitrary coordinate directions `v`, using the formal partial
derivatives of `qⱼ`. This is the regular-point corollary of projective Fritz John stationarity:
independence forces the objective multiplier to be nonzero, allowing normalization. At a singular
point this normalization can fail even though projective multipliers exist.

Sources: Gross et al., published article (2016), Proposition 3.1, equations (3.1)–(3.4),
https://doi.org/10.1098/rsif.2016.0256 (projective Fritz John conditions; regular corollary
derived here). Compare the normalized equations in the preprint, Proposition 1, (6)–(9),
https://arxiv.org/abs/1507.04331v3. -/
theorem critical_equations (M : SteadyStateModel k n m r) (b : Fin m → ℝ) {z : Point k n m}
    (hz : z ∈ M.modelVariety) {c : ℕ} (q : Fin c → MvPolynomial ((Fin k ⊕ Fin n) ⊕ Fin m) ℝ)
    (hcut : M.modelVariety =ᶠ[𝓝 z] {w | ∀ j, eval w (q j) = 0})
    (hind : LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun w ↦ eval w (q j)) z))
    (hmin : IsLocalMinOn (fun w ↦ ∑ i, (w (.inr i) - b i) ^ 2) M.modelVariety z) :
    (∀ j, eval z (q j) = 0) ∧ (∀ i, z (.inr i) = eval (fun j ↦ z (.inl (.inr j)))
      (M.observable i)) ∧ ∃ u : Fin c → ℝ, ∀ v : Point k n m,
        (∑ j, u j * ∑ a, eval z (pderiv a (q j)) * v a) +
          ∑ i, (z (.inr i) - b i) * v (.inr i) = 0 := by
  classical
  have hq : ∀ j, eval z (q j) = 0 := (hcut.self_of_nhds).mp hz
  refine ⟨hq, hz.2, ?_⟩
  let D (j : Fin c) := fderiv ℝ (fun w ↦ eval w (q j)) z
  let L (i : Fin m) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
    (Sum.inr (α := Fin k ⊕ Fin n) i)
  let G := ∑ i, (2 * (z (.inr i) - b i)) • L i
  have hG : HasStrictFDerivAt (fun w : Point k n m ↦ ∑ i, (w (.inr i) - b i) ^ 2) G z := by
    apply HasStrictFDerivAt.fun_sum
    intro i _
    simpa [L, two_nsmul, two_mul] using
      (((hasStrictFDerivAt_apply (𝕜 := ℝ) (.inr i) z).sub_const (b i)).pow 2)
  have hloc : IsLocalExtrOn (fun w : Point k n m ↦ ∑ i, (w (.inr i) - b i) ^ 2)
      {w | ∀ j, eval w (q j) = eval z (q j)} z := by
    left
    simp only [hq]
    rw [← nhdsWithin_eq_iff_eventuallyEqSet.mpr hcut]
    exact hmin
  obtain ⟨μ, t, hne, heq⟩ := hloc.exists_multipliers_of_hasStrictFDerivAt
    (fun j ↦ (AnalyticOnNhd.eval_mvPolynomial (q j) z (mem_univ z)).hasStrictFDerivAt) hG
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at heq
    have hμ : μ = 0 := funext (Fintype.linearIndependent_iff.mp hind μ heq)
    exact hne (by simp [hμ])
  refine ⟨fun j ↦ (2 * t)⁻¹ * μ j, fun v ↦ ?_⟩
  have hD (j : Fin c) : D j v = ∑ a, eval z (pderiv a (q j)) * v a := by
    simp [D, (hasFDerivAt_eval (q j) z).fderiv]
  have h := congrArg (fun F : Point k n m →L[ℝ] ℝ ↦ F v) heq
  change (∑ j, μ j • D j) v + t * G v = 0 at h
  simp only [sum_apply, smul_apply, smul_eq_mul, hD, G, L, ContinuousLinearMap.proj_apply,
    mul_assoc, ← Finset.mul_sum] at h
  simp only [mul_assoc, ← Finset.mul_sum]
  field_simp [ht]
  linarith

end SteadyStateModel
end SystemsBiology
