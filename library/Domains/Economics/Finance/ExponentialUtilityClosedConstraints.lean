/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Process.Predictable
public import MathlibExt.Probability.ItoIntegral

/-!
# Exponential utility with closed trading constraints

Money invested in the stocks is mapped to Brownian exposure by the volatility matrix.
Admissibility applies to that exposure, including to the family of exponential wealths
at bounded stopping times. The value is a supremum in the extended reals.

## Main definitions

* `ExponentialUtility.BrownianMarket`: a finite-horizon Brownian market with uniformly elliptic
  volatility and a zero-interest bond.
* `ExponentialUtility.BrownianMarket.IsAdmissible`: square-integrable, predictable exposure,
  the closed trading constraint, and uniform integrability at bounded stopping times.
* `ExponentialUtility.BrownianMarket.value`: the constrained exponential utility value.

## References

* [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
  (§§1–2, electronic reprint pp. 3–7)][hu2005utility].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace ExponentialUtility

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The nearest points to `a` in a constraint set, using Mathlib's Euclidean distance
and infimum distance. No convexity or uniqueness is assumed.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, the definitions of distance and nearest points, electronic reprint p. 3)][hu2005utility]. -/
def nearestPoints (C : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m)) := {b ∈ C | dist a b = Metric.infDist a C}

/-- A nonempty closed constraint set has a nearest point. Nonemptiness is needed for the
source's minimum to exist; closedness alone does not rule out the empty constraint set.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, nearest points, electronic reprint p. 3)][hu2005utility]. -/
lemma nearestPoints_nonempty {C : Set (EuclideanSpace ℝ (Fin m))}
    (hC : IsClosed C) (hne : C.Nonempty) (a : EuclideanSpace ℝ (Fin m)) :
    (nearestPoints C a).Nonempty := by
  obtain ⟨b, hb, heq⟩ := hC.exists_infDist_eq_dist hne a
  exact ⟨b, hb, heq.symm⟩

/-- The market price of Brownian risk is `σᵀ(σσᵀ)⁻¹ b`. Ellipticity ensures the inverse
is nonsingular at the coefficient values for which the formula is used.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, the formula for θ after Eq. (1), electronic reprint p. 4)][hu2005utility]. -/
noncomputable def marketPriceOfRisk (σ : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ) :
    Fin m → ℝ := σᵀ *ᵥ ((σ * σᵀ)⁻¹ *ᵥ b)

/-- The squared Euclidean norm of the market price of risk is at most the squared norm
of the drift divided by the strictly positive lower ellipticity constant.

Source: derived here from [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, boundedness of θ after Eq. (1), electronic reprint p. 4)][hu2005utility]. -/
lemma sum_sq_marketPriceOfRisk_le (σ : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hEll : ∀ y : Fin d → ℝ,
      ε * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((σ * σᵀ) *ᵥ y)) :
    ∑ i, marketPriceOfRisk σ b i ^ 2 ≤ (∑ i, b i ^ 2) / ε := by
  let A := σ * σᵀ
  have hsq (z : Fin d → ℝ) : 0 ≤ z ⬝ᵥ z := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  have hker (z : Fin d → ℝ) (hz : A *ᵥ z = 0) : z = 0 := by
    have h := hEll z
    change ε * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) at h
    rw [hz, dotProduct_zero] at h
    have hzero : z ⬝ᵥ z = 0 := by nlinarith [hsq z]
    funext i
    have hi : z i * z i ≤ z ⬝ᵥ z :=
      Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _) (by simp)
    have : z i = 0 := by nlinarith
    exact this
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  let y := A⁻¹ *ᵥ b
  have hy : A *ᵥ y = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hyb : ε * (y ⬝ᵥ y) ≤ y ⬝ᵥ b := by simpa only [← hy] using hEll y
  have hEq : (marketPriceOfRisk σ b ⬝ᵥ marketPriceOfRisk σ b) = y ⬝ᵥ b := by
    change (σᵀ *ᵥ y) ⬝ᵥ (σᵀ *ᵥ y) = _
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, ← hy]
  have hc : (y ⬝ᵥ b) ^ 2 ≤ (y ⬝ᵥ y) * (b ⬝ᵥ b) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y b
  simp only [pow_two]
  change (marketPriceOfRisk σ b ⬝ᵥ marketPriceOfRisk σ b) ≤ (b ⬝ᵥ b) / ε
  rw [hEq, le_div_iff₀ hε]
  by_cases h : 0 < y ⬝ᵥ b
  · apply le_of_mul_le_mul_right _ h
    calc
      (y ⬝ᵥ b) * ε * (y ⬝ᵥ b) = ε * (y ⬝ᵥ b) ^ 2 := by ring
      _ ≤ (ε * (y ⬝ᵥ y)) * (b ⬝ᵥ b) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc hε.le
      _ ≤ (b ⬝ᵥ b) * (y ⬝ᵥ b) := by
        rw [mul_comm (b ⬝ᵥ b)]
        exact mul_le_mul_of_nonneg_right hyb (hsq b)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hε.le).trans (hsq b)

/-- The finite-horizon market of Eq. (1) has a zero-interest bond, `d ≤ m` stocks,
and `m` independent Brownian coordinates. The Brownian laws, the independence of the
coordinates and their adaptedness hold at all nonnegative times; independence of the
increments from the filtration is required up to `T`. Up to `T` the filtration
is generated by the vector observations and the null sets. The stock rule is written
in integrated stochastic-exponential form, using the scalar Itô integrals of the
volatility coordinates. All coefficient bounds and ellipticity hold almost surely on
the horizon. This structure specifies a market; it does not prove SDE existence.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, Eq. (1) and surrounding text, electronic reprint pp. 3–4)][hu2005utility].
The use of the integrated stochastic exponential is derived here. -/
structure BrownianMarket (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (T : ℝ≥0) (d m : ℕ) where
  /-- Total mass of the physical probability measure is one. -/
  isProbability : IsProbabilityMeasure P
  /-- The dimension inequality for the full-row-rank volatility matrix. -/
  dimension_le : d ≤ m
  /-- The Brownian coordinates. -/
  W : Fin m → ℝ≥0 → Ω → ℝ
  /-- Each driving coordinate is a standard Brownian process. -/
  brownian : ∀ j, IsBrownianReal (W j) P
  /-- Independence of the Brownian coordinate processes. -/
  indepCoordinates : iIndepFun (fun j ω t => W j t ω) P
  /-- Observation of each coordinate is adapted to the trading filtration. -/
  adapted : ∀ j, Adapted F (W j)
  /-- The Brownian increments used for integration are independent of past information. -/
  indepIncrements : ∀ j s t, s ≤ t → t ≤ T →
    Indep (MeasurableSpace.comap (fun ω => W j t ω - W j s ω) inferInstance) (F s) P
  /-- Up to the horizon the filtration is the natural filtration of the vector augmented by all
  ambient measurable `P`-null sets. No completeness of the space is assumed, so a nonmeasurable
  subset of a null set need not belong to it. -/
  completedNatural : ∀ t ≤ T,
    F t = (⨆ s ≤ t, MeasurableSpace.comap (fun ω j => W j s ω) inferInstance) ⊔
      MeasurableSpace.generateFrom {N | MeasurableSet N ∧ P N = 0}
  /-- The predictable drift of the proportional stock returns. -/
  drift : ℝ≥0 → Ω → Fin d → ℝ
  /-- The predictable volatility of the proportional stock returns. -/
  volatility : ℝ≥0 → Ω → Matrix (Fin d) (Fin m) ℝ
  /-- The drift is predictable for the trading filtration. -/
  drift_predictable : IsStronglyPredictable F drift
  /-- The volatility is predictable for the trading filtration. -/
  volatility_predictable : IsStronglyPredictable F volatility
  /-- Almost surely, the drift is uniformly bounded in squared Euclidean norm on `[0, T]`. -/
  drift_bounded : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, ∑ i, drift t ω i ^ 2 ≤ B
  /-- Almost surely, the entries of the volatility matrix are uniformly bounded on `[0, T]`. -/
  volatility_bounded : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i j, |volatility t ω i j| ≤ B
  /-- Almost surely, the Gram matrix of the volatility is uniformly elliptic on `[0, T]`, in
  quadratic form order. -/
  elliptic : ∃ ε K : ℝ, 0 < ε ∧ ε < K ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ y : Fin d → ℝ,
    ε * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((volatility t ω * (volatility t ω)ᵀ) *ᵥ y) ∧
    y ⬝ᵥ ((volatility t ω * (volatility t ω)ᵀ) *ᵥ y) ≤ K * (y ⬝ᵥ y)
  /-- The discounted stock prices, with the bond normalized to one. -/
  stockPrice : ℝ≥0 → Ω → Fin d → ℝ
  /-- Prices are adapted to the filtration. -/
  stock_adapted : Adapted F stockPrice
  /-- Prices have continuous paths up to the horizon, almost surely. -/
  stock_continuous : ∀ᵐ ω ∂P, ContinuousOn (fun t => stockPrice t ω) (Set.Icc 0 T)
  /-- Initial stock prices are strictly positive, almost surely. -/
  stock_initial : ∀ᵐ ω ∂P, ∀ i, 0 < stockPrice 0 ω i
  /-- Integrated form of the proportional-price dynamics, coordinate by coordinate. -/
  stock_dynamics : ∀ t ≤ T, ∀ i, ∀ᵐ ω ∂P,
    stockPrice t ω i = stockPrice 0 ω i * Real.exp (
      (∫ u in (0 : ℝ)..t, drift u.toNNReal ω i - (∑ j, volatility u.toNNReal ω i j ^ 2) / 2) +
      ∑ j, itoIntegral P F (W j) (fun u x => volatility u x i j) t ω)

namespace BrownianMarket

variable {P : Measure Ω} {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {T : ℝ≥0}

/-- Uniform ellipticity and a uniformly bounded drift give a uniformly bounded
market price of risk over the trading horizon.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§1, after Eq. (1), electronic reprint p. 4)][hu2005utility]. -/
lemma marketPriceOfRisk_bounded (M : BrownianMarket P F T d m) :
    ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ∑ j, marketPriceOfRisk (M.volatility t ω) (M.drift t ω) j ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := M.drift_bounded
  obtain ⟨ε, _, hε, _, hEll⟩ := M.elliptic
  refine ⟨B / ε, ?_⟩
  filter_upwards [hB, hEll] with ω hω heω t ht
  exact (sum_sq_marketPriceOfRisk_le _ _ hε fun y => (heω t ht y).1).trans
    (div_le_div_of_nonneg_right (hω t ht) hε.le)

/-- Stock amounts must lie in a closed constraint set. No convexity is required.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§2, Definition 1, electronic reprint p. 5)][hu2005utility]. -/
structure ClosedConstraint (d : ℕ) where
  /-- Allowed stock amounts. -/
  carrier : Set (Fin d → ℝ)
  /-- Closedness of the constraint set. -/
  closed : IsClosed carrier

/-- A stopping time taking values in the finite trading interval on every path.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§2, Definition 1 and Remark 5, electronic reprint pp. 5–6)][hu2005utility]. -/
abbrev BoundedStoppingTime (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T : ℝ≥0) :=
  {τ : Ω → WithTop ℝ≥0 // IsStoppingTime F τ ∧ ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)}

/-- Admissibility in Brownian-exposure coordinates. The exposure is predictable and square
integrable for time times probability, and belongs to the volatility image of the closed stock
constraint almost everywhere for that measure. Wealth is represented continuously on the horizon
and agrees at each fixed time almost surely with capital plus the coordinate Itô integrals and the
drift integral, with `p · θ` integrable on `[0, T]` almost surely, which is automatic here. The
family `exp (-α X_τ)`, indexed by the stopping times `τ` with values in `[0, T]`, must be
uniformly integrable. Continuity identifies the integral version used at random times; a
fixed-time equivalence alone would not specify it.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§2, Definition 1 and Remark 5, electronic reprint pp. 5–6)][hu2005utility]. -/
def IsAdmissible (M : BrownianMarket P F T d m) (C : ClosedConstraint d)
    (x : ℝ) (α : ℝ) (p : ℝ≥0 → Ω → Fin m → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F p ∧
  (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (∑ j, p s.toNNReal ω j ^ 2)) ∂P) < ∞ ∧
  (∀ᵐ z : ℝ × Ω ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P),
    p z.1.toNNReal z.2 ∈ (fun q => q ᵥ* M.volatility z.1.toNNReal z.2) '' C.carrier) ∧
  (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 T)) ∧
  (∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ =>
    p s.toNNReal ω ⬝ᵥ marketPriceOfRisk (M.volatility s.toNNReal ω) (M.drift s.toNNReal ω))
    volume 0 T) ∧
  (∀ t ≤ T, ∀ᵐ ω ∂P, X t ω = x +
    (∑ j, itoIntegral P F (M.W j) (fun u y => p u y j) t ω) +
    ∫ s in (0 : ℝ)..t, p s.toNNReal ω ⬝ᵥ marketPriceOfRisk (M.volatility s.toNNReal ω)
      (M.drift s.toNNReal ω)) ∧
  UniformIntegrable (fun (τ : BoundedStoppingTime F T) ω =>
    Real.exp (-α * stoppedValue X τ.val ω)) 1 P

/-- A bounded terminal liability is measurable at the horizon and essentially bounded.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§§1–2, bounded terminal liability and Eq. (5), electronic reprint pp. 5 and 7)][hu2005utility]. -/
structure TerminalLiability (P : Measure Ω) (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (T : ℝ≥0) where
  /-- The liability paid at the horizon. -/
  payoff : Ω → ℝ
  /-- The liability is known at the horizon. -/
  measurable_payoff : Measurable[F T] payoff
  /-- The liability is essentially bounded. -/
  bounded_payoff : ∃ B : ℝ, ∀ᵐ ω ∂P, |payoff ω| ≤ B

/-- Expected negative exponential utility is minus the nonnegative integral of the
exponential loss, in `EReal`. An infinite integral gives minus infinity, not zero.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§2, Eq. (5), electronic reprint p. 7)][hu2005utility]. The extended-real convention
is specified here. -/
noncomputable def expectedUtility (P : Measure Ω) (α : ℝ) (netWealth : Ω → ℝ) : EReal :=
  -((∫⁻ ω, ENNReal.ofReal (Real.exp (-α * netWealth ω)) ∂P) : EReal)

/-- The value at capital `x` is the supremum of expected utility of terminal wealth
minus the liability, over admissible exposure and wealth pairs. Risk aversion `α` is
strictly positive, and the supremum of an empty admissible class is minus infinity.

Source: [Hu, Imkeller and Müller, *Utility maximization in incomplete markets*
(§2, Eq. (5), electronic reprint p. 7)][hu2005utility]. The empty-class convention
is specified here. -/
noncomputable def value (M : BrownianMarket P F T d m) (C : ClosedConstraint d)
    (x : ℝ) (α : {a : ℝ // 0 < a}) (L : TerminalLiability P F T) : EReal :=
  ⨆ (p : ℝ≥0 → Ω → Fin m → ℝ) (X : ℝ≥0 → Ω → ℝ) (_ : IsAdmissible M C x α p X),
    expectedUtility P α fun ω => X T ω - L.payoff ω

end BrownianMarket

end ExponentialUtility
