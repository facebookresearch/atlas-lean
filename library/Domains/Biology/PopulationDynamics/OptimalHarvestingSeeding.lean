/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harvesting and seeding at bounded rates

At a fixed population state a negative net rate harvests a species and a positive rate seeds it.
The maximum in the Hamilton–Jacobi–Bellman equation is attained by comparing each marginal value
with the local sale price and replacement cost. This is a threshold in *marginal value*, not a
claim about fixed population thresholds or the admissibility of a feedback process.

Sources: A. Hening and K. Tran, *Harvesting and seeding of stochastic populations: analysis and
numerical approximation*, [§2](https://arxiv.org/abs/1911.00734), equations (2.4), (2.14)–(2.18).
-/

@[expose] public section

namespace OptimalHarvestingSeeding

/-- For one species with price `f`, seeding cost `g`, marginal value `p` and signed net seeding
rate `q`, the instantaneous control term is `max (-q) 0 * (f - p) + max q 0 * (p - g)`.
There are no sign restrictions in the definition.

Sources: Hening and Tran, [§2.2, equation (2.18)](https://arxiv.org/abs/1911.00734). -/
noncomputable def controlTerm (f g p q : ℝ) : ℝ := max (-q) 0 * (f - p) + max q 0 * (p - g)

/-- For harvest and seed rates `r, c ≥ 0`, canceling their overlap keeps net rate `c - r`
and increases the control term by exactly `min r c * (g - f)` for any marginal value `p`
and prices `f ≤ g`.
The gain is nonnegative and is strictly positive if `r, c > 0` and `f < g`.

Sources: Hening and Tran, [§2.2, equations (2.14)–(2.17)](https://arxiv.org/abs/1911.00734);
the exact cancellation identity is derived here. -/
theorem cancelOverlap {r c f g : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (p : ℝ) (hfg : f ≤ g) :
    controlTerm f g p (c - r) - (r * (f - p) + c * (p - g)) = min r c * (g - f) ∧
      0 ≤ min r c * (g - f) ∧ (0 < r → 0 < c → f < g → 0 < min r c * (g - f)) := by
  constructor
  · rcases le_total r c with h | h
    · rw [controlTerm, max_eq_right (by linarith : -(c - r) ≤ 0),
        max_eq_left (sub_nonneg.mpr h), min_eq_left h]
      ring
    · rw [controlTerm, max_eq_left (by linarith : 0 ≤ -(c - r)),
        max_eq_right (sub_nonpos.mpr h), min_eq_right h]
      ring
  · exact ⟨mul_nonneg (le_min hr hc) (sub_nonneg.mpr hfg),
      fun h₁ h₂ h₃ => mul_pos (lt_min h₁ h₂) (sub_pos.mpr h₃)⟩

/-- With harvest cap `μ`, seeding cap `lam`, local prices `f, g` and marginal value `p`, choose
`-μ` if `p < f`, `lam` if `f ≤ p` and `g < p`, and zero otherwise. For `f ≤ g` this tie rule
chooses inaction at either price. The selection itself has no hypotheses.

Sources: Hening and Tran, [§2.2, equation (2.18)](https://arxiv.org/abs/1911.00734);
the choice of a maximizer, including its tie rule, is derived here. -/
noncomputable def thresholdRate (μ lam f g p : ℝ) : ℝ :=
  if p < f then -μ else if g < p then lam else 0

private theorem thresholdRate_spec {μ lam f g p : ℝ} (hμ : 0 ≤ μ) (hl : 0 ≤ lam) (hfg : f ≤ g) :
    let q := thresholdRate μ lam f g p
    q ∈ Set.Icc (-μ) lam ∧ controlTerm f g p q = μ * max (f - p) 0 + lam * max (p - g) 0 := by
  dsimp only
  by_cases h₁ : p < f
  · have h₂ : p ≤ g := h₁.le.trans hfg
    simp [thresholdRate, h₁, Set.mem_Icc, (neg_nonpos.mpr hμ).trans hl, controlTerm,
      max_eq_left hμ, max_eq_right (neg_nonpos.mpr hμ), max_eq_left (sub_nonneg.mpr h₁.le),
      max_eq_right (sub_nonpos.mpr h₂)]
  · have hf := le_of_not_gt h₁
    by_cases h₂ : g < p
    · simp [thresholdRate, h₁, h₂, Set.mem_Icc, (neg_nonpos.mpr hμ).trans hl, controlTerm,
        max_eq_left hl, max_eq_right (neg_nonpos.mpr hl), max_eq_right (sub_nonpos.mpr hf),
        max_eq_left (sub_nonneg.mpr h₂.le)]
    · simp [thresholdRate, h₁, h₂, Set.mem_Icc, neg_nonpos.mpr hμ, hl, controlTerm,
        max_eq_right (sub_nonpos.mpr hf), max_eq_right (sub_nonpos.mpr (le_of_not_gt h₂))]

private theorem controlTerm_le {μ lam f g p q : ℝ} (hμ : 0 ≤ μ) (hl : 0 ≤ lam)
    (hlo : -μ ≤ q) (hhi : q ≤ lam) :
    controlTerm f g p q ≤ μ * max (f - p) 0 + lam * max (p - g) 0 := by
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (le_max_left ..) (le_max_right ..)).trans
      (mul_le_mul_of_nonneg_right (max_le (by linarith : -q ≤ μ) hμ) (le_max_right ..))
  · exact (mul_le_mul_of_nonneg_left (le_max_left ..) (le_max_right ..)).trans
      (mul_le_mul_of_nonneg_right (max_le hhi hl) (le_max_right ..))

/-- For finitely many species, nonnegative harvest caps `μ` and seed caps `lam`, prices `f ≤ g`
and any marginal values `p`, the maximum over the entire box `-μ ≤ q ≤ lam` of the sum of the
control terms is `∑ i, μᵢ max (fᵢ - pᵢ) 0 + lamᵢ max (pᵢ - gᵢ) 0`. It is attained by the
componentwise threshold rate. Zero caps and equality at either price are allowed.

Sources: Hening and Tran, [§2.2, equation (2.18)](https://arxiv.org/abs/1911.00734);
the attained maximum is evaluated here. -/
theorem boundedRateMaximum {d : ℕ} {μ lam f g : Fin d → ℝ} (p : Fin d → ℝ)
    (hμ : 0 ≤ μ) (hl : 0 ≤ lam) (hfg : f ≤ g) :
    let qStar := fun i => thresholdRate (μ i) (lam i) (f i) (g i) (p i)
    let score := fun q : Fin d → ℝ => ∑ i, controlTerm (f i) (g i) (p i) (q i)
    let best := ∑ i, (μ i * max (f i - p i) 0 + lam i * max (p i - g i) 0)
    qStar ∈ Set.Icc (-μ) lam ∧ score qStar = best ∧
      IsGreatest (score '' Set.Icc (-μ) lam) best := by
  dsimp only
  have hs := fun i => thresholdRate_spec (p := p i) (hμ i) (hl i) (hfg i)
  have hb : (fun i => thresholdRate (μ i) (lam i) (f i) (g i) (p i)) ∈ Set.Icc (-μ) lam :=
    ⟨fun i => (hs i).1.1, fun i => (hs i).1.2⟩
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (hs i).2)
  refine ⟨hb, he, ⟨_, hb, he⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact Finset.sum_le_sum fun i _ => controlTerm_le (hμ i) (hl i) (hq.1 i) (hq.2 i)

/-- At `x` the discounted diffusion generator plus the bounded-rate maximum, for drift `b`,
noise matrix `σ`, discount `δ`, caps `μ, lam`, state-dependent prices `f, g` and test function
`φ`, is `b·Dφ + tr(σσᵀD²φ)/2 - δφ + ∑ i, μᵢ(fᵢ-Dᵢφ)⁺ + lamᵢ(Dᵢφ-gᵢ)⁺`. Here `a⁺ = max a 0`.
The generator interpretation uses a twice differentiable test at an interior state; the maximum
interpretation uses nonnegative caps and `f(x) ≤ g(x)`. Outside differentiability the formula
uses Mathlib's total Fréchet derivatives, not a claim about a diffusion generator.

Sources: Hening and Tran, [§2, equations (2.4) and (2.18)](https://arxiv.org/abs/1911.00734). -/
noncomputable def hjbResidual {d : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Fin d → Fin d → ℝ) (δ : ℝ) (μ lam : Fin d → ℝ)
    (f g : (Fin d → ℝ) → Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  let e := fun i : Fin d => Pi.single i (1 : ℝ)
  let p := fun i => fderiv ℝ φ x (e i)
  let h := fun i j => fderiv ℝ (fderiv ℝ φ) x (e i) (e j)
  (∑ i, b x i * p i) + (∑ i, ∑ j, (∑ k, σ x i k * σ x j k) * h j i) / 2 - δ * φ x +
    ∑ i, (μ i * max (f x i - p i) 0 + lam i * max (p i - g x i) 0)

/-- For any finite set of species indexed by `Fin d`, nonnegative harvest and seeding caps,
and `f(x) ≤ g(x)`, the HJB residual equals the discounted generator plus the supremum in
(2.18) over `[-μ, lam]`. The gradient and Hessian are the Fréchet derivatives in the standard
coordinate directions. The equality of the two expressions uses no regularity; their diffusion
generator interpretation applies to twice differentiable tests at interior states.

Sources: Hening and Tran, [§2, (2.4) and (2.18)](https://arxiv.org/abs/1911.00734);
the supremum formula follows from the attained bounded-rate maximum. -/
theorem hjbResidual_eq_controlSup {d : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Fin d → Fin d → ℝ) (δ : ℝ) {μ lam : Fin d → ℝ}
    (f g : (Fin d → ℝ) → Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hμ : 0 ≤ μ) (hl : 0 ≤ lam) (hfg : f x ≤ g x) :
    let e := fun i : Fin d => Pi.single i (1 : ℝ)
    let p := fun i => fderiv ℝ φ x (e i)
    let h := fun i j => fderiv ℝ (fderiv ℝ φ) x (e i) (e j)
    hjbResidual b σ δ μ lam f g φ x = (∑ i, b x i * p i) +
      (∑ i, ∑ j, (∑ k, σ x i k * σ x j k) * h j i) / 2 - δ * φ x +
      sSup ((fun q : Fin d → ℝ => ∑ i, controlTerm (f x i) (g x i) (p i) (q i)) ''
        Set.Icc (-μ) lam) := by
  dsimp only
  have hg := (boundedRateMaximum (fun i => fderiv ℝ φ x (Pi.single i 1)) hμ hl hfg).2.2
  simp only [hjbResidual, hg.isLUB.csSup_eq ⟨_, hg.1⟩]

/-- For finitely many species at `x`, assume `δ ≥ 0`, the fixed prices `fᵢ` are nonnegative,
`zᵢ ≤ U` for every `i`, and the drift sum `∑ᵢ (bᵢ - δ(xᵢ - U))fᵢ` is strictly negative.
Then the same sum with `zᵢ` in place of `U` is strictly negative. In particular this applies
to the clipped starting point `zᵢ = min(xᵢ,U)` in the affine comparison outside the box.

Sources: Hening and Tran, [§2.1, (2.10) and Appendix A, (A.1)](https://arxiv.org/abs/1911.00734);
the componentwise comparison is derived here. -/
theorem affineBarrierDrift_neg {d : ℕ} {x z b f : Fin d → ℝ} {δ U : ℝ} (hδ : 0 ≤ δ)
    (hf : 0 ≤ f) (hz : ∀ i, z i ≤ U) (hd : (∑ i, (b i - δ * (x i - U)) * f i) < 0) :
    (∑ i, (b i - δ * (x i - z i)) * f i) < 0 := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hd
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hz i) (x i)) hδ) (b i)) (hf i)

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]

local notation "VEC" => (Fin d → ℝ)
local notation "PROC" => (ℝ≥0 → Ω → VEC)
local notation "CUM" => (Ω → Fin d → StieltjesFunction ℝ)

/-- A nonnegative state from `x`, given cumulative net additions `K`, is adapted to `F`, remains
in the closed orthant almost surely, and `X - K` has almost surely continuous paths. For each
time `t` and species `i`, the left-endpoint sums of `∑ⱼ σᵢⱼ(X) dWⱼ` on `n` equal subintervals
converge in `P`-probability to `Xᵢ(t) - xᵢ - ∫₀ᵗ bᵢ(X) ds - Kᵢ(t)`. These conditions include
the initial jump `X(0) = x + K(0)` almost surely. For the stochastic-integral interpretation
`W` is Brownian and `K` has adapted right-continuous paths of finite variation; callers below
supply these through the noise assumptions and the two cumulative controls.

Sources: Hening and Tran, [§2, (2.1)–(2.3)](https://arxiv.org/abs/1911.00734); the stochastic
integral is expressed by its left-point approximation. -/
def IsPopulationState (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : PROC)
    (b : VEC → VEC) (σ : VEC → Fin d → VEC) (x : VEC) (K X : PROC) : Prop :=
  Adapted F X ∧ (∀ᵐ ω ∂P, (∀ t, 0 ≤ X t ω) ∧ Continuous (fun t => X t ω - K t ω)) ∧
    ∀ (t : ℝ≥0) (i : Fin d), TendstoInMeasure P (fun n : ℕ => fun ω =>
      ∑ k ∈ Finset.range n, ∑ j : Fin d,
        σ (X (t * k / n) ω) i j * (W (t * (k + 1 : ℕ) / n) ω j - W (t * k / n) ω j)) atTop
      (fun ω => X t ω i - x i - (∫ s in (0 : ℝ)..(t : ℝ), b (X s.toNNReal ω) i) - K t ω i)

/-- A population path `x` has no spontaneous repopulation relative to cumulative seeding `z`
if, for every species `i` and all times `s ≤ t`, `xᵢ(s) = 0` and `zᵢ(t) = zᵢ(s)` imply
`xᵢ(t) = 0`. With nondecreasing `z`, equality at the endpoints means no seeding of that
species in `(s,t]`. Other species may still be seeded. For the uncontrolled path take `z = 0`.

Sources: Hening and Tran, [§2, p. 5, following (2.1)](https://arxiv.org/abs/1911.00734);
the interval formulation distinguishes seeding from spontaneous repopulation. -/
def NoSpontaneousRepopulation (z x : ℝ≥0 → VEC) : Prop :=
  ∀ (i : Fin d) (s t : ℝ≥0), s ≤ t → x s i = 0 → z t i = z s i → x t i = 0

/-- The standing diffusion and price assumptions: `W` is adapted with independent real Brownian
coordinates under `P` and its vector increments after `s` are independent of `F s`. The drift
and noise are locally Lipschitz on the closed orthant and vanish at zero. From each nonnegative
initial state there is a global nonnegative uncontrolled solution, unique up to
indistinguishability. Almost surely, each coordinate that reaches zero stays zero thereafter;
from strictly positive starts the state stays strictly positive. On the closed orthant
`f, g` are continuous and non-increasing in the product order, with
`0 < fᵢ(x) < gᵢ(x)` for each species. The probability and usual-filtration conditions are
supplied separately in the targets.

Sources: Hening and Tran, [§2, (2.1) and Assumption 2.1](https://arxiv.org/abs/1911.00734).
The strict-positivity statement concerns starts in the open orthant, not the absorbing origin. -/
def PopulationAssumptions (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : PROC)
    (b : VEC → VEC) (σ : VEC → Fin d → VEC) (f g : VEC → VEC) : Prop :=
  Adapted F W ∧ (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
    iIndepFun (fun (i : Fin d) (ω : Ω) (t : ℝ≥0) => W t ω i) P ∧
    (∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance)
      (F s) P) ∧
    LocallyLipschitzOn (Ici 0) b ∧ LocallyLipschitzOn (Ici 0) σ ∧ b 0 = 0 ∧ σ 0 = 0 ∧
    (∀ x : VEC, 0 ≤ x → ∃ X : PROC, IsPopulationState P F W b σ x 0 X ∧
      (∀ᵐ ω ∂P, NoSpontaneousRepopulation 0 (fun t => X t ω)) ∧
      ((∀ i, 0 < x i) → ∀ᵐ ω ∂P, ∀ t i, 0 < X t ω i) ∧
      ∀ X', IsPopulationState P F W b σ x 0 X' → ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
    ContinuousOn f (Ici 0) ∧ ContinuousOn g (Ici 0) ∧ AntitoneOn f (Ici 0) ∧
    AntitoneOn g (Ici 0) ∧ ∀ x : VEC, 0 ≤ x → ∀ i, 0 < f x i ∧ f x i < g x i

/-- A cumulative control `Y` with bound `cap` is the time integral from zero of an adapted
rate `r`. Almost surely `0 ≤ r(t) ≤ cap` at all times and each component is integrable on each
finite time interval. Thus `Yᵢ(0) = 0` almost surely. The cap does not constrain `Y` at
negative times: absence of a jump at zero also uses the zero history in `attainableProfits`.

Sources: Hening and Tran, [§2, the three rate regimes](https://arxiv.org/abs/1911.00734). -/
def HasRateCap (P : Measure Ω) (F : Filtration ℝ≥0 m) (cap : VEC) (Y : CUM) : Prop :=
  ∃ r : PROC, Adapted F r ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, r t ω ∈ Icc 0 cap ∧ ∀ i : Fin d,
    IntervalIntegrable (fun s : ℝ => r s.toNNReal ω i) volume 0 (t : ℝ) ∧
      Y ω i (t : ℝ) = ∫ s in (0 : ℝ)..(t : ℝ), r s.toNNReal ω i

/-- If a cumulative control `Y` is the time integral of an adapted nonnegative bounded rate
under `P` and `F`, then `Yᵢ(0) = 0` for every species almost surely. No left-limit or jump
condition follows from the cap alone.

Sources: Hening and Tran, [§2, bounded-rate controls](https://arxiv.org/abs/1911.00734);
this initial-time consequence is derived here. -/
theorem HasRateCap.initial_eq_zero {P : Measure Ω} {F : Filtration ℝ≥0 m} {cap : VEC} {Y : CUM}
    (h : HasRateCap P F cap Y) : ∀ᵐ ω ∂P, ∀ i, Y ω i 0 = 0 := by
  obtain ⟨_, _, hr⟩ := h
  filter_upwards [hr] with ω hω
  exact fun i => by simpa using ((hω 0).2 i).2

/-- Attainable finite, nonnegative expected discounted profits from `x`. The cumulative harvest
`Y` and seed `Z` are adapted, monotone and right-continuous, with zero history before time zero.
An optional cap requires an integral of an adapted bounded rate; `none` allows singular control.
`X` is the unique nonnegative state for `K = Z - Y`, up to indistinguishability. Almost surely
an extinct species stays at zero on each interval without new seeding of that species. An optional
ceiling `U` requires every coordinate of `X` to stay at most `U`, including after a time-zero
jump. The integrable profit is the expected sum over species of the discounted Stieltjes
integral of price `fᵢ(X(t-))` against `Yᵢ` less that of cost `gᵢ(X(t-))` against `Zᵢ`;
`X(0-) = x`. The discounts are `exp(-δt)`. Integrability of the component cash flows is
required pathwise. This ceiling restricts strategies, not the dynamics by a reflection term.

Sources: Hening and Tran, [§2, (2.2)–(2.9), (2.14)–(2.17)](https://arxiv.org/abs/1911.00734).
-/
noncomputable def attainableProfits (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : PROC)
    (b : VEC → VEC) (σ : VEC → Fin d → VEC) (f g : VEC → VEC) (δ : ℝ)
    (harvestCap seedCap : Option VEC) (ceiling : Option ℝ) (x : VEC) : Set ℝ :=
  {v | ∃ (Y Z : CUM) (X : PROC),
    let K := fun (t : ℝ≥0) (ω : Ω) (i : Fin d) => Z ω i (t : ℝ) - Y ω i (t : ℝ)
    let prev := fun (ω : Ω) (t : ℝ) =>
      if t ≤ 0 then x else Function.leftLim (fun s : ℝ => X s.toNNReal ω) t
    let cash := fun (price : VEC → VEC) (i : Fin d) (ω : Ω) (t : ℝ) =>
      Real.exp (-δ * t) * price (prev ω t) i
    let profit := fun ω => ∑ i : Fin d,
      ((∫ t in Ici (0 : ℝ), cash f i ω t ∂(Y ω i).measure) -
       (∫ t in Ici (0 : ℝ), cash g i ω t ∂(Z ω i).measure))
    (∀ᵐ ω ∂P, ∀ t < (0 : ℝ), ∀ i, Y ω i t = 0 ∧ Z ω i t = 0) ∧
      Adapted F (fun (t : ℝ≥0) ω i => Y ω i (t : ℝ)) ∧
      Adapted F (fun (t : ℝ≥0) ω i => Z ω i (t : ℝ)) ∧
      (∀ cap ∈ harvestCap, HasRateCap P F cap Y) ∧ (∀ cap ∈ seedCap, HasRateCap P F cap Z) ∧
      IsPopulationState P F W b σ x K X ∧
      (∀ᵐ ω ∂P, NoSpontaneousRepopulation (fun t i => Z ω i (t : ℝ)) (fun t => X t ω)) ∧
      (∀ X', IsPopulationState P F W b σ x K X' → ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
      (∀ U ∈ ceiling, ∀ᵐ ω ∂P, ∀ t i, X t ω i ≤ U) ∧
      (∀ᵐ ω ∂P, ∀ i, IntegrableOn (cash f i ω) (Ici 0) (Y ω i).measure ∧
        IntegrableOn (cash g i ω) (Ici 0) (Z ω i).measure) ∧
      Integrable profit P ∧ 0 ≤ v ∧ v = ∫ ω, profit ω ∂P}

end OptimalHarvestingSeeding
