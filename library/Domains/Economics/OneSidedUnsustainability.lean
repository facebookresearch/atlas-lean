/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-!
# One-sided tests of unsustainability

The result concerns a fixed production technology. Each test includes the case of equality.

An attainable utility floor bounds the welfare of its witness from below.
Equality makes that witness constant in utility, first almost everywhere
and then everywhere by continuity. Optimality and uniqueness rule this out
at the welfare of the given nonconstant continuation.

The Hamiltonian derivative and transversality give the present-value identity.
The real-price conversion and the green NNP identity provide the sign test.
The final theorem retains all economic assumptions of the original statement.
The hypotheses prefixed with an underscore describe the underlying optimum,
technology and price system. Once optimality and the two identities are given,
the proof does not need their derivation from these background conditions.
-/

@[expose] public section

namespace MathlibExt.Economics.OneSidedUnsustainability

open Set Filter MeasureTheory
open scoped Topology

/-- Consumption (including amenities), net investment, and productive stocks. -/
structure EconomicPath (m n : ℕ) where
  /-- Consumption of goods and amenities at each date. -/
  consumption : ℝ → Fin m → ℝ
  /-- Net investment in each productive stock at each date. -/
  investment : ℝ → Fin n → ℝ
  /-- Levels of productive stocks at each date. -/
  stocks : ℝ → Fin n → ℝ

/-- A smooth production boundary has local regular `C¹` sublevel descriptions. -/
def SmoothProduction {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ k z, z ∈ frontier (S k) →
    ∃ (f : ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ)
      (V : Set ((Fin m → ℝ) × (Fin n → ℝ))),
      IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ 1 f V ∧ f z = 0 ∧
        fderiv ℝ f z ≠ 0 ∧ ∀ w ∈ V, (w ∈ S k ↔ f w ≤ 0)

/-- A feasible admissible path starts at `k`, obeys stock evolution and production,
    has continuous consumption, and has absolutely integrable discounted utility.
    Derivatives at the starting time are right derivatives. -/
def Feasible {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ)
    (x : EconomicPath m n) : Prop :=
  x.stocks a = k ∧ ContinuousOn x.consumption (Ici a) ∧
    IntegrableOn (fun s => U (x.consumption s) * Real.exp (-ρ * (s - a))) (Ici a) ∧
    ∀ s ∈ Ici a,
      HasDerivWithinAt x.stocks (x.investment s) (Ici a) s ∧
        (x.consumption s, x.investment s) ∈ S (x.stocks s)

/-- Discounted utility of a continuation, using Lebesgue measure on `[a, ∞)`. -/
noncomputable def welfare {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (ρ a : ℝ) (x : EconomicPath m n) : ℝ :=
  ∫ s in Ici a, U (x.consumption s) * Real.exp (-ρ * (s - a))

/-- Utility floors attained along feasible continuations from the given stock. -/
def sustainableFloors {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ) : Set ℝ :=
  {u | ∃ x : EconomicPath m n, Feasible S U ρ a k x ∧
    ∀ s ∈ Ici a, u ≤ U (x.consumption s)}

/-- The current-value Hamiltonian of a path at time `s`, given investment prices `Ψ`:
    the utility of consumption plus net investment valued at `Ψ(s)`, that is
    `U(c(s)) + Ψ(s) · I(s)`, where `c` is the path's consumption and `I` its net investment. -/
def hamiltonian {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (x : EconomicPath m n) (Ψ : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  U (x.consumption s) + Ψ s ⬝ᵥ x.investment s

/-- Real net investment of a path at time `s`: its net investment `I(s)` valued at the
    real investment prices `Q(s)`, that is `Q(s) · I(s)`. -/
def netInvestment {m n : ℕ} (x : EconomicPath m n)
    (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  Q s ⬝ᵥ x.investment s

/-- Green net national product of a path at time `s`: its consumption `c(s)` valued at
    the real consumption prices `P(s)` plus its real net investment, that is
    `P(s) · c(s) + Q(s) · I(s)`. -/
def greenNNP {m n : ℕ} (x : EconomicPath m n)
    (P : ℝ → Fin m → ℝ) (Q : ℝ → Fin n → ℝ) (s : ℝ) : ℝ :=
  P s ⬝ᵥ x.consumption s + netInvestment x Q s

section Discounting

private lemma discount_deriv (ρ t s : ℝ) :
    HasDerivAt (fun r => Real.exp (-ρ * (r - t))) (Real.exp (-ρ * (s - t)) * -ρ) s := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id s).sub_const t).const_mul (-ρ)).exp

-- The normalized discount density is the derivative of the negative discount factor.
private lemma discount_mass {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    IntegrableOn (fun s => ρ * Real.exp (-ρ * (s - t))) (Ici t) ∧
    (∫ s in Ici t, ρ * Real.exp (-ρ * (s - t))) = 1 := by
  let d := fun s => Real.exp (-ρ * (s - t))
  have hd : ∀ s ∈ Ici t, HasDerivAt (fun r => -d r) (ρ * d s) s := by
    intro s _
    rw [show ρ * d s = -(d s * -ρ) by ring]
    exact (discount_deriv ρ t s).neg
  have hp (s : ℝ) (_ : s ∈ Ioi t) : 0 ≤ ρ * d s :=
    (mul_pos hρ (Real.exp_pos _)).le
  have hshift : Tendsto (fun s : ℝ => s - t) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + t)] with s hs
    exact le_sub_iff_add_le.mpr hs
  have hlim : Tendsto (fun s => -d s) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (hshift.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ))
    simpa only [d, Function.comp_apply, neg_zero] using he.neg
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hd hp hlim
  · rw [integral_Ici_eq_integral_Ioi]
    simpa [d] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim

-- At equality, a continuous utility stream above the floor must equal it everywhere.
-- This includes the left endpoint, even though a singleton has zero Lebesgue measure.
private lemma floor_bound {ρ t u : ℝ} {g : ℝ → ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn g (Ici t))
    (hi : IntegrableOn (fun s => g s * Real.exp (-ρ * (s - t))) (Ici t))
    (hu : ∀ s ∈ Ici t, u ≤ g s) :
    u ≤ ρ * (∫ s in Ici t, g s * Real.exp (-ρ * (s - t))) ∧
      (u = ρ * (∫ s in Ici t, g s * Real.exp (-ρ * (s - t))) → ∀ s ∈ Ici t, u = g s) := by
  let d := fun s => Real.exp (-ρ * (s - t))
  let f := fun s => u * (ρ * d s)
  let F := fun s => ρ * (g s * d s)
  obtain ⟨hdi, hmass⟩ := discount_mass hρ t
  have hf : IntegrableOn f (Ici t) := hdi.const_mul u
  have hF : IntegrableOn F (Ici t) := hi.const_mul ρ
  have hle : f ≤ᵐ[volume.restrict (Ici t)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    change u * (ρ * d s) ≤ ρ * (g s * d s)
    rw [mul_left_comm u ρ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu s hs)
      (Real.exp_pos _).le) hρ.le
  have he : (∫ s in Ici t, f s) = u := by
    unfold f d
    rw [integral_const_mul, hmass, mul_one]
  have he' : (∫ s in Ici t, F s) = ρ * (∫ s in Ici t, g s * Real.exp (-ρ * (s - t))) :=
    integral_const_mul _ _
  constructor
  · rw [← he, ← he']
    exact integral_mono_ae hf hF hle
  · intro h
    have hae : f =ᵐ[volume.restrict (Ici t)] F :=
      (integral_eq_iff_of_ae_le hf hF hle).mp (he.trans (h.trans he'.symm))
    have hdc : ContinuousOn d (Ici t) :=
      fun s _ => (discount_deriv ρ t s).continuousAt.continuousWithinAt
    have hfc : ContinuousOn f (Ici t) := continuousOn_const.mul (continuousOn_const.mul hdc)
    have hFc : ContinuousOn F (Ici t) := continuousOn_const.mul (hc.mul hdc)
    have hall := Measure.eqOn_of_ae_eq hae hfc hFc (by rw [interior_Ici, closure_Ioi])
    intro s hs
    have hpoint : u * (ρ * d s) = ρ * (g s * d s) := hall hs
    rw [mul_left_comm u ρ] at hpoint
    exact mul_right_cancel₀ (Real.exp_pos _).ne' (mul_left_cancel₀ hρ.ne' hpoint)

end Discounting

section Continuation

variable {m n : ℕ}
  {S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ))}
  {U : (Fin m → ℝ) → ℝ} {ρ t u : ℝ} {x : EconomicPath m n}
  {Ψ Q : ℝ → Fin n → ℝ}

/-- Every attainable floor is strictly below the annualized welfare of an optimal
continuation whose utility stream is unique and nonconstant. No constant path
at the floor is needed. -/
lemma sustainable_floor_lt_annualized_welfare (hρ : 0 < ρ) (hc : Continuous U)
    (hopt : ∀ y : EconomicPath m n, Feasible S U ρ t (x.stocks t) y →
      welfare U ρ t y ≤ welfare U ρ t x)
    (hunique : ∀ y : EconomicPath m n, Feasible S U ρ t (x.stocks t) y →
      welfare U ρ t y = welfare U ρ t x →
        ∀ s ∈ Ici t, U (y.consumption s) = U (x.consumption s))
    (hvar : ∃ a ∈ Ici t, ∃ b ∈ Ici t, U (x.consumption a) ≠ U (x.consumption b))
    (hu : u ∈ sustainableFloors S U ρ t (x.stocks t)) :
    u < ρ * welfare U ρ t x := by
  obtain ⟨y, hy, hfloor⟩ := hu
  have hcy : ContinuousOn (fun s => U (y.consumption s)) (Ici t) :=
    hc.comp_continuousOn hy.2.1
  obtain ⟨hle, heq⟩ := floor_bound hρ hcy hy.2.2.1 hfloor
  have hopt' := mul_le_mul_of_nonneg_left (hopt y hy) hρ.le
  refine lt_of_le_of_ne (hle.trans hopt') fun he => ?_
  have hsame : ρ * welfare U ρ t y = ρ * welfare U ρ t x :=
    hopt'.antisymm (he.symm.le.trans hle)
  have hut := hunique y hy (mul_left_cancel₀ hρ.ne' hsame)
  have hflat (s : ℝ) (hs : s ∈ Ici t) : u = U (x.consumption s) :=
    (heq (he.trans hsame.symm) s hs).trans (hut s hs)
  obtain ⟨a, ha, b, hb, hab⟩ := hvar
  exact hab ((hflat a ha).symm.trans (hflat b hb))

/-- The discounted Hamiltonian identity identifies annualized continuation welfare.
Only continuity from the right is used at the lower endpoint. -/
lemma annualized_welfare_eq_hamiltonian (ht : 0 ≤ t)
    (hi : IntegrableOn (fun s => U (x.consumption s) * Real.exp (-ρ * (s - t))) (Ici t))
    (hH : ∀ s ∈ Ici 0, HasDerivWithinAt (hamiltonian U x Ψ)
      (ρ * (Ψ s ⬝ᵥ x.investment s)) (Ici 0) s)
    (hlim : Tendsto (fun s => hamiltonian U x Ψ s * Real.exp (-ρ * (s - t))) atTop (𝓝 0)) :
    ρ * welfare U ρ t x = hamiltonian U x Ψ t := by
  let d := fun s => Real.exp (-ρ * (s - t))
  let F := fun s => -(hamiltonian U x Ψ s * d s)
  let f := fun s => ρ * (U (x.consumption s) * d s)
  have hc : ContinuousWithinAt F (Ici t) t :=
    (((hH t ht).continuousWithinAt.mono (Ici_subset_Ici.mpr ht)).mul
      (discount_deriv ρ t t).continuousAt.continuousWithinAt).neg
  have hd : ∀ s ∈ Ioi t, HasDerivAt F (f s) s := by
    intro s hs
    have hs' : 0 < s := ht.trans_lt hs
    have h := (hH s hs'.le).hasDerivAt (Ici_mem_nhds hs')
    have hval : f s = -(ρ * (Ψ s ⬝ᵥ x.investment s) * d s +
        hamiltonian U x Ψ s * (d s * -ρ)) := by
      unfold f hamiltonian
      ring
    rw [hval]
    exact (h.mul (discount_deriv ρ t s)).neg
  have hint : IntegrableOn f (Ioi t) := (hi.mono_set Ioi_subset_Ici_self).const_mul ρ
  have htop : Tendsto F atTop (𝓝 0) := by simpa only [neg_zero] using hlim.neg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint htop
  rw [← integral_Ici_eq_integral_Ioi] at he
  unfold f F d at he
  rw [integral_const_mul] at he
  simpa [welfare] using he

/-- Nonpositive real investment bounds the current-value Hamiltonian from above.
A positive real interest rate turns the green NNP test into the same sign condition. -/
lemma hamiltonian_le_utility_of_nonpositive {p r y : ℝ} (hp : 0 < p)
    (hq : ∀ j, Q t j = Ψ t j / p) (hr : 0 < r) (hy : y = r * netInvestment x Q t)
    (htest : netInvestment x Q t ≤ 0 ∨ y ≤ 0) :
    hamiltonian U x Ψ t ≤ U (x.consumption t) := by
  have hnet : netInvestment x Q t ≤ 0 := by
    rcases htest with h | h
    · exact h
    · rw [hy] at h
      exact nonpos_of_mul_nonpos_right h hr
  have hprice : Ψ t = p • Q t := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, hq, mul_div_cancel₀ _ hp.ne']
  rw [hamiltonian, hprice, smul_dotProduct, smul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hnet)

end Continuation

/-- **Nonpositive real net investment or nonpositive green NNP growth implies current
    utility above the maximum sustainable utility.** Consumption vectors lie in `ℝ^m`
    and stock vectors in `ℝ^n`; utility `U` is concave, nondecreasing and twice
    continuously differentiable; each production set `S(k)` is convex with a smooth
    boundary; the discount rate is `ρ > 0`. The path `x` starts at stock `K₀`, is
    feasible from its own stock at every time `a ≥ 0`, and maximizes discounted
    continuation utility among feasible paths from that stock at every `a ≥ 0`.
    Fix `t ≥ 0`. Assume jointly that the utility continuation on `[t, ∞)` is unique
    (every feasible continuation from `x`'s stock at `t` with the same welfare has the
    same utility at every `s ≥ t`) and not constant on `[t, ∞)`. Along the path, for
    `s ≥ 0`, the current-value Hamiltonian `H(s) = U(c(s)) + Ψ(s) · I(s)` satisfies
    `H'(s) = ρ Ψ(s) · I(s)`; real prices are `P(s) = ∇U(c(s)) / (λ(s) π(s))` and
    `Q(s) = Ψ(s) / (λ(s) π(s))` with `λ(s) > 0` and `π(s) > 0`; the Divisia condition
    `P'(s) · c(s) = 0` holds; the real interest rate is
    `R(s) = ρ - λ'(s)/λ(s) - π'(s)/π(s)`; and green NNP
    `Y(s) = P(s) · c(s) + Q(s) · I(s)` satisfies `Y'(s) = R(s) Q(s) · I(s)`. Assume
    further that `R(t) > 0`, that `H(s) e^(-ρ(s - t)) → 0` as `s → ∞`, and that the
    maximum sustainable utility `Um` at `t` (the largest floor at or above which some
    feasible continuation from `x`'s stock at `t` keeps utility at every `s ≥ t`) is
    attained. Then real net investment `Q(t) · I(t) ≤ 0`, or green NNP growth
    `Y'(t) ≤ 0`, implies `Um < U(c(t))`. Both tests include equality; no converse is
    asserted.

    Admissible paths have continuous consumption and absolutely integrable discounted
    utility. Time derivatives are within `[0, ∞)` (right derivatives at zero). Smooth
    production means a locally regular `C¹` boundary. Marginal utilities are
    coordinates of the Fréchet differential in the standard basis.

    Source: J. C. V. Pezzey, "One-sided sustainability tests with amenities, and
    changes in technology, trade and population", Journal of Environmental
    Economics and Management 48(1):613–631 (2004), Sections 2.1–2.2, Proposition 1,
    https://doi.org/10.1016/j.jeem.2003.10.002.

    Source: G. B. Asheim and M. L. Weitzman, "Does NNP growth indicate welfare
    improvement?", Economics Letters 73:233–239 (2001). -/
theorem utility_gt_maximum_sustainable_of_nonpositive
    {m n : ℕ}
    (S : (Fin n → ℝ) → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ : ℝ) (K₀ : Fin n → ℝ)
    (x : EconomicPath m n) (Ψ Q : ℝ → Fin n → ℝ)
    (P Pdot : ℝ → Fin m → ℝ) (lam π lamdot πdot R Ydot : ℝ → ℝ)
    (t Um : ℝ)
    (h_time : 0 ≤ t) (h_discount : 0 < ρ)
    (_h_utility_concave : ConcaveOn ℝ univ U)
    (_h_utility_monotone : Monotone U)
    (h_utility_smooth : ContDiff ℝ 2 U)
    (_h_production_convex : ∀ k, Convex ℝ (S k))
    (_h_production_smooth : SmoothProduction S)
    (_h_initial : x.stocks 0 = K₀)
    (h_feasible : ∀ a, 0 ≤ a → Feasible S U ρ a (x.stocks a) x)
    (h_optimal : ∀ a, 0 ≤ a → ∀ y : EconomicPath m n,
      Feasible S U ρ a (x.stocks a) y → welfare U ρ a y ≤ welfare U ρ a x)
    (h_unique_nonconstant :
      (∀ y : EconomicPath m n, Feasible S U ρ t (x.stocks t) y →
        welfare U ρ t y = welfare U ρ t x →
          ∀ s ∈ Ici t, U (y.consumption s) = U (x.consumption s)) ∧
      ∃ s₁ ∈ Ici t, ∃ s₂ ∈ Ici t, U (x.consumption s₁) ≠ U (x.consumption s₂))
    (h_hamiltonian : ∀ s ∈ Ici 0,
      HasDerivWithinAt (hamiltonian U x Ψ)
        (ρ * (Ψ s ⬝ᵥ x.investment s)) (Ici 0) s)
    (h_positive_prices : ∀ s ∈ Ici 0, 0 < lam s ∧ 0 < π s)
    (_h_consumption_prices : ∀ s ∈ Ici 0, ∀ j : Fin m,
      P s j = fderiv ℝ U (x.consumption s) (Pi.single j 1) / (lam s * π s))
    (h_investment_prices : ∀ s ∈ Ici 0, ∀ j : Fin n,
      Q s j = Ψ s j / (lam s * π s))
    (_h_price_derivatives : ∀ s ∈ Ici 0,
      HasDerivWithinAt lam (lamdot s) (Ici 0) s ∧
      HasDerivWithinAt π (πdot s) (Ici 0) s ∧
      HasDerivWithinAt P (Pdot s) (Ici 0) s)
    (_h_divisia : ∀ s ∈ Ici 0, Pdot s ⬝ᵥ x.consumption s = 0)
    (_h_interest : ∀ s ∈ Ici 0, R s = ρ - lamdot s / lam s - πdot s / π s)
    (_h_green_derivative : ∀ s ∈ Ici 0,
      HasDerivWithinAt (greenNNP x P Q) (Ydot s) (Ici 0) s)
    (h_green_identity : ∀ s ∈ Ici 0, Ydot s = R s * netInvestment x Q s)
    (h_maximum : IsGreatest (sustainableFloors S U ρ t (x.stocks t)) Um)
    (h_positive_interest : 0 < R t)
    (h_transversality : Tendsto
      (fun s => hamiltonian U x Ψ s * Real.exp (-ρ * (s - t))) atTop (𝓝 0))
    (h_test : netInvestment x Q t ≤ 0 ∨ Ydot t ≤ 0) :
    Um < U (x.consumption t) := by
  have hprices := h_positive_prices t h_time
  calc
    Um < ρ * welfare U ρ t x :=
      sustainable_floor_lt_annualized_welfare h_discount h_utility_smooth.continuous
        (h_optimal t h_time) h_unique_nonconstant.1 h_unique_nonconstant.2 h_maximum.1
    _ = hamiltonian U x Ψ t :=
      annualized_welfare_eq_hamiltonian h_time (h_feasible t h_time).2.2.1
        h_hamiltonian h_transversality
    _ ≤ U (x.consumption t) :=
      hamiltonian_le_utility_of_nonpositive (mul_pos hprices.1 hprices.2)
        (h_investment_prices t h_time) h_positive_interest (h_green_identity t h_time) h_test

end MathlibExt.Economics.OneSidedUnsustainability
