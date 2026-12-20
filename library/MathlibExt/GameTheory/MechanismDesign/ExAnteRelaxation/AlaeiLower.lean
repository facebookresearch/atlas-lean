/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiProgram
import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The lower bound of Alaei et al.: `ρ` is the least valid constant

`alaeiRho_le_of_isTriangularAPBound`: every `c` with `IsTriangularAPBound c` satisfies `ρ ≤ c`.
With `isTriangularAPBound_alaeiRho` this makes `ρ = 1 + V(Q⁻¹(1))` the least valid factor for
program (P3) of Alaei, Hartline, Niazadeh, Pountourakis and Yuan (arXiv:1507.02615v1,
Theorem 1.1 and Lemma 4.1; numbering of that version). The finite instances approximate `ρ`.
Whether any finite instance attains it is not asserted here.

## The finite family

Write `V = R` and `θ = (1 - 2ζ)²`. For a top price `U`, a level price `u* > Q⁻¹(1)`, a mesh
`h = (U - u*)/m` and small `δ, ζ` (the conditions are collected in `GridParams`), the instance
`gridValue`, `gridCap` has

* a top bidder `Tri(1/δ - 1, δ)` (revenue `1 - δ`), and
* bidders `k < m` with values `u (k+1)` on the descending grid `u k = U - k h` and revenues
  `θ ρₖ`, where `ρₖ = exp (V (u (k+1)) - V (u k)) - 1` is the base increment `gridBase`.

The source imposes (P3.1) for prices `p ≥ 1`. `GridParams.feasible` states the cap
`triPriceRev ≤ 1` at every positive price, with the factors `1 - q̄` kept. For `0 < p < 1`,
revenue is at most `p`. It suffices to check the cap at the bidder
values. At a grid value `p = u (i+1)` the active grid increments telescope to `V p - V U ≤ V p`,
and the grid bidders contribute at most `(V p - V U)/p` by `log (1 + x) ≤ x` and
`θ/(1 - q̄) ≤ 1 - 2ζ ≤ 1 - ρₖ`; the top bidder contributes `log (1 + 1/p)`. At the top value
`p = 1/δ - 1 ≥ U` no grid bidder is active and only the top bidder contributes `log (1 + 1/p)`.
In both cases `log (1 + 1/p) + V p / p = log (p/(p - 1))`. Above the top value no bidder buys.

`GridParams.capacity` states only that the total capacity is at most `1`. Its proof bounds the
grid capacities by `(1 + ζ)² Q(u*)`, using `V a - V b ≤ b (Q a - Q b)` for each increment, and
then uses the standing condition `δ + (1 + ζ)² Q(u*) ≤ 1`. The objective is at least
`1 - δ + θ (V u* - V U)` (`GridParams.revenue`). For every `ε > 0`, `exists_gridParams_ge`
chooses finite parameters giving objective at least `ρ - ε`, and `exists_feasible_ge` turns them
into a feasible instance. This replaces the paper's `γ`-correction of Lemma 4.1 by the factor `θ`.

The instances are finite real vectors feasible for the algebraic program (P3); the direction
proved is a lower bound on its value. They are not auctions, and the triangular bidders they
describe have atoms, so they are not instances of the regular densities of `RevenueCurve`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set Finset
open AnonymousPricingConstant (R RDeriv hasDerivAt_R' strictAntiOn_R R_pos tendsto_R_atTop
  Q_sub_le_R_sub_le R_sub_le_of_ge)

/-! ### Analytic estimates -/

theorem alaeiV_sub_eq_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    R a - R b = ∫ v in a..b, -RDeriv v := by
  have hsub : ∀ x ∈ uIcc a b, 1 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  have hint : IntervalIntegrable RDeriv MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable fun x hx =>
      (continuousAt_alaeiDeriv (hsub x hx)).continuousWithinAt
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_R' (hsub x hx)) hint]
  ring

/-- **Increments of `V` against increments of `Q`.** For reals `1 < a ≤ b`,
`R a - R b ≤ b * (alaeiQ a - alaeiQ b)`: on `[a, b]`,
`-V'(v) = v · (-V'(v)/v) ≤ b · (-V'(v)/v)`. It is the upper half of
`AnonymousPricingConstant.Q_sub_le_R_sub_le`, with `alaeiQ = Q` on `(1, ∞)` (`alaeiQ_eq_Q`). -/
theorem alaeiV_sub_le_mul_alaeiQ_sub {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    R a - R b ≤ b * (alaeiQ a - alaeiQ b) := by
  rw [alaeiQ_eq_Q ha, alaeiQ_eq_Q (lt_of_lt_of_le ha hab)]
  exact (Q_sub_le_R_sub_le ha hab).2

/-- **A Lipschitz bound for `V`.** For reals `1 < a ≤ b`,
`R a - R b ≤ (b - a) * (2 / (a ^ 2 - 1))`, since
`-V'(v) ≤ 2 / (v² - 1) ≤ 2 / (a² - 1)` on `[a, b]`. It is
`AnonymousPricingConstant.R_sub_le_of_ge` at the lower endpoint `a`. -/
theorem alaeiV_sub_le_lip {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    R a - R b ≤ (b - a) * (2 / (a ^ 2 - 1)) := by
  rw [mul_comm]; exact R_sub_le_of_ge ha le_rfl hab

theorem exp_sub_one_le_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : exp x - 1 ≤ x + x ^ 2 := by
  have := abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have := le_abs_self (exp x - 1 - x)
  linarith

theorem mul_one_sub_le_log {x : ℝ} (hx : 0 ≤ x) : x * (1 - x) ≤ log (1 + x) := by
  have h := one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
  have : x * (1 - x) ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  linarith

/-! ### Feasibility from logarithmic constraints -/

/-- **(P3) at one price from its logarithmic form.** Let `v i ≥ 0` and `0 ≤ q i < 1` for every
bidder `i`, and let `p > 1`. If
`∑ᵢ log (1 + (if p ≤ v i then v i * q i / (p * (1 - q i)) else 0)) ≤ log (p / (p - 1))`, then
`triPriceRev v q p ≤ 1`. This is the constraint (P3.1) at one price `p > 1`, with the factors
`1 - q i` kept, in logarithmic form. The rearrangement requires `p > 1`. At `p = 1` the
totalized real expression `log (p/(p - 1))` equals zero; this lemma does not apply there.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3, p. 8, the rearranged form of (P3.1), which the source
states for `p ≥ 1`. -/
theorem triPriceRev_le_one_of_sum_log {κ : Type*} [Fintype κ] {v q : κ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {p : ℝ} (hp : 1 < p)
    (h : ∑ i, log (1 + (if p ≤ v i then v i * q i / (p * (1 - q i)) else 0)) ≤
      log (p / (p - 1))) :
    triPriceRev v q p ≤ 1 := by
  have hp0 : 0 < p := by linarith
  set a : κ → ℝ := fun i => if p ≤ v i then v i * q i / (p * (1 - q i)) else 0 with hadef
  have ha : ∀ i, 0 ≤ a i := fun i => by
    simp only [hadef]; split_ifs
    · exact div_nonneg (mul_nonneg (hv i) (hq i).1)
        (mul_nonneg hp0.le (sub_nonneg.2 (hq i).2.le))
    · exact le_rfl
  have hfac : ∀ i, 1 - triSale (v i) (q i) p = 1 / (1 + a i) := by
    intro i
    simp only [hadef, triSale]
    by_cases hi : v i < p
    · simp [hi, not_le.2 hi]
    · have hpi : p ≤ v i := not_lt.1 hi
      simp only [hi, hpi, ↓reduceIte]
      have hq1 : 0 < 1 - q i := sub_pos.2 (hq i).2
      have : 0 ≤ v i * q i := mul_nonneg (hv i) (hq i).1
      have hD : 0 < p * (1 - q i) + v i * q i := by positivity
      field_simp
      ring
  have hpos : ∀ i ∈ Finset.univ, 1 + a i ≠ 0 := fun i _ => by linarith [ha i]
  rw [← log_prod hpos] at h
  have hprod : ∏ i, (1 + a i) ≤ p / (p - 1) := by
    rwa [log_le_log_iff (Finset.prod_pos fun i _ => by linarith [ha i])
      (div_pos hp0 (by linarith))] at h
  have hP : 0 < ∏ i, (1 + a i) := Finset.prod_pos fun i _ => by linarith [ha i]
  set P := ∏ i, (1 + a i) with hPdef
  have h1 : (p - 1) * P ≤ p := by
    have := mul_le_mul_of_nonneg_left hprod (show 0 ≤ p - 1 by linarith)
    rwa [mul_div_cancel₀ _ (show p - 1 ≠ 0 by linarith)] at this
  unfold triPriceRev priceRev
  simp only [hfac]
  rw [Finset.prod_div_distrib, Finset.prod_const_one, ← hPdef]
  have h2 : p - 1 ≤ p / P := by rw [le_div_iff₀ hP]; linarith
  have e : p * (1 - 1 / P) = p - p / P := by field_simp
  rw [e]; linarith

/-! ### The grid instance -/

section Grid

variable (U us δ ζ : ℝ) (m : ℕ)

/-- **The grid.** For reals `U`, `us` and naturals `m`, `k`,
`gridPoint U us m k = U - k (U - us)/m`. Under `GridParams` (`us < U`, `m > 0`) the points
`u 0 = U > u 1 > ⋯ > u m = us` are evenly spaced by `(U - us)/m`. For `m = 0`, with division by
zero taken as zero, every point is `U`; `GridParams` excludes it. Here `us` is the level price
`u*`. -/
noncomputable def gridPoint (k : ℕ) : ℝ := U - k * ((U - us) / m)

/-- **The base increment of grid bidder `k`.** For reals `U`, `us` and naturals `m`, `k`,
`gridBase U us m k = exp (R (u (k+1)) - R (u k)) - 1`, with `u = gridPoint U us m`. It is a total
formula. Outside `GridParams` it can be negative: at `U = 2`, `us = 3`, `m = 1`, `k = 0` it
is `exp (R 3 - R 2) - 1 < 0`. Under `GridParams` and `k < m` the grid is descending,
`u (k+1) < u k`, and the increment lies in `[0, 2ζ]` (`GridParams.base_mem`). Grid bidder `k + 1`
has revenue `θ` times this base, `θ = (1 - 2ζ)²` (`GridParams.grid_rev`).

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, §3, p. 9, equations (8) and (P5.1): for values
`v̄₂ ≥ ⋯ ≥ v̄ₙ` in decreasing order, the canonical (unscaled) revenue is
`v̄ₖ q̄ₖ = exp (V(v̄ₖ) - V(v̄ₖ₋₁)) - 1` at successive indices. -/
noncomputable def gridBase (k : ℕ) : ℝ :=
  exp (R (gridPoint U us m (k + 1)) - R (gridPoint U us m k)) - 1

/-- **Values of the grid instance.** The `m + 1` values `gridValue U us δ m : Fin (m + 1) → ℝ`:
the top bidder `0` has value `1/δ - 1`, and bidder `k + 1` (for `k < m`) has the grid value
`u (k+1)`. The definition takes no `GridParams`; at `δ = 0`, with division by zero taken as zero,
the top value is `-1`, outside the nonnegative domain of the program. -/
noncomputable def gridValue : Fin (m + 1) → ℝ :=
  Fin.cons (1 / δ - 1) fun k : Fin m => gridPoint U us m (k.val + 1)

/-- **Capacities of the grid instance.** `gridCap U us δ ζ m : Fin (m + 1) → ℝ`: the top
bidder `0` has capacity `δ`, and bidder `k + 1` (for `k < m`) has `θ ρₖ / u (k+1)`, where
`θ = (1 - 2ζ)²` and `ρₖ = gridBase U us m k`. The definition takes no `GridParams`: with division
by zero taken as zero, a grid value `u (k+1) = 0` gives capacity `0` (at `U = 5`, `us = 0`,
`m = 1`, bidder `1`). Under `GridParams` the grid value is positive, so its product with its
capacity is `θ ρₖ` (`GridParams.grid_rev`). -/
noncomputable def gridCap : Fin (m + 1) → ℝ :=
  Fin.cons δ fun k : Fin m => (1 - 2 * ζ) ^ 2 * gridBase U us m k.val / gridPoint U us m (k.val + 1)

end Grid

section GridFacts

variable {U us δ ζ : ℝ} {m : ℕ}

/-- **Standing conditions on the grid parameters.** `GridParams U us δ ζ m` holds when
`1 < us < U`, `m > 0`, `0 < ζ ≤ 1/4`, the mesh `h = (U - us)/m` satisfies `h ≤ ζ` and
`h · 2/(us² - 1) ≤ ζ`, `0 < δ ≤ 1/(U + 1)`, and `δ + (1 + ζ)² alaeiQ us ≤ 1`. They make the grid
instance feasible for (P3) (`GridParams.feasible`, `GridParams.capacity`); `exists_feasible_ge`
chooses parameters satisfying them. -/
structure GridParams (U us δ ζ : ℝ) (m : ℕ) : Prop where
  one_lt_us : 1 < us
  us_lt_U : us < U
  m_pos : 0 < m
  ζ_pos : 0 < ζ
  ζ_le : ζ ≤ 1 / 4
  mesh_le : (U - us) / m ≤ ζ
  lip_le : (U - us) / m * (2 / (us ^ 2 - 1)) ≤ ζ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / (U + 1)
  cap_le : δ + (1 + ζ) ^ 2 * alaeiQ us ≤ 1

variable (H : GridParams U us δ ζ m)
include H

theorem GridParams.h_pos : 0 < (U - us) / m :=
  div_pos (by linarith [H.us_lt_U]) (by exact_mod_cast H.m_pos)

theorem GridParams.point_ge {k : ℕ} (hk : k ≤ m) : us ≤ gridPoint U us m k := by
  unfold gridPoint
  have hm : (0 : ℝ) < m := by exact_mod_cast H.m_pos
  have : (k : ℝ) * ((U - us) / m) ≤ U - us := by
    rw [mul_div_assoc', div_le_iff₀ hm]
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    nlinarith [H.us_lt_U]
  linarith

theorem GridParams.point_le (k : ℕ) : gridPoint U us m k ≤ U := by
  unfold gridPoint
  have := H.h_pos
  have : 0 ≤ (k : ℝ) * ((U - us) / m) := by positivity
  linarith

omit H in
theorem GridParams.point_succ (k : ℕ) :
    gridPoint U us m (k + 1) = gridPoint U us m k - (U - us) / m := by
  unfold gridPoint; push_cast; ring

/-- **The grid order.** Under `GridParams`, for naturals `j`, `k`,
`gridPoint U us m j ≤ gridPoint U us m k ↔ k ≤ j`: the grid is decreasing in the index. Despite
the name, both sides are weak orders. -/
theorem GridParams.point_lt_iff {j k : ℕ} :
    gridPoint U us m j ≤ gridPoint U us m k ↔ k ≤ j := by
  unfold gridPoint
  have h := H.h_pos
  constructor
  · intro hle
    by_contra hkj
    push Not at hkj
    have : (j : ℝ) < k := by exact_mod_cast hkj
    nlinarith
  · intro hkj
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    nlinarith

omit H in
theorem GridParams.point_zero : gridPoint U us m 0 = U := by simp [gridPoint]

theorem GridParams.point_m : gridPoint U us m m = us := by
  unfold gridPoint
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast H.m_pos.ne'
  field_simp; ring

theorem GridParams.one_lt_point {k : ℕ} (hk : k ≤ m) : 1 < gridPoint U us m k :=
  lt_of_lt_of_le H.one_lt_us (H.point_ge hk)

/-- **Level increments of the grid.** Under `GridParams`, for `k < m`, the level increment
`ΔSₖ = R (u (k+1)) - R (u k)` lies in `[0, ζ]`. -/
theorem GridParams.incr_mem {k : ℕ} (hk : k < m) :
    0 ≤ R (gridPoint U us m (k + 1)) - R (gridPoint U us m k) ∧
      R (gridPoint U us m (k + 1)) - R (gridPoint U us m k) ≤ ζ := by
  have h1 := H.one_lt_point (show k + 1 ≤ m by omega)
  have hle : gridPoint U us m (k + 1) ≤ gridPoint U us m k := by
    rw [GridParams.point_succ]; linarith [H.h_pos]
  refine ⟨sub_nonneg.2 (strictAntiOn_R.antitoneOn h1 (lt_of_lt_of_le h1 hle) hle), ?_⟩
  refine (alaeiV_sub_le_lip h1 hle).trans ?_
  have hdiff : gridPoint U us m k - gridPoint U us m (k + 1) = (U - us) / m := by
    rw [GridParams.point_succ]; ring
  rw [hdiff]
  refine le_trans ?_ H.lip_le
  refine mul_le_mul_of_nonneg_left ?_ H.h_pos.le
  rw [div_le_div_iff_of_pos_left two_pos (sq_sub_one_pos h1) (sq_sub_one_pos H.one_lt_us)]
  nlinarith [H.point_ge (show k + 1 ≤ m by omega), H.one_lt_us]

theorem GridParams.base_mem {k : ℕ} (hk : k < m) :
    0 ≤ gridBase U us m k ∧ gridBase U us m k ≤ 2 * ζ := by
  obtain ⟨h0, h1⟩ := H.incr_mem hk
  unfold gridBase
  refine ⟨by linarith [add_one_le_exp (R (gridPoint U us m (k + 1)) -
    R (gridPoint U us m k))], ?_⟩
  have := exp_sub_one_le_add_sq h0 (by linarith [H.ζ_le])
  nlinarith [H.ζ_le, H.ζ_pos]

omit H in
theorem GridParams.log_base {k : ℕ} :
    log (1 + gridBase U us m k) =
      R (gridPoint U us m (k + 1)) - R (gridPoint U us m k) := by
  unfold gridBase; rw [add_sub_cancel, log_exp]

theorem GridParams.top_ge_U : U ≤ 1 / δ - 1 := by
  have := H.δ_le
  have hU : 0 < U + 1 := by linarith [H.us_lt_U, H.one_lt_us]
  rw [le_div_iff₀ hU] at this
  rw [le_sub_iff_add_le, le_div_iff₀ H.δ_pos]
  linarith

theorem GridParams.cap_mem (i : Fin (m + 1)) : gridCap U us δ ζ m i ∈ Ico (0 : ℝ) 1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [gridCap, Fin.cons_zero]
    have : δ < 1 := by
      have h := H.δ_le
      have : 1 / (U + 1) < 1 := by
        rw [div_lt_one (by linarith [H.us_lt_U, H.one_lt_us])]; linarith [H.us_lt_U, H.one_lt_us]
      linarith
    exact ⟨H.δ_pos.le, this⟩
  · simp only [gridCap, Fin.cons_succ]
    obtain ⟨hb0, hb1⟩ := H.base_mem k.isLt
    have hu := H.one_lt_point (show k.val + 1 ≤ m by omega)
    have hθ : (1 - 2 * ζ) ^ 2 ≤ 1 := by nlinarith [H.ζ_pos, H.ζ_le]
    refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hb0) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    nlinarith [H.ζ_le, sq_nonneg (1 - 2 * ζ)]

theorem GridParams.value_nonneg (i : Fin (m + 1)) : 0 ≤ gridValue U us δ m i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [gridValue, Fin.cons_zero]; linarith [H.top_ge_U, H.us_lt_U, H.one_lt_us]
  · simp only [gridValue, Fin.cons_succ]
    linarith [H.one_lt_point (show k.val + 1 ≤ m by omega)]

/-- **Revenue of the top bidder.** Under `GridParams` (which gives `δ > 0`),
`(1/δ - 1) · δ = 1 - δ`: the revenue `v̄ q̄` of the top bidder is `1 - δ`. -/
theorem GridParams.top_rev : (1 / δ - 1) * δ = 1 - δ := by
  field_simp [H.δ_pos.ne']

/-- **Revenue of a grid bidder.** Under `GridParams`, for `k < m`, grid bidder `k + 1` has revenue
`u (k+1) · (θ ρₖ / u (k+1)) = θ ρₖ`, with `θ = (1 - 2ζ)²` and `ρₖ = gridBase U us m k`. -/
theorem GridParams.grid_rev (k : Fin m) :
    gridPoint U us m (k.val + 1) * ((1 - 2 * ζ) ^ 2 * gridBase U us m k.val /
      gridPoint U us m (k.val + 1)) = (1 - 2 * ζ) ^ 2 * gridBase U us m k.val := by
  have hu := H.one_lt_point (show k.val + 1 ≤ m by omega)
  field_simp [show gridPoint U us m (k.val + 1) ≠ 0 by linarith]

/-- **One grid term of the price constraint.** Under `GridParams`, let `k < m` and `p > 1`.
Write `θ = (1 - 2ζ)²`, `ρₖ = gridBase U us m k`, and `w = u (k+1)` and `q = θ ρₖ / w` for the value
and capacity of grid bidder `k + 1`. Then `log (1 + (if p ≤ w then w q / (p (1 - q)) else 0))` is
at most `(R w - R (u k)) / p` if `p ≤ w`, and at most `0` otherwise. -/
theorem GridParams.grid_term_le (k : Fin m) {p : ℝ} (hp : 1 < p) :
    log (1 + (if p ≤ gridPoint U us m (k.val + 1) then
      gridPoint U us m (k.val + 1) * ((1 - 2 * ζ) ^ 2 * gridBase U us m k.val /
        gridPoint U us m (k.val + 1)) / (p * (1 - (1 - 2 * ζ) ^ 2 * gridBase U us m k.val /
          gridPoint U us m (k.val + 1))) else 0)) ≤
      if p ≤ gridPoint U us m (k.val + 1) then
        (R (gridPoint U us m (k.val + 1)) - R (gridPoint U us m k.val)) / p else 0 := by
  split_ifs with hact
  · rw [H.grid_rev k]
    set ρk := gridBase U us m k.val
    set u := gridPoint U us m (k.val + 1)
    obtain ⟨hb0, hb1⟩ := H.base_mem k.isLt
    have hu : 1 < u := H.one_lt_point (show k.val + 1 ≤ m by omega)
    have hp0 : 0 < p := by linarith
    have hζ := H.ζ_le
    have hζ0 := H.ζ_pos
    set θ := (1 - 2 * ζ) ^ 2
    have hθ0 : 0 ≤ θ := sq_nonneg _
    have hθ1 : θ ≤ 1 - 2 * ζ := by
      simp only [θ]; nlinarith
    have hq : θ * ρk / u ≤ 2 * ζ := by
      rw [div_le_iff₀ (by linarith)]
      have : θ * ρk ≤ 1 * ρk := mul_le_mul_of_nonneg_right (by nlinarith) hb0
      nlinarith
    have hq1 : 0 < 1 - θ * ρk / u := by linarith
    -- `log (1 + x) ≤ x`
    have hx0 : 0 ≤ θ * ρk / (p * (1 - θ * ρk / u)) := by positivity
    refine (log_le_sub_one_of_pos (by linarith)).trans ?_
    rw [add_sub_cancel_left]
    -- `θ / (1 - q̄) ≤ 1 - 2ζ ≤ 1 - ρk`
    have hθq : θ ≤ (1 - 2 * ζ) * (1 - θ * ρk / u) := by
      have : (1 - 2 * ζ) * (1 - 2 * ζ) ≤ (1 - 2 * ζ) * (1 - θ * ρk / u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      simp only [θ, sq] at this ⊢; linarith
    have hlog := mul_one_sub_le_log hb0
    rw [GridParams.log_base] at hlog
    rw [div_le_div_iff₀ (by positivity) hp0]
    have key : θ * ρk ≤ ρk * (1 - ρk) * (1 - θ * ρk / u) := by
      have h1 : θ * ρk ≤ (1 - 2 * ζ) * (1 - θ * ρk / u) * ρk := by nlinarith
      have h2 : (1 - 2 * ζ) ≤ 1 - ρk := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hq1.le hb0)]
    nlinarith [mul_le_mul_of_nonneg_right hlog (mul_nonneg hp0.le hq1.le)]
  · simp

theorem GridParams.point_succ_lt_U (j : ℕ) : gridPoint U us m (j + 1) < U := by
  rw [GridParams.point_succ]; linarith [H.point_le j, H.h_pos]

/-- **The active grid levels telescope.** Under `GridParams`, let `p > 1` be either at least `U`
or one of the grid values `u (i+1)` with `i < m`. Then
`∑_{j < m} (if p ≤ u (j+1) then R (u (j+1)) - R (u j) else 0) ≤ R p`. -/
theorem GridParams.grid_levels_le {p : ℝ} (hp : 1 < p)
    (hcase : U ≤ p ∨ ∃ i, i < m ∧ p = gridPoint U us m (i + 1)) :
    ∑ j : Fin m, (if p ≤ gridPoint U us m (j.val + 1) then
      R (gridPoint U us m (j.val + 1)) - R (gridPoint U us m j.val) else 0) ≤
        R p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if p ≤ gridPoint U us m (j + 1) then
    R (gridPoint U us m (j + 1)) - R (gridPoint U us m j) else 0) m]
  rcases hcase with hpU | ⟨i, him, rfl⟩
  · have : ∀ j ∈ range m, (if p ≤ gridPoint U us m (j + 1) then
        R (gridPoint U us m (j + 1)) - R (gridPoint U us m j) else 0) = 0 :=
      fun j _ => by simp only [not_le.2 (lt_of_lt_of_le (H.point_succ_lt_U j) hpU), ↓reduceIte]
    rw [sum_congr rfl this, sum_const_zero]
    exact (R_pos hp).le
  · have hfilter : (range m).filter
        (fun j => gridPoint U us m (i + 1) ≤ gridPoint U us m (j + 1)) = range (i + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, H.point_lt_iff]
      omega
    rw [← sum_filter, hfilter,
      sum_range_sub (fun j => R (gridPoint U us m j)), GridParams.point_zero]
    linarith [R_pos (show 1 < U from lt_trans H.one_lt_us H.us_lt_U)]

/-- **Feasibility of the grid instance for (P3).** Under `GridParams`, for every price `p > 0`,
`triPriceRev (gridValue U us δ m) (gridCap U us δ ζ m) p ≤ 1`. The source imposes (P3.1) for
`p ≥ 1`; here the cap is stated for all `p > 0`, since a price `0 < p < 1` earns at most `p`. The
proof checks the bidder values only (`triPriceRev_le_of_le_at_values`), with the factors `1 - q̄`
kept.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, pp. 6–8, (P2.1) and (P3.1) for `p ≥ 1`, and p. 6,
`PriceRev(I, p) < 1` for `p ∈ [0, 1)`. -/
theorem GridParams.feasible : ∀ p, 0 < p →
    triPriceRev (gridValue U us δ m) (gridCap U us δ ζ m) p ≤ 1 := by
  have hv := H.value_nonneg
  have hq : ∀ i, gridCap U us δ ζ m i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨(H.cap_mem i).1, (H.cap_mem i).2.le⟩
  have hU1 : 1 < U := lt_trans H.one_lt_us H.us_lt_U
  have htop := H.top_ge_U
  intro p hp
  refine triPriceRev_le_of_le_at_values hv hq zero_le_one (fun k => ?_) hp
  -- the price is the top value or a grid value
  have hcase : gridValue U us δ m k = 1 / δ - 1 ∨
      ∃ i, i < m ∧ gridValue U us δ m k = gridPoint U us m (i + 1) := by
    refine Fin.cases ?_ (fun i => ?_) k
    · left; simp [gridValue]
    · right; exact ⟨i.val, i.isLt, by simp [gridValue]⟩
  set p' := gridValue U us δ m k with hp'
  have hp1 : 1 < p' := by
    rcases hcase with h | ⟨i, hi, h⟩
    · rw [h]; linarith
    · rw [h]; exact H.one_lt_point (by omega)
  have hp'top : p' ≤ 1 / δ - 1 := by
    rcases hcase with h | ⟨i, hi, h⟩
    · rw [h]
    · rw [h]; linarith [H.point_le (i + 1)]
  have hgrid : U ≤ p' ∨ ∃ i, i < m ∧ p' = gridPoint U us m (i + 1) := by
    rcases hcase with h | h
    · left; rw [h]; exact htop
    · exact Or.inr h
  have hp0 : 0 < p' := by linarith
  refine triPriceRev_le_one_of_sum_log hv (H.cap_mem) hp1 ?_
  rw [Fin.sum_univ_succ]
  -- the top bidder contributes `log (1 + 1/p)`
  have htopterm : log (1 + (if p' ≤ gridValue U us δ m 0 then gridValue U us δ m 0 *
      gridCap U us δ ζ m 0 / (p' * (1 - gridCap U us δ ζ m 0)) else 0)) = log (1 + 1 / p') := by
    simp only [gridValue, gridCap, Fin.cons_zero, hp'top, ↓reduceIte]
    rw [H.top_rev]
    have : 1 - δ ≠ 0 := by
      have := (H.cap_mem 0).2
      simp only [gridCap, Fin.cons_zero] at this; linarith
    congr 2
    field_simp
  rw [htopterm]
  -- the grid bidders
  have hgridterm : ∑ j : Fin m, log (1 + (if p' ≤ gridValue U us δ m j.succ then
      gridValue U us δ m j.succ * gridCap U us δ ζ m j.succ /
        (p' * (1 - gridCap U us δ ζ m j.succ)) else 0)) ≤
      (∑ j : Fin m, (if p' ≤ gridPoint U us m (j.val + 1) then
        R (gridPoint U us m (j.val + 1)) - R (gridPoint U us m j.val) else 0)) / p' := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [gridValue, gridCap, Fin.cons_succ]
    refine (H.grid_term_le j hp1).trans (le_of_eq ?_)
    split_ifs <;> simp
  have hlev := H.grid_levels_le hp1 hgrid
  have hVp : R p' / p' = log (p' ^ 2 / (p' ^ 2 - 1)) := by
    rw [R]; field_simp
  have h1 := div_le_div_of_nonneg_right hlev hp0.le
  rw [hVp, ← log_div_sub_log_one_add hp1] at h1
  linarith

/-- **Capacity of the grid instance.** Under `GridParams`, `∑ᵢ gridCap U us δ ζ m i ≤ 1`, the sum
over all `m + 1` bidders. The proof bounds the grid part by `(1 + ζ)² Q(us)` and then uses the
standing condition `δ + (1 + ζ)² Q(us) ≤ 1`. -/
theorem GridParams.capacity : ∑ i, gridCap U us δ ζ m i ≤ 1 := by
  rw [Fin.sum_univ_succ]
  simp only [gridCap, Fin.cons_zero, Fin.cons_succ]
  have hζ := H.ζ_le
  have hζ0 := H.ζ_pos
  have hterm : ∀ j : Fin m, (1 - 2 * ζ) ^ 2 * gridBase U us m j.val /
      gridPoint U us m (j.val + 1) ≤
        (1 + ζ) ^ 2 *
          (alaeiQ (gridPoint U us m (j.val + 1)) - alaeiQ (gridPoint U us m j.val)) := by
    intro j
    obtain ⟨hd0, hd1⟩ := H.incr_mem j.isLt
    obtain ⟨hb0, _⟩ := H.base_mem j.isLt
    set a := gridPoint U us m (j.val + 1)
    set b := gridPoint U us m j.val
    have ha : 1 < a := H.one_lt_point (by omega)
    have hab : b = a + (U - us) / m := by
      simp only [a, b]; rw [GridParams.point_succ]; ring
    have hle : a ≤ b := by rw [hab]; linarith [H.h_pos]
    have hθ : (1 - 2 * ζ) ^ 2 ≤ 1 := by nlinarith
    -- `ρ ≤ (1 + ζ) ΔS`
    have hρ : gridBase U us m j.val ≤ (1 + ζ) * (R a - R b) := by
      have := exp_sub_one_le_add_sq hd0 (by linarith)
      unfold gridBase
      nlinarith
    -- `ΔS ≤ b ΔQ`
    have hS := alaeiV_sub_le_mul_alaeiQ_sub ha hle
    have hQ0 : 0 ≤ alaeiQ a - alaeiQ b := by
      rw [alaeiQ_sub ha hle]
      exact intervalIntegral.integral_nonneg hle fun x hx =>
        (div_pos (neg_pos.2 (alaeiDeriv_neg (lt_of_lt_of_le ha hx.1)))
          (by linarith [lt_of_lt_of_le ha hx.1])).le
    -- `b / a ≤ 1 + ζ`
    have hba : b ≤ (1 + ζ) * a := by rw [hab]; nlinarith [H.mesh_le, H.h_pos]
    rw [div_le_iff₀ (by linarith)]
    calc (1 - 2 * ζ) ^ 2 * gridBase U us m j.val ≤ 1 * gridBase U us m j.val :=
          mul_le_mul_of_nonneg_right hθ hb0
      _ ≤ (1 + ζ) * (b * (alaeiQ a - alaeiQ b)) := by nlinarith
      _ ≤ (1 + ζ) * ((1 + ζ) * a * (alaeiQ a - alaeiQ b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul_of_nonneg_right hba hQ0
      _ = (1 + ζ) ^ 2 * (alaeiQ a - alaeiQ b) * a := by ring
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
    alaeiQ (gridPoint U us m (j + 1)) - alaeiQ (gridPoint U us m j)) m,
    sum_range_sub (fun j => alaeiQ (gridPoint U us m j)), GridParams.point_zero, H.point_m] at hsum
  have hQU : 0 < alaeiQ U := alaeiQ_pos (lt_trans H.one_lt_us H.us_lt_U)
  have := H.cap_le
  nlinarith [sq_nonneg (1 + ζ)]

/-- **Ex ante revenue of the grid instance.** Under `GridParams`,
`1 - δ + (1 - 2ζ)² (R us - R U) ≤ ∑ᵢ gridValue U us δ m i * gridCap U us δ ζ m i`.
The right side is the objective `∑ v̄ q̄` of (P3), the ex ante revenue (6) of the triangular
instance. -/
theorem GridParams.revenue :
    1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) ≤
      ∑ i, gridValue U us δ m i * gridCap U us δ ζ m i := by
  rw [Fin.sum_univ_succ]
  simp only [gridValue, gridCap, Fin.cons_zero, Fin.cons_succ]
  rw [H.top_rev]
  have hrev : ∀ j : Fin m, (1 - 2 * ζ) ^ 2 * (R (gridPoint U us m (j.val + 1)) -
      R (gridPoint U us m j.val)) ≤ gridPoint U us m (j.val + 1) *
        ((1 - 2 * ζ) ^ 2 * gridBase U us m j.val / gridPoint U us m (j.val + 1)) := by
    intro j
    rw [H.grid_rev j]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← GridParams.log_base]
    have := log_le_sub_one_of_pos (show 0 < 1 + gridBase U us m j.val by
      linarith [(H.base_mem j.isLt).1])
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrev j
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
    R (gridPoint U us m (j + 1)) - R (gridPoint U us m j)) m,
    sum_range_sub (fun j => R (gridPoint U us m j)), GridParams.point_zero, H.point_m] at hsum
  linarith

end GridFacts

/-! ### Choosing the parameters -/

/-- For every `ε > 0`, there are parameters `U, us, δ, ζ` and a finite grid size `m`
satisfying `GridParams` for which `ρ - ε ≤ 1 - δ + (1 - 2 ζ)² (R(us) - R(U))`. This is a
lower estimate for the explicitly constructed objective. -/
theorem exists_gridParams_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (U us δ ζ : ℝ) (m : ℕ), GridParams U us δ ζ m ∧
      alaeiRho - ε ≤ 1 - δ + (1 - 2 * ζ) ^ 2 * (R us - R U) := by
  set ps := alaeiThreshold
  have hps := one_lt_alaeiThreshold
  have hcont : ContinuousAt R ps := (hasDerivAt_R' hps).continuousAt
  obtain ⟨η, hη, hηV⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set us := ps + η / 2
  have hus : 1 < us := by simp only [us]; linarith
  have hVus : R ps - ε / 4 ≤ R us := by
    have := hηV (x := us) (by
      simp only [us, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
    rw [Real.dist_eq] at this
    linarith [neg_abs_le (R us - R ps)]
  set κ := 1 - alaeiQ us
  have hκ : 0 < κ := by
    have := strictAntiOn_alaeiQ hps hus (show ps < us by simp only [us]; linarith)
    rw [alaeiQ_alaeiThreshold] at this
    simp only [κ]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (tendsto_R_atTop.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  set U := max (us + 1) N
  have hU : us < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hVU : R U ≤ ε / 4 := (hN U (le_max_right _ _)).le
  set B := us / (us ^ 2 - 1)
  have hB : R us ≤ B := alaeiV_le hus
  have hB0 : 0 < B := div_pos (by linarith) (sq_sub_one_pos hus)
  set ζ := min (min (κ / 9) (ε / (16 * (B + 1)))) (1 / 4)
  have hζ0 : 0 < ζ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hζκ : ζ ≤ κ / 9 := (min_le_left _ _).trans (min_le_left _ _)
  have hζε : ζ ≤ ε / (16 * (B + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hζ4 : ζ ≤ 1 / 4 := min_le_right _ _
  set C := 2 / (us ^ 2 - 1)
  have hC : 0 < C := div_pos two_pos (sq_sub_one_pos hus)
  obtain ⟨m, hm⟩ := exists_nat_gt ((U - us) * (1 + C) / ζ)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (div_pos (mul_pos (by linarith) (by linarith)) hζ0) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmesh : (U - us) / m * (1 + C) ≤ ζ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    rw [div_lt_iff₀ hζ0] at hm
    linarith
  set δ := min (min (κ / 3) (ε / 4)) (1 / (U + 1))
  have hU1 : 0 < U + 1 := by linarith
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδκ : δ ≤ κ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hh0 : 0 < (U - us) / m := div_pos (by linarith) hmR
  have H : GridParams U us δ ζ m := by
    refine ⟨hus, hU, hm0, hζ0, hζ4, ?_, ?_, hδ0, min_le_right _ _, ?_⟩
    · nlinarith
    · nlinarith
    · have hQ : alaeiQ us = 1 - κ := by simp only [κ]; ring
      rw [hQ]
      have hκ1 : κ ≤ 1 := by simp only [κ]; linarith [alaeiQ_pos hus]
      have : (1 + ζ) ^ 2 ≤ 1 + κ / 3 := by nlinarith
      nlinarith
  refine ⟨U, us, δ, ζ, m, H, ?_⟩
  have hX0 : 0 ≤ R us - R U :=
    sub_nonneg.2 (strictAntiOn_R.antitoneOn hus (lt_trans hus hU) hU.le)
  have hθ : 1 - 4 * ζ ≤ (1 - 2 * ζ) ^ 2 := by nlinarith
  have hζB : 4 * ζ * B ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hζε
    nlinarith
  have hXB : R us - R U ≤ B := by linarith [(R_pos (lt_trans hus hU)).le]
  unfold alaeiRho
  nlinarith [mul_le_mul_of_nonneg_right hθ hX0, mul_le_mul_of_nonneg_left hXB hζ0.le]

/-- **The finite limiting family (Lemma 4.1).** For every real `ε > 0` there are `n` and
`v q : Fin n → ℝ` with `v i ≥ 0`, `q i ≥ 0`, `∑ q i ≤ 1`, `triPriceRev v q p ≤ 1` at every
positive price `p`, and `alaeiRho - ε ≤ ∑ v i * q i`. Each instance is finite; no bidder of
infinite value is used. Attainment of `alaeiRho` is not asserted. The source imposes (P3.1) for
`p ≥ 1`; the cap here holds at every positive price, since a price `p < 1` earns at most `p`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Lemma 4.1, pp. 12–14. The source corrects its
construction by factors `γᵢ,ₖ` ((14), p. 13); here the capacities carry the factor `(1 - 2ζ)²`
instead (`gridCap`). -/
theorem exists_feasible_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (v q : Fin n → ℝ), (∀ i, 0 ≤ v i) ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i ≤ 1 ∧
      (∀ p, 0 < p → triPriceRev v q p ≤ 1) ∧ alaeiRho - ε ≤ ∑ i, v i * q i := by
  obtain ⟨U, us, δ, ζ, m, H, hρ⟩ := exists_gridParams_ge hε
  exact ⟨m + 1, gridValue U us δ m, gridCap U us δ ζ m, H.value_nonneg,
    fun i => (H.cap_mem i).1, H.capacity, H.feasible, hρ.trans H.revenue⟩

/-- **Theorem 1.1, lower bound, for program (P3).** Every real `c` with `IsTriangularAPBound c`
satisfies `alaeiRho ≤ c`.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2, lower bound) and Lemma 4.1
(pp. 12–14). -/
theorem alaeiRho_le_of_isTriangularAPBound {c : ℝ} (hc : IsTriangularAPBound c) :
    alaeiRho ≤ c := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, v, q, hv, hq0, hcap, hrev, hge⟩ := exists_feasible_ge (half_pos hε)
  have := hc n v q hv hq0 hcap 1 hrev
  linarith

/-- **Theorem 1.1 for program (P3).** `alaeiRho = 1 + V(Q⁻¹(1))` is the least real `c` with
`IsTriangularAPBound c`: it has the property (`isTriangularAPBound_alaeiRho`) and is at most every
`c` that has it (`alaeiRho_le_of_isTriangularAPBound`). This is a leastness statement about
factors, not an assertion about attaining the bound with a finite instance.

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs.
anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2), for program (P3) (p. 7). -/
theorem isLeast_alaeiRho : IsLeast {c | IsTriangularAPBound c} alaeiRho :=
  ⟨isTriangularAPBound_alaeiRho, fun _ hc => alaeiRho_le_of_isTriangularAPBound hc⟩

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
