/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rate and effort control in an age-structured fishery

With direct removals the state is affine in the controls. With proportional removals the stock
multiplies effort, and mortality may depend on the integral of the entire age profile. For both
models the pointwise Hamiltonian is affine in the control. The results below characterize its
maximizers, including the indifference at zero stock for effort but not necessarily for rate.
They do not infer pointwise maximization from global optimality without a multiplier theorem.

## Reference

J. Yu, L. S. Wang and Y. Liang, *Age-Structured Harvesting Models: A Structural Comparison of
Rate-Control and Effort-Control Optimality Systems*, doi:10.1155/ijmm/6212516.
Equation numbers below are those of <https://arxiv.org/abs/2603.09767v3>.
-/

@[expose] public section

noncomputable section

namespace AgeStructuredHarvesting

open MeasureTheory Set

/-- On the infinite time horizon and finite positive age interval `(0,A)`, the cylinder
`Q = (0,∞) × (0,A)` carries two-dimensional Lebesgue measure. No endpoint values enter its
integrals. The same set expression is empty for `A ≤ 0`.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §3.2, equations (2)–(8). -/
def cylinder (A : ℝ) : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 A

/-- The characteristic representative of the rate-controlled state. At time `t ≥ 0` and age
`a ≥ 0`, follow the line `(t+s-a,s)` back to age `b = max 0 (a-t)`. Its starting density is
`p(t-a)` if `a ≤ t`, otherwise `x₀(a-t)`. Discount this by survival from `b` to `a` and subtract
all removals `u(t+s-a,s)` weighted by survival from `s` to `a`. At the corner this chooses the
boundary datum. The formula represents the mild solution almost everywhere for bounded measurable
mortality and controls and integrable initial density. Interval integrals are oriented and total.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (18)–(20), §3.4;
characteristic form derived here. -/
def rateState (μ : ℝ × ℝ → ℝ) (x₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  let (t, a) := z
  let b := max 0 (a - t)
  let survival := fun s => Real.exp (-(∫ q in s..a, μ (t + (q - a), q)))
  (if a ≤ t then p (t - a) else x₀ (a - t)) * survival b -
    ∫ s in b..a, survival s * u (t + (s - a), s)

/-- The infinite-horizon discounted payoff for direct harvesting: integrate age-specific
revenue `∫₀ᴬ c(t,a) u(t,a) da` minus recruitment cost `k(t)p(t)`, with weight `exp(-rt)`
for `t > 0`. Its economic domain has `A,r > 0` and bounded nonnegative values, costs and
controls. These are not needed to form the expression; a nonintegrable integral is zero in Lean.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Problem 4.1, (17). -/
def ratePayoff (A r : ℝ) (c : ℝ × ℝ → ℝ) (k : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ((∫ a in (0 : ℝ)..A, c (t, a) * u (t, a)) - k t * p t)

/-- For terminal age `A`, discount `r`, mortality `μ` and state-constraint density `η`, the
backward characteristic price at `(t,a)` is `∫ₐᴬ exp(-∫ₐˢ (r+μ(t+q-a,q))dq) η(t+s-a,s)ds`.
This uses the zero terminal-age condition, not a terminal-time condition. Its model domain is
`t ≥ 0`, `0 ≤ a ≤ A`; the formula uses total oriented interval integrals for all real arguments.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.8, (26)–(27) and (46);
nonstationary integrating-factor formula derived here. -/
def ratePrice (A r : ℝ) (μ η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ s in z.2..A, Real.exp (-(∫ q in z.2..s, r + μ (z.1 + (q - z.2), q))) *
    η (z.1 + (s - z.2), s)

/-- The backward price at terminal age `A` is zero for every time, discount, mortality and
multiplier, since the characteristic ends immediately.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (27). -/
theorem ratePrice_terminal (A r t : ℝ) (μ η : ℝ × ℝ → ℝ) : ratePrice A r μ η (t, A) = 0 := by
  simp [ratePrice]

/-- When mortality and the multiplier depend only on age, the backward characteristic price
at any `(t,a)` is `∫ₐᴬ exp(-∫ₐˢ (r+μ(q))dq) η(s)ds`, independent of time. The model uses
`0 ≤ a ≤ A`; the identity itself holds for oriented integrals without sign restrictions.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Proposition 6.5, (46). -/
theorem ratePrice_stationary (A r t a : ℝ) (μ η : ℝ → ℝ) :
    ratePrice A r (fun z => μ z.2) (fun z => η z.2) (t, a) =
      ∫ s in a..A, Real.exp (-(∫ q in a..s, r + μ q)) * η s := rfl

/-- For autonomous mortality and harvesting, constant inflow `p` and `a ≤ t`, the formula is
`p exp(-∫₀ᵃ μ)` minus the integral
of past removals `u(s)` times `exp(-∫ₛᵃ μ)`. This does not require stationary initial data.

Hypothesis: `a ≤ t`, so for nonnegative ages the characteristic starts at the inflow boundary.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Proposition 6.3, (43);
identity after arrival of the boundary characteristic derived here. -/
theorem rateState_of_boundary_reached {t a : ℝ} (hat : a ≤ t) (μ u x₀ : ℝ → ℝ) (p : ℝ) :
    rateState (fun z => μ z.2) x₀ (fun z => u z.2) (fun _ => p) (t, a) =
      p * Real.exp (-(∫ q in (0 : ℝ)..a, μ q)) -
        ∫ s in (0 : ℝ)..a, Real.exp (-(∫ q in s..a, μ q)) * u s := by
  simp [rateState, hat]

/-- Total stock of the age profile `x` at a given time is `E = ∫₀ᴬ x(s) ds` for maximal age
`A > 0`. The expression uses an oriented integral, zero on a nonintegrable profile.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (6). -/
def totalStock (A : ℝ) (x : ℝ → ℝ) : ℝ := ∫ s in (0 : ℝ)..A, x s

/-- The effort-controlled mild state satisfies, almost everywhere on the time-age cylinder, the
characteristic equation with no direct removal and with mortality `μ(∫₀ᴬ x(t,s)ds,a) + w(t,a)`.
The characteristic starts at the initial profile `x₀` or the boundary inflow `p`. This is an
implicit equation for `x`, not a claim of existence or uniqueness. Its demographic use assumes
positive maximal age, nonnegative admissible data and integrable sections.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (5)–(8), §3.4. -/
def IsEffortState (A : ℝ) (μ : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (p : ℝ → ℝ) (x : ℝ × ℝ → ℝ) : Prop :=
  x =ᵐ[volume.restrict (cylinder A)] rateState
    (fun z => μ (totalStock A (fun s => x (z.1, s))) z.2 + w z) x₀ (fun _ => 0) p

/-- With autonomous effort `w`, fixed aggregate stock `E`, constant inflow `p` and `a ≤ t`,
the effort-state characteristic equals `p exp(-∫₀ᵃ (μ(E,q)+w(q))dq)`. This is the profile at a
given stock, not a claim that `E` satisfies the stock consistency equation.

Hypothesis: `a ≤ t`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Proposition 6.4, (44). -/
theorem effortState_of_boundary_reached {t a : ℝ} (hat : a ≤ t) (μ : ℝ → ℝ → ℝ)
    (w x₀ : ℝ → ℝ) (p E : ℝ) :
    rateState (fun z => μ E z.2 + w z.2) x₀ (fun _ => 0) (fun _ => p) (t, a) =
      p * Real.exp (-(∫ q in (0 : ℝ)..a, μ E q + w q)) := by
  simpa using rateState_of_boundary_reached hat (fun q => μ E q + w q) (fun _ => 0) x₀ p

/-- At fixed real local values, the discounted rate Hamiltonian density augmented by the state
constraint is `exp(-rt)[cu - ℓ(μx+u) + ηx]`. Here `ℓ` is the current-value adjoint and `η`
the multiplier. Sign or feasibility restrictions are not needed for this algebraic expression.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (21), (24)–(25). -/
def rateHamiltonian (r t c ℓ μ x η u : ℝ) : ℝ :=
  Real.exp (-r * t) * (c * u - ℓ * (μ * x + u) + η * x)

/-- At fixed real local values, the discounted effort Hamiltonian density is
`exp(-rt)[cwx - ℓ(μ+w)x]`, with `μ` evaluated at the current aggregate stock and age. No
optimizer or smoothness is assumed in this scalar expression.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §5.1, following (34). -/
def effortHamiltonian (r t c ℓ μ x w : ℝ) : ℝ :=
  Real.exp (-r * t) * (c * w * x - ℓ * (μ + w) * x)

/-- For arbitrary real discount, time, value, adjoint, mortality, stock and efforts `w,v`,
changing effort from `w` to `v` changes the discounted Hamiltonian by exactly
`exp(-rt) x(c-ℓ)(v-w)`. Thus an empty age class has zero effort switching gradient even when
its harvest value differs from its shadow price.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (32), Remark 5.3. -/
theorem effortHamiltonian_change (r t c ℓ μ x w v : ℝ) :
    effortHamiltonian r t c ℓ μ x v - effortHamiltonian r t c ℓ μ x w =
      Real.exp (-r * t) * (x * (c - ℓ) * (v - w)) := by
  unfold effortHamiltonian
  ring

private theorem affine_max_iff {H : ℝ → ℝ} {M u g d : ℝ} (hu : u ∈ Icc 0 M) (hd : 0 < d)
    (hΔ : ∀ v, H v - H u = d * (g * (v - u))) :
    IsMaxOn H (Icc 0 M) u ↔ (g < 0 → u = 0) ∧ (0 < g → u = M) := by
  have hdiff (v : ℝ) : H v ≤ H u ↔ g * (v - u) ≤ 0 := by
    rw [← sub_nonpos, hΔ]
    exact ⟨fun h => le_of_not_gt fun hx => (not_lt_of_ge h) (mul_pos hd hx),
      fun h => mul_nonpos_of_nonneg_of_nonpos hd.le h⟩
  rw [isMaxOn_iff]
  constructor
  · intro h
    constructor
    · intro hg
      by_contra hne
      have hu' : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
      exact (not_lt_of_ge ((hdiff 0).mp (h 0 ⟨le_rfl, hu.1.trans hu.2⟩)))
        (mul_pos_of_neg_of_neg hg (sub_neg.mpr hu'))
    · intro hg
      by_contra hne
      exact (not_lt_of_ge ((hdiff M).mp (h M ⟨hu.1.trans hu.2, le_rfl⟩)))
        (mul_pos hg (sub_pos.mpr (lt_of_le_of_ne hu.2 hne)))
  · rintro ⟨hn, hp⟩ v hv
    apply (hdiff v).mpr
    rcases lt_trichotomy g 0 with hg | hg | hg
    · rw [hn hg]
      exact mul_nonpos_of_nonpos_of_nonneg hg.le (sub_nonneg.mpr hv.1)
    · simp [hg]
    · rw [hp hg]
      exact mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hv.2)

/-- Fix `u ∈ [0,M]` and any real time, discount, price, adjoint, mortality, stock and multiplier.
The rate Hamiltonian is maximal over the box at `u` exactly when `c < ℓ` forces `u = 0` and
`ℓ < c` forces `u = M`. When `c = ℓ`, all feasible rates maximize it, even at zero stock.
This is pointwise Hamiltonian maximization, not a sufficient condition for state feasibility.

Hypothesis: `0 ≤ u ≤ M`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.8(iii), (28), (30). -/
theorem rateHamiltonian_isMaxOn_iff {M u : ℝ} (hu : u ∈ Icc 0 M) (r t c ℓ μ x η : ℝ) :
    IsMaxOn (rateHamiltonian r t c ℓ μ x η) (Icc 0 M) u ↔
      (c < ℓ → u = 0) ∧ (ℓ < c → u = M) := by
  have h := affine_max_iff (H := rateHamiltonian r t c ℓ μ x η) (g := c - ℓ) hu
    (Real.exp_pos (-r * t)) (fun v => by unfold rateHamiltonian; ring)
  simpa only [sub_neg, sub_pos] using h

/-- Fix `p ∈ [0,M]` and real time, discount, age-zero adjoint `ℓ₀` and recruitment cost `k`.
The boundary term `exp(-rt)(ℓ₀p-kp)` is maximal at `p` exactly when `ℓ₀ < k` forces `p = 0`
and `k < ℓ₀` forces `p = M`. Equality leaves the entire box indifferent.

Hypothesis: `0 ≤ p ≤ M`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Theorem 4.8(iv), (25), (29)–(30). -/
theorem boundary_isMaxOn_iff {M p : ℝ} (hp : p ∈ Icc 0 M) (r t ℓ₀ k : ℝ) :
    IsMaxOn (fun q => Real.exp (-r * t) * (ℓ₀ * q - k * q)) (Icc 0 M) p ↔
      (ℓ₀ < k → p = 0) ∧ (k < ℓ₀ → p = M) := by
  have h := affine_max_iff (H := fun q => Real.exp (-r * t) * (ℓ₀ * q - k * q))
    (g := ℓ₀ - k) hp (Real.exp_pos (-r * t)) (fun v => by ring)
  simpa only [sub_neg, sub_pos] using h

/-- Fix `w ∈ [0,M]` and real local data. The effort Hamiltonian is maximal at `w` exactly
when negative `x(c-ℓ)` forces zero effort and positive `x(c-ℓ)` forces maximal effort. The
positive discount factor preserves the sign. In particular zero stock makes every effort
indifferent; positive stock recovers the sign of `c-ℓ`. No global effort optimizer is asserted.

Hypothesis: `0 ≤ w ≤ M`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Remark 5.3. -/
theorem effortHamiltonian_isMaxOn_iff {M w : ℝ} (hw : w ∈ Icc 0 M) (r t c ℓ μ x : ℝ) :
    IsMaxOn (effortHamiltonian r t c ℓ μ x) (Icc 0 M) w ↔
      (x * (c - ℓ) < 0 → w = 0) ∧ (0 < x * (c - ℓ) → w = M) :=
  affine_max_iff hw (Real.exp_pos (-r * t)) (effortHamiltonian_change r t c ℓ μ x w)

/-- Suppose the age profile `x` and direction `h` are integrable from zero to `A`, and at age `a`
mortality has stock derivative `m'` at `E=∫₀ᴬ x`. The derivative at zero of the mortality loss
for `x+εh` is `m' (∫₀ᴬ h) x(a) + μ(E,a) h(a)`. The first term depends on the change at every
age, not merely on `h(a)`. This is a directional derivative with the stock recomputed for each
perturbed profile, not a derivative with stock held constant.

Hypothesis: `x` is interval integrable between `0` and `A`.
Hypothesis: `h` is interval integrable between `0` and `A`.
Hypothesis: `E ↦ μ(E,a)` has derivative `m'` at `E = ∫₀ᴬ x`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §5.1, calculation preceding (33). -/
theorem hasDerivAt_effortMortality {A a m' : ℝ} {μ : ℝ → ℝ → ℝ} {x h : ℝ → ℝ}
    (hx : IntervalIntegrable x volume 0 A) (hh : IntervalIntegrable h volume 0 A)
    (hμ : HasDerivAt (fun E => μ E a) m' (totalStock A x)) :
    HasDerivAt (fun ε => μ (totalStock A (fun s => x s + ε * h s)) a * (x a + ε * h a))
      (m' * totalStock A h * x a + μ (totalStock A x) a * h a) 0 := by
  have hstock (ε : ℝ) : totalStock A (fun s => x s + ε * h s) =
      totalStock A x + ε * totalStock A h := by
    unfold totalStock
    rw [intervalIntegral.integral_add hx (hh.const_mul ε), intervalIntegral.integral_const_mul]
  have hline (b d : ℝ) : HasDerivAt (fun ε : ℝ => b + ε * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add b)
  have hμ' : HasDerivAt (fun E => μ E a) m' (totalStock A x + 0 * totalStock A h) := by
    simpa only [zero_mul, add_zero] using hμ
  simp_rw [hstock]
  simpa only [Function.comp_apply, zero_mul, add_zero] using
    ((hμ'.comp 0 (hline (totalStock A x) (totalStock A h))).fun_mul (hline (x a) (h a)))

/-- Along an age-profile variation `x+εh`, with aggregate stock recomputed before evaluating
mortality, the derivative at zero of the *signed* effort Hamiltonian at age `a` is
`exp(-rt)[(cw-(μ(E,a)+w)ℓ)h(a) - m' x(a)ℓ ∫₀ᴬ h]`, where `E=∫₀ᴬ x`. The minus sign follows
from the mortality loss in the Hamiltonian itself.

Hypothesis: `x` and `h` are interval integrable between `0` and `A`.
Hypothesis: mortality at age `a` has stock derivative `m'` at `E`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (32)–(34). -/
theorem hasDerivAt_effortHamiltonian_state {A a m' : ℝ} {μ : ℝ → ℝ → ℝ} {x h : ℝ → ℝ}
    (r t c ℓ w : ℝ) (hx : IntervalIntegrable x volume 0 A) (hh : IntervalIntegrable h volume 0 A)
    (hμ : HasDerivAt (fun E => μ E a) m' (totalStock A x)) :
    HasDerivAt (fun ε => effortHamiltonian r t c ℓ (μ (totalStock A (fun s => x s + ε * h s)) a)
        (x a + ε * h a) w)
      (Real.exp (-r * t) * ((c * w - (μ (totalStock A x) a + w) * ℓ) * h a -
        m' * x a * ℓ * totalStock A h)) 0 := by
  have hline : HasDerivAt (fun ε : ℝ => x a + ε * h a) (h a) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h a)).const_add (x a))
  have hm := hasDerivAt_effortMortality (μ := μ) (a := a) hx hh hμ
  have hH := (((hline.const_mul (c * w)).fun_sub
    ((hm.fun_add (hline.const_mul w)).const_mul ℓ)).const_mul (Real.exp (-r * t)))
  convert hH using 1
  · funext ε
    dsimp [effortHamiltonian]
    ring
  · ring

/-- At fixed time, the nonlocal part of the mortality variation can be paired in either order:
`∫₀ᴬ h(a)(∫₀ᴬ δx)da = ∫₀ᴬ (∫₀ᴬ h)δx(a)da`, where `h(a)=∂₁μ(E,a)x(a)ℓ(a)` and `E = ∫₀ᴬ x`.
For the biological interpretation mortality is differentiable in stock. The integral identity
needs no regularity because its two factors separate; it also holds for totalized integrals.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §5.1, (33). -/
theorem effort_nonlocal_pairing (A : ℝ) (μ : ℝ → ℝ → ℝ) (x ℓ δx : ℝ → ℝ) :
    let h := fun a => deriv (fun e => μ e a) (totalStock A x) * x a * ℓ a
    (∫ a in (0 : ℝ)..A, h a * (∫ s in (0 : ℝ)..A, δx s)) =
      ∫ s in (0 : ℝ)..A, (∫ a in (0 : ℝ)..A, h a) * δx s := by
  dsimp only
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- At age `a` and fixed time the formal current-value effort adjoint right-hand side is
`(r+μ(E,a)+w(a))ℓ(a) - c(a)w(a) + ∫₀ᴬ ∂₁μ(E,s)x(s)ℓ(s)ds`, where `E=∫₀ᴬ x`.
The integral enters with a plus sign; no existence of an effort optimizer is asserted.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Proposition 5.1, (34)–(35). -/
def effortAdjointRhs (A r : ℝ) (μ : ℝ → ℝ → ℝ) (c w x ℓ : ℝ → ℝ) (a : ℝ) : ℝ :=
  let E := totalStock A x
  (r + μ E a + w a) * ℓ a - c a * w a +
    ∫ s in (0 : ℝ)..A, deriv (fun e => μ e s) E * x s * ℓ s

/-- At a fixed time, add the transported-price term `exp(-rt)(d-rℓ)h` to the signed directional
Hamiltonian derivative, with stock recomputed at `x+εh`, and integrate over age. The result is
`∫₀ᴬ exp(-rt)(d-effortAdjointRhs)h`. In the transport application `d=∂tℓ+∂aℓ`; the identity
holds for any such profile `d`. It integrates pointwise derivatives, not a derivative taken
under an integral sign. The nonlocal sign is fixed by differentiating the original Hamiltonian.

Hypothesis: `x` and `h` are interval integrable from `0` to `A`.
Hypothesis: `E ↦ μ(E,s)` is differentiable at the total stock for every age between `0` and `A`.
Hypothesis: the local integrand `(d-rℓ+cw-(μ+w)ℓ)h` is interval integrable.
Hypothesis: the feedback density `∂₁μ(E,·)xℓ` is interval integrable.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, §5.1, (32)–(35). -/
theorem effort_variation_eq_adjoint_residual (A r t : ℝ) (μ : ℝ → ℝ → ℝ)
    (c w x ℓ d h : ℝ → ℝ) (hx : IntervalIntegrable x volume 0 A)
    (hh : IntervalIntegrable h volume 0 A)
    (hμ : ∀ s ∈ uIcc 0 A, DifferentiableAt ℝ (fun e => μ e s) (totalStock A x))
    (hb : IntervalIntegrable (fun s => (d s - r * ℓ s + c s * w s -
      (μ (totalStock A x) s + w s) * ℓ s) * h s) volume 0 A)
    (hg : IntervalIntegrable (fun s => deriv (fun e => μ e s) (totalStock A x) * x s * ℓ s)
      volume 0 A) :
    (∫ s in (0 : ℝ)..A, (deriv (fun ε => effortHamiltonian r t (c s) (ℓ s)
        (μ (totalStock A (fun q => x q + ε * h q)) s) (x s + ε * h s) (w s)) 0 +
        Real.exp (-r * t) * (d s - r * ℓ s) * h s)) =
      ∫ s in (0 : ℝ)..A, Real.exp (-r * t) * (d s - effortAdjointRhs A r μ c w x ℓ s) * h s := by
  let b := fun s => (d s - r * ℓ s + c s * w s - (μ (totalStock A x) s + w s) * ℓ s) * h s
  let g := fun s => deriv (fun e => μ e s) (totalStock A x) * x s * ℓ s
  calc
    _ = ∫ s in (0 : ℝ)..A, Real.exp (-r * t) * (b s - g s * totalStock A h) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [(hasDerivAt_effortHamiltonian_state (a := s) (μ := μ) r t (c s) (ℓ s) (w s)
        hx hh (hμ s hs).hasDerivAt).deriv]
      dsimp only [b, g]
      ring
    _ = ∫ s in (0 : ℝ)..A, Real.exp (-r * t) * (b s - totalStock A g * h s) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hb (hg.mul_const _),
        intervalIntegral.integral_sub hb (hh.const_mul _), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
      rfl
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only [b, g, totalStock, effortAdjointRhs]
      ring

/-- At `(t,a)` let `D=∂tℓ+∂aℓ` be the transport derivative, `E=∫₀ᴬ x(t,s)ds` the stock, and
`N=∫₀ᴬ ∂₁μ(E,s)x(t,s)ℓ(t,s)ds` the nonlocal feedback. The discounted state-variation coefficient
vanishes iff `D = (r+μ(E,a)+w)ℓ - cw + N`. Interpreting the equivalence as the formal adjoint
on `t>0, 0<a<A` requires differentiable data and justified integration by parts. The algebraic
identity itself holds everywhere for Lean's total derivatives and integrals.

Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Proposition 5.1, (33)–(35). -/
theorem effort_adjoint_residual_iff (A r t a : ℝ) (μ : ℝ → ℝ → ℝ) (c w x ℓ : ℝ × ℝ → ℝ) :
    let z := (t, a)
    let D := deriv (fun τ => ℓ (τ, a)) t + deriv (fun s => ℓ (t, s)) a
    let E := totalStock A (fun s => x (t, s))
    let N := ∫ s in (0 : ℝ)..A, deriv (fun e => μ e s) E * x (t, s) * ℓ (t, s)
    Real.exp (-r * t) * (D - r * ℓ z + c z * w z - (μ E a + w z) * ℓ z - N) = 0 ↔
      D = effortAdjointRhs A r μ (fun s => c (t, s)) (fun s => w (t, s))
        (fun s => x (t, s)) (fun s => ℓ (t, s)) a := by
  dsimp only [effortAdjointRhs]
  rw [mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]
  constructor <;> intro h <;> linarith only [h]

/-- On a finite time-age slab `Q`, adding the time and age integration-by-parts identities gives
`∫ [P(-μ dx-du)+(Pt+Pa)dx] = F+O-I`, where `F,O,I` are the final, outflow and inflow pairings.
Here `Bt` and `Ba` represent `P ∂t dx` and `P ∂a dx`. Only their sum is replaced using transport.
The addition argument holds on any Lebesgue-measured time-age set with the following data.

Hypothesis: `Bt`, `Ba`, `Pt dx` and `Pa dx` are separately integrable on `Q`.
Hypothesis: `Bt+Ba = P(-μ dx-du)` almost everywhere on `Q`.
Hypothesis: `∫ (Bt+Pt dx) = F` and `∫ (Ba+Pa dx) = O-I` on `Q`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, (R6), (22)–(24). -/
theorem rate_green_of_parts (Q : Set (ℝ × ℝ)) (P dx μ du Pt Pa Bt Ba : ℝ × ℝ → ℝ)
    (F O I : ℝ) (ht : IntegrableOn Bt Q) (ha : IntegrableOn Ba Q)
    (hPt : IntegrableOn (fun z => Pt z * dx z) Q) (hPa : IntegrableOn (fun z => Pa z * dx z) Q)
    (heq : ∀ᵐ z ∂volume.restrict Q, Bt z + Ba z = P z * (-μ z * dx z - du z))
    (hFt : (∫ z in Q, Bt z + Pt z * dx z) = F)
    (hFa : (∫ z in Q, Ba z + Pa z * dx z) = O - I) :
    (∫ z in Q, P z * (-μ z * dx z - du z) + (Pt z + Pa z) * dx z) = F + O - I := by
  calc
    _ = ∫ z in Q, (Bt z + Pt z * dx z) + (Ba z + Pa z * dx z) := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      rw [← hz]
      ring
    _ = F + O - I := by
      rw [integral_add (f := fun z => Bt z + Pt z * dx z) (g := fun z => Ba z + Pa z * dx z)
        (ht.add hPt) (ha.add hPa), hFt, hFa]
      ring

open Filter Topology in
/-- Let `ν` be Lebesgue measure on `(0,A)`. Suppose `Cℓ ≥ 0`, `ρ+σ < r`, and, eventually in time
`T`, `|ℓ(T,a)| ≤ Cℓ exp(ρT)` for `ν`-almost all ages, `δx(T,·)` is integrable and its `L¹(ν)`
norm is at most `Cx exp(σT)`. Then the discounted terminal pairing tends to zero. The estimate
also holds for arbitrary real `ρ,σ` satisfying the strict gap (the source takes both nonnegative).
The conclusion uses the totalized Lebesgue integral; measurable bounded price slices suffice for
its usual interpretation. Nonnegativity of `Cx` follows from the assumed norm bound.

Hypothesis: `Cℓ ≥ 0`.
Hypothesis: `ρ+σ < r`.
Hypothesis: for all sufficiently large `T`, `|ℓ(T,·)| ≤ Cℓ exp(ρT)` almost everywhere in age.
Hypothesis: for all sufficiently large `T`, `δx(T,·)` is integrable in age.
Hypothesis: for all sufficiently large `T`, `∫₀ᴬ |δx(T,a)|da ≤ Cx exp(σT)`.
Sources: Yu, Wang and Liang, arXiv:2603.09767v3, Lemma 4.6. -/
theorem discounted_pairing_tendsto_zero {A r ρ σ Cℓ Cx : ℝ} (hCℓ : 0 ≤ Cℓ)
    (hgap : ρ + σ < r) (ℓ δx : ℝ × ℝ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop,
      (∀ᵐ a ∂volume.restrict (Ioo 0 A), |ℓ (T, a)| ≤ Cℓ * Real.exp (ρ * T)) ∧
      IntegrableOn (fun a => δx (T, a)) (Ioo 0 A) ∧
      (∫ a in Ioo 0 A, |δx (T, a)|) ≤ Cx * Real.exp (σ * T)) :
    Tendsto (fun T => ∫ a in Ioo 0 A, Real.exp (-r * T) * ℓ (T, a) * δx (T, a))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => Cℓ * Cx * Real.exp (-((r - ρ - σ) * T))) atTop (𝓝 0) := by
    have hpos : 0 < r - ρ - σ := by linarith
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
    simpa [Function.comp_def] using ht.const_mul (Cℓ * Cx)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hb] with T hT
  let B := Real.exp (-r * T) * (Cℓ * Real.exp (ρ * T))
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (mul_nonneg hCℓ (Real.exp_pos _).le)
  calc
    _ ≤ ∫ a in Ioo 0 A, B * |δx (T, a)| := by
      apply norm_integral_le_of_norm_le (hT.2.1.norm.const_mul B)
      filter_upwards [hT.1] with a ha
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
        (abs_nonneg _)
    _ = B * ∫ a in Ioo 0 A, |δx (T, a)| := integral_const_mul _ _
    _ ≤ B * (Cx * Real.exp (σ * T)) := mul_le_mul_of_nonneg_left hT.2.2 hB
    _ = Cℓ * Cx * Real.exp (-((r - ρ - σ) * T)) := by
      rw [show -((r - ρ - σ) * T) = -r * T + ρ * T + σ * T by ring,
        Real.exp_add, Real.exp_add]
      dsimp [B]
      ring

end AgeStructuredHarvesting
