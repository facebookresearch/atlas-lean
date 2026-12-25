/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radioactive decay and recovery under constant supply

This module models the decay and recovery curves of Rutherford and Soddy (1902–1903). It first
proves the general ODE result `decayRecovery_constantSupply_of_ne_zero` for arbitrary real
parameters $q, a, r$ and nonzero rate $k \ne 0$, and then deduces the physical-domain statement
`decayRecovery_constantSupply` for $q, a, r \ge 0$ and $k > 0$.

For equilibrium amount $N_\infty = q / k$, the removed amount $N_s(t) = a e^{-kt}$ and retained
amount $N_r(t) = N_\infty + (r - N_\infty) e^{-kt}$ are the unique differentiable solutions on
$\mathbb{R}$, satisfy the complementary proportionality
$a (N_r(t_2) - N_r(t_1)) = (N_\infty - r) (N_s(t_1) - N_s(t_2))$ with half-life
$t_{1/2} = \ln 2 / k$, and conserve total amount $N_\infty$ and total activity $q$ whenever
$a + r = N_\infty$.

Sources:
- E. Rutherford and F. Soddy, "The cause and nature of radioactivity. Part I" (1902), §IV,
  pp. 379–382, Eqs. (1)–(2), https://doi.org/10.1080/14786440209462856.
- E. Rutherford and F. Soddy, "Radioactive change" (1903), §5, pp. 581–583,
  https://doi.org/10.1080/14786440309462960.
- E. Rutherford, "A radio-active substance emitted from thorium compounds" (1900), pp. 1–14,
  https://doi.org/10.1080/14786440009463821.
-/

namespace WantedExt.Physics

open MathlibExt.Biology.Biophysics.CompartmentKinetics
  (amount steadyAmount halfLife amount_zero hasDerivAt_amount amount_bolus amount_eq_of_ne_zero)

private lemma eq_amount_of_hasDerivAt_all {k R A₀ : ℝ} {f : ℝ → ℝ}
    (h0 : f 0 = A₀) (hderiv : ∀ t : ℝ, HasDerivAt f (R - k * f t) t) :
    f = amount k R A₀ := by
  let D : ℝ → ℝ := fun s => (f s - amount k R A₀ s) * Real.exp (k * s)
  have hD : ∀ s : ℝ, HasDerivAt D 0 s := by
    intro s
    have h1 : HasDerivAt (fun x => f x - amount k R A₀ x)
        ((R - k * f s) - (R - k * amount k R A₀ s)) s :=
      (hderiv s).sub (hasDerivAt_amount k R A₀ s)
    have h2 : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * s) * (k * 1)) s :=
      ((hasDerivAt_id s).const_mul k).exp
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    ring
  have hconst : ∀ t : ℝ, D t = D 0 :=
    fun t => is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
      (fun s => (hD s).deriv) t 0
  funext t
  have ht := hconst t
  simp only [D, h0, amount_zero, sub_self, zero_mul, mul_eq_zero,
    (Real.exp_pos (k * t)).ne', or_false] at ht
  linarith

/-- **General decay and recovery under constant supply.** For real numbers $q$, $k$, $a$, and $r$
with $k \ne 0$, let $N_\infty = q / k$, $N_s(t) = \mathrm{amount}(k, 0, a, t)$, and
$N_r(t) = \mathrm{amount}(k, q, r, t)$. Then $N_s$ and $N_r$ are the unique differentiable
solutions on $\mathbb{R}$ to $N_s(0) = a$, $N_s' = -k N_s$ and $N_r(0) = r$,
$N_r' = q - k N_r$, given explicitly by $N_s(t) = a e^{-kt}$ and
$N_r(t) = N_\infty + (r - N_\infty) e^{-kt}$.

For all real times $t_1, t_2$, we have
$a (N_r(t_2) - N_r(t_1)) = (N_\infty - r) (N_s(t_1) - N_s(t_2))$. Whenever $a \ne 0$ and
$r \ne N_\infty$, both $(N_r(t_2) - N_r(t_1)) / (N_\infty - r)$ and $(N_s(t_1) - N_s(t_2)) / a$
equal $e^{-k t_1} - e^{-k t_2}$, and both equal $1/2$ between $t_1 = 0$ and
$t_2 = (\ln 2) / k$. Whenever $a + r = N_\infty$, we have $N_s(t) + N_r(t) = N_\infty$ and
$k N_s(t) + k N_r(t) = q$ for every $t \in \mathbb{R}$.

Source: derived here. -/
public theorem decayRecovery_constantSupply_of_ne_zero {q k a r : ℝ} (hk : k ≠ 0) :
    let Ninf := steadyAmount k q
    let Ns := amount k 0 a
    let Nr := amount k q r
    (Ns 0 = a ∧ Nr 0 = r ∧
      ∀ t : ℝ, HasDerivAt Ns (-k * Ns t) t ∧ HasDerivAt Nr (q - k * Nr t) t) ∧
    (∀ S : ℝ → ℝ, S 0 = a → (∀ t : ℝ, HasDerivAt S (-k * S t) t) → S = Ns) ∧
    (∀ R : ℝ → ℝ, R 0 = r → (∀ t : ℝ, HasDerivAt R (q - k * R t) t) → R = Nr) ∧
    (∀ t : ℝ, Ns t = a * Real.exp (-k * t) ∧
      Nr t = Ninf + (r - Ninf) * Real.exp (-k * t)) ∧
    (∀ t₁ t₂ : ℝ,
      a * (Nr t₂ - Nr t₁) = (Ninf - r) * (Ns t₁ - Ns t₂)) ∧
    (a ≠ 0 → r ≠ Ninf →
      (∀ t₁ t₂ : ℝ,
        (Nr t₂ - Nr t₁) / (Ninf - r) = Real.exp (-k * t₁) - Real.exp (-k * t₂) ∧
        (Ns t₁ - Ns t₂) / a = Real.exp (-k * t₁) - Real.exp (-k * t₂)) ∧
      (Nr (halfLife k) - Nr 0) / (Ninf - r) = (1 / 2 : ℝ) ∧
      (Ns 0 - Ns (halfLife k)) / a = (1 / 2 : ℝ)) ∧
    (a + r = Ninf → ∀ t : ℝ,
      Ns t + Nr t = Ninf ∧ k * Ns t + k * Nr t = q) := by
  intro Ninf Ns Nr
  have hNs : ∀ t : ℝ, Ns t = a * Real.exp (-k * t) := fun t => amount_bolus k a t
  have hNr : ∀ t : ℝ, Nr t = Ninf + (r - Ninf) * Real.exp (-k * t) :=
    fun t => amount_eq_of_ne_zero hk q r t
  refine ⟨⟨amount_zero k 0 a, amount_zero k q r, fun t =>
      ⟨by simpa using hasDerivAt_amount k 0 a t, hasDerivAt_amount k q r t⟩⟩,
    ?_, ?_, fun t => ⟨hNs t, hNr t⟩, ?_, ?_, ?_⟩
  · intro S hS0 hSderiv
    exact eq_amount_of_hasDerivAt_all hS0 fun t => by simpa using hSderiv t
  · intro R hR0 hRderiv
    exact eq_amount_of_hasDerivAt_all hR0 hRderiv
  · intro t₁ t₂
    rw [hNr t₂, hNr t₁, hNs t₁, hNs t₂]
    ring
  · intro ha_ne hr_ne
    have hdiff_ne : Ninf - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
    have hnorm : ∀ t₁ t₂ : ℝ,
        (Nr t₂ - Nr t₁) / (Ninf - r) = Real.exp (-k * t₁) - Real.exp (-k * t₂) ∧
        (Ns t₁ - Ns t₂) / a = Real.exp (-k * t₁) - Real.exp (-k * t₂) := by
      intro t₁ t₂
      rw [hNr t₂, hNr t₁, hNs t₁, hNs t₂]
      constructor
      · field_simp [hdiff_ne]
        ring
      · field_simp [ha_ne]
    have hexp_half : Real.exp (-k * 0) - Real.exp (-k * halfLife k) = (1 / 2 : ℝ) := by
      rw [mul_zero, Real.exp_zero, halfLife,
        show -k * (Real.log 2 / k) = -Real.log 2 by field_simp [hk],
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    obtain ⟨h1, h2⟩ := hnorm 0 (halfLife k)
    exact ⟨hnorm, h1.trans hexp_half, h2.trans hexp_half⟩
  · intro hsum t
    have htot : Ns t + Nr t = Ninf := by
      rw [hNs t, hNr t]
      linear_combination hsum * Real.exp (-k * t)
    refine ⟨htot, ?_⟩
    rw [← mul_add, htot]
    dsimp only [Ninf, steadyAmount]
    exact mul_div_cancel₀ q hk

/-- **Decay and recovery under constant supply.** A product supplied at a constant rate `q ≥ 0` and
decaying at rate `k > 0` has equilibrium amount `Ninf = q / k`. After removing `a ≥ 0` and retaining
`r ≥ 0`, the existing constant-input relaxation functions with inputs zero and `q` are the unique
differentiable solutions on all real times, with values `a * exp (-k * t)` and
`Ninf + (r - Ninf) * exp (-k * t)`.

Write `Ns` for the removed amount and `Nr` for the retained amount. For `t₁ ≤ t₂`, put
`G = Nr t₂ - Nr t₁` and `L = Ns t₁ - Ns t₂`. Then `a * G = (Ninf - r) * L`. If `a > 0` and
`r < Ninf`, `G / (Ninf - r)` and `L / a` both equal `exp (-k * t₁) - exp (-k * t₂)`. Both equal one
half on `[0, halfLife k]`, where `halfLife k = log 2 / k`. If `a + r = Ninf`, total amount is `Ninf`
and total activity, with each activity defined as `k` times amount, is `q` at every real time.

Historical references for the model, not proofs cited for the full statement above:

Source: E. Rutherford and F. Soddy, "The cause and nature of radioactivity. Part I" (1902), §IV, pp.
379–382, Eqs. (1)–(2), https://doi.org/10.1080/14786440209462856.

Source: E. Rutherford and F. Soddy, "Radioactive change" (1903), §5, pp. 581–583,
https://doi.org/10.1080/14786440309462960.

Source: E. Rutherford, "A radio-active substance emitted from thorium compounds" (1900), pp. 1–14,
https://doi.org/10.1080/14786440009463821. -/
public theorem decayRecovery_constantSupply {q k a r : ℝ}
    (_hq : 0 ≤ q) (hk : 0 < k) (_ha : 0 ≤ a) (_hr : 0 ≤ r) :
    let Ninf := steadyAmount k q
    let Ns := amount k 0 a
    let Nr := amount k q r
    (Ns 0 = a ∧ Nr 0 = r ∧
      ∀ t : ℝ, HasDerivAt Ns (-k * Ns t) t ∧ HasDerivAt Nr (q - k * Nr t) t) ∧
    (∀ S : ℝ → ℝ, S 0 = a → (∀ t : ℝ, HasDerivAt S (-k * S t) t) → S = Ns) ∧
    (∀ R : ℝ → ℝ, R 0 = r → (∀ t : ℝ, HasDerivAt R (q - k * R t) t) → R = Nr) ∧
    (∀ t : ℝ, Ns t = a * Real.exp (-k * t) ∧
      Nr t = Ninf + (r - Ninf) * Real.exp (-k * t)) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      a * (Nr t₂ - Nr t₁) = (Ninf - r) * (Ns t₁ - Ns t₂)) ∧
    (0 < a → r < Ninf →
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        (Nr t₂ - Nr t₁) / (Ninf - r) = Real.exp (-k * t₁) - Real.exp (-k * t₂) ∧
        (Ns t₁ - Ns t₂) / a = Real.exp (-k * t₁) - Real.exp (-k * t₂)) ∧
      (Nr (halfLife k) - Nr 0) / (Ninf - r) = (1 / 2 : ℝ) ∧
      (Ns 0 - Ns (halfLife k)) / a = (1 / 2 : ℝ)) ∧
    (a + r = Ninf → ∀ t : ℝ,
      Ns t + Nr t = Ninf ∧ k * Ns t + k * Nr t = q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    decayRecovery_constantSupply_of_ne_zero (q := q) (a := a) (r := r) hk.ne'
  refine ⟨h1, h2, h3, h4, fun t₁ t₂ _ => h5 t₁ t₂, fun ha_pos hr_lt => ?_, h7⟩
  obtain ⟨hnorm, hhalf1, hhalf2⟩ := h6 ha_pos.ne' hr_lt.ne
  exact ⟨fun t₁ t₂ _ => hnorm t₁ t₂, hhalf1, hhalf2⟩

end WantedExt.Physics
