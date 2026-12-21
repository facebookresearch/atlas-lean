/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Steindl model of random income growth

In the Steindl model of X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of
inequality", *Econometrica* 84(6) (2016), 2071–2111, Section 4.2.3, the logarithm of each
individual's income grows at a constant rate `μ > 0` and is reset to `0` at Poisson rate `δ > 0`.
`IsTransition` defines the transitions of the density of log income from an initial density: the
forward equation `p_t = -μ p_x - δ p` in its integral form along the characteristics
`s ↦ (x + μ s, t + s)`, with the reset flow `δ / μ` as the condition at `x = 0`.

`stationaryDensity_spec` shows that the stationary density is the exponential density
`ζ e^{-ζ x}`, `ζ = δ / μ` (Mathlib's `exponentialPDFReal ζ`), the only transition that does not
depend on time, and a Pareto density with exponent `ζ` in levels. `transport_iff_forwardEquation`
shows that for a function continuous on the closed quadrant and differentiable inside it, the
transport condition is the forward equation. Its proof follows the characteristics: the forward
equation says that `s ↦ e^{δ s} p(x + μ s, t + s)` has derivative zero.
-/

@[expose] public section

namespace Domains.Economics.SteindlModel

open MeasureTheory Set Real Filter Topology

noncomputable section

/-- **Transitions of the Steindl model.** In the Steindl model, the logarithm $x \ge 0$ of each
individual's income grows at a constant rate $\mu > 0$ and is reset to $0$ at Poisson rate
$\delta > 0$. Given an initial density $p_0$ on $[0, \infty)$, nonnegative and integrable there
with integral $1$, a transition is a function $p$ of $(x, t) \in [0, \infty) \times [0, \infty)$
with values in $[0, \infty)$ such that:

- (initial condition) $p(x, 0) = p_0(x)$ for $x > 0$;
- (reset flow) $p(0, t) = \delta/\mu$ for $t > 0$;
- (transport with decay) for every $(x, t)$ and every $s \ge 0$,
  $p(x + \mu s, t + s) = e^{-\delta s}\, p(x, t)$.

The predicate includes the setting: it is false unless $\mu > 0$, $\delta > 0$ and $p_0$ is a
density on $[0, \infty)$.

Source: introduced here, for the Steindl special case of the income process of X. Gabaix,
J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6) (2016),
2071–2111 (the published version, the version read): Section 4.2.3, the process (1) with
$\sigma = 0$ and resets to $0$, whose density is stated there to satisfy the Kolmogorov forward
equation (5) with $\sigma = 0$ for $x > 0$. -/
def IsTransition (μ δ : ℝ) (p₀ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  0 < μ ∧ 0 < δ ∧
    ((∀ x, 0 ≤ x → 0 ≤ p₀ x) ∧ IntegrableOn p₀ (Ici 0) ∧ ∫ x in Ici 0, p₀ x = 1) ∧
    (∀ x, 0 ≤ x → ∀ t, 0 ≤ t → 0 ≤ p x t) ∧
    (∀ x, 0 < x → p x 0 = p₀ x) ∧
    (∀ t, 0 < t → p 0 t = δ / μ) ∧
    ∀ x, 0 ≤ x → ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → p (x + μ * s) (t + s) = exp (-δ * s) * p x t

/-! ### The stationary density -/

section Stationary

open ProbabilityTheory

-- The exponential density on the nonnegative reals.
private theorem exponentialPDFReal_eq {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * exp (-(r * x)) := by
  simp [exponentialPDFReal, gammaPDFReal, hx]

-- The tail of the exponential density, by `integral_exp_mul_Ioi`.
private theorem integral_Ici_exponentialPDFReal {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ici a, exponentialPDFReal r x = exp (-(r * a)) := by
  rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi
    fun x hx => exponentialPDFReal_eq (r := r) (ha.trans (le_of_lt hx)), integral_const_mul]
  have e : (fun x => exp (-(r * x))) = fun x => exp (-r * x) := by
    funext x
    rw [neg_mul]
  rw [e, integral_exp_mul_Ioi (neg_neg_iff_pos.2 hr) a, neg_div_neg_eq, mul_div_cancel₀ _ hr.ne',
    neg_mul]

/-- **The stationary density of the Steindl model.** In the Steindl model with growth rate
$\mu > 0$ and reset rate $\delta > 0$, let $\zeta = \delta/\mu$ be its stationary exponent and
$p_\infty(x) = \zeta e^{-\zeta x}$ for $x \ge 0$. Then:

1. $p_\infty$ is a density on $[0, \infty)$: it is nonnegative there, integrable, and its integral
   is $1$;
2. the function $p(x, t) = p_\infty(x)$, which does not depend on $t$, is a transition from
   $p_\infty$;
3. it is the only such transition: if $q$ is a function for which $p(x, t) = q(x)$ is a transition
   from $q$, then $q = p_\infty$ on $[0, \infty)$;
4. in levels it is a Pareto density with exponent $\zeta$: for every income level $y \ge 1$, the
   share of log incomes above $\log y$ is $\int_{\log y}^\infty p_\infty(x)\, dx = y^{-\zeta}$.

Source's version: Gabaix, Lasry, Lions and Moll state that the stationary distribution of the
Steindl model is the Pareto distribution $p_\infty(x) = \zeta e^{-\zeta x}$ with
$\zeta = \delta/\mu$, for their forward equation (5) with $\sigma = 0$ for $x > 0$.

Source: X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality",
*Econometrica* 84(6) (2016), 2071–2111 (the published version, the version read): Section 4.2.3. -/
theorem stationaryDensity_spec {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ((∀ x, 0 ≤ x → 0 ≤ exponentialPDFReal (δ / μ) x) ∧
        IntegrableOn (exponentialPDFReal (δ / μ)) (Ici 0) ∧
        ∫ x in Ici 0, exponentialPDFReal (δ / μ) x = 1) ∧
      IsTransition μ δ (exponentialPDFReal (δ / μ)) (fun x _ => exponentialPDFReal (δ / μ) x) ∧
      (∀ q : ℝ → ℝ, IsTransition μ δ q (fun x _ => q x) →
        ∀ x, 0 ≤ x → q x = exponentialPDFReal (δ / μ) x) ∧
      ∀ y, 1 ≤ y → ∫ x in Ici (log y), exponentialPDFReal (δ / μ) x = y ^ (-(δ / μ)) := by
  have hζ : 0 < δ / μ := div_pos hδ hμ
  have hint : IntegrableOn (exponentialPDFReal (δ / μ)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hζ).const_mul (δ / μ))
      (fun x hx => ?_) measurableSet_Ioi
    rw [exponentialPDFReal_eq (le_of_lt hx), neg_mul]
  have hdens : (∀ x, 0 ≤ x → 0 ≤ exponentialPDFReal (δ / μ) x) ∧
      IntegrableOn (exponentialPDFReal (δ / μ)) (Ici 0) ∧
      ∫ x in Ici 0, exponentialPDFReal (δ / μ) x = 1 :=
    ⟨fun x _ => exponentialPDFReal_nonneg hζ x, hint, by
      rw [integral_Ici_exponentialPDFReal hζ le_rfl, mul_zero, neg_zero, exp_zero]⟩
  refine ⟨hdens, ⟨hμ, hδ, hdens, fun x _ _ _ => exponentialPDFReal_nonneg hζ x,
      fun _ _ => rfl, fun _ _ => ?_, fun x hx _ _ s hs => ?_⟩, fun q hq x hx => ?_,
      fun y hy => ?_⟩
  · dsimp only
    rw [exponentialPDFReal_eq le_rfl, mul_zero, neg_zero, exp_zero, mul_one]
  · dsimp only
    rw [exponentialPDFReal_eq (add_nonneg hx (mul_nonneg hμ.le hs)), exponentialPDFReal_eq hx]
    have e : -(δ / μ * (x + μ * s)) = -δ * s + -(δ / μ * x) := by
      field_simp
      ring
    rw [e, exp_add]
    ring
  · obtain ⟨-, -, -, -, -, hreset, htrans⟩ := hq
    have h0 : q 0 = δ / μ := hreset 1 one_pos
    have h := htrans 0 le_rfl 0 le_rfl (x / μ) (div_nonneg hx hμ.le)
    simp only [zero_add] at h
    rw [mul_div_cancel₀ x hμ.ne', h0] at h
    rw [h, exponentialPDFReal_eq hx]
    have e : -δ * (x / μ) = -(δ / μ * x) := by ring
    rw [e, mul_comm]
  · rw [integral_Ici_exponentialPDFReal hζ (log_nonneg hy),
      rpow_def_of_pos (zero_lt_one.trans_le hy)]
    congr 1
    ring

end Stationary

/-! ### The forward equation -/

section ForwardEquation

variable {p : ℝ → ℝ → ℝ}

-- The partial derivative in the first variable.
private theorem hasDerivAt_fst {x t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    HasDerivAt (fun x' => p x' t) (fderiv ℝ (Function.uncurry p) (x, t) (1, 0)) x := by
  have hγ : HasDerivAt (fun x' : ℝ => (x', t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
  exact h.hasFDerivAt.comp_hasDerivAt x hγ

-- The partial derivative in the second variable.
private theorem hasDerivAt_snd {x t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    HasDerivAt (fun t' => p x t') (fderiv ℝ (Function.uncurry p) (x, t) (0, 1)) t := by
  have hγ : HasDerivAt (fun t' : ℝ => (x, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact h.hasFDerivAt.comp_hasDerivAt t hγ

-- The derivative along a characteristic.
private theorem hasDerivAt_char (μ : ℝ) {x t s : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry p) (x + μ * s, t + s)) :
    HasDerivAt (fun s' => p (x + μ * s') (t + s'))
      (μ * deriv (fun x' => p x' (t + s)) (x + μ * s) +
        deriv (fun t' => p (x + μ * s) t') (t + s)) s := by
  have hγ : HasDerivAt (fun s' : ℝ => (x + μ * s', t + s')) (μ, (1 : ℝ)) s := by
    have h1 : HasDerivAt (fun s' : ℝ => x + μ * s') μ s := by
      simpa using ((hasDerivAt_id' s).const_mul μ).const_add x
    have h2 : HasDerivAt (fun s' : ℝ => t + s') 1 s := (hasDerivAt_id' s).const_add t
    exact h1.prodMk h2
  have hc : HasDerivAt (fun s' => p (x + μ * s') (t + s'))
      (fderiv ℝ (Function.uncurry p) (x + μ * s, t + s) (μ, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry p)
      (f := fun s' : ℝ => (x + μ * s', t + s')) s h.hasFDerivAt hγ
  rw [(hasDerivAt_fst h).deriv, (hasDerivAt_snd h).deriv]
  refine hc.congr_deriv ?_
  have e : ((μ, (1 : ℝ)) : ℝ × ℝ) = μ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]

-- From the interior of the quadrant, the forward equation gives the transport condition.
private theorem transport_of_forwardEquation {μ δ : ℝ} (hμ : 0 < μ)
    (hd : ∀ x, 0 < x → ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry p) (x, t))
    (hpde : ∀ x, 0 < x → ∀ t, 0 < t →
      deriv (fun t' => p x t') t = -μ * deriv (fun x' => p x' t) x - δ * p x t)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) :
    p (x + μ * s) (t + s) = exp (-δ * s) * p x t := by
  set f : ℝ → ℝ := fun s' => exp (δ * s') * p (x + μ * s') (t + s') with hf
  have hderiv : ∀ s', 0 ≤ s' → HasDerivAt f 0 s' := fun s' hs' => by
    have hx' : 0 < x + μ * s' := by nlinarith
    have ht' : 0 < t + s' := by linarith
    have hpd := hd _ hx' _ ht'
    have h1 : HasDerivAt (fun s'' => exp (δ * s'')) (exp (δ * s') * δ) s' := by
      simpa using ((hasDerivAt_id' s').const_mul δ).exp
    have h := h1.mul (hasDerivAt_char μ hpd)
    convert h using 1
    rw [hpde _ hx' _ ht']
    ring
  have hcont : ContinuousOn f (Icc 0 s) := fun s' hs' =>
    (hderiv s' hs'.1).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun s' hs' => (hderiv s' hs'.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
  simp only [hf, mul_zero, exp_zero, one_mul, add_zero] at hconst
  calc p (x + μ * s) (t + s) = exp (-δ * s) * (exp (δ * s) * p (x + μ * s) (t + s)) := by
        rw [← mul_assoc, ← exp_add, show -δ * s + δ * s = 0 by ring, exp_zero, one_mul]
    _ = exp (-δ * s) * p x t := by rw [hconst]

/-- **The transport condition is the forward equation.** In the Steindl model with growth rate
$\mu > 0$ and reset rate $\delta$, let $p$ be a function of $(x, t)$ that is continuous on
$[0, \infty) \times [0, \infty)$ and differentiable at every $(x, t)$ with $x > 0$ and $t > 0$.
Then the transport condition, $p(x + \mu s, t + s) = e^{-\delta s}\, p(x, t)$ for all $x \ge 0$,
$t \ge 0$ and $s \ge 0$, is the forward equation $p_t = -\mu p_x - \delta p$ written along its
characteristics: it holds if and only if
$\partial_t p(x, t) = -\mu\, \partial_x p(x, t) - \delta\, p(x, t)$ at every $(x, t)$ with $x > 0$
and $t > 0$, where $\partial_x p$ and $\partial_t p$ are the derivatives of $x \mapsto p(x, t)$
and of $t \mapsto p(x, t)$.

Source's version: Gabaix, Lasry, Lions and Moll state that the density of log income in the
Steindl model satisfies their Kolmogorov forward equation (5) with $\sigma = 0$ for $x > 0$,
$p_t = -\mu p_x - \delta p$, with initial condition $p(x, 0) = p_0(x)$. Derived here: the
equivalence with the transport condition.

Source: X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality",
*Econometrica* 84(6) (2016), 2071–2111 (the published version, the version read): Section 4,
equation (5), and Section 4.2.3. -/
theorem transport_iff_forwardEquation {μ δ : ℝ} (hμ : 0 < μ)
    (hc : ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Ici 0))
    (hd : ∀ x, 0 < x → ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    (∀ x, 0 ≤ x → ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → p (x + μ * s) (t + s) = exp (-δ * s) * p x t) ↔
      ∀ x, 0 < x → ∀ t, 0 < t →
        deriv (fun t' => p x t') t = -μ * deriv (fun x' => p x' t) x - δ * p x t := by
  refine ⟨fun hT x hx t ht => ?_, fun hpde x hx t ht s hs => ?_⟩
  · -- the transport condition holds on a neighbourhood of `s = 0`, backwards too
    have hε : 0 < min (x / μ) t := lt_min (div_pos hx hμ) ht
    have heq : (fun s => p (x + μ * s) (t + s)) =ᶠ[𝓝 0] fun s => exp (-δ * s) * p x t := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hs
      rcases le_or_gt 0 s with h0 | h0
      · exact hT x hx.le t ht.le s h0
      · have hxs : 0 ≤ x + μ * s := by
          have := hs.1
          have h1 : -(x / μ) ≤ -min (x / μ) t := neg_le_neg (min_le_left _ _)
          have h2 : -(x / μ) * μ = -x := by field_simp
          nlinarith
        have hts : 0 ≤ t + s := by
          have h1 : -t ≤ -min (x / μ) t := neg_le_neg (min_le_right _ _)
          linarith [hs.1]
        have h := hT (x + μ * s) hxs (t + s) hts (-s) (by linarith)
        have e1 : x + μ * s + μ * -s = x := by ring
        have e2 : t + s + -s = t := by ring
        rw [e1, e2] at h
        rw [h, ← mul_assoc, ← exp_add, show -δ * s + -δ * -s = 0 by ring, exp_zero, one_mul]
    have hpd : DifferentiableAt ℝ (Function.uncurry p) (x + μ * 0, t + 0) := by
      simpa using hd x hx t ht
    have hg := hasDerivAt_char μ hpd
    simp only [mul_zero, add_zero] at hg
    have hh : HasDerivAt (fun s => exp (-δ * s) * p x t) (-δ * p x t) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).const_mul (-δ)).exp).mul_const (p x t)
      simpa using this
    have := hg.unique (hh.congr_of_eventuallyEq heq)
    linarith
  · rcases hs.eq_or_lt with rfl | hs'
    · simp
    -- from the interior, then let the starting point tend to `(x, t)`
    have hint : ∀ ε ∈ Ioo 0 s, p (x + μ * s) (t + s) =
        exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε) := fun ε hε => by
      have h := transport_of_forwardEquation hμ hd hpde (by nlinarith [hε.1] : 0 < x + μ * ε)
        (by linarith [hε.1] : 0 < t + ε) (sub_nonneg.2 hε.2.le)
      have e1 : x + μ * ε + μ * (s - ε) = x + μ * s := by ring
      have e2 : t + ε + (s - ε) = t + s := by ring
      rwa [e1, e2] at h
    have hγ : ContinuousWithinAt (fun ε : ℝ => (x + μ * ε, t + ε)) (Ioi 0) 0 :=
      (by fun_prop : Continuous fun ε : ℝ => (x + μ * ε, t + ε)).continuousWithinAt
    have hmaps : MapsTo (fun ε : ℝ => (x + μ * ε, t + ε)) (Ioi 0) (Ici 0 ×ˢ Ici 0) :=
      fun ε hε => ⟨by
        change (0 : ℝ) ≤ x + μ * ε
        nlinarith [hε.out], by
        change (0 : ℝ) ≤ t + ε
        linarith [hε.out]⟩
    have hpt : ContinuousWithinAt (Function.uncurry p) (Ici 0 ×ˢ Ici 0) (x + μ * 0, t + 0) := by
      simpa using hc (x, t) ⟨hx, ht⟩
    have hlim : Tendsto (fun ε => exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε)) (𝓝[>] 0)
        (𝓝 (exp (-δ * (s - 0)) * p (x + μ * 0) (t + 0))) := by
      have h1 : Tendsto (fun ε : ℝ => exp (-δ * (s - ε))) (𝓝[>] 0) (𝓝 (exp (-δ * (s - 0)))) :=
        ((by fun_prop : Continuous fun ε : ℝ => exp (-δ * (s - ε))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => p (x + μ * ε) (t + ε)) (𝓝[>] 0)
          (𝓝 (p (x + μ * 0) (t + 0))) :=
        (ContinuousWithinAt.comp (f := fun ε : ℝ => (x + μ * ε, t + ε)) (x := (0 : ℝ)) hpt hγ
          hmaps).tendsto
      exact h1.mul h2
    have hev : (fun _ : ℝ => p (x + μ * s) (t + s)) =ᶠ[𝓝[>] 0]
        fun ε => exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε) := by
      filter_upwards [Ioo_mem_nhdsGT hs'] with ε hε
      exact hint ε hε
    have := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim hev
    simpa using this

end ForwardEquation

end

end Domains.Economics.SteindlModel
