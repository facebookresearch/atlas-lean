/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Nash sharing and the worker recursions

With Nash sharing and the first-order conditions of hiring, shedding and freezing firms, the
values of an unemployed and of an employed worker reduce to closed forms in next period's value
of unemployment: the worker's values in hiring and shedding firms are pinned down by the sharing
identities, and only the freezing region keeps the marginal surplus `J`.

## Main results

* `MetaMathlibExt.worker_recursions_of_nash_sharing`: the value of unemployment and the value of
  employment in closed form, under the model's assumptions.
-/

namespace MetaMathlibExt

open MeasureTheory Set

-- The general form of `worker_recursions_of_nash_sharing`, without the model's parameter ranges.
-- It needs only probability measures `G`, `ν` with `G (Iio 0) = 0` and `ν (Iic R_v) = 0`,
-- thresholds `0 ≤ R ≤ R_v`, the integrability of `J` on `[R, R_v]` and the three sharing
-- identities: no range of `η`, `β`, `c`, `q`, `f` or `s` is used.
-- Lean reads division by zero as `0`, so `η / (1 - η)` is `0` at `η = 1` and `c / q` is `0` at
-- `q = 0`.
public theorem worker_recursions_of_sharing_identities
    (η β c q f b w Υ' R Rv : ℝ) (G ν : Measure ℝ) [IsProbabilityMeasure G]
    [IsProbabilityMeasure ν] (hG : G (Iio 0) = 0) (hR : 0 ≤ R) (hRv : R ≤ Rv)
    (hν : ν (Iic Rv) = 0) (J W Ws Wh : ℝ → ℝ) (hJ : IntegrableOn J (Icc R Rv) G)
    (hire : ∀ x, Rv < x → Wh x - Υ' = η / (1 - η) * (c / q))
    (shed : ∀ x ∈ Ico 0 R, Ws x = Υ')
    (freeze : ∀ x, R ≤ x → x ≤ Rv → W x - Υ' = η / (1 - η) * J x) :
    (∀ Υ, Υ = b + β * ((1 - f) * Υ' + f * ∫ x, Wh x ∂ν) →
      Υ = b + β * Υ' + β * f * (η / (1 - η)) * (c / q)) ∧
    ∀ s W₀, W₀ = w + β * ((∫ x in Ico 0 R, (s * Υ' + (1 - s) * Ws x) ∂G) +
        (∫ x in Icc R Rv, W x ∂G) + ∫ x in Ioi Rv, Wh x ∂G) →
      W₀ = w + β * Υ' + β * (η / (1 - η)) * (∫ _x in Ioi Rv, c / q ∂G) +
        β * (η / (1 - η)) * ∫ x in Icc R Rv, J x ∂G := by
  set κ := η / (1 - η)
  -- Part 1: `W^h` is `ν`-almost everywhere the constant `Υ' + κ c / q`.
  have hWh : ∫ x, Wh x ∂ν = Υ' + κ * (c / q) := by
    have hae : ∀ᵐ x ∂ν, Wh x = Υ' + κ * (c / q) := by
      have hIoi : ∀ᵐ x ∂ν, Rv < x := by
        rw [ae_iff]
        convert hν using 2
        ext x
        simp [not_lt]
      filter_upwards [hIoi] with x hx
      linarith [hire x hx]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  -- Part 2: the three regions split `[0, ∞)`, which carries all the mass of `G`.
  have hmass : G.real (Ico 0 R) + G.real (Icc R Rv) + G.real (Ioi Rv) = 1 := by
    have h1 : Ico 0 R ∪ Icc R Rv = Icc 0 Rv := Ico_union_Icc_eq_Icc hR hRv
    have h2 : Icc 0 Rv ∪ Ioi Rv = Ici 0 := Icc_union_Ioi_eq_Ici (hR.trans hRv)
    have hd1 : Disjoint (Ico 0 R) (Icc R Rv) :=
      disjoint_left.mpr fun x hx hx' => (not_le.mpr hx.2) hx'.1
    have hd2 : Disjoint (Icc 0 Rv) (Ioi Rv) :=
      disjoint_left.mpr fun x hx hx' => (not_le.mpr (mem_Ioi.mp hx')) hx.2
    have hIci : G.real (Ici 0) = 1 := by
      rw [← compl_Iio, measureReal_def, prob_compl_eq_one_sub measurableSet_Iio, hG]
      simp
    rw [← measureReal_union hd1 measurableSet_Icc, h1, ← measureReal_union hd2 measurableSet_Ioi,
      h2, hIci]
  have hfreeze : ∫ x in Icc R Rv, W x ∂G =
      G.real (Icc R Rv) * Υ' + κ * ∫ x in Icc R Rv, J x ∂G := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun x => Υ' + κ * J x) fun x hx => by
      simp only
      linarith [freeze x hx.1 hx.2], integral_add (integrableOn_const) (hJ.const_mul κ),
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have hhire : ∫ x in Ioi Rv, Wh x ∂G = G.real (Ioi Rv) * (Υ' + κ * (c / q)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => Υ' + κ * (c / q)) fun x hx => by
      simp only
      linarith [hire x (mem_Ioi.mp hx)], setIntegral_const, smul_eq_mul]
  have hconst : ∫ _x in Ioi Rv, c / q ∂G = G.real (Ioi Rv) * (c / q) := by
    rw [setIntegral_const, smul_eq_mul]
  refine ⟨fun Υ hΥ => ?_, fun s W₀ hW₀ => ?_⟩
  · rw [hΥ, hWh]
    ring
  · have hshed : ∫ x in Ico 0 R, (s * Υ' + (1 - s) * Ws x) ∂G = G.real (Ico 0 R) * Υ' := by
      rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => Υ') fun x hx => by
        simp only [shed x hx]
        ring, setIntegral_const, smul_eq_mul]
    rw [hW₀, hshed, hfreeze, hhire, hconst]
    linear_combination β * Υ' * hmass

/-- **Nash sharing and the first-order conditions reduce the worker recursions.** Let
$\eta \in (0, 1)$, $\beta \in (0, 1)$, $c \ge 0$, $q \in (0, 1)$, $f \in [0, 1]$ and
$b, \Upsilon' \in \mathbb{R}$. Let $G$ be a probability distribution on $[0, \infty)$ (a probability
measure on $\mathbb{R}$ with $G((-\infty, 0)) = 0$), and let $0 \le R \le R_v$ be thresholds. Let
$J$ and $W$ be functions of next period's productivity $x'$ on $[R, R_v]$, $W^s$ a function on
$[0, R)$ and $W^h$ a function on $(R_v, \infty)$, all integrable against $G$ on these ranges, and
assume the sharing identities

* $W^h(x') - \Upsilon' = \frac{\eta}{1 - \eta} \frac{c}{q}$ for $x' > R_v$ (hiring firms),
* $W^s(x') = \Upsilon'$ for $0 \le x' < R$ (shedding firms),
* $W(x') - \Upsilon' = \frac{\eta}{1 - \eta} J(x')$ for $R \le x' \le R_v$ (freezing firms).

Then, for a probability measure $\nu$ supported on $(R_v, \infty)$, a value of unemployment
$\Upsilon = b + \beta [(1 - f) \Upsilon' + f \int W^h \, d\nu]$ satisfies
$\Upsilon = b + \beta \Upsilon' + \beta f \frac{\eta}{1 - \eta} \frac{c}{q}$; and for every
$\tilde s \in [0, 1]$ and real $w$, a value of employment
$W_0 = w + \beta [\int_{[0, R)} (\tilde s \Upsilon' + (1 - \tilde s) W^s) \, dG +
\int_{[R, R_v]} W \, dG + \int_{(R_v, \infty)} W^h \, dG]$ satisfies
$W_0 = w + \beta \Upsilon' + \beta \frac{\eta}{1 - \eta} \int_{(R_v, \infty)} \frac{c}{q} \, dG +
\beta \frac{\eta}{1 - \eta} \int_{[R, R_v]} J \, dG$.

The functions are defined on all of $\mathbb{R}$; only their values on the stated ranges matter.
The ranges of $\eta$, $\beta$, $c$, $q$, $f$ and $\tilde s$ and the integrability of $W$, $W^s$
and $W^h$ are the page's standing assumptions; the proof does not need them. This is
`worker_recursions_of_sharing_identities` specialized to these assumptions.

Source: Derived here from the [Nash sharing and the first-order conditions reduce the worker recursions](https://github.com/facebookresearch/atlas-lean/blob/adf12ef2541ec281ab7806fdd644fb442d57c3ba/graph/roadmap/Economics/labor-and-distribution/bargained-wages-with-decreasing-returns-to-labor/nash-sharing-and-the-first-order-conditions-reduce-the-worker-recursions.md), which credits [M. W. L. Elsby and R. Michaels,
*Marginal jobs, heterogeneous firms, and unemployment flows*, American Economic Journal:
Macroeconomics 5(1) (2013) (Mathematical Appendix, proof of Proposition 1,
(A2)–(A5))][elsby2013marginal] (not read; unverified). -/
public theorem worker_recursions_of_nash_sharing
    (η β c q f b w Υ' R Rv : ℝ) (_hη : η ∈ Ioo 0 1) (_hβ : β ∈ Ioo 0 1) (_hc : 0 ≤ c)
    (_hq : q ∈ Ioo 0 1) (_hf : f ∈ Icc 0 1) (G ν : Measure ℝ) [IsProbabilityMeasure G]
    [IsProbabilityMeasure ν] (hG : G (Iio 0) = 0) (hR : 0 ≤ R) (hRv : R ≤ Rv)
    (hν : ν (Iic Rv) = 0) (J W Ws Wh : ℝ → ℝ) (hJ : IntegrableOn J (Icc R Rv) G)
    (_hW : IntegrableOn W (Icc R Rv) G) (_hWs : IntegrableOn Ws (Ico 0 R) G)
    (_hWh : IntegrableOn Wh (Ioi Rv) G)
    (hire : ∀ x, Rv < x → Wh x - Υ' = η / (1 - η) * (c / q))
    (shed : ∀ x ∈ Ico 0 R, Ws x = Υ')
    (freeze : ∀ x, R ≤ x → x ≤ Rv → W x - Υ' = η / (1 - η) * J x) :
    (∀ Υ, Υ = b + β * ((1 - f) * Υ' + f * ∫ x, Wh x ∂ν) →
      Υ = b + β * Υ' + β * f * (η / (1 - η)) * (c / q)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ W₀, W₀ = w + β * ((∫ x in Ico 0 R, (s * Υ' + (1 - s) * Ws x) ∂G) +
        (∫ x in Icc R Rv, W x ∂G) + ∫ x in Ioi Rv, Wh x ∂G) →
      W₀ = w + β * Υ' + β * (η / (1 - η)) * (∫ _x in Ioi Rv, c / q ∂G) +
        β * (η / (1 - η)) * ∫ x in Icc R Rv, J x ∂G :=
  let h := worker_recursions_of_sharing_identities η β c q f b w Υ' R Rv G ν hG hR hRv hν J W Ws
    Wh hJ hire shed freeze
  ⟨h.1, fun s _ W₀ hW₀ => h.2 s W₀ hW₀⟩

end MetaMathlibExt
