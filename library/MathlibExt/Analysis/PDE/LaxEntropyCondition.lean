/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The Lax entropy condition for scalar conservation laws

Let $u$ be a piecewise $C^1$ weak solution of the scalar conservation law $u_t + f(u)_x = 0$ in one
space dimension, with a jump across a $C^1$ curve $x = \gamma(t)$, left and right traces
$u_-(t) \ne u_+(t)$, and speed $s(t) = \gamma'(t) = (f(u_+(t)) - f(u_-(t)))/(u_+(t) - u_-(t))$.
The shock satisfies the Lax entropy condition at time $t$ if $f'(u_-(t)) > s(t) > f'(u_+(t))$. For
a strictly convex $C^2$ flux this holds exactly when $u_-(t) > u_+(t)$. For a general flux, the
oriented Oleinik E-condition asks that, for every $u$ strictly between $u_-$ and $u_+$,
$(f(u) - f(u_-))/(u - u_-) \ge s \ge (f(u) - f(u_+))/(u - u_+)$: the graph of $f$ lies on or
below the chord through $(u_-, f(u_-))$ and $(u_+, f(u_+))$ when $u_- > u_+$, and on or above it
when $u_- < u_+$.

## Main definitions

* `MathlibExt.Analysis.PDE.ScalarConservationLaw.LaxEntropyCondition`: the Lax entropy condition
  for a jump from $u_-$ to $u_+$.
* `MathlibExt.Analysis.PDE.ScalarConservationLaw.OleinikECondition`: the oriented Oleinik
  E-condition for a jump from $u_-$ to $u_+$.

## Main statements

* `MathlibExt.Analysis.PDE.ScalarConservationLaw.laxEntropyCondition_iff_lt`: for a $C^2$ flux
  with everywhere-positive second derivative, the Lax entropy condition holds exactly when
  $u_+ < u_-$.
* `MathlibExt.Analysis.PDE.ScalarConservationLaw.oleinikECondition_iff_le_chord` and
  `MathlibExt.Analysis.PDE.ScalarConservationLaw.oleinikECondition_iff_chord_le`: the E-condition
  says that the graph of $f$ lies on or below the chord when $u_+ < u_-$, and on or above it when
  $u_- < u_+$.

## Implementation notes

The conditions are stated for the two values $u_-$ and $u_+$ of the traces at one time. The weak
solution, its shock curve and the Rankine–Hugoniot relation $\gamma' = s$ are the setting in
which the page applies them, and are not part of the definitions, which take every function $f$
and every pair of reals. The speed $s$ is the difference quotient of $f$ between the two values;
it is $0$ when $u_- = u_+$ (division by zero gives zero), a case outside the page, where
$u_- \ne u_+$. The derivative $f'$ is `deriv f`, which is $0$ at a point where $f$ is not
differentiable; the page's fluxes are $C^2$ for the Lax condition and $C^1$ for the E-condition.

For a strictly convex flux, the mean value theorem makes the difference quotient between two
points a value of $f'$ at a point strictly between them, and $f'$ is strictly increasing.

## References

* [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2, pp. 544–545)][lax1957hyperbolic]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.ScalarConservationLaw

/-- **Lax entropy condition.** For a function $f : \mathbb{R} \to \mathbb{R}$, the flux, and the
left and right values $u_-$ and $u_+$ of a jump, let $s = (f(u_+) - f(u_-))/(u_+ - u_-)$, the
shock speed of the Rankine–Hugoniot condition. The jump satisfies the Lax entropy condition if
$f'(u_-) > s > f'(u_+)$.

Here $f'(v)$ is the derivative of $f$ at $v$, taken to be $0$ where $f$ is not differentiable,
and $s$ is taken to be $0$ when $u_- = u_+$, so that the condition then reads
$f'(u_-) > 0 > f'(u_-)$ and fails. The page states the condition for a strictly convex $C^2$ flux,
at a time $t$, for the traces $u_-(t) \ne u_+(t)$ of a piecewise $C^1$ weak solution of
$u_t + f(u)_x = 0$ across a $C^1$ curve that moves with speed $s(t)$; the definition takes any
flux and any two values.

Source: [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2,
pp. 544–545)][lax1957hyperbolic] (not read; unverified). -/
def LaxEntropyCondition (f : ℝ → ℝ) (uMinus uPlus : ℝ) : Prop :=
  let s := (f uPlus - f uMinus) / (uPlus - uMinus)
  s < deriv f uMinus ∧ deriv f uPlus < s

/-- **Oriented Oleinik E-condition.** For a function $f : \mathbb{R} \to \mathbb{R}$, the flux,
and the left and right values $u_-$ and $u_+$ of a jump, let
$s = (f(u_+) - f(u_-))/(u_+ - u_-)$. The jump satisfies the oriented Oleinik E-condition if, for
every real $u$ strictly between $u_-$ and $u_+$,

$$\frac{f(u) - f(u_-)}{u - u_-} \ge s \ge \frac{f(u) - f(u_+)}{u - u_+}.$$

When $u_- = u_+$ no real lies strictly between them, so the condition holds; this case is outside
the page, where $u_- \ne u_+$. The page states the condition for $C^1$ fluxes that need not be
convex; the definition takes any flux.

Source: [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2,
pp. 544–545)][lax1957hyperbolic] (not read; unverified). -/
def OleinikECondition (f : ℝ → ℝ) (uMinus uPlus : ℝ) : Prop :=
  let s := (f uPlus - f uMinus) / (uPlus - uMinus)
  ∀ u, min uMinus uPlus < u → u < max uMinus uPlus →
    s ≤ (f u - f uMinus) / (u - uMinus) ∧ (f u - f uPlus) / (u - uPlus) ≤ s

/-- **The Lax entropy condition for a strictly convex flux.** Let $f : \mathbb{R} \to \mathbb{R}$
be twice continuously differentiable with $f''(u) > 0$ for every real $u$. Then a jump from
$u_-$ to $u_+$ satisfies the Lax entropy condition exactly when $u_- > u_+$. The page has
$u_- \ne u_+$; the equivalence holds for every pair of reals.

Source: [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2,
pp. 544–545)][lax1957hyperbolic] (not read; unverified). The proof is derived here. It applies
`exists_deriv_eq_slope` and `strictMono_of_deriv_pos`, with `ContDiff.differentiable`,
`iteratedDeriv_succ`, `iteratedDeriv_one`, `Differentiable.continuous`,
`DifferentiableAt.differentiableWithinAt`, `neg_div_neg_eq` and `lt_trichotomy`. -/
theorem laxEntropyCondition_iff_lt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ∀ u, 0 < iteratedDeriv 2 f u) (uMinus uPlus : ℝ) :
    LaxEntropyCondition f uMinus uPlus ↔ uPlus < uMinus := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hmono : StrictMono (deriv f) := by
    apply strictMono_of_deriv_pos
    intro x
    have h2 : iteratedDeriv 2 f x = deriv (deriv f) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]
    exact hconv x
  have hslope : ∀ {a b : ℝ}, a < b →
      deriv f a < (f b - f a) / (b - a) ∧ (f b - f a) / (b - a) < deriv f b := by
    intro a b hab
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f hab hd.continuous.continuousOn
      (fun x _ => (hd x).differentiableWithinAt)
    rw [← hcd]
    exact ⟨hmono hc.1, hmono hc.2⟩
  have hsymm : (f uPlus - f uMinus) / (uPlus - uMinus) =
      (f uMinus - f uPlus) / (uMinus - uPlus) := by
    rw [← neg_sub (f uMinus), ← neg_sub uMinus, neg_div_neg_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy uPlus uMinus with hlt | heq | hgt
    · exact hlt
    · subst heq
      simp only [sub_self, div_zero] at h1 h2
      exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (not_lt.mpr (hslope hgt).1.le)
  · intro hlt
    have h := hslope hlt
    refine ⟨?_, ?_⟩
    · show (f uPlus - f uMinus) / (uPlus - uMinus) < deriv f uMinus
      rw [hsymm]
      exact h.2
    · show deriv f uPlus < (f uPlus - f uMinus) / (uPlus - uMinus)
      rw [hsymm]
      exact h.1

/-- **The E-condition below the chord.** Let $f : \mathbb{R} \to \mathbb{R}$ and let $u_+ < u_-$,
with $s = (f(u_+) - f(u_-))/(u_+ - u_-)$. Then a jump from $u_-$ to $u_+$ satisfies the oriented
Oleinik E-condition exactly when the graph of $f$ lies on or below the chord through
$(u_-, f(u_-))$ and $(u_+, f(u_+))$ between these points: $f(u) \le f(u_-) + s(u - u_-)$ for every
real $u$ with $u_+ < u < u_-$.

Source: [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2,
pp. 544–545)][lax1957hyperbolic] (not read; unverified). The proof is derived here. It applies
`le_div_iff_of_neg` and `div_le_iff₀`, with `div_mul_cancel₀`, `min_eq_right`, `max_eq_left`,
`sub_ne_zero`, `sub_neg` and `sub_pos`. -/
theorem oleinikECondition_iff_le_chord {f : ℝ → ℝ} {uMinus uPlus : ℝ} (h : uPlus < uMinus) :
    OleinikECondition f uMinus uPlus ↔ ∀ u, uPlus < u → u < uMinus →
      f u ≤ f uMinus + (f uPlus - f uMinus) / (uPlus - uMinus) * (u - uMinus) := by
  set s := (f uPlus - f uMinus) / (uPlus - uMinus) with hs_def
  have hs : s * (uPlus - uMinus) = f uPlus - f uMinus :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)
  have hmin : min uMinus uPlus = uPlus := min_eq_right h.le
  have hmax : max uMinus uPlus = uMinus := max_eq_left h.le
  unfold OleinikECondition
  simp only [hmin, hmax]
  constructor
  · intro H u hu1 hu2
    have h1 := (H u hu1 hu2).1
    rw [le_div_iff_of_neg (sub_neg.mpr hu2)] at h1
    linarith
  · intro H u hu1 hu2
    have hc := H u hu1 hu2
    refine ⟨?_, ?_⟩
    · rw [le_div_iff_of_neg (sub_neg.mpr hu2)]
      linarith
    · rw [div_le_iff₀ (sub_pos.mpr hu1)]
      nlinarith

/-- **The E-condition above the chord.** Let $f : \mathbb{R} \to \mathbb{R}$ and let $u_- < u_+$,
with $s = (f(u_+) - f(u_-))/(u_+ - u_-)$. Then a jump from $u_-$ to $u_+$ satisfies the oriented
Oleinik E-condition exactly when the graph of $f$ lies on or above the chord through
$(u_-, f(u_-))$ and $(u_+, f(u_+))$ between these points: $f(u_-) + s(u - u_-) \le f(u)$ for every
real $u$ with $u_- < u < u_+$.

Source: [P. D. Lax, *Hyperbolic systems of conservation laws II* (§2,
pp. 544–545)][lax1957hyperbolic] (not read; unverified). The proof is derived here. It applies
`le_div_iff₀` and `div_le_iff_of_neg`, with `div_mul_cancel₀`, `min_eq_left`, `max_eq_right`,
`sub_ne_zero`, `sub_neg` and `sub_pos`. -/
theorem oleinikECondition_iff_chord_le {f : ℝ → ℝ} {uMinus uPlus : ℝ} (h : uMinus < uPlus) :
    OleinikECondition f uMinus uPlus ↔ ∀ u, uMinus < u → u < uPlus →
      f uMinus + (f uPlus - f uMinus) / (uPlus - uMinus) * (u - uMinus) ≤ f u := by
  set s := (f uPlus - f uMinus) / (uPlus - uMinus) with hs_def
  have hs : s * (uPlus - uMinus) = f uPlus - f uMinus :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have hmin : min uMinus uPlus = uMinus := min_eq_left h.le
  have hmax : max uMinus uPlus = uPlus := max_eq_right h.le
  unfold OleinikECondition
  simp only [hmin, hmax]
  constructor
  · intro H u hu1 hu2
    have h1 := (H u hu1 hu2).1
    rw [le_div_iff₀ (sub_pos.mpr hu1)] at h1
    linarith
  · intro H u hu1 hu2
    have hc := H u hu1 hu2
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (sub_pos.mpr hu1)]
      linarith
    · rw [div_le_iff_of_neg (sub_neg.mpr hu2)]
      nlinarith

end MathlibExt.Analysis.PDE.ScalarConservationLaw
