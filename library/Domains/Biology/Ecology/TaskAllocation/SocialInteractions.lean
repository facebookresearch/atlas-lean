/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TaskAllocation.TwoTask
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The effect of social interactions on task allocation

For two task groups, the inside task `0` with mortality `μ₁` and the outside task `1` with mortality
`μ₂ > μ₁`, `s = 2` and `f(N_c(μ₂), μ₂) < 0`, Kang and Theraulaz compare the inside allocation of
their model with the one of the model without social switching (not read; unverified), in which
workers change tasks only through recruitment and mortality. With `D̂ i = γ i / (θ i α i)` and
`κ = μ₁ D̂₂ / (μ₂ D̂₁)`, the equilibria with workers of the model without social switching have the
inside allocation `x₁ᴺˢ = 1 / (1 + √κ)`. When `μ₁ / μ₂ ≠ D̂₂ / D̂₁`, the inside allocation of the
full model lies strictly between `x₁ᴺˢ` and `x₁ˢᴵ = 1 / (1 + D̂₂ / D̂₁)`, the zero in `(0, 1)` of
the contribution of social switching to the allocation equation.

## Main results

* `ResponseThresholdColony.social_interactions_effect`: the theorem.

## Implementation notes

`ResponseThresholdColony.noSocialField`, the field of `ResponseThresholdColony.colonyField`
without the switching term `x i (D i / θ i - ∑ j, x j D j / θ j) / Σ`, is an undocumented part of
the statement, with `stateSpace`, `ResponseThresholdColony.Positive`,
`ResponseThresholdColony.relativeDemand` and the condition `f(N_c(μ₂), μ₂) < 0` of
`ResponseThresholdColony.two_task_allocation`.

* **Without social switching.** At an equilibrium with workers, `D i = γ i / (α i x i)` and the
  recruitment equals `μ = μ₁ x₁ + μ₂ x₂`, so the equation for `x₁` reads
  `μ D̂₁ / x₁ = μ₁ x₁ Σ`; with `x₂ = 1 - x₁` it gives `μ₂ D̂₁ x₂ = μ₁ D̂₂ x₁ · x₁ / x₂`, that is
  `(1 - x₁)² = κ x₁²`. An equilibrium with this allocation is the point with the demands
  `γ i / (α i x i)` and a colony size at which the recruitment equals `μ`, which exists since
  `μ < μ₂` and `f(N_c(μ₂), μ₂) < 0`.
* **With social switching.** `ResponseThresholdColony.two_task_allocation` gives the equilibria
  with workers and their inside allocation `x₁*`, the root in `(0, 1)` of the allocation equation.
  The equation divided by `x (1 - x)`, `allocationGap`, strictly decreases on `(0, 1)`; at `x₁ᴺˢ`
  it equals `-SI(x₁ᴺˢ) / (x₁ᴺˢ (1 - x₁ᴺˢ))`, and at `x₁ˢᴵ` it has the sign of
  `(1 - x₁ˢᴵ)² - κ (x₁ˢᴵ)²`, which places `x₁*`.

## References

* Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect colonies*,
  Bull. Math. Biol. 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>; numbering of
  arXiv:1511.04769v1: Section 3, Model (8), Lemma 3.3 and Theorem 3.3 (not read; unverified).
-/

@[expose] public section

open Set

namespace Domains.Biology.Ecology.TaskAllocation

namespace ResponseThresholdColony

section General

variable {ι : Type*} (P : ResponseThresholdColony ι)

-- The vector field of the model without social switching, the source's Model (8): the field of
-- `colonyField` without the switching term `x i (D i / θ i - ∑ j, x j D j / θ j) / Σ`.
@[nolint docBlame]
noncomputable def noSocialField [Fintype ι] (z : ℝ × (ι → ℝ) × (ι → ℝ)) :
    ℝ × (ι → ℝ) × (ι → ℝ) :=
  (z.1 * (P.recruitment z.1 - ∑ j, P.μ j * z.2.1 j),
    fun i => P.recruitment z.1 * (z.2.2 i / P.θ i / P.totalStimulus z.2.2 - z.2.1 i) -
      P.μ i * z.2.1 i + z.2.1 i * ∑ j, P.μ j * z.2.1 j,
    fun i => z.1 * (P.γ i - P.α i * z.2.1 i * z.2.2 i))

end General

variable {P : ResponseThresholdColony (Fin 2)}

/-! ### Two comparisons on `(0, 1)` -/

private theorem one_sub_sq_sub (κ x : ℝ) (hκ : 0 ≤ κ) :
    (1 - x) ^ 2 - κ * x ^ 2 = (1 - (1 + √κ) * x) * (1 - x + √κ * x) := by
  linear_combination x ^ 2 * Real.sq_sqrt hκ

-- For `x ∈ (0, 1)`, `(1 - x)² < κ x²` exactly when `1 / (1 + √κ) < x`.
private theorem sq_lt_iff {κ x : ℝ} (hκ : 0 ≤ κ) (hx : x ∈ Ioo 0 1) :
    (1 - x) ^ 2 < κ * x ^ 2 ↔ 1 / (1 + √κ) < x := by
  have hs := Real.sqrt_nonneg κ
  have hpos : 0 < 1 - x + √κ * x := by nlinarith [hx.1, hx.2]
  rw [← sub_neg, one_sub_sq_sub κ x hκ, mul_neg_iff, div_lt_iff₀ (by linarith)]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, hpos⟩

-- For `x ∈ (0, 1)`, `κ x² < (1 - x)²` exactly when `x < 1 / (1 + √κ)`.
private theorem lt_sq_iff {κ x : ℝ} (hκ : 0 ≤ κ) (hx : x ∈ Ioo 0 1) :
    κ * x ^ 2 < (1 - x) ^ 2 ↔ x < 1 / (1 + √κ) := by
  have hs := Real.sqrt_nonneg κ
  have hpos : 0 < 1 - x + √κ * x := by nlinarith [hx.1, hx.2]
  rw [← sub_pos, one_sub_sq_sub κ x hκ, lt_div_iff₀ (by linarith)]
  constructor
  · intro h
    have := (pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_right (fun h' => by linarith [h'.2])
    linarith [this.1]
  · intro h
    exact mul_pos (by linarith) hpos

-- `1 / (1 + √κ)` lies in `(0, 1)` for `κ > 0`, and `1 - 1 / (1 + √κ) = √κ / (1 + √κ)`.
private theorem inv_one_add_sqrt_facts {κ : ℝ} (hκ : 0 < κ) :
    1 / (1 + √κ) ∈ Ioo 0 1 ∧ 1 - 1 / (1 + √κ) = √κ * (1 / (1 + √κ)) := by
  have hs := Real.sqrt_pos.2 hκ
  refine ⟨⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
  field_simp
  ring

-- The sign of `x (1 - x) / μ₂ ((1 + ρ) x - 1)` on `(0, 1)`.
private theorem si_pos_iff {μ₂ ρ x : ℝ} (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) (hx : x ∈ Ioo 0 1) :
    0 < x * (1 - x) / μ₂ * ((1 + ρ) * x - 1) ↔ 1 / (1 + ρ) < x := by
  have hc : 0 < x * (1 - x) / μ₂ := div_pos (mul_pos hx.1 (sub_pos.2 hx.2)) hμ₂
  rw [mul_pos_iff_of_pos_left hc, sub_pos, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

private theorem si_neg_iff {μ₂ ρ x : ℝ} (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) (hx : x ∈ Ioo 0 1) :
    x * (1 - x) / μ₂ * ((1 + ρ) * x - 1) < 0 ↔ x < 1 / (1 + ρ) := by
  have hc : 0 < x * (1 - x) / μ₂ := div_pos (mul_pos hx.1 (sub_pos.2 hx.2)) hμ₂
  rw [lt_div_iff₀ (by linarith)]
  constructor
  · intro h
    by_contra hcon
    have := mul_nonneg hc.le (by linarith : 0 ≤ (1 + ρ) * x - 1)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hc (by linarith)

private theorem sq_lt_mul_iff {ρ c : ℝ} (hρ : 0 < ρ) : ρ ^ 2 < c * ρ ↔ ρ < c := by
  constructor <;> intro h <;> nlinarith

private theorem mul_lt_sq_iff {ρ c : ℝ} (hρ : 0 < ρ) : c * ρ < ρ ^ 2 ↔ c < ρ := by
  constructor <;> intro h <;> nlinarith

/-! ### The model without social switching -/

-- At an equilibrium with workers of the model without social switching, the recruitment equals
-- the allocation-weighted mortality and `D i = γ i / (α i x i)`.
private theorem noSocial_relations {ι : Type*} [Fintype ι] {Q : ResponseThresholdColony ι}
    (hP : Q.Positive) {w : ℝ × (ι → ℝ) × (ι → ℝ)} (hw : Q.noSocialField w = 0) (hN : w.1 ≠ 0) :
    Q.recruitment w.1 = ∑ j, Q.μ j * w.2.1 j ∧
      ∀ i, w.2.1 i ≠ 0 ∧ w.2.2 i = Q.γ i / (Q.α i * w.2.1 i) := by
  have h1 : w.1 * (Q.recruitment w.1 - ∑ j, Q.μ j * w.2.1 j) = 0 := congrArg Prod.fst hw
  have h3 : ∀ i, w.1 * (Q.γ i - Q.α i * w.2.1 i * w.2.2 i) = 0 := fun i =>
    congrFun (congrArg (fun z : ℝ × (ι → ℝ) × (ι → ℝ) => z.2.2) hw) i
  refine ⟨by have := (mul_eq_zero.1 h1).resolve_left hN; linarith, fun i => ?_⟩
  have h := (mul_eq_zero.1 (h3 i)).resolve_left hN
  have hγ := hP.2.2.2.2.2.1 i
  have hα := hP.2.2.2.2.2.2 i
  have hx : w.2.1 i ≠ 0 := fun hx => by
    rw [hx, mul_zero, zero_mul, sub_zero] at h
    linarith
  refine ⟨hx, ?_⟩
  rw [eq_div_iff (mul_ne_zero hα.ne' hx)]
  linarith

-- Every equilibrium with workers in the state space of the model without social switching has
-- the inside allocation `1 / (1 + √κ)`.
private theorem noSocial_allocation (hP : P.Positive) {w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hws : w ∈ stateSpace (Fin 2)) (hN : w.1 ≠ 0) (hw : P.noSocialField w = 0) :
    w.2.1 0 = 1 / (1 + √(P.μ 0 * P.relativeDemand 1 / (P.μ 1 * P.relativeDemand 0))) ∧
      w.2.1 1 = 1 - 1 / (1 + √(P.μ 0 * P.relativeDemand 1 / (P.μ 1 * P.relativeDemand 0))) := by
  obtain ⟨hrec, hrel⟩ := noSocial_relations hP hw hN
  obtain ⟨-, hxnn, hsum, -⟩ := hws
  obtain ⟨-, -, -, hμ, hθ, hγ, hα⟩ := hP
  rw [Fin.sum_univ_two] at hsum hrec
  set x₀ := w.2.1 0 with hx₀def
  set x₁ := w.2.1 1 with hx₁def
  have hx₀ : 0 < x₀ := lt_of_le_of_ne (hxnn 0) (hrel 0).1.symm
  have hx₁ : 0 < x₁ := lt_of_le_of_ne (hxnn 1) (hrel 1).1.symm
  -- The `x₀` component of the field, with the equilibrium demands.
  have h0 : (P.noSocialField w).2.1 0 = 0 := by rw [hw]; rfl
  simp only [noSocialField, totalStimulus, Fin.sum_univ_two, hrec, (hrel 0).2, (hrel 1).2] at h0
  rw [← hx₀def, ← hx₁def] at h0
  set a := P.γ 0 / (P.α 0 * x₀) / P.θ 0 with ha
  set b := P.γ 1 / (P.α 1 * x₁) / P.θ 1 with hb
  have ha0 : 0 < a := by have := hγ 0; have := hα 0; have := hθ 0; positivity
  have hb0 : 0 < b := by have := hγ 1; have := hα 1; have := hθ 1; positivity
  -- `μ₂ x₂ a = μ₁ x₁ b`.
  have key : P.μ 1 * x₁ * a = P.μ 0 * x₀ * b := by
    have hab : a + b ≠ 0 := by positivity
    field_simp at h0
    nlinarith [h0]
  have hD0 : P.relativeDemand 0 = x₀ * a := by
    unfold relativeDemand
    rw [ha]
    have := (hθ 0).ne'; have := (hα 0).ne'; have := hx₀.ne'
    field_simp
  have hD1 : P.relativeDemand 1 = x₁ * b := by
    unfold relativeDemand
    rw [hb]
    have := (hθ 1).ne'; have := (hα 1).ne'; have := hx₁.ne'
    field_simp
  have hκ : P.μ 0 * P.relativeDemand 1 / (P.μ 1 * P.relativeDemand 0) = (x₁ / x₀) ^ 2 := by
    have := hμ 1
    rw [hD0, hD1, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(x₁ * x₀)) * key
  rw [hκ, Real.sqrt_sq (div_nonneg hx₁.le hx₀.le)]
  have hx0 : x₀ = 1 / (1 + x₁ / x₀) := by
    field_simp
    linarith
  exact ⟨hx0, by rw [← hx0]; linarith⟩

-- The point with colony size `N`, inside allocation `x` and the equilibrium demands is an
-- equilibrium of the model without social switching when the recruitment there equals
-- `μ₁ x + μ₂ (1 - x)` and `μ₂ D̂₁ (1 - x)² = μ₁ D̂₂ x²`.
private theorem noSocialField_twoTaskPoint_eq_zero (hP : P.Positive) {N x : ℝ} (hx : x ∈ Ioo 0 1)
    (hΦ : P.recruitment N = P.μ 0 * x + P.μ 1 * (1 - x))
    (hroot : P.μ 1 * P.relativeDemand 0 * (1 - x) ^ 2 = P.μ 0 * P.relativeDemand 1 * x ^ 2) :
    P.noSocialField (P.twoTaskPoint N x) = 0 := by
  obtain ⟨-, -, -, hμ, hθ, hγ, hα⟩ := hP
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have ha0 : 0 < P.γ 0 / (P.α 0 * x) / P.θ 0 := by
    have := hγ 0; have := hα 0; have := hθ 0; have := hx.1; positivity
  have hb0 : 0 < P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1 := by
    have := hγ 1; have := hα 1; have := hθ 1; have := sub_pos.2 hx.2; positivity
  have hD0 : P.relativeDemand 0 = x * (P.γ 0 / (P.α 0 * x) / P.θ 0) := by
    unfold relativeDemand
    have := (hθ 0).ne'; have := (hα 0).ne'
    field_simp
  have hD1 : P.relativeDemand 1 = (1 - x) * (P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1) := by
    unfold relativeDemand
    have := (hθ 1).ne'; have := (hα 1).ne'
    field_simp
  rw [hD0, hD1] at hroot
  -- With `a = D₁ / θ₁` and `b = D₂ / θ₂` at the point: `μ₂ (1 - x) a = μ₁ x b`.
  have hc : (P.noSocialField (P.twoTaskPoint N x)).2.1 0 = 0 ∧
      (P.noSocialField (P.twoTaskPoint N x)).2.1 1 = 0 := by
    simp only [noSocialField, twoTaskPoint, totalStimulus, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hΦ]
    generalize P.γ 0 / (P.α 0 * x) / P.θ 0 = a at hroot ha0 ⊢
    generalize P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1 = b at hroot hb0 ⊢
    have key : P.μ 1 * (1 - x) * a = P.μ 0 * x * b := by
      have hxx : x * (1 - x) ≠ 0 := mul_ne_zero hx0 hx1
      have : (P.μ 1 * (1 - x) * a - P.μ 0 * x * b) * (x * (1 - x)) = 0 := by
        linear_combination hroot
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hxx)
    have hinv : (a + b) * (a + b)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    constructor
    · linear_combination (a + b)⁻¹ * key + P.μ 0 * x * hinv
    · linear_combination (-(a + b)⁻¹) * key + P.μ 1 * (1 - x) * hinv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change N * (P.recruitment N - ∑ j, P.μ j * (![x, 1 - x] : Fin 2 → ℝ) j) = 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hΦ, sub_self,
      mul_zero]
  · funext i
    fin_cases i
    · exact hc.1
    · exact hc.2
  · funext i
    fin_cases i
    · change N * (P.γ 0 - P.α 0 * x * (P.γ 0 / (P.α 0 * x))) = 0
      have := (hα 0).ne'
      field_simp
      ring
    · change N * (P.γ 1 - P.α 1 * (1 - x) * (P.γ 1 / (P.α 1 * (1 - x)))) = 0
      have := (hα 1).ne'
      field_simp
      ring

/-! ### The theorem -/

/-- **Effect of social interactions on task allocation.** Let all parameters of a response
threshold colony with two task groups be positive, with the inside task $1$ of mortality $\mu_1$
and the outside task $2$ of mortality $\mu_2 > \mu_1$, Allee exponent $s = 2$ and
$f(N_c(\mu_2), \mu_2) < 0$, and let $\hat D_i = \gamma_i / (\theta_i \alpha_i)$ be the relative
demands. Let

$$
SI(x) = \frac{x (1 - x)}{\mu_2} \Bigl[\Bigl(1 + \frac{\hat D_2}{\hat D_1}\Bigr) x - 1\Bigr],
\qquad x_1^{NS} = \frac{1}{1 + \sqrt{\dfrac{\mu_1 \hat D_2}{\mu_2 \hat D_1}}},
\qquad x_1^{SI} = \frac{1}{1 + \hat D_2 / \hat D_1}.
$$

1. The full model has an equilibrium with workers in the state space, and the inside allocation
   $x_1^R$ of every such equilibrium lies in $(0, 1)$ and solves
   $(1 - x_1)^2 = \frac{\mu_1 \hat D_2}{\mu_2 \hat D_1} x_1^2 + SI(x_1)$.
2. Without the social switching term, the model has an equilibrium with workers in the state
   space, and every such equilibrium has the task allocation $(x_1^{NS}, 1 - x_1^{NS})$. If
   $\mu_1 / \mu_2 > \hat D_1 / \hat D_2$ then $x_1^{NS} < 1 - x_1^{NS}$, and if
   $\mu_1 / \mu_2 < \hat D_1 / \hat D_2$ then $x_1^{NS} > 1 - x_1^{NS}$.
3. $x_1^{SI} \in (0, 1)$ is a zero of $SI$, and on $(0, 1)$, $SI > 0$ exactly above $x_1^{SI}$
   and $SI < 0$ exactly below it. If $\mu_1 / \mu_2 > \hat D_2 / \hat D_1$ then
   $x_1^{NS} < x_1^R < x_1^{SI}$, and if $\mu_1 / \mu_2 < \hat D_2 / \hat D_1$ then
   $x_1^{SI} < x_1^R < x_1^{NS}$.

Here the tasks $1$ and $2$ are the first and second task groups. The full model is the colony's
vector field, and the model without social switching is the same field without the term
$x_i \bigl(D_i / \theta_i - \sum_j x_j D_j / \theta_j\bigr) / \Sigma$ of $x_i'$. An equilibrium with
workers is a point of the state space with a nonzero colony size at which the field vanishes, and
its inside allocation is its share $x_1$.

Source claims: Kang and Theraulaz state Lemma 3.3 for their Model (8), the model without social
switching, whose equation for the allocation writes the recruitment as $r N^{s-1} / (1 + a N^s)$
(not read; unverified); here it is $r N^{s-1} / (b + N^s)$, as in their Model (2) and in the
equation for $N$ of Model (8) (not read; unverified). They state the zero and the signs of $SI$
after their equation (13), and Theorem 3.3 for the inside allocations of the two models (not read;
unverified). Their condition **H** also asks that $N(0) > N_m^-$ (not read; unverified), a condition
on initial values that statements about equilibria do not use.

Source: Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect
colonies*, Bull. Math. Biol. 78 (2016) 879–915; numbering of arXiv:1511.04769v1: Section 3,
Model (8) (p. 8), and Section 3.3, Lemma 3.3 and equation (13) (p. 12) and Theorem 3.3 (p. 13)
(not read; unverified). The existence of an equilibrium with workers of the model without social
switching is derived here. -/
theorem social_interactions_effect (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : P.alleeGap (P.μ 1) (P.criticalSize (P.μ 1)) < 0) :
    let D₁ := P.relativeDemand 0
    let D₂ := P.relativeDemand 1
    let κ := P.μ 0 * D₂ / (P.μ 1 * D₁)
    let SI := fun x : ℝ => x * (1 - x) / P.μ 1 * ((1 + D₂ / D₁) * x - 1)
    let xNS := 1 / (1 + √κ)
    let xSI := 1 / (1 + D₂ / D₁)
    ((∃ w ∈ stateSpace (Fin 2), w.1 ≠ 0 ∧ P.colonyField w = 0) ∧
      ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P.colonyField w = 0 →
        w.2.1 0 ∈ Ioo 0 1 ∧ (1 - w.2.1 0) ^ 2 = κ * w.2.1 0 ^ 2 + SI (w.2.1 0)) ∧
    ((∃ w ∈ stateSpace (Fin 2), w.1 ≠ 0 ∧ P.noSocialField w = 0) ∧
      (∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P.noSocialField w = 0 →
        w.2.1 0 = xNS ∧ w.2.1 1 = 1 - xNS) ∧
      (D₁ / D₂ < P.μ 0 / P.μ 1 → xNS < 1 - xNS) ∧
      (P.μ 0 / P.μ 1 < D₁ / D₂ → 1 - xNS < xNS)) ∧
    (xSI ∈ Ioo 0 1 ∧ SI xSI = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, (0 < SI x ↔ xSI < x) ∧ (SI x < 0 ↔ x < xSI)) ∧
      (D₂ / D₁ < P.μ 0 / P.μ 1 → ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P.colonyField w = 0 →
        xNS < w.2.1 0 ∧ w.2.1 0 < xSI) ∧
      (P.μ 0 / P.μ 1 < D₂ / D₁ → ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P.colonyField w = 0 →
        xSI < w.2.1 0 ∧ w.2.1 0 < xNS)) := by
  intro D₁ D₂ κ SI xNS xSI
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, -, -, -⟩ := hP'
  have hD₁ : 0 < D₁ := relativeDemand_pos hP 0
  have hD₂ : 0 < D₂ := relativeDemand_pos hP 1
  have hρ : 0 < D₂ / D₁ := div_pos hD₂ hD₁
  have hκ : 0 < κ := div_pos (mul_pos (hμp 0) hD₂) (mul_pos (hμp 1) hD₁)
  have hκρ : κ = P.μ 0 * (D₂ / D₁) / P.μ 1 := by
    simp only [κ]
    field_simp
  obtain ⟨hNS, hNS1⟩ := inv_one_add_sqrt_facts hκ
  have hSI : xSI ∈ Ioo 0 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  -- The full model, from `two_task_allocation`.
  have hfull := two_task_allocation hP hs hμ hH
  obtain ⟨⟨hx₁, hiff⟩, ⟨hNm, hNlt, hmemP, heqP, -, -, hall⟩, -, -, -, -⟩ := hfull
  set x₁ := insideAllocation (P.μ 0) (P.μ 1) (D₂ / D₁) with hx₁def
  -- Every equilibrium with workers of the full model has the inside allocation `x₁`.
  have hfullx : ∀ w ∈ stateSpace (Fin 2), w.1 ≠ 0 → P.colonyField w = 0 → w.2.1 0 = x₁ := by
    intro w hw hN heq
    rcases (hall w hw hN).1 heq with rfl | rfl <;> rfl
  have heq₁ : (1 - x₁) ^ 2 = κ * x₁ ^ 2 + SI x₁ := by
    rw [hκρ]
    exact (hiff x₁ hx₁).2 rfl
  -- The allocation gap at `x₁ᴺˢ` and `x₁ˢᴵ`.
  have hgap := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => allocationGap_mul (μ₁ := P.μ 0)
    (ρ := D₂ / D₁) (hμp 1) hx
  have hgap₁ : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) x₁ = 0 :=
    (allocationGap_eq_zero_iff (hμp 1) hx₁).2 ((hiff x₁ hx₁).2 rfl)
  have hanti := allocationGap_strictAntiOn (hμp 0).le (hμp 1) hρ.le
  have hNSeq : (1 - xNS) ^ 2 = κ * xNS ^ 2 := by
    rw [hNS1, mul_pow, Real.sq_sqrt hκ.le]
  have hgapNS : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xNS * (xNS * (1 - xNS)) = -SI xNS := by
    rw [hgap xNS hNS, ← hκρ, hNSeq]
    ring
  have hgapSI : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xSI * (xSI * (1 - xSI)) =
      (1 - xSI) ^ 2 - κ * xSI ^ 2 := by
    rw [hgap xSI hSI, ← hκρ]
    have : (1 + D₂ / D₁) * xSI - 1 = 0 := by
      simp only [xSI]
      field_simp
      ring
    rw [this, mul_zero, add_zero]
  have hpNS : 0 < xNS * (1 - xNS) := mul_pos hNS.1 (sub_pos.2 hNS.2)
  have hpSI : 0 < xSI * (1 - xSI) := mul_pos hSI.1 (sub_pos.2 hSI.2)
  -- `x₁ᴺˢ` and `x₁ˢᴵ` compare as `D̂₂ / D̂₁` and `μ₁ / μ₂` do.
  have hκ' : κ = P.μ 0 / P.μ 1 * (D₂ / D₁) := by rw [hκρ]; ring
  have hcmp : xNS < xSI ↔ D₂ / D₁ < P.μ 0 / P.μ 1 := by
    simp only [xNS, xSI]
    rw [one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left,
      Real.lt_sqrt hρ.le, hκ', sq_lt_mul_iff hρ]
  have hcmp' : xSI < xNS ↔ P.μ 0 / P.μ 1 < D₂ / D₁ := by
    simp only [xNS, xSI]
    rw [one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left,
      Real.sqrt_lt' hρ, hκ', mul_lt_sq_iff hρ]
  refine ⟨⟨⟨_, hmemP, (hNm.trans hNlt).ne', heqP⟩, fun w hw hN heq => ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    hSI, ?_, fun x hx => ⟨si_pos_iff (hμp 1) hρ hx, si_neg_iff (hμp 1) hρ hx⟩, ?_, ?_⟩
  · rw [hfullx w hw hN heq]
    exact ⟨hx₁, heq₁⟩
  · -- An equilibrium of the model without social switching.
    have hlo : P.μ 0 < P.μ 0 * xNS + P.μ 1 * (1 - xNS) := by
      linear_combination mul_pos (sub_pos.2 hμ) (sub_pos.2 hNS.2)
    have hhi : P.μ 0 * xNS + P.μ 1 * (1 - xNS) < P.μ 1 := by
      linear_combination mul_pos (sub_pos.2 hμ) hNS.1
    have hμpos : 0 < P.μ 0 * xNS + P.μ 1 * (1 - xNS) := (hμp 0).trans hlo
    have hH' : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2 := (alleeGap_criticalSize_neg_iff hs (hμp 1)).1 hH
    have hD : 4 * P.b * (P.μ 0 * xNS + P.μ 1 * (1 - xNS)) ^ 2 < P.r ^ 2 := by
      have h2 := pow_lt_pow_left₀ hhi hμpos.le two_ne_zero
      have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 4 * P.b)
      linarith
    obtain ⟨hNm', hNlt', hiff'⟩ := colonySize_spec hr hb hμpos hD
    have hΦ : P.recruitment (colonySizePlus P.r P.b (P.μ 0 * xNS + P.μ 1 * (1 - xNS))) =
        P.μ 0 * xNS + P.μ 1 * (1 - xNS) := by
      rw [recruitment_of_two hs]
      exact (hiff' _ (hNm'.trans hNlt')).2 (Or.inr rfl)
    refine ⟨_, twoTaskPoint_mem_stateSpace hP (hNm'.trans hNlt').le hNS, (hNm'.trans hNlt').ne',
      noSocialField_twoTaskPoint_eq_zero hP hNS hΦ ?_⟩
    have hκdef : κ = P.μ 0 * P.relativeDemand 1 / (P.μ 1 * P.relativeDemand 0) := rfl
    rw [hNSeq, hκdef]
    generalize xNS ^ 2 = X
    have := (hμp 1).ne'
    have := (relativeDemand_pos hP 0).ne'
    field_simp
  · exact fun w hw hN heq => noSocial_allocation hP hw hN heq
  · intro h
    have h1 : 1 < √κ := by
      rw [Real.lt_sqrt zero_le_one, one_pow, hκ', div_mul_div_comm,
        one_lt_div (mul_pos (hμp 1) hD₁)]
      rw [div_lt_div_iff₀ hD₂ (hμp 1)] at h
      linarith
    rw [hNS1]
    exact lt_mul_of_one_lt_left hNS.1 h1
  · intro h
    have h1 : √κ < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, hκ', div_mul_div_comm,
        div_lt_one (mul_pos (hμp 1) hD₁)]
      rw [div_lt_div_iff₀ (hμp 1) hD₂] at h
      linarith
    rw [hNS1]
    exact mul_lt_of_lt_one_left hNS.1 h1
  · simp only [SI, xSI]
    field_simp
    ring
  · intro hcase w hw hN heq
    have hlt := hcmp.2 hcase
    rw [hfullx w hw hN heq]
    have hgNS : 0 < allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xNS := by
      have hneg : SI xNS < 0 := (si_neg_iff (hμp 1) hρ hNS).2 hlt
      have : 0 < allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xNS * (xNS * (1 - xNS)) := by
        rw [hgapNS]
        linarith
      exact pos_of_mul_pos_left this hpNS.le
    have hgSI : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xSI < 0 := by
      have : (1 - xSI) ^ 2 < κ * xSI ^ 2 := (sq_lt_iff hκ.le hSI).2 hlt
      have : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xSI * (xSI * (1 - xSI)) < 0 := by
        rw [hgapSI]
        linarith
      exact neg_of_mul_neg_left this hpSI.le
    refine ⟨(hanti.lt_iff_gt hx₁ hNS).1 (by rw [hgap₁]; exact hgNS),
      (hanti.lt_iff_gt hSI hx₁).1 (by rw [hgap₁]; exact hgSI)⟩
  · intro hcase w hw hN heq
    have hlt : xSI < xNS := hcmp'.2 hcase
    rw [hfullx w hw hN heq]
    have hgNS : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xNS < 0 := by
      have hpos : 0 < SI xNS := (si_pos_iff (hμp 1) hρ hNS).2 hlt
      have : allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xNS * (xNS * (1 - xNS)) < 0 := by
        rw [hgapNS]
        linarith
      exact neg_of_mul_neg_left this hpNS.le
    have hgSI : 0 < allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xSI := by
      have : κ * xSI ^ 2 < (1 - xSI) ^ 2 := (lt_sq_iff hκ.le hSI).2 hlt
      have : 0 < allocationGap (P.μ 0) (P.μ 1) (D₂ / D₁) xSI * (xSI * (1 - xSI)) := by
        rw [hgapSI]
        linarith
      exact pos_of_mul_pos_left this hpSI.le
    refine ⟨(hanti.lt_iff_gt hx₁ hSI).1 (by rw [hgap₁]; exact hgSI),
      (hanti.lt_iff_gt hNS hx₁).1 (by rw [hgap₁]; exact hgNS)⟩

end ResponseThresholdColony

end Domains.Biology.Ecology.TaskAllocation
