/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.SylvesterCriterion
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic stability of the delay-free observer for the SIR model

In the normalized SIR model with transmission rate $\beta(t) > 0$, the delay-free observer with
gains $\alpha_1, \alpha_2$ has, to first order, error dynamics $\dot{\tilde x} = \beta(t) A(t)
\tilde x$, where $A(t)$ is `errorMatrix α₁ α₂ (S t) (I t)` along the trajectory.

* `errorMatrix`: the error matrix at a state $(S, I)$.
* `IsQuadraticallyStable`: one positive definite $P$ gives $A^{\mathsf T} P + P A$ negative
  definite for every matrix $A$ of a family.
* `errorMatrix_isQuadraticallyStable`: for $\alpha_1 > 1/(4\sqrt2)$ and
  $\alpha_2 > (\alpha_1^2 + 1)/(4\sqrt2\,\alpha_1 - 1)$, the matrices $\beta A$ with $\beta > 0$,
  $S, I \ge 0$ and $S + I \le 1$ form a quadratically stable family.

The proof exhibits the matrix $P$, explicit in $\alpha_1$ and $\alpha_2$, and checks it with
Sylvester's criterion `Matrix.posDef_iff_leadingPrincipalMinors_pos`.
-/

public section

open Matrix

namespace Domains.Biology.Epidemiology.SIRObserverStability

/-- **Error matrix of the delay-free SIR observer.** For observer gains $\alpha_1, \alpha_2$ and a
state with susceptible fraction $S$ and infected fraction $I$, the error matrix is

$$A = \begin{pmatrix} -\alpha_1 & 1 \\ -\alpha_2 - S I & -I \end{pmatrix}.$$

Source: as defined on the repository page [Observer-based predictor for an SIR model with delayed
control and
measurement](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/observer-based-prediction-for-delayed-sir-control/observer-based-predictor-for-sir-with-delays.md),
which credits [F. Castaños and S. Mondié, *Observer-based predictor for a
susceptible-infectious-recovered model with delays: An optimal-control case study* (Section 4,
Proposition 1)][castanosMondie2021observer] (not read; unverified). -/
def errorMatrix (α₁ α₂ S I : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-α₁, 1; -α₂ - S * I, -I]

/-- **Quadratic stability of a family of matrices.** A family $\mathcal A$ of real $n \times n$
matrices is quadratically stable when a single positive definite matrix $P$ makes
$A^{\mathsf T} P + P A$ negative definite for every $A \in \mathcal A$.

Source: as defined on the repository page [Observer-based predictor for an SIR model with delayed
control and
measurement](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/observer-based-prediction-for-delayed-sir-control/observer-based-predictor-for-sir-with-delays.md),
which credits [F. Castaños and S. Mondié, *Observer-based predictor for a
susceptible-infectious-recovered model with delays: An optimal-control case study* (Section 4,
Proposition 1)][castanosMondie2021observer] (not read; unverified). -/
def IsQuadraticallyStable {n : ℕ} (𝒜 : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ ∀ A ∈ 𝒜, (-(Aᵀ * P + P * A)).PosDef

/-- **Quadratic stability of the delay-free SIR observer.** Let the observer gains satisfy

$$\alpha_1 > \frac{1}{4\sqrt2}, \qquad \alpha_2 > \frac{\alpha_1^2 + 1}{4\sqrt2\,\alpha_1 - 1}.$$

Then the error matrices $\beta A$, with $A = \begin{pmatrix} -\alpha_1 & 1 \\ -\alpha_2 - S I & -I
\end{pmatrix}$, over all transmission rates $\beta > 0$ and all states with $S, I \ge 0$ and
$S + I \le 1$, form a quadratically stable family: one positive definite $P$ makes
$(\beta A)^{\mathsf T} P + P (\beta A)$ negative definite for all of them, so $x^{\mathsf T} P x$ is
a common quadratic Lyapunov function of the systems $\dot x = \beta(t) A(t) x$ whose matrices
$\beta(t) A(t)$ stay in this family.

The explicit matrix $P$, with $B = \alpha_2 + \tfrac18$, has entries $128 \alpha_1 B^2 - \alpha_1$,
$-1$, $-1$ and $128 \alpha_1 B$; it is derived here.

Source: as stated on the repository page [Observer-based predictor for an SIR model with delayed
control and
measurement](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/observer-based-prediction-for-delayed-sir-control/observer-based-predictor-for-sir-with-delays.md),
which credits [F. Castaños and S. Mondié, *Observer-based predictor for a
susceptible-infectious-recovered model with delays: An optimal-control case study* (Section 4,
Proposition 1)][castanosMondie2021observer] (not read; unverified). -/
theorem errorMatrix_isQuadraticallyStable {α₁ α₂ : ℝ} (h₁ : 1 / (4 * Real.sqrt 2) < α₁)
    (h₂ : (α₁ ^ 2 + 1) / (4 * Real.sqrt 2 * α₁ - 1) < α₂) :
    IsQuadraticallyStable {A | ∃ β S I : ℝ, 0 < β ∧ 0 ≤ S ∧ 0 ≤ I ∧ S + I ≤ 1 ∧
      A = β • errorMatrix α₁ α₂ S I} := by
  set s := Real.sqrt 2 with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by nlinarith
  set a := α₁
  set b := α₂
  have ha4 : 1 < 4 * s * a := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * s)).1 h₁
    linarith
  have ha : 0 < a := by nlinarith
  have hb' : a ^ 2 + 1 < b * (4 * s * a - 1) := (div_lt_iff₀ (by linarith)).1 h₂
  have hb : 0 < b := by
    by_contra hb
    push Not at hb
    nlinarith [sq_nonneg a, mul_nonneg (neg_nonneg.2 hb) (by linarith : (0 : ℝ) ≤ 4 * s * a - 1)]
  -- the key inequality `64 X² > a² + b + 1/4` for `X = a (b + 1/8)`
  set B := b + 1 / 8 with hB
  set X := a * B with hX
  have hz : 1 < 4 * s * (a * b) := by nlinarith
  have hXz : a * b ≤ X := by rw [hX, hB]; nlinarith
  have hI : a ^ 2 + b + 1 / 4 < 64 * X ^ 2 := by
    have h4 : a ^ 2 + b + 1 < 4 * s * (a * b) := by nlinarith
    have hz0 : 0 < a * b := by positivity
    -- `64 (ab)² ≥ 4√2 ab` because `ab > 1/(4√2) ≥ √2/16`
    have h64 : 4 * s * (a * b) ≤ 64 * (a * b) ^ 2 := by nlinarith
    nlinarith [mul_le_mul hXz hXz hz0.le (hz0.le.trans hXz)]
  have hX0 : 0 < X := by positivity
  have hX16 : 1 / 16 < X := by nlinarith
  set p := 128 * a * B ^ 2 - a with hp
  set r := 128 * a * B with hr
  have hB8 : 1 / 8 ≤ B := by rw [hB]; linarith
  have hp0 : 0 < p := by rw [hp]; nlinarith
  have hpr : (-1) ^ 2 < p * r := by
    have h1 : a ≤ p := by rw [hp]; nlinarith
    have h2 : 128 * a * X ≤ p * r := by
      rw [hr, hX]; nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 128 * a * B)]
    have h3 : 1 < 128 * a * X := by nlinarith
    nlinarith
  -- Sylvester's criterion for the `2 × 2` matrices below
  refine ⟨!![p, -1; -1, r], (posDef_iff_leadingPrincipalMinors_pos 2 _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)).2 fun k hk => ?_, ?_⟩
  · interval_cases k
    · simp [leadingPrincipalSubmatrix]
    · simpa [leadingPrincipalSubmatrix, det_unique] using hp0
    · rw [leadingPrincipalSubmatrix_self, det_fin_two_of]; linarith
  · clear_value p r X B
    rintro A ⟨β, S, I, hβ, hS, hI0, hSI, rfl⟩
    -- the form `-(Aᵀ P + P A)` for `A = β E`
    have hc0 : 0 ≤ S * I := mul_nonneg hS hI0
    have hc : S * I ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (S - I), mul_nonneg (add_nonneg hS hI0) (sub_nonneg.2 hSI), hSI]
    have hd : I ≤ 1 := by linarith only [hSI, hS]
    have hmat : -((β • errorMatrix a b S I)ᵀ * !![p, -1; -1, r] +
        !![p, -1; -1, r] * (β • errorMatrix a b S I)) =
        !![β * (2 * (a * p - b - S * I)), β * (-(p + a + I - (b + S * I) * r));
          β * (-(p + a + I - (b + S * I) * r)), β * (2 * (1 + r * I))] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [errorMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmat]
    clear hmat
    have hpa : p + a = r * (b + 1 / 8) := by simp only [hp, hr, hB]; ring
    have hN12 : p + a + I - (b + S * I) * r = r * (1 / 8 - S * I) + I := by
      linear_combination hpa
    rw [hN12]
    have hap : a * p = 128 * X ^ 2 - a ^ 2 := by simp only [hp, hX]; ring
    have hN11 : 128 * X ^ 2 < 2 * (a * p - b - S * I) := by
      rw [hap]; linarith only [hI, hc]
    have h00 : 0 < β * (2 * (a * p - b - S * I)) :=
      mul_pos hβ (by linarith only [hN11, sq_nonneg X])
    suffices hdet : (β * -(r * (1 / 8 - S * I) + I)) ^ 2 <
        β * (2 * (a * p - b - S * I)) * (β * (2 * (1 + r * I))) by
      refine (posDef_iff_leadingPrincipalMinors_pos 2 _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl)).2 fun k hk => ?_
      interval_cases k
      · simp [leadingPrincipalSubmatrix]
      · simpa [leadingPrincipalSubmatrix, det_unique] using h00
      · rw [leadingPrincipalSubmatrix_self, det_fin_two_of]; linarith
    -- the determinant: `d (32768 X³ - 32 X - d) ≥ 0`, strict at `d = 0`
    have hr' : r = 128 * X := by rw [hr, hX]; ring
    have hbound : |r * (1 / 8 - S * I) + I| ≤ 16 * X + I := by
      have hXc : 0 ≤ X * (S * I) := mul_nonneg hX0.le hc0
      have hXc' : X * (S * I) ≤ X * (1 / 4) := mul_le_mul_of_nonneg_left hc hX0.le
      have e : r * (1 / 8 - S * I) = 16 * X - 128 * (X * (S * I)) := by rw [hr']; ring
      have : |r * (1 / 8 - S * I)| ≤ 16 * X := by
        rw [e, abs_le]; constructor <;> linarith only [hXc, hXc', hX0]
      calc |r * (1 / 8 - S * I) + I| ≤ |r * (1 / 8 - S * I)| + |I| := abs_add_le _ _
        _ ≤ 16 * X + I := by rw [abs_of_nonneg hI0]; linarith only [this]
    have hsq : (r * (1 / 8 - S * I) + I) ^ 2 ≤ (16 * X + I) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have hYX : 64 * X ^ 2 < a * p - b - S * I := by rw [hap]; linarith only [hI, hc]
    have hmain : (16 * X + I) ^ 2 < (2 * (a * p - b - S * I)) * (2 * (1 + r * I)) := by
      rw [hr']
      have h32 : 0 ≤ I * (32768 * X ^ 3 - 32 * X - I) := by
        refine mul_nonneg hI0 ?_
        have hX2 : 1 / 256 < X ^ 2 := by nlinarith only [hX16, hX0]
        have : 128 * X ≤ 32768 * X ^ 3 := by
          have e : 32768 * X ^ 3 = 128 * X * (256 * X ^ 2) := by ring
          rw [e]
          have : 1 ≤ 256 * X ^ 2 := by linarith only [hX2]
          nlinarith only [this, hX0]
        linarith only [this, hX16, hd]
      have hpos : 0 < 1 + 128 * X * I := by positivity
      have hlt := mul_lt_mul_of_pos_right hYX hpos
      have e1 : (16 * X + I) ^ 2 = 256 * X ^ 2 * (1 + 128 * X * I) -
          I * (32768 * X ^ 3 - 32 * X - I) := by ring
      have e2 : 2 * (a * p - b - S * I) * (2 * (1 + 128 * X * I)) =
          4 * ((a * p - b - S * I) * (1 + 128 * X * I)) := by ring
      rw [e1, e2]
      linarith only [hlt, h32]
    have hβ2 : 0 < β ^ 2 := by positivity
    have e3 : (β * -(r * (1 / 8 - S * I) + I)) ^ 2 = β ^ 2 * (r * (1 / 8 - S * I) + I) ^ 2 := by
      ring
    have e4 : β * (2 * (a * p - b - S * I)) * (β * (2 * (1 + r * I))) =
        β ^ 2 * ((2 * (a * p - b - S * I)) * (2 * (1 + r * I))) := by ring
    rw [e3, e4]
    exact mul_lt_mul_of_pos_left (hsq.trans_lt hmain) hβ2

end Domains.Biology.Epidemiology.SIRObserverStability
