/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability thresholds of the LPAA model of flour beetle populations

The LPAA model of a *Tribolium* population follows larvae $L$, pupae $P$, newly emerged (callow)
adults $A_1$ and mature adults $A_2$ in steps of two weeks:
$L' = b A_2 e^{-c_1 A_2}$, $P' = (1 - \mu_l) L$, $A_1' = (1 - \mu_p) P$ and
$A_2' = A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2$ (`lpaaMap`), where $b$ is the fecundity,
$\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities, and $c_1, c_2$ measure the
cannibalism of eggs and of callow adults by mature adults. Its inherent net reproductive number is
$R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$. This module proves that a box of states is mapped into
itself, that on the nonnegative orthant the extinction state is globally asymptotically stable for
$R_0 < 1$ and unstable for $R_0 > 1$, that for $R_0 > 1$ the model has exactly one positive
equilibrium, with explicit coordinates, and that this equilibrium is locally asymptotically stable
on one range of $R_0$ and attracts every nonzero orbit of the orthant on a smaller range.

## Main definitions

* `lpaaMap`: one step of the LPAA model, on states $(L, P, A_1, A_2) \in \mathbb R^4$.

## Main results

* `mapsTo_lpaaMap`: with $\hat L = b / (e c_1)$, the nonnegative states with $L \le \hat L$,
  $P \le (1 - \mu_l) \hat L$, $A_1 \le \hat A_1 = (1 - \mu_p)(1 - \mu_l) \hat L$ and
  $A_2 \le \hat A_1 / \mu_a + K$, for any $K \ge 0$, are mapped into themselves.
* `lpaaMap_extinction`: if $R_0 < 1$, the extinction state $0$ is locally asymptotically stable
  and attracts every orbit from the nonnegative orthant; if $R_0 > 1$, it is not Lyapunov stable.
* `lpaaMap_eq_self_iff`: for $R_0 > 1$, the fixed points of the model are $0$ and one state $E^*$
  with positive coordinates, $A_2^* = \ln R_0 / (c_1 + c_2)$, $A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$,
  $L^* = b A_2^* e^{-c_1 A_2^*}$ and $P^* = (1 - \mu_l) L^*$.
* `isLocallyAsymptoticallyStableOn_lpaaMap`: $E^*$ is locally asymptotically stable when
  $1 < R_0 < \min\{\exp(1 + c_2/c_1), \exp(((1 - \mu_a)/\mu_a)(1 + c_1/c_2))\}$.
* `lpaaMap_global_stability`: when $1 < R_0 < \min\{e, e c_1 (1 - \mu_a)/(c_2 \mu_a)\}$, $E^*$ is
  locally asymptotically stable on the nonnegative orthant, and every orbit from a nonzero state
  of the orthant tends to $E^*$.

## Implementation notes

* States are vectors `Fin 4 → ℝ` in the order $(L, P, A_1, A_2)$, with the distance of the largest
  coordinate difference. Stability is `MathlibExt.Dynamics.FixedPointStability`'s, relative to the
  nonnegative orthant for the extinction state and to all states for $E^*$.
* For $R_0 < 1$ the proof bounds the model from above by its linearization at $0$ and uses a
  positive linear function $V$ with $V(\text{next state}) \le \rho V$ for some $\rho < 1$; for
  $R_0 > 1$ a positive linear function grows by a factor $\sigma > 1$ near $0$. At $E^*$ the
  linearization is a nonnegative matrix on the stated range, and a weighted largest-coordinate
  distance contracts by a factor $k < 1$ near $E^*$; no Perron–Frobenius or Jury criterion is used.
* For the global stability of $E^*$, the mature adults satisfy the delay equation
  $A_2(t + 4) = (1 - \mu_a) A_2(t + 3) + \beta A_2(t) e^{-c_1 A_2(t) - c_2 A_2(t + 3)}$ with
  $\beta = b (1 - \mu_l)(1 - \mu_p)$; the orbit enters a box on which its right side is
  monotone, and the largest and smallest of four consecutive values, each compared with $A_2^*$,
  converge to $A_2^*$.
* Not stated here: the numerical bifurcation results of the source's Sections 7 and 8.

## References

* S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
  *Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Sections 2
  and 4, Lemma 4.1, Theorems 5.1, 6.1 and 7.1.
* S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, *SIAM Journal on Applied
  Mathematics* 84 (2024), 2300–2320 (not read).
-/

@[expose] public section

namespace Domains.Biology.Ecology.LPAATribolium

open Real Filter Topology Set Function
open MathlibExt.Dynamics.FixedPointStability

/-- **The LPAA model of flour beetle populations.** For a fecundity $b$, larval, pupal and adult
mortalities $\mu_l, \mu_p, \mu_a$ and cannibalism coefficients $c_1, c_2$, one two-week step of the
model sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow adults and mature adults to

$$\big(b A_2 e^{-c_1 A_2},\ (1 - \mu_l) L,\ (1 - \mu_p) P,\
A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2\big).$$

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Section 2, the LPAA
model (2.1), which is stated there for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 \ge 0$; here
the parameters are any real numbers. -/
noncomputable def lpaaMap (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![b * x 3 * exp (-(c₁ * x 3)), (1 - μl) * x 0, (1 - μp) * x 1,
    x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3]

variable {b μl μp μa c₁ c₂ : ℝ}

private theorem lpaaMap_apply_zero (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 0 = b * x 3 * exp (-(c₁ * x 3)) := rfl

private theorem lpaaMap_apply_one (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 1 = (1 - μl) * x 0 := rfl

private theorem lpaaMap_apply_two (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 2 = (1 - μp) * x 1 := rfl

private theorem lpaaMap_apply_three (x : Fin 4 → ℝ) :
    lpaaMap b μl μp μa c₁ c₂ x 3 = x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3 := rfl

-- `s e^{-cs} ≤ 1 / (e c)` for every real `s` and `c > 0`, from Mathlib's `y e^{-y} ≤ e^{-1}`.
private theorem mul_exp_neg_le {c s : ℝ} (hc : 0 < c) : s * exp (-(c * s)) ≤ 1 / (exp 1 * c) := by
  rw [le_div_iff₀ (by positivity)]
  calc s * exp (-(c * s)) * (exp 1 * c) = c * s * exp (-(c * s)) * exp 1 := by ring
    _ ≤ exp (-1) * exp 1 := mul_le_mul_of_nonneg_right (mul_exp_neg_le_exp_neg_one _) (exp_pos 1).le
    _ = 1 := by rw [← exp_add]; simp

-- The nonnegative orthant is mapped into itself.
private theorem lpaaMap_nonneg (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1)
    {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ lpaaMap b μl μp μa c₁ c₂ x i := by
  intro i
  fin_cases i
  · exact mul_nonneg (mul_nonneg hb (hx 3)) (exp_pos _).le
  · exact mul_nonneg (by linarith) (hx 0)
  · exact mul_nonneg (by linarith) (hx 1)
  · exact add_nonneg (mul_nonneg (hx 2) (exp_pos _).le) (mul_nonneg (by linarith) (hx 3))

/-- **A box of states is mapped into itself by the LPAA model.** One step of the LPAA model of a
flour beetle population sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow adults
and mature adults to
$(b A_2 e^{-c_1 A_2}, (1 - \mu_l) L, (1 - \mu_p) P, A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2)$, where $b$
is the fecundity, $\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities and $c_1, c_2$
are the cannibalism coefficients. Let $b \ge 0$, $\mu_l, \mu_p \le 1$, $0 < \mu_a \le 1$, $c_1 > 0$,
$c_2 \ge 0$ and $K \ge 0$, and let $\hat L = b / (e c_1)$, $\hat P = (1 - \mu_l) \hat L$ and
$\hat A_1 = (1 - \mu_p) \hat P$. Then the model maps the set of states with nonnegative coordinates,
$L \le \hat L$, $P \le \hat P$, $A_1 \le \hat A_1$ and $A_2 \le \hat A_1 / \mu_a + K$ into itself.
For $K = A_2(0)$ this set is the region $\Omega$ of the source; it contains the initial state when
the coordinates of that state are nonnegative and its first three satisfy the bounds.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Lemma 4.1, which
states that the region $\Omega$ with $K = A_2(0)$ is positively invariant for $b > 0$, mortalities
in $(0, 1)$, $c_1 > 0$, which its $\hat L$ needs, and $c_2 \ge 0$; here $b \ge 0$, $\mu_l$ and
$\mu_p$ are any numbers up to $1$, $\mu_a = 1$ is allowed, and $K$ is any nonnegative number. -/
theorem mapsTo_lpaaMap {K : ℝ} (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hK : 0 ≤ K) :
    MapsTo (lpaaMap b μl μp μa c₁ c₂)
      {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ b / (exp 1 * c₁) ∧ x 1 ≤ (1 - μl) * (b / (exp 1 * c₁)) ∧
        x 2 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) ∧
        x 3 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) / μa + K}
      {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ b / (exp 1 * c₁) ∧ x 1 ≤ (1 - μl) * (b / (exp 1 * c₁)) ∧
        x 2 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) ∧
        x 3 ≤ (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁))) / μa + K} := by
  rintro x ⟨hx, h0, h1, h2, h3⟩
  refine ⟨lpaaMap_nonneg hb hμl hμp hμa₁ hx, ?_, ?_, ?_, ?_⟩
  · rw [lpaaMap_apply_zero]
    calc b * x 3 * exp (-(c₁ * x 3)) = b * (x 3 * exp (-(c₁ * x 3))) := by ring
      _ ≤ b * (1 / (exp 1 * c₁)) := mul_le_mul_of_nonneg_left (mul_exp_neg_le hc₁) hb
      _ = b / (exp 1 * c₁) := by ring
  · rw [lpaaMap_apply_one]
    exact mul_le_mul_of_nonneg_left h0 (by linarith)
  · rw [lpaaMap_apply_two]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  · rw [lpaaMap_apply_three]
    set A := (1 - μp) * ((1 - μl) * (b / (exp 1 * c₁)))
    have he : exp (-(c₂ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have h2' : x 2 * exp (-(c₂ * x 3)) ≤ A := (mul_le_of_le_one_right (hx 2) he).trans h2
    have h3' : (1 - μa) * x 3 ≤ (1 - μa) * (A / μa + K) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have hid : A + (1 - μa) * (A / μa + K) = A / μa + K - μa * K := by
      field_simp
      ring
    nlinarith [mul_nonneg hμa.le hK]

-- Near `1` from below, a continuous function exceeds a bound it exceeds at `1`.
private theorem exists_lt_one_of_lt {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : C < g 1) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ C < g ρ := by
  have h1 : ∀ᶠ ρ in 𝓝 (1 : ℝ), C < g ρ := (hg.tendsto 1).eventually (lt_mem_nhds hC)
  obtain ⟨ρ, hρ, hρ'⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨ρ, hρ'.1, hρ'.2, hρ⟩

-- Near `1` from above, a continuous function stays below a bound it is below at `1`.
private theorem exists_one_lt_of_lt {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : g 1 < C) :
    ∃ σ, 1 < σ ∧ g σ < C := by
  have h1 : ∀ᶠ σ in 𝓝 (1 : ℝ), g σ < C := (hg.tendsto 1).eventually (gt_mem_nhds hC)
  obtain ⟨σ, hσ, hσ'⟩ :=
    ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num))).exists
  exact ⟨σ, hσ'.1, hσ⟩

-- The largest coordinate of a vector.
private theorem norm_le_of_forall_le {x : Fin 4 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i| ≤ r) : ‖x‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i => by rw [Real.norm_eq_abs]; exact h i

private theorem abs_le_norm (x : Fin 4 → ℝ) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i

-- A linear function of the four coordinates.
private noncomputable def lin (a₀ a₁ a₂ a₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  a₀ * x 0 + a₁ * x 1 + a₂ * x 2 + a₃ * x 3

private theorem lin_le_mul_norm {a₀ a₁ a₂ a₃ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (x : Fin 4 → ℝ) : lin a₀ a₁ a₂ a₃ x ≤ (a₀ + a₁ + a₂ + a₃) * ‖x‖ := by
  have e₀ := mul_le_mul_of_nonneg_left ((le_abs_self (x 0)).trans (abs_le_norm x 0)) h₀
  have e₁ := mul_le_mul_of_nonneg_left ((le_abs_self (x 1)).trans (abs_le_norm x 1)) h₁
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self (x 2)).trans (abs_le_norm x 2)) h₂
  have e₃ := mul_le_mul_of_nonneg_left ((le_abs_self (x 3)).trans (abs_le_norm x 3)) h₃
  simp only [lin]
  linarith

private theorem mul_norm_le_lin {a₀ a₁ a₂ a₃ m : ℝ} (hm : 0 < m) (h₀ : m ≤ a₀) (h₁ : m ≤ a₁)
    (h₂ : m ≤ a₂) (h₃ : m ≤ a₃) {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    m * ‖x‖ ≤ lin a₀ a₁ a₂ a₃ x := by
  have p₀ := mul_le_mul_of_nonneg_right h₀ (hx 0)
  have p₁ := mul_le_mul_of_nonneg_right h₁ (hx 1)
  have p₂ := mul_le_mul_of_nonneg_right h₂ (hx 2)
  have p₃ := mul_le_mul_of_nonneg_right h₃ (hx 3)
  have q₀ := mul_nonneg hm.le (hx 0)
  have q₁ := mul_nonneg hm.le (hx 1)
  have q₂ := mul_nonneg hm.le (hx 2)
  have q₃ := mul_nonneg hm.le (hx 3)
  have hlin : 0 ≤ lin a₀ a₁ a₂ a₃ x := by simp only [lin]; linarith
  rw [← le_div_iff₀' hm]
  refine norm_le_of_forall_le (div_nonneg hlin hm.le) fun i => ?_
  rw [abs_of_nonneg (hx i), le_div_iff₀' hm]
  simp only [lin]
  fin_cases i <;> simp <;> linarith

-- The extinction state for `b (1 - μl) (1 - μp) < μa`.
private theorem extinction_stable (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hβ : b * ((1 - μl) * (1 - μp)) < μa) :
    IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 ∧
      ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
        Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0) := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  rw [← hqdef] at hβ
  have hμp' : 0 < 1 - μp := by linarith
  have hg1 : b * q < (fun s : ℝ => s ^ 3 * (s - 1 + μa)) 1 := by
    change b * q < (1 : ℝ) ^ 3 * (1 - 1 + μa)
    linarith
  obtain ⟨ρ, hρ0, hρ1, hρβ⟩ :=
    exists_lt_one_of_lt (g := fun s : ℝ => s ^ 3 * (s - 1 + μa)) (by fun_prop) hg1
  have hS : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      (lpaaMap b μl μp μa c₁ c₂)^[n] y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} :=
    fun y hy n => (MapsTo.iterate (fun x hx => lpaaMap_nonneg hb hμl.le hμp.le hμa₁ hx) n) hy
  -- `V = lin q (ρ (1 - μp)) ρ² ρ³` contracts by `ρ` on the orthant.
  have hV : ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
      lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) (lpaaMap b μl μp μa c₁ c₂ x) ≤
        ρ * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) x := by
    intro x hx
    simp only [lin, lpaaMap_apply_zero, lpaaMap_apply_one, lpaaMap_apply_two,
      lpaaMap_apply_three]
    have he₁ : exp (-(c₁ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have he₂ : exp (-(c₂ * x 3)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hx 3])
    have h1 : q * (b * x 3 * exp (-(c₁ * x 3))) ≤ q * (b * x 3) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hb (hx 3)) he₁) hq.le
    have h2 : ρ ^ 3 * (x 2 * exp (-(c₂ * x 3))) ≤ ρ ^ 3 * x 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hx 2) he₂) (by positivity)
    have h3 : (b * q + ρ ^ 3 * (1 - μa)) * x 3 ≤ ρ ^ 4 * x 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hx 3)
    have hq' : ρ * (1 - μp) * ((1 - μl) * x 0) = ρ * q * x 0 := by rw [hqdef]; ring
    nlinarith
  obtain ⟨m, hmdef⟩ : ∃ m, m = min (min q (ρ * (1 - μp))) (min (ρ ^ 2) (ρ ^ 3)) := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ lt_min (lt_min hq (by positivity))
    (lt_min (by positivity) (by positivity))
  have hm₀ : m ≤ q := hmdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hm₁ : m ≤ ρ * (1 - μp) := hmdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hm₂ : m ≤ ρ ^ 2 := hmdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ ρ ^ 3 := hmdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M, hMdef⟩ : ∃ M, M = q + ρ * (1 - μp) + ρ ^ 2 + ρ ^ 3 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hbound : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M / m * ρ ^ n * ‖y‖ := by
    intro y hy n
    have hiter : lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) ((lpaaMap b μl μp μa c₁ c₂)^[n] y) ≤
        ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        calc _ ≤ ρ * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) ((lpaaMap b μl μp μa c₁ c₂)^[n] y) :=
              hV _ (hS y hy n)
          _ ≤ ρ * (ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y) :=
              mul_le_mul_of_nonneg_left ih hρ0.le
          _ = ρ ^ (n + 1) * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := by ring
    have hlow := mul_norm_le_lin hm hm₀ hm₁ hm₂ hm₃ (hS y hy n)
    have hup := lin_le_mul_norm (a₀ := q) (a₁ := ρ * (1 - μp)) (a₂ := ρ ^ 2) (a₃ := ρ ^ 3) hq.le
      (by positivity) (by positivity) (by positivity) y
    rw [← hMdef] at hup
    have key : m * ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M * ρ ^ n * ‖y‖ := by
      calc _ ≤ ρ ^ n * lin q (ρ * (1 - μp)) (ρ ^ 2) (ρ ^ 3) y := hlow.trans hiter
        _ ≤ ρ ^ n * (M * ‖y‖) := mul_le_mul_of_nonneg_left hup (by positivity)
        _ = M * ρ ^ n * ‖y‖ := by ring
    calc ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖
        = m * ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ / m := by field_simp
      _ ≤ M * ρ ^ n * ‖y‖ / m := by gcongr
      _ = M / m * ρ ^ n * ‖y‖ := by ring
  have hlim : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
      Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0) := by
    intro y hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have : Tendsto (fun n : ℕ => M / m * ρ ^ n * ‖y‖) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (M / m)).mul_const
        ‖y‖
    exact squeeze_zero (fun n => norm_nonneg _) (hbound y hy) this
  refine ⟨⟨fun ε hε => ⟨ε * m / M, by positivity, fun y hy hdist n => ?_⟩,
    ⟨1, one_pos, fun y hy _ => hlim y hy⟩⟩, hlim⟩
  rw [dist_zero_right] at hdist ⊢
  have hpow : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  calc ‖(lpaaMap b μl μp μa c₁ c₂)^[n] y‖ ≤ M / m * ρ ^ n * ‖y‖ := hbound y hy n
    _ ≤ M / m * 1 * ‖y‖ := by gcongr
    _ < M / m * 1 * (ε * m / M) := by gcongr
    _ = ε := by field_simp

-- The extinction state for `b (1 - μl) (1 - μp) > μa`.
private theorem extinction_unstable (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hβ : μa < b * ((1 - μl) * (1 - μp))) :
    ¬ IsLyapunovStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  rw [← hqdef] at hβ
  have hμp' : 0 < 1 - μp := by linarith
  have hS : ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, ∀ n : ℕ,
      (lpaaMap b μl μp μa c₁ c₂)^[n] y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} :=
    fun y hy n => (MapsTo.iterate (fun x hx => lpaaMap_nonneg hb hμl.le hμp.le hμa₁ hx) n) hy
  have hg1 : (fun s : ℝ => s ^ 3 * (s - 1 + μa)) 1 < b * q := by
    change (1 : ℝ) ^ 3 * (1 - 1 + μa) < b * q
    linarith
  obtain ⟨σ, hσ1, hσβ⟩ :=
    exists_one_lt_of_lt (g := fun s : ℝ => s ^ 3 * (s - 1 + μa)) (by fun_prop) hg1
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = σ ^ 3 * (σ - 1 + μa) := ⟨_, rfl⟩
  rw [← hγdef] at hσβ
  have hγ : 0 < γ := hγdef ▸ mul_pos (pow_pos (by linarith) 3) (by linarith)
  have hbq : 0 < b * q := hγ.trans hσβ
  obtain ⟨η, hηdef⟩ : ∃ η, η = log (b * q / γ) / (c₁ + c₂ + 1) := ⟨_, rfl⟩
  have hlog : 0 < log (b * q / γ) := log_pos ((one_lt_div hγ).2 hσβ)
  have hη : 0 < η := hηdef ▸ div_pos hlog (by linarith)
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = exp (-(c₂ * η)) := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκdef ▸ exp_pos _
  have hκ : γ ≤ b * q * exp (-(c₁ * η)) * κ := by
    have hle : (c₁ + c₂) * η ≤ log (b * q / γ) := by
      rw [hηdef, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : γ / (b * q) ≤ exp (-((c₁ + c₂) * η)) := by
      rw [show γ / (b * q) = exp (-log (b * q / γ)) by
        rw [exp_neg, exp_log (div_pos hbq hγ), inv_div]]
      exact exp_le_exp.2 (by linarith)
    rw [hκdef, mul_assoc, ← exp_add, show -(c₁ * η) + -(c₂ * η) = -((c₁ + c₂) * η) by ring]
    rwa [div_le_iff₀' hbq] at hexp
  -- `W = lin (q κ) (σ (1 - μp) κ) (σ² κ) σ³` grows by `σ` while `A₂ ≤ η`.
  have hW : ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) → x 3 ≤ η →
      σ * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) x ≤
        lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (lpaaMap b μl μp μa c₁ c₂ x) := by
    intro x hx hx3
    simp only [lin, lpaaMap_apply_zero, lpaaMap_apply_one, lpaaMap_apply_two,
      lpaaMap_apply_three]
    have hle1 : exp (-(c₁ * η)) ≤ exp (-(c₁ * x 3)) := exp_le_exp.2 (by nlinarith)
    have hle2 : κ ≤ exp (-(c₂ * x 3)) := hκdef ▸ exp_le_exp.2 (by nlinarith)
    have h1 : q * κ * (b * x 3 * exp (-(c₁ * η))) ≤ q * κ * (b * x 3 * exp (-(c₁ * x 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (mul_nonneg hb (hx 3)))
        (by positivity)
    have h2 : σ ^ 3 * (x 2 * κ) ≤ σ ^ 3 * (x 2 * exp (-(c₂ * x 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (hx 2)) (by positivity)
    have h3 : σ ^ 4 * x 3 ≤ (b * q * exp (-(c₁ * η)) * κ + σ ^ 3 * (1 - μa)) * x 3 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hx 3)
    have hq' : σ * (1 - μp) * κ * ((1 - μl) * x 0) = σ * (q * κ * x 0) := by rw [hqdef]; ring
    nlinarith
  refine not_isLyapunovStableOn_of_escape hη fun δ hδ => ?_
  obtain ⟨t, htdef⟩ : ∃ t, t = min δ η / 2 := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have htδ : t < δ := by
    have := min_le_left δ η
    rw [htdef]; linarith
  have hyS : (fun _ => t : Fin 4 → ℝ) ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} := fun _ => ht.le
  refine ⟨fun _ => t, hyS, ?_, ?_⟩
  · rw [dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_of_pos ht]
    exact htδ
  · by_contra hcon
    push Not at hcon
    have hgrow : ∀ n : ℕ, σ ^ n * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
        (fun _ => t) ≤ lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
          ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        have hn3 : ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) 3 ≤ η := by
          have := hcon n
          rw [dist_zero_right] at this
          exact ((le_abs_self _).trans (abs_le_norm _ 3)).trans this.le
        calc _ = σ * (σ ^ n * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
              (fun _ => t)) := by ring
          _ ≤ σ * lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3)
              ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ _ := hW _ (hS _ hyS n) hn3
    have hWy : 0 < lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (fun _ => t) := by
      simp only [lin]
      positivity
    obtain ⟨Ws, hWsdef⟩ : ∃ Ws, Ws = q * κ + σ * (1 - μp) * κ + σ ^ 2 * κ + σ ^ 3 := ⟨_, rfl⟩
    have hWs : 0 ≤ Ws := by rw [hWsdef]; positivity
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (Ws * η / lin (q * κ) (σ * (1 - μp) * κ) (σ ^ 2 * κ) (σ ^ 3) (fun _ => t)) hσ1
    have h1 := hgrow n
    have h2 := lin_le_mul_norm (a₀ := q * κ) (a₁ := σ * (1 - μp) * κ) (a₂ := σ ^ 2 * κ)
      (a₃ := σ ^ 3) (by positivity) (by positivity) (by positivity) (by positivity)
      ((lpaaMap b μl μp μa c₁ c₂)^[n] (fun _ => t))
    rw [← hWsdef] at h2
    have h3 := hcon n
    rw [dist_zero_right] at h3
    rw [div_lt_iff₀ hWy] at hn
    nlinarith [mul_le_mul_of_nonneg_left h3.le hWs]

/-- **Extinction threshold of the LPAA model.** One step of the LPAA model of a flour beetle
population sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow adults and mature
adults to $(b A_2 e^{-c_1 A_2}, (1 - \mu_l) L, (1 - \mu_p) P, A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2)$,
where $b$ is the fecundity, $\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities and
$c_1, c_2$ are the cannibalism coefficients. Let $b \ge 0$, $\mu_l, \mu_p < 1$, $0 < \mu_a \le 1$
and $c_1, c_2 \ge 0$, let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$, and let $S$ be the set of states
with nonnegative coordinates. For the model and the extinction state $0$:

1. if $R_0 < 1$, then $0$ is locally asymptotically stable relative to $S$, and every orbit that
   starts in $S$ tends to $0$;
2. if $R_0 > 1$, then $0$ is not Lyapunov stable relative to $S$.

The two properties in item 1 together are the global asymptotic stability of $0$ on $S$.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Theorem 5.1, which
states that the extinction equilibrium is locally and globally asymptotically stable when $R_0 < 1$
and unstable when $R_0 > 1$, for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 \ge 0$; here
$b \ge 0$, $\mu_l$ and $\mu_p$ are any numbers below $1$, and $\mu_a = 1$ is allowed. The proof is
derived here, with explicit linear functions in place of the Perron–Frobenius theorem. -/
theorem lpaaMap_extinction {R₀ : ℝ} (hb : 0 ≤ b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hμa₁ : μa ≤ 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) :
    (R₀ < 1 → IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0 ∧
      ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i},
        Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop (𝓝 0)) ∧
    (1 < R₀ → ¬ IsLyapunovStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i} 0) := by
  have hRq : R₀ * μa = b * ((1 - μl) * (1 - μp)) := by rw [hR₀]; field_simp
  refine ⟨fun hR => extinction_stable hb hμl hμp hμa₁ hc₁ hc₂ (by nlinarith),
    fun hR => extinction_unstable hb hμl hμp hμa hμa₁ hc₁ hc₂ (by nlinarith)⟩

/-- **The positive equilibrium of the LPAA model.** One step of the LPAA model of a flour beetle
population sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow adults and mature
adults to $(b A_2 e^{-c_1 A_2}, (1 - \mu_l) L, (1 - \mu_p) P, A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2)$,
where $b$ is the fecundity, $\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities and
$c_1, c_2$ are the cannibalism coefficients. Let $b > 0$, $\mu_l < 1$, $\mu_a > 0$ and
$c_1 + c_2 > 0$, let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$ with $R_0 > 1$, let
$A_2^* = \ln R_0 / (c_1 + c_2)$, and let $E^* = (L^*, P^*, A_1^*, A_2^*)$ with
$L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and $A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$.
Then:

1. a state $x \in \mathbb R^4$ is a fixed point of the model if and only if $x = 0$ or $x = E^*$;
2. every coordinate of $E^*$ is positive.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Section 4, which
states that the steady states are the extinction state and, when $R_0 > 1$, a unique positive one,
with $A_2^* = \ln R_0 / (c_1 + c_2)$, $L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and
$A_1^* = (1 - \mu_p) P^*$, for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 \ge 0$ with
$c_1 + c_2 > 0$, which $A_2^*$ needs. Here $\mu_l$ is any number below $1$, no condition is put on
$\mu_p$ (which $R_0 > 1$ forces below $1$), $\mu_a$ is any positive number, and $c_1$ and $c_2$ may
have any signs with $c_1 + c_2 > 0$; the proof is derived here. -/
theorem lpaaMap_eq_self_iff {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1) (hμa : 0 < μa)
    (hc : 0 < c₁ + c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) (hR : 1 < R₀)
    (ha : a = log R₀ / (c₁ + c₂)) :
    (∀ x : Fin 4 → ℝ, lpaaMap b μl μp μa c₁ c₂ x = x ↔
      x = 0 ∨ x = ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))),
        μa * a * exp (c₂ * a), a]) ∧
    ∀ i, 0 < ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))),
        μa * a * exp (c₂ * a), a] i := by
  have hR0 : 0 < R₀ := by linarith
  have ha0 : 0 < a := ha ▸ div_pos (log_pos hR) hc
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by
    rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have hbq : b * (1 - μl) * (1 - μp) = μa * R₀ := by rw [hR₀]; field_simp
  have hkey : (1 - μp) * ((1 - μl) * (b * a * exp (-(c₁ * a)))) = μa * a * exp (c₂ * a) := by
    have h : exp (c₂ * a) = R₀ * exp (-(c₁ * a)) := by
      rw [← hexp, ← exp_add]
      ring_nf
    rw [h]
    linear_combination (a * exp (-(c₁ * a))) * hbq
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun i => ?_⟩
  · have h0 : b * x 3 * exp (-(c₁ * x 3)) = x 0 := congrFun hx 0
    have h1 : (1 - μl) * x 0 = x 1 := congrFun hx 1
    have h2 : (1 - μp) * x 1 = x 2 := congrFun hx 2
    have h3 : x 2 * exp (-(c₂ * x 3)) + (1 - μa) * x 3 = x 3 := congrFun hx 3
    by_cases hx3 : x 3 = 0
    · left
      have e0 : x 0 = 0 := by rw [← h0, hx3]; ring
      have e1 : x 1 = 0 := by rw [← h1, e0]; ring
      have e2 : x 2 = 0 := by rw [← h2, e1]; ring
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact hx3
    · right
      have e1 : μa * x 3 = x 2 * exp (-(c₂ * x 3)) := by linarith
      have e3 : μa * x 3 = b * (1 - μl) * (1 - μp) * exp (-((c₁ + c₂) * x 3)) * x 3 := by
        rw [e1, ← h2, ← h1, ← h0,
          show -((c₁ + c₂) * x 3) = -(c₁ * x 3) + -(c₂ * x 3) by ring, exp_add]
        ring
      have e4 : μa = μa * R₀ * exp (-((c₁ + c₂) * x 3)) := by
        rw [← hbq]
        exact mul_right_cancel₀ hx3 e3
      have e5 : exp ((c₁ + c₂) * x 3) = R₀ := by
        have h := e4
        rw [exp_neg] at h
        field_simp at h
        linarith
      have e6 : x 3 = a := by
        have h := congrArg log e5
        rw [log_exp] at h
        rw [ha, ← h]
        field_simp
      have e7 : x 2 = μa * a * exp (c₂ * a) := by
        rw [← e6]
        have hpos : 0 < exp (-(c₂ * x 3)) := exp_pos _
        have h : exp (c₂ * x 3) * exp (-(c₂ * x 3)) = 1 := by rw [← exp_add]; simp
        calc x 2 = x 2 * exp (-(c₂ * x 3)) * exp (c₂ * x 3) := by
              rw [mul_assoc, mul_comm (exp _), h, mul_one]
          _ = μa * x 3 * exp (c₂ * x 3) := by rw [e1]
      funext i
      fin_cases i
      · change x 0 = b * a * exp (-(c₁ * a))
        rw [← e6, h0]
      · change x 1 = (1 - μl) * (b * a * exp (-(c₁ * a)))
        rw [← e6, h0, h1]
      · exact e7
      · exact e6
  · rintro (rfl | rfl)
    · funext i
      fin_cases i <;> simp [lpaaMap]
    · funext i
      fin_cases i
      · rfl
      · rfl
      · exact hkey
      · change μa * a * exp (c₂ * a) * exp (-(c₂ * a)) + (1 - μa) * a = a
        rw [mul_assoc, ← exp_add]
        simp only [add_neg_cancel, exp_zero]
        ring
  · fin_cases i
    · change 0 < b * a * exp (-(c₁ * a))
      positivity
    · change 0 < (1 - μl) * (b * a * exp (-(c₁ * a)))
      exact mul_pos (by linarith) (by positivity)
    · change 0 < μa * a * exp (c₂ * a)
      positivity
    · exact ha0

-- A weighted contraction near a point gives local asymptotic stability.
private theorem isLocallyAsymptoticallyStableOn_of_weighted {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {E u : Fin 4 → ℝ} {k r umin umax : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hr : 0 < r)
    (humin : 0 < umin) (hu : ∀ j, umin ≤ u j) (hu' : ∀ j, u j ≤ umax)
    (h : ∀ y : Fin 4 → ℝ, ∀ m : ℝ, 0 ≤ m → m ≤ r → (∀ j, |y j - E j| ≤ u j * m) →
      ∀ j, |f y j - E j| ≤ u j * (k * m)) :
    IsLocallyAsymptoticallyStableOn f univ E := by
  have humax : 0 < umax := humin.trans_le ((hu 0).trans (hu' 0))
  have hiter : ∀ y : Fin 4 → ℝ, ∀ m : ℝ, 0 ≤ m → m ≤ r → (∀ j, |y j - E j| ≤ u j * m) →
      ∀ n : ℕ, ∀ j, |f^[n] y j - E j| ≤ u j * (k ^ n * m) := by
    intro y m hm hmr hy n
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [iterate_succ_apply']
      have hkn : k ^ n * m ≤ r := (mul_le_of_le_one_left hm (pow_le_one₀ hk0 hk.le)).trans hmr
      intro j
      calc |f (f^[n] y) j - E j| ≤ u j * (k * (k ^ n * m)) :=
            h _ (k ^ n * m) (by positivity) hkn ih j
        _ = u j * (k ^ (n + 1) * m) := by ring
  have hdist : ∀ y : Fin 4 → ℝ, dist y E < umin * r → ∀ n : ℕ,
      dist (f^[n] y) E ≤ umax / umin * k ^ n * dist y E := by
    intro y hy n
    have hm : 0 ≤ dist y E / umin := div_nonneg dist_nonneg humin.le
    have hmr : dist y E / umin ≤ r := by rw [div_le_iff₀' humin]; exact hy.le
    have hyj : ∀ j, |y j - E j| ≤ u j * (dist y E / umin) := fun j => by
      have h1 : |y j - E j| ≤ dist y E := by
        rw [dist_eq_norm]
        exact abs_le_norm (y - E) j
      calc |y j - E j| ≤ dist y E := h1
        _ = umin * (dist y E / umin) := by field_simp
        _ ≤ u j * (dist y E / umin) := mul_le_mul_of_nonneg_right (hu j) hm
    have hn := hiter y _ hm hmr hyj n
    rw [dist_eq_norm]
    refine norm_le_of_forall_le (by positivity) fun j => ?_
    rw [Pi.sub_apply]
    calc |f^[n] y j - E j| ≤ u j * (k ^ n * (dist y E / umin)) := hn j
      _ ≤ umax * (k ^ n * (dist y E / umin)) :=
          mul_le_mul_of_nonneg_right (hu' j) (by positivity)
      _ = umax / umin * k ^ n * dist y E := by ring
  refine ⟨fun ε hε => ⟨min (umin * r) (ε * umin / umax), lt_min (by positivity) (by positivity),
    fun y _ hy n => ?_⟩, ⟨umin * r, by positivity, fun y _ hy => ?_⟩⟩
  · have hy1 : dist y E < umin * r := hy.trans_le (min_le_left _ _)
    have hy2 : dist y E < ε * umin / umax := hy.trans_le (min_le_right _ _)
    have hpow : k ^ n ≤ 1 := pow_le_one₀ hk0 hk.le
    calc dist (f^[n] y) E ≤ umax / umin * k ^ n * dist y E := hdist y hy1 n
      _ ≤ umax / umin * 1 * dist y E := by gcongr
      _ < umax / umin * 1 * (ε * umin / umax) := by gcongr
      _ = ε := by field_simp
  · rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => umax / umin * k ^ n * dist y E) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk).const_mul
        (umax / umin)).mul_const (dist y E)
    exact squeeze_zero (fun n => dist_nonneg) (hdist y hy) hlim

-- A difference controlled by a derivative bound.
private theorem abs_le_of_deriv_bound {g d ε s a m : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (h : |g - (s - a) * d| ≤ ε * |s - a|) (hs : |s - a| ≤ m) : |g| ≤ (d + ε) * m := by
  have habs : |(s - a) * d| = |s - a| * d := by rw [abs_mul, abs_of_nonneg hd]
  calc |g| = |(g - (s - a) * d) + (s - a) * d| := by congr 1; ring
    _ ≤ |g - (s - a) * d| + |(s - a) * d| := abs_add_le _ _
    _ ≤ (d + ε) * |s - a| := by rw [habs]; linarith
    _ ≤ (d + ε) * m := mul_le_mul_of_nonneg_left hs (by linarith)

-- A coordinate scaled by a nonnegative factor.
private theorem abs_mul_le_of_le {c z w v m : ℝ} (hc : 0 ≤ c) (hz : |z| ≤ w * m) (hm : 0 ≤ m)
    (hv : c * w ≤ v) : |c * z| ≤ v * m := by
  rw [abs_mul, abs_of_nonneg hc]
  calc c * |z| ≤ c * (w * m) := mul_le_mul_of_nonneg_left hz hc
    _ = c * w * m := by ring
    _ ≤ v * m := mul_le_mul_of_nonneg_right hv hm

-- The last coordinate: a product plus a difference controlled by a derivative bound.
private theorem abs_add_le_of_bounds {z e g s a m w eb d ε : ℝ} (hz : |z| ≤ w * m) (he0 : 0 < e)
    (he : e ≤ eb) (hd : 0 ≤ d) (hε : 0 ≤ ε) (h : |g - (s - a) * d| ≤ ε * |s - a|)
    (hs : |s - a| ≤ m) (hm : 0 ≤ m) (hw : 0 ≤ w) : |z * e + g| ≤ (w * eb + (d + ε)) * m := by
  have h1 : |z * e| ≤ w * m * eb := by
    rw [abs_mul, abs_of_pos he0]
    exact mul_le_mul hz he he0.le (by positivity)
  have h2 := abs_le_of_deriv_bound hd hε h hs
  calc |z * e + g| ≤ |z * e| + |g| := abs_add_le _ _
    _ ≤ w * m * eb + (d + ε) * m := add_le_add h1 h2
    _ = (w * eb + (d + ε)) * m := by ring

-- The bounds on `R₀` as bounds on `A₂* = ln R₀ / (c₁ + c₂)`.
private theorem bounds_of_lt_min {R₀ a : ℝ} (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR : 1 < R₀) (hR' : R₀ < min (exp (1 + c₂ / c₁)) (exp ((1 - μa) / μa * (1 + c₁ / c₂))))
    (ha : a = log R₀ / (c₁ + c₂)) : c₁ * a < 1 ∧ c₂ * μa * a < 1 - μa := by
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  obtain ⟨hR1, hR2⟩ := lt_min_iff.1 hR'
  constructor
  · have h := log_lt_log hR0 hR1
    rw [log_exp] at h
    have h' : c₁ * log R₀ < c₁ * (1 + c₂ / c₁) := mul_lt_mul_of_pos_left h hc₁
    rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_one] at h'
    rw [ha, mul_div_assoc', div_lt_one hc]
    linarith
  · have h := log_lt_log hR0 hR2
    rw [log_exp] at h
    have h' := mul_lt_mul_of_pos_left h (mul_pos hμa hc₂)
    have hid : μa * c₂ * ((1 - μa) / μa * (1 + c₁ / c₂)) = (1 - μa) * (c₁ + c₂) := by
      field_simp
      ring
    rw [hid] at h'
    rw [ha, show c₂ * μa * (log R₀ / (c₁ + c₂)) = μa * c₂ * log R₀ / (c₁ + c₂) by ring,
      div_lt_iff₀ hc]
    exact h'

/-- **Local stability threshold of the positive equilibrium of the LPAA model.** One step of the
LPAA model of a flour beetle population sends a state $(L, P, A_1, A_2)$ of larvae,
pupae, callow adults and mature adults to
$(b A_2 e^{-c_1 A_2}, (1 - \mu_l) L, (1 - \mu_p) P, A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2)$, where $b$
is the fecundity, $\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities and $c_1, c_2$
are the cannibalism coefficients. Let $b > 0$, $\mu_l, \mu_p < 1$, $\mu_a > 0$ and $c_1, c_2 > 0$,
let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$, let $A_2^* = \ln R_0 / (c_1 + c_2)$, and let
$E^* = (L^*, P^*, A_1^*, A_2^*)$ with $L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and
$A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$, the positive equilibrium of the model. If

$$1 < R_0 < \min\Big\{\exp\Big(1 + \frac{c_2}{c_1}\Big),\
\exp\Big(\frac{1 - \mu_a}{\mu_a}\Big(1 + \frac{c_1}{c_2}\Big)\Big)\Big\},$$

then $E^*$ is locally asymptotically stable for the model, relative to all states in
$\mathbb R^4$. This range of $R_0$ is empty unless $\mu_a < 1$.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Theorem 6.1, which
states this for $b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 > 0$; here $\mu_l$ and $\mu_p$ are
any numbers below $1$, $\mu_a$ is any positive number, and the stability is relative to all of
$\mathbb R^4$. The proof is derived here: on this range the linearization at $E^*$ is a nonnegative
matrix, and a weighted largest-coordinate distance to $E^*$ contracts near $E^*$. -/
theorem isLocallyAsymptoticallyStableOn_lpaaMap {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1)
    (hμp : μp < 1) (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa) (hR : 1 < R₀)
    (hR' : R₀ < min (exp (1 + c₂ / c₁)) (exp ((1 - μa) / μa * (1 + c₁ / c₂))))
    (ha : a = log R₀ / (c₁ + c₂)) :
    IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) univ
      ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))), μa * a * exp (c₂ * a),
        a] := by
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  have hlog : 0 < log R₀ := log_pos hR
  have ha0 : 0 < a := ha ▸ div_pos hlog hc
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by
    rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have hbq : b * (1 - μl) * (1 - μp) = μa * R₀ := by rw [hR₀]; field_simp
  obtain ⟨hca, hca2⟩ := bounds_of_lt_min hμa hc₁ hc₂ hR hR' ha
  -- The equilibrium and its identities.
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → ℝ, E = ![b * a * exp (-(c₁ * a)),
      (1 - μl) * (b * a * exp (-(c₁ * a))), μa * a * exp (c₂ * a), a] := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : E 0 = b * a * exp (-(c₁ * a)) := by rw [hE]; rfl
  have hE1 : E 1 = (1 - μl) * E 0 := by rw [hE]; rfl
  have hE2 : E 2 = μa * a * exp (c₂ * a) := by rw [hE]; rfl
  have hE3 : E 3 = a := by rw [hE]; rfl
  have hE21 : E 2 = (1 - μp) * E 1 := by
    have h : exp (c₂ * a) = R₀ * exp (-(c₁ * a)) := by
      rw [← hexp, ← exp_add]
      ring_nf
    rw [hE2, hE1, hE0, h]
    linear_combination (-(a * exp (-(c₁ * a)))) * hbq
  have hE2e : E 2 * exp (-(c₂ * a)) = μa * a := by
    rw [hE2, mul_assoc, ← exp_add]
    simp
  -- The linearization: `d₁` and `d₄` are its two nonconstant entries.
  obtain ⟨d₁, hd₁def⟩ : ∃ d₁, d₁ = b * (1 - c₁ * a) * exp (-(c₁ * a)) := ⟨_, rfl⟩
  have hd₁ : 0 < d₁ := by
    rw [hd₁def]
    exact mul_pos (mul_pos hb (by linarith)) (exp_pos _)
  obtain ⟨d₄, hd₄def⟩ : ∃ d₄, d₄ = 1 - μa - c₂ * μa * a := ⟨_, rfl⟩
  have hd₄ : 0 < d₄ := by rw [hd₄def]; linarith
  have hg1 : (fun t : ℝ => t ^ 3 * (1 - c₁ * a)) 1 < 1 + c₂ * a := by
    change (1 : ℝ) ^ 3 * (1 - c₁ * a) < 1 + c₂ * a
    nlinarith
  obtain ⟨θ, hθ1, hθ⟩ :=
    exists_one_lt_of_lt (g := fun t : ℝ => t ^ 3 * (1 - c₁ * a)) (by fun_prop) hg1
  have hθ0 : 0 < θ := by linarith
  -- The weights.
  obtain ⟨q, hqdef⟩ : ∃ q, q = (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ mul_pos (by linarith) (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, u = ![θ * d₁, θ ^ 2 * (1 - μl) * d₁, θ ^ 3 * q * d₁, 1] :=
    ⟨_, rfl⟩
  have hu0 : u 0 = θ * d₁ := by rw [hu]; rfl
  have hu1 : u 1 = θ ^ 2 * (1 - μl) * d₁ := by rw [hu]; rfl
  have hu2 : u 2 = θ ^ 3 * q * d₁ := by rw [hu]; rfl
  have hu3 : u 3 = 1 := by rw [hu]; rfl
  have hu2e : u 2 * exp (-(c₂ * a)) = θ ^ 3 * μa * (1 - c₁ * a) := by
    have h : exp (-(c₁ * a)) * exp (-(c₂ * a)) * R₀ = 1 := by
      rw [← hexp, ← exp_add, ← exp_add]
      ring_nf
      exact exp_zero
    rw [hu2, hd₁def, hqdef]
    linear_combination (θ ^ 3 * (1 - c₁ * a) * exp (-(c₁ * a)) * exp (-(c₂ * a))) * hbq +
      θ ^ 3 * μa * (1 - c₁ * a) * h
  -- The contraction factor.
  obtain ⟨k₄, hk₄def⟩ : ∃ k₄, k₄ = θ ^ 3 * μa * (1 - c₁ * a) + d₄ := ⟨_, rfl⟩
  have hk₄ : k₄ < 1 := by
    rw [hk₄def, hd₄def]
    nlinarith
  obtain ⟨k, hkdef⟩ : ∃ k, k = (1 + max θ⁻¹ k₄) / 2 := ⟨_, rfl⟩
  have hθinv : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ1
  have hk1 : k < 1 := by
    rw [hkdef]
    have := max_lt hθinv hk₄
    linarith
  have hkθ : θ⁻¹ < k := by
    rw [hkdef]
    have := le_max_left θ⁻¹ k₄
    linarith
  have hkk₄ : k₄ < k := by
    rw [hkdef]
    have := le_max_right θ⁻¹ k₄
    linarith
  have hk0 : 0 ≤ k := (inv_pos.2 hθ0).le.trans hkθ.le
  have hθk : 1 < θ * k := by
    have := mul_lt_mul_of_pos_left hkθ hθ0
    rwa [mul_inv_cancel₀ hθ0.ne'] at this
  -- The slack for the nonlinear terms.
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁, ε₁ = (θ * k - 1) * d₁ := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := hε₁def ▸ mul_pos (by linarith) hd₁
  obtain ⟨ε₄, hε₄def⟩ : ∃ ε₄, ε₄ = (k - k₄) / 2 := ⟨_, rfl⟩
  have hε₄ : 0 < ε₄ := by rw [hε₄def]; linarith
  have hu2pos : 0 < u 2 := by rw [hu2]; positivity
  obtain ⟨ε₃, hε₃def⟩ : ∃ ε₃, ε₃ = (k - k₄) / (2 * u 2) := ⟨_, rfl⟩
  have hε₃ : 0 < ε₃ := by rw [hε₃def]; exact div_pos (by linarith) (by positivity)
  have hlin : ∀ c : ℝ, HasDerivAt (fun s : ℝ => -(c * s)) (-c) a := fun c => by
    have h := (hasDerivAt_id a).const_mul (-c)
    convert h using 1
    · funext s
      simp only [id]
      ring
    · ring
  have hd₁' : HasDerivAt (fun s => b * s * exp (-(c₁ * s))) d₁ a := by
    have h1 := ((hasDerivAt_id a).const_mul b).mul (hlin c₁).exp
    rw [hd₁def]
    exact h1.congr_deriv (by simp only [id]; ring)
  have hd₄' : HasDerivAt (fun s => E 2 * exp (-(c₂ * s)) + (1 - μa) * s) d₄ a := by
    have h1 := (((hlin c₂).exp).const_mul (E 2)).add ((hasDerivAt_id a).const_mul (1 - μa))
    rw [hd₄def]
    refine h1.congr_deriv ?_
    linear_combination (-c₂) * hE2e
  have hlo₁ := (hasDerivAt_iff_isLittleO.1 hd₁').def hε₁
  have hlo₄ := (hasDerivAt_iff_isLittleO.1 hd₄').def hε₄
  have hc3 : ∀ᶠ s in 𝓝 a, exp (-(c₂ * s)) < exp (-(c₂ * a)) + ε₃ :=
    ContinuousAt.eventually_lt (f := fun s => exp (-(c₂ * s)))
      (g := fun _ => exp (-(c₂ * a)) + ε₃) (by fun_prop) continuousAt_const (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hlo₁.and hlo₄).and hc3)
  -- The weighted contraction.
  refine isLocallyAsymptoticallyStableOn_of_weighted (u := u) (k := k) (r := η / 2)
    (umin := min (min (u 0) (u 1)) (min (u 2) (u 3))) (umax := u 0 + u 1 + u 2 + u 3) hk0 hk1
    (by positivity) ?_ ?_ ?_ ?_
  · have h0 : 0 < u 0 := by rw [hu0]; positivity
    have h1 : 0 < u 1 := by
      rw [hu1]
      exact mul_pos (mul_pos (by positivity) (by linarith)) hd₁
    have h3 : 0 < u 3 := by rw [hu3]; exact one_pos
    exact lt_min (lt_min h0 h1) (lt_min hu2pos h3)
  · intro j
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · have h0 : 0 ≤ u 0 := by rw [hu0]; positivity
    have h1 : 0 ≤ u 1 := by
      rw [hu1]
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) hd₁.le
    have h3 : 0 ≤ u 3 := by rw [hu3]; exact zero_le_one
    intro j
    fin_cases j
    · change u 0 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 1 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 2 ≤ u 0 + u 1 + u 2 + u 3
      linarith
    · change u 3 ≤ u 0 + u 1 + u 2 + u 3
      linarith
  · intro y m hm hmr hy
    have hy3 : |y 3 - a| ≤ m := by
      have := hy 3
      rwa [hE3, hu3, one_mul] at this
    have hyη : dist (y 3) a < η := by
      rw [Real.dist_eq]
      linarith
    obtain ⟨⟨P1, P4⟩, P3⟩ := hball hyη
    simp only [Real.norm_eq_abs, smul_eq_mul] at P1 P4
    intro j
    fin_cases j
    · change |lpaaMap b μl μp μa c₁ c₂ y 0 - E 0| ≤ u 0 * (k * m)
      rw [lpaaMap_apply_zero, hE0, hu0]
      calc _ ≤ (d₁ + ε₁) * m := abs_le_of_deriv_bound hd₁.le hε₁.le P1 hy3
        _ = θ * d₁ * (k * m) := by rw [hε₁def]; ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 1 - E 1| ≤ u 1 * (k * m)
      rw [lpaaMap_apply_one, hE1, hu1, ← mul_sub]
      have h0 := hy 0
      rw [hu0] at h0
      have hv : (1 - μl) * (θ * d₁) ≤ θ ^ 2 * (1 - μl) * d₁ * k := by
        have hnn : 0 ≤ (1 - μl) * θ * d₁ := mul_nonneg (mul_nonneg (by linarith) hθ0.le) hd₁.le
        have := mul_le_mul_of_nonneg_left hθk.le hnn
        linarith
      calc _ ≤ θ ^ 2 * (1 - μl) * d₁ * k * m := abs_mul_le_of_le (by linarith) h0 hm hv
        _ = θ ^ 2 * (1 - μl) * d₁ * (k * m) := by ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 2 - E 2| ≤ u 2 * (k * m)
      rw [lpaaMap_apply_two, hE21, hu2, ← mul_sub]
      have h1 := hy 1
      rw [hu1] at h1
      have hv : (1 - μp) * (θ ^ 2 * (1 - μl) * d₁) ≤ θ ^ 3 * q * d₁ * k := by
        have hnn : 0 ≤ θ ^ 2 * q * d₁ := mul_nonneg (mul_nonneg (by positivity) hq.le) hd₁.le
        have := mul_le_mul_of_nonneg_left hθk.le hnn
        have hid : (1 - μp) * (θ ^ 2 * (1 - μl) * d₁) = θ ^ 2 * q * d₁ := by rw [hqdef]; ring
        rw [hid]
        linarith
      calc _ ≤ θ ^ 3 * q * d₁ * k * m := abs_mul_le_of_le (by linarith) h1 hm hv
        _ = θ ^ 3 * q * d₁ * (k * m) := by ring
    · change |lpaaMap b μl μp μa c₁ c₂ y 3 - E 3| ≤ u 3 * (k * m)
      rw [lpaaMap_apply_three, hE3, hu3, one_mul]
      have h2 := hy 2
      have hsplit : y 2 * exp (-(c₂ * y 3)) + (1 - μa) * y 3 - a =
          (y 2 - E 2) * exp (-(c₂ * y 3)) +
            ((E 2 * exp (-(c₂ * y 3)) + (1 - μa) * y 3) -
              (E 2 * exp (-(c₂ * a)) + (1 - μa) * a)) := by
        rw [hE2e]
        ring
      have htot : u 2 * (exp (-(c₂ * a)) + ε₃) + (d₄ + ε₄) = k := by
        have h3 : u 2 * ε₃ = (k - k₄) / 2 := by
          rw [hε₃def]
          field_simp
        have h4 : u 2 * exp (-(c₂ * a)) + d₄ = k₄ := by rw [hu2e, hk₄def]
        calc _ = (u 2 * exp (-(c₂ * a)) + d₄) + u 2 * ε₃ + ε₄ := by ring
          _ = k := by rw [h3, h4, hε₄def]; ring
      rw [hsplit, ← htot]
      exact abs_add_le_of_bounds h2 (exp_pos _) P3.le hd₄.le hε₄.le P4 hy3 hm hu2pos.le

-- `v e^{-c v}` increases on `[0, 1/c]`.
private theorem mul_exp_neg_mono {c v v' : ℝ} (hv : 0 ≤ v) (hvv : v ≤ v')
    (hv' : c * v' ≤ 1) : v * exp (-(c * v)) ≤ v' * exp (-(c * v')) := by
  have h1 : 1 - c * (v' - v) ≤ exp (-(c * (v' - v))) := by
    linarith [add_one_le_exp (-(c * (v' - v)))]
  have hv'0 : 0 ≤ v' := hv.trans hvv
  have h3 : v ≤ v' * (1 - c * (v' - v)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hvv) (sub_nonneg.2 hv')]
  have h2 : v ≤ v' * exp (-(c * (v' - v))) := h3.trans (mul_le_mul_of_nonneg_left h1 hv'0)
  calc v * exp (-(c * v)) ≤ v' * exp (-(c * (v' - v))) * exp (-(c * v)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = v' * exp (-(c * v')) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

-- `e^{-c u} - e^{-c u'} ≤ c (u' - u)` for `0 ≤ u ≤ u'` and `c ≥ 0`.
private theorem exp_neg_sub_le {c u u' : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (huu : u ≤ u') :
    exp (-(c * u)) - exp (-(c * u')) ≤ c * (u' - u) := by
  have h1 : 1 - c * (u' - u) ≤ exp (-(c * (u' - u))) := by
    linarith [add_one_le_exp (-(c * (u' - u)))]
  have h2 : exp (-(c * u')) = exp (-(c * u)) * exp (-(c * (u' - u))) := by
    rw [← exp_add]
    congr 1
    ring
  have h3 : exp (-(c * u)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h4 : 0 ≤ c * (u' - u) := mul_nonneg hc (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-(c * u))).le,
    mul_le_mul_of_nonneg_right h3 h4]

-- The adult delay map is monotone in both arguments on `[0, B]²` when `c₁ B ≤ 1`.
private theorem delay_mono {β B : ℝ} (hβ : 0 ≤ β) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hβc : β * c₂ ≤ (1 - μa) * (exp 1 * c₁)) (hB : c₁ * B ≤ 1) {u u' v v' : ℝ} (hu : 0 ≤ u)
    (huu : u ≤ u') (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ B) :
    (1 - μa) * u + β * v * exp (-(c₁ * v)) * exp (-(c₂ * u)) ≤
      (1 - μa) * u' + β * v' * exp (-(c₁ * v')) * exp (-(c₂ * u')) := by
  have hφ : v * exp (-(c₁ * v)) ≤ v' * exp (-(c₁ * v')) :=
    mul_exp_neg_mono hv hvv (by nlinarith)
  have hφ1 : v' * exp (-(c₁ * v')) ≤ 1 / (exp 1 * c₁) := mul_exp_neg_le hc₁
  have hd := exp_neg_sub_le hc₂ hu huu
  have hd0 : 0 ≤ exp (-(c₂ * u)) - exp (-(c₂ * u')) :=
    sub_nonneg.2 (exp_le_exp.2 (by nlinarith))
  have s1 : β * v * exp (-(c₁ * v)) * exp (-(c₂ * u)) ≤
      β * v' * exp (-(c₁ * v')) * exp (-(c₂ * u)) := by
    have := mul_le_mul_of_nonneg_left hφ (mul_nonneg hβ (exp_pos (-(c₂ * u))).le)
    linarith
  have hec : 0 < exp 1 * c₁ := by positivity
  have s2 : β * (v' * exp (-(c₁ * v'))) * (exp (-(c₂ * u)) - exp (-(c₂ * u'))) ≤
      (1 - μa) * (u' - u) := by
    calc _ ≤ β * (1 / (exp 1 * c₁)) * (c₂ * (u' - u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ1 hβ) hd hd0 (by positivity)
      _ = β * c₂ / (exp 1 * c₁) * (u' - u) := by ring
      _ ≤ (1 - μa) * (u' - u) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [div_le_iff₀ hec]
          exact hβc
  linarith

-- The largest of the last four values of the delay equation and `x` does not increase, and
-- tends to `x`.
private theorem delay_upper {F : ℝ → ℝ → ℝ} {a : ℕ → ℝ} {x B : ℝ} (hx : 0 < x) (hxB : x ≤ B)
    (hmono : ∀ u u' v v', 0 ≤ u → u ≤ u' → u' ≤ B → 0 ≤ v → v ≤ v' → v' ≤ B →
      F u v ≤ F u' v')
    (hcont : Continuous fun w => F w w) (hfix : F x x = x)
    (hlt : ∀ w, x < w → w ≤ B → F w w < w) (ha0 : ∀ t, 0 < a t) (haB : ∀ t, a t ≤ B)
    (hrec : ∀ t, a (t + 4) = F (a (t + 3)) (a t)) :
    Tendsto (fun t => max (max (max (a t) (a (t + 1))) (max (a (t + 2)) (a (t + 3)))) x)
      atTop (𝓝 x) := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ,
      U = fun t => max (max (max (a t) (a (t + 1))) (max (a (t + 2)) (a (t + 3)))) x :=
    ⟨_, rfl⟩
  rw [← hU]
  have hUx : ∀ t, x ≤ U t := fun t => by rw [hU]; exact le_max_right _ _
  have hUB : ∀ t, U t ≤ B := fun t => by
    rw [hU]
    exact max_le (max_le (max_le (haB _) (haB _)) (max_le (haB _) (haB _))) hxB
  have hU0 : ∀ t, a t ≤ U t := fun t => by
    rw [hU]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hU3 : ∀ t, a (t + 3) ≤ U t := fun t => by
    rw [hU]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hUle : ∀ t c, a t ≤ c → a (t + 1) ≤ c → a (t + 2) ≤ c → a (t + 3) ≤ c → x ≤ c →
      U t ≤ c := by
    intro t c h0 h1 h2 h3 hx'
    rw [hU]
    exact max_le (max_le (max_le h0 h1) (max_le h2 h3)) hx'
  have hstep : ∀ t, a (t + 4) ≤ F (U t) (U t) := fun t => by
    rw [hrec t]
    exact hmono _ _ _ _ (ha0 _).le (hU3 t) (hUB t) (ha0 _).le (hU0 t) (hUB t)
  have hgU : ∀ t, F (U t) (U t) ≤ U t := fun t => by
    rcases (hUx t).eq_or_lt with h | h
    · rw [← h, hfix]
    · exact (hlt _ h (hUB t)).le
  have hanti : Antitone U := by
    refine antitone_nat_of_succ_le fun t => hUle (t + 1) (U t) ?_ ?_ ?_ ?_ (hUx t)
    · rw [hU]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    · rw [hU]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    · exact hU3 t
    · exact (hstep t).trans (hgU t)
  have hbdd : BddBelow (range U) := ⟨x, by rintro _ ⟨t, rfl⟩; exact hUx t⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hxL : x ≤ ⨅ t, U t := le_ciInf hUx
  have hLB : ⨅ t, U t ≤ B := (ciInf_le hbdd 0).trans (hUB 0)
  have hU4 : ∀ t, U (t + 4) ≤ F (U t) (U t) := fun t => by
    have hs : ∀ j, a (t + j + 4) ≤ F (U t) (U t) := fun j =>
      (hstep (t + j)).trans (hmono _ _ _ _ (hx.le.trans (hUx _)) (hanti (Nat.le_add_right t j))
        (hUB t) (hx.le.trans (hUx _)) (hanti (Nat.le_add_right t j)) (hUB t))
    refine hUle (t + 4) _ (hs 0) (hs 1) (hs 2) (hs 3) ?_
    calc x = F x x := hfix.symm
      _ ≤ F (U t) (U t) := hmono _ _ _ _ hx.le (hUx t) (hUB t) hx.le (hUx t) (hUB t)
  have hlim4 : Tendsto (fun t => U (t + 4)) atTop (𝓝 (⨅ t, U t)) :=
    (tendsto_add_atTop_iff_nat 4).2 hlim
  have hlimF : Tendsto (fun t => F (U t) (U t)) atTop (𝓝 (F (⨅ t, U t) (⨅ t, U t))) :=
    (hcont.tendsto _).comp hlim
  have hLF := le_of_tendsto_of_tendsto' hlim4 hlimF hU4
  have hLx : ⨅ t, U t = x := by
    by_contra hne
    have := hlt _ (lt_of_le_of_ne hxL (Ne.symm hne)) hLB
    linarith
  exact hLx ▸ hlim

-- The smallest of the last four values of the delay equation and `x` does not decrease, and
-- tends to `x`.
private theorem delay_lower {F : ℝ → ℝ → ℝ} {a : ℕ → ℝ} {x B : ℝ} (hx : 0 < x) (hxB : x ≤ B)
    (hmono : ∀ u u' v v', 0 ≤ u → u ≤ u' → u' ≤ B → 0 ≤ v → v ≤ v' → v' ≤ B →
      F u v ≤ F u' v')
    (hcont : Continuous fun w => F w w) (hfix : F x x = x)
    (hgt : ∀ w, 0 < w → w < x → w < F w w) (ha0 : ∀ t, 0 < a t) (haB : ∀ t, a t ≤ B)
    (hrec : ∀ t, a (t + 4) = F (a (t + 3)) (a t)) :
    Tendsto (fun t => min (min (min (a t) (a (t + 1))) (min (a (t + 2)) (a (t + 3)))) x)
      atTop (𝓝 x) := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ,
      V = fun t => min (min (min (a t) (a (t + 1))) (min (a (t + 2)) (a (t + 3)))) x :=
    ⟨_, rfl⟩
  rw [← hV]
  have hVx : ∀ t, V t ≤ x := fun t => by rw [hV]; exact min_le_right _ _
  have hV0 : ∀ t, 0 < V t := fun t => by
    rw [hV]
    exact lt_min (lt_min (lt_min (ha0 _) (ha0 _)) (lt_min (ha0 _) (ha0 _))) hx
  have hVa0 : ∀ t, V t ≤ a t := fun t => by
    rw [hV]; exact min_le_of_left_le (min_le_of_left_le (min_le_left _ _))
  have hVa3 : ∀ t, V t ≤ a (t + 3) := fun t => by
    rw [hV]; exact min_le_of_left_le (min_le_of_right_le (min_le_right _ _))
  have hleV : ∀ t c, c ≤ a t → c ≤ a (t + 1) → c ≤ a (t + 2) → c ≤ a (t + 3) → c ≤ x →
      c ≤ V t := by
    intro t c h0 h1 h2 h3 hx'
    rw [hV]
    exact le_min (le_min (le_min h0 h1) (le_min h2 h3)) hx'
  have hVB : ∀ t, V t ≤ B := fun t => (hVx t).trans hxB
  have hstep : ∀ t, F (V t) (V t) ≤ a (t + 4) := fun t => by
    rw [hrec t]
    exact hmono _ _ _ _ (hV0 t).le (hVa3 t) (haB _) (hV0 t).le (hVa0 t) (haB _)
  have hgV : ∀ t, V t ≤ F (V t) (V t) := fun t => by
    rcases (hVx t).eq_or_lt with h | h
    · rw [h, hfix]
    · exact (hgt _ (hV0 t) h).le
  have hmon : Monotone V := by
    refine monotone_nat_of_le_succ fun t => hleV (t + 1) (V t) ?_ ?_ ?_ ?_ (hVx t)
    · rw [hV]; exact min_le_of_left_le (min_le_of_left_le (min_le_right _ _))
    · rw [hV]; exact min_le_of_left_le (min_le_of_right_le (min_le_left _ _))
    · exact hVa3 t
    · exact (hgV t).trans (hstep t)
  have hbdd : BddAbove (range V) := ⟨x, by rintro _ ⟨t, rfl⟩; exact hVx t⟩
  have hlim := tendsto_atTop_ciSup hmon hbdd
  have hLx' : ⨆ t, V t ≤ x := ciSup_le hVx
  have hL0 : 0 < ⨆ t, V t := (hV0 0).trans_le (le_ciSup hbdd 0)
  have hV4 : ∀ t, F (V t) (V t) ≤ V (t + 4) := fun t => by
    have hs : ∀ j, F (V t) (V t) ≤ a (t + j + 4) := fun j =>
      (hmono _ _ _ _ (hV0 t).le (hmon (Nat.le_add_right t j)) (hVB _) (hV0 t).le
        (hmon (Nat.le_add_right t j)) (hVB _)).trans (hstep (t + j))
    refine hleV (t + 4) _ (hs 0) (hs 1) (hs 2) (hs 3) ?_
    calc F (V t) (V t) ≤ F x x := hmono _ _ _ _ (hV0 t).le (hVx t) hxB (hV0 t).le (hVx t) hxB
      _ = x := hfix
  have hlim4 : Tendsto (fun t => V (t + 4)) atTop (𝓝 (⨆ t, V t)) :=
    (tendsto_add_atTop_iff_nat 4).2 hlim
  have hlimF : Tendsto (fun t => F (V t) (V t)) atTop (𝓝 (F (⨆ t, V t) (⨆ t, V t))) :=
    (hcont.tendsto _).comp hlim
  have hLF := le_of_tendsto_of_tendsto' hlimF hlim4 hV4
  have hLx : ⨆ t, V t = x := by
    by_contra hne
    have := hgt _ hL0 (lt_of_le_of_ne hLx' hne)
    linarith
  exact hLx ▸ hlim

-- A positive solution of the delay equation that stays in `(0, B]` tends to `x`.
private theorem tendsto_of_delay {F : ℝ → ℝ → ℝ} {a : ℕ → ℝ} {x B : ℝ} (hx : 0 < x)
    (hxB : x ≤ B)
    (hmono : ∀ u u' v v', 0 ≤ u → u ≤ u' → u' ≤ B → 0 ≤ v → v ≤ v' → v' ≤ B →
      F u v ≤ F u' v')
    (hcont : Continuous fun w => F w w) (hfix : F x x = x)
    (hlt : ∀ w, x < w → w ≤ B → F w w < w) (hgt : ∀ w, 0 < w → w < x → w < F w w)
    (ha0 : ∀ t, 0 < a t) (haB : ∀ t, a t ≤ B) (hrec : ∀ t, a (t + 4) = F (a (t + 3)) (a t)) :
    Tendsto a atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (delay_lower hx hxB hmono hcont hfix hgt ha0 haB hrec)
    (delay_upper hx hxB hmono hcont hfix hlt ha0 haB hrec)
    (fun _ => min_le_of_left_le (min_le_of_left_le (min_le_left _ _)))
    (fun _ => le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))

-- Along an orbit from a nonzero state with nonnegative coordinates, the mature adults tend to
-- `A₂*` on the range of the global stability theorem.
private theorem tendsto_adults {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1)
    (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa)
    (hR : 1 < R₀) (hRe : R₀ < exp 1) (hRc : R₀ * (c₂ * μa) < exp 1 * c₁ * (1 - μa))
    (ha : a = log R₀ / (c₁ + c₂)) {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0) :
    Tendsto (fun n : ℕ => ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 3) atTop (𝓝 a) := by
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  have hμa1 : μa < 1 := by
    by_contra h
    push Not at h
    have h1 : exp 1 * c₁ * (1 - μa) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : 0 < R₀ * (c₂ * μa) := by positivity
    linarith
  obtain ⟨β, hβdef⟩ : ∃ β, β = b * (1 - μl) * (1 - μp) := ⟨_, rfl⟩
  have hβR : β = μa * R₀ := by rw [hβdef, hR₀]; field_simp
  have hβ : 0 < β := by rw [hβR]; positivity
  obtain ⟨f, hf⟩ : ∃ f, f = lpaaMap b μl μp μa c₁ c₂ := ⟨_, rfl⟩
  rw [← hf]
  have hmaps : MapsTo f {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} := by
    intro x hx
    rw [hf]
    exact lpaaMap_nonneg hb.le hμl.le hμp.le hμa1.le hx
  have hS : ∀ n : ℕ, ∀ i, 0 ≤ (f^[n] y) i := fun n => (hmaps.iterate n) hy
  have h0 : ∀ s : ℕ, (f^[s + 1] y) 0 = b * (f^[s] y) 3 * exp (-(c₁ * (f^[s] y) 3)) :=
    fun s => by rw [iterate_succ_apply', hf]; rfl
  have h1 : ∀ s : ℕ, (f^[s + 1] y) 1 = (1 - μl) * (f^[s] y) 0 :=
    fun s => by rw [iterate_succ_apply', hf]; rfl
  have h2 : ∀ s : ℕ, (f^[s + 1] y) 2 = (1 - μp) * (f^[s] y) 1 :=
    fun s => by rw [iterate_succ_apply', hf]; rfl
  have h3 : ∀ s : ℕ, (f^[s + 1] y) 3 =
      (f^[s] y) 2 * exp (-(c₂ * (f^[s] y) 3)) + (1 - μa) * (f^[s] y) 3 :=
    fun s => by rw [iterate_succ_apply', hf]; rfl
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun n => (f^[n] y) 3 := ⟨_, rfl⟩
  rw [show (fun n : ℕ => (f^[n] y) 3) = A from hA.symm]
  have hAnn : ∀ t, 0 ≤ A t := fun t => by rw [hA]; exact hS t 3
  have hrecA : ∀ t, A (t + 4) = (1 - μa) * A (t + 3) +
      β * A t * exp (-(c₁ * A t)) * exp (-(c₂ * A (t + 3))) := by
    intro t
    have e3 : (f^[t + 4] y) 3 = (f^[t + 3] y) 2 * exp (-(c₂ * (f^[t + 3] y) 3)) +
        (1 - μa) * (f^[t + 3] y) 3 := h3 (t + 3)
    have e2 : (f^[t + 3] y) 2 = (1 - μp) * (f^[t + 2] y) 1 := h2 (t + 2)
    have e1 : (f^[t + 2] y) 1 = (1 - μl) * (f^[t + 1] y) 0 := h1 (t + 1)
    rw [hA]
    simp only
    rw [e3, e2, e1, h0 t, hβdef]
    ring
  -- The mature adults are positive from the fourth state on.
  have hstepA : ∀ s, (1 - μa) * A s ≤ A (s + 1) := fun s => by
    rw [hA]
    simp only
    rw [h3 s]
    have := mul_nonneg (hS s 2) (exp_pos (-(c₂ * (f^[s] y) 3))).le
    linarith
  have hgeA : ∀ s, (f^[s] y) 2 * exp (-(c₂ * A s)) ≤ A (s + 1) := fun s => by
    rw [hA]
    simp only
    rw [h3 s]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - μa) (hS s 3)
    linarith
  have hA3 : 0 < A 3 := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < y i := by
      by_contra hcon
      push Not at hcon
      exact hy0 (funext fun i => le_antisymm (hcon i) (hy i))
    have hq1 : 0 < 1 - μa := by linarith
    have hA12 : 0 < A 1 → 0 < A 3 := fun h => by
      have := hstepA 1
      have := hstepA 2
      have : 0 < (1 - μa) * A 1 := mul_pos hq1 h
      have : 0 < A 2 := by linarith
      have : 0 < (1 - μa) * A 2 := mul_pos hq1 this
      linarith
    fin_cases i
    · have e : (f^[2] y) 2 = (1 - μp) * ((1 - μl) * y 0) := by
        rw [show (f^[2] y) 2 = (1 - μp) * (f^[1] y) 1 from h2 1,
          show (f^[1] y) 1 = (1 - μl) * (f^[0] y) 0 from h1 0]
        rfl
      have hp : 0 < (f^[2] y) 2 * exp (-(c₂ * A 2)) := by
        rw [e]
        exact mul_pos (mul_pos (by linarith) (mul_pos (by linarith) hi)) (exp_pos _)
      exact hp.trans_le (hgeA 2)
    · have e : (f^[1] y) 2 = (1 - μp) * y 1 := h2 0
      have hp : 0 < (f^[1] y) 2 * exp (-(c₂ * A 1)) := by
        rw [e]
        exact mul_pos (mul_pos (by linarith) hi) (exp_pos _)
      have h2' : 0 < A 2 := hp.trans_le (hgeA 1)
      have := hstepA 2
      have : 0 < (1 - μa) * A 2 := mul_pos hq1 h2'
      linarith
    · have hp : 0 < (f^[0] y) 2 * exp (-(c₂ * A 0)) := mul_pos hi (exp_pos _)
      exact hA12 (hp.trans_le (hgeA 0))
    · have h0' : 0 < A 0 := by rw [hA]; exact hi
      have := hstepA 0
      exact hA12 (by nlinarith)
  have hApos : ∀ t, 0 < A (t + 3) := fun t => by
    induction t with
    | zero => exact hA3
    | succ t ih =>
      have := hstepA (t + 3)
      have : 0 < (1 - μa) * A (t + 3) := mul_pos (by linarith) ih
      exact this.trans_le (hstepA (t + 3))
  -- An eventual upper bound below `1 / c₁`.
  obtain ⟨K, hKdef⟩ : ∃ K, K = R₀ / (exp 1 * c₁) := ⟨_, rfl⟩
  have hec : 0 < exp 1 * c₁ := by positivity
  have hKμ : β / (exp 1 * c₁) = μa * K := by rw [hKdef, hβR]; ring
  have hK1 : c₁ * K < 1 := by
    rw [hKdef, mul_div_assoc', div_lt_one hec]
    nlinarith
  have hAup : ∀ t, A (t + 4) ≤ (1 - μa) * A (t + 3) + μa * K := fun t => by
    rw [hrecA t, ← hKμ]
    have e1 : A t * exp (-(c₁ * A t)) ≤ 1 / (exp 1 * c₁) := mul_exp_neg_le hc₁
    have e2 : exp (-(c₂ * A (t + 3))) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hApos t])
    have e3 : 0 ≤ A t * exp (-(c₁ * A t)) := mul_nonneg (hAnn t) (exp_pos _).le
    have : β * A t * exp (-(c₁ * A t)) * exp (-(c₂ * A (t + 3))) ≤ β / (exp 1 * c₁) := by
      calc _ = β * (A t * exp (-(c₁ * A t))) * exp (-(c₂ * A (t + 3))) := by ring
        _ ≤ β * (A t * exp (-(c₁ * A t))) * 1 :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hβ.le e3)
        _ ≤ β * (1 / (exp 1 * c₁)) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left e1 hβ.le
        _ = β / (exp 1 * c₁) := by ring
    linarith
  obtain ⟨B, hBdef⟩ : ∃ B, B = (K + 1 / c₁) / 2 := ⟨_, rfl⟩
  have hKB : K < B := by
    rw [hBdef]
    have : K < 1 / c₁ := by rw [lt_div_iff₀ hc₁]; linarith
    linarith
  have hB1 : c₁ * B ≤ 1 := by
    rw [hBdef, show c₁ * ((K + 1 / c₁) / 2) = (c₁ * K + 1) / 2 by field_simp]
    linarith
  obtain ⟨M, hMdef⟩ : ∃ M, M = max (A 3 - K) 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hdecay : ∀ t, A (t + 3) - K ≤ (1 - μa) ^ t * M := fun t => by
    induction t with
    | zero => rw [hMdef]; simp
    | succ t ih =>
      have h := hAup t
      calc A (t + 1 + 3) - K = A (t + 4) - K := rfl
        _ ≤ (1 - μa) * (A (t + 3) - K) := by linarith
        _ ≤ (1 - μa) * ((1 - μa) ^ t * M) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - μa) ^ (t + 1) * M := by ring
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.2 hKB) (by linarith : (0 : ℝ) < M + 1)) (by linarith : 1 - μa < 1)
  have hT' : (1 - μa) ^ T * (M + 1) < B - K := by rwa [lt_div_iff₀ (by linarith)] at hT
  have hAB : ∀ t, T ≤ t → A (t + 3) ≤ B := fun t ht => by
    have e1 := hdecay t
    have e2 : (1 - μa) ^ t ≤ (1 - μa) ^ T := pow_le_pow_of_le_one (by linarith) (by linarith) ht
    have e3 : 0 ≤ (1 - μa) ^ T := pow_nonneg (by linarith) T
    nlinarith [mul_le_mul_of_nonneg_right e2 hM0]
  -- The adult delay map and its fixed point.
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have ha0 : 0 < a := ha ▸ div_pos (log_pos hR) hc
  have haK : a ≤ K := by
    have hlog : log R₀ ≤ R₀ / exp 1 := by
      have := log_le_sub_one_of_pos (show 0 < R₀ / exp 1 by positivity)
      rw [log_div hR0.ne' (exp_pos 1).ne', log_exp] at this
      linarith
    rw [ha, hKdef]
    calc log R₀ / (c₁ + c₂) ≤ log R₀ / c₁ :=
          div_le_div_of_nonneg_left (log_pos hR).le hc₁ (by linarith)
      _ ≤ R₀ / exp 1 / c₁ := div_le_div_of_nonneg_right hlog hc₁.le
      _ = R₀ / (exp 1 * c₁) := by ring
  have hprod : ∀ w, exp (-(c₁ * w)) * exp (-(c₂ * w)) = exp (-((c₁ + c₂) * w)) := fun w => by
    rw [← exp_add]
    congr 1
    ring
  have hβe : β * exp (-((c₁ + c₂) * a)) = μa := by
    rw [hβR, exp_neg, hexp]
    field_simp
  have hβc : β * c₂ ≤ (1 - μa) * (exp 1 * c₁) := by rw [hβR]; nlinarith
  refine (tendsto_add_atTop_iff_nat (T + 3)).1 ?_
  refine tendsto_of_delay (F := fun u v => (1 - μa) * u + β * v * exp (-(c₁ * v)) *
      exp (-(c₂ * u))) (B := B) ha0 (haK.trans hKB.le) ?_ (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u u' v v' hu huu _ hv hvv hv'
    exact delay_mono hβ.le hc₁ hc₂.le hβc hB1 hu huu hv hvv hv'
  · rw [mul_assoc (β * a), hprod, mul_comm β a, mul_assoc a, hβe]
    ring
  · intro w hw _
    rw [mul_assoc (β * w), hprod]
    have e1 : exp (-((c₁ + c₂) * w)) < exp (-((c₁ + c₂) * a)) :=
      exp_lt_exp.2 (by nlinarith)
    have e2 : β * w * exp (-((c₁ + c₂) * w)) < β * w * exp (-((c₁ + c₂) * a)) :=
      mul_lt_mul_of_pos_left e1 (mul_pos hβ (ha0.trans hw))
    have e3 : β * w * exp (-((c₁ + c₂) * a)) = μa * w := by rw [← hβe]; ring
    linarith
  · intro w hw hwa
    rw [mul_assoc (β * w), hprod]
    have e1 : exp (-((c₁ + c₂) * a)) < exp (-((c₁ + c₂) * w)) :=
      exp_lt_exp.2 (by nlinarith)
    have e2 : β * w * exp (-((c₁ + c₂) * a)) < β * w * exp (-((c₁ + c₂) * w)) :=
      mul_lt_mul_of_pos_left e1 (mul_pos hβ hw)
    have e3 : β * w * exp (-((c₁ + c₂) * a)) = μa * w := by rw [← hβe]; ring
    linarith
  · intro t
    rw [show t + (T + 3) = t + T + 3 by omega]
    exact hApos (t + T)
  · intro t
    rw [show t + (T + 3) = t + T + 3 by omega]
    exact hAB (t + T) (Nat.le_add_left T t)
  · intro t
    rw [show t + 4 + (T + 3) = t + T + 3 + 4 by omega,
      show t + 3 + (T + 3) = t + T + 3 + 3 by omega, show t + (T + 3) = t + T + 3 by omega]
    exact hrecA (t + T + 3)

/-- **Global stability of the positive equilibrium of the LPAA model.** One step of the LPAA model
of a flour beetle population sends a state $(L, P, A_1, A_2)$ of larvae, pupae, callow
adults and mature adults to
$(b A_2 e^{-c_1 A_2}, (1 - \mu_l) L, (1 - \mu_p) P, A_1 e^{-c_2 A_2} + (1 - \mu_a) A_2)$, where $b$
is the fecundity, $\mu_l, \mu_p, \mu_a$ are the larval, pupal and adult mortalities and $c_1, c_2$
are the cannibalism coefficients. Let $b > 0$, $\mu_l, \mu_p < 1$, $\mu_a > 0$ and $c_1, c_2 > 0$,
let $R_0 = b (1 - \mu_l)(1 - \mu_p) / \mu_a$, let $A_2^* = \ln R_0 / (c_1 + c_2)$, let
$E^* = (L^*, P^*, A_1^*, A_2^*)$ with $L^* = b A_2^* e^{-c_1 A_2^*}$, $P^* = (1 - \mu_l) L^*$ and
$A_1^* = \mu_a A_2^* e^{c_2 A_2^*}$, the positive equilibrium of the model, and let $S$ be the set
of states with nonnegative coordinates. If

$$1 < R_0 < \min\Big\{e,\ \frac{e c_1 (1 - \mu_a)}{c_2 \mu_a}\Big\},$$

then:

1. $E^*$ is locally asymptotically stable relative to $S$;
2. every orbit that starts at a state of $S$ other than $0$ tends to $E^*$.

Item 2 excludes the extinction state $0$, which is a fixed point. This
range of $R_0$ is empty unless $\mu_a < 1$.

Source: S. J. Brozak, S. Peralta, T. Phan, J. D. Nagy and Y. Kuang, "Dynamics of an LPAA model for
*Tribolium* growth: insights into population chaos", arXiv:2411.14603 (2024), Theorem 7.1, which
states that the positive steady state is globally asymptotically stable on this range of $R_0$, for
$b > 0$, mortalities in $(0, 1)$ and $c_1, c_2 > 0$; here $\mu_l$ and $\mu_p$ are any numbers below
$1$, $\mu_a$ is any positive number, and the orbits start at every nonzero state of $S$, where the
source's proof takes $A_2(0) > 0$. The proof is derived here: the mature adults satisfy a delay
equation that is monotone on a box the orbit enters, and the largest and the smallest of four
consecutive values of its solution converge to $A_2^*$. -/
theorem lpaaMap_global_stability {R₀ a : ℝ} (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1)
    (hμa : 0 < μa) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hR₀ : R₀ = b * (1 - μl) * (1 - μp) / μa)
    (hR : 1 < R₀) (hR' : R₀ < min (exp 1) (exp 1 * c₁ * (1 - μa) / (c₂ * μa)))
    (ha : a = log R₀ / (c₁ + c₂)) :
    IsLocallyAsymptoticallyStableOn (lpaaMap b μl μp μa c₁ c₂) {x | ∀ i, 0 ≤ x i}
      ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))), μa * a * exp (c₂ * a),
        a] ∧
    ∀ y ∈ {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}, y ≠ 0 →
      Tendsto (fun n : ℕ => (lpaaMap b μl μp μa c₁ c₂)^[n] y) atTop
        (𝓝 ![b * a * exp (-(c₁ * a)), (1 - μl) * (b * a * exp (-(c₁ * a))),
          μa * a * exp (c₂ * a), a]) := by
  obtain ⟨hRe, hRc'⟩ := lt_min_iff.1 hR'
  have hcμ : 0 < c₂ * μa := mul_pos hc₂ hμa
  have hRc : R₀ * (c₂ * μa) < exp 1 * c₁ * (1 - μa) := (lt_div_iff₀ hcμ).1 hRc'
  have hR0 : 0 < R₀ := by linarith
  have hc : 0 < c₁ + c₂ := by linarith
  have hμa1 : μa < 1 := by
    by_contra h
    push Not at h
    have h1 : exp 1 * c₁ * (1 - μa) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : 0 < R₀ * (c₂ * μa) := by positivity
    linarith
  -- The global range lies inside the local one.
  have hloc : R₀ < min (exp (1 + c₂ / c₁)) (exp ((1 - μa) / μa * (1 + c₁ / c₂))) := by
    refine lt_min (hRe.trans (exp_lt_exp.2 (by have := div_pos hc₂ hc₁; linarith))) ?_
    obtain ⟨z, hz⟩ : ∃ z, z = c₁ * (1 - μa) / (c₂ * μa) := ⟨_, rfl⟩
    have hz0 : 0 < z := by rw [hz]; exact div_pos (mul_pos hc₁ (by linarith)) hcμ
    have h1 : R₀ < exp 1 * z := by
      rw [hz, mul_div_assoc', ← mul_assoc]
      exact hRc'
    have h2 : exp 1 * z ≤ exp z := by
      have := add_one_le_exp (z - 1)
      have h3 : exp 1 * exp (z - 1) = exp z := by rw [← exp_add]; ring_nf
      nlinarith [exp_pos 1]
    have h4 : z ≤ (1 - μa) / μa * (1 + c₁ / c₂) := by
      have : (1 - μa) / μa * (1 + c₁ / c₂) = (1 - μa) / μa + z := by
        rw [hz]
        field_simp
      rw [this]
      have : 0 ≤ (1 - μa) / μa := div_nonneg (by linarith) hμa.le
      linarith
    exact h1.trans_le (h2.trans (exp_le_exp.2 h4))
  refine ⟨(isLocallyAsymptoticallyStableOn_lpaaMap hb hμl hμp hμa hc₁ hc₂ hR₀ hR hloc
    ha).mono (subset_univ _), fun y hy hy0 => ?_⟩
  -- The full state follows the mature adults.
  have hA := tendsto_adults hb hμl hμp hμa hc₁ hc₂ hR₀ hR hRe hRc ha hy hy0
  have hexp : exp ((c₁ + c₂) * a) = R₀ := by rw [ha, mul_div_cancel₀ _ hc.ne', exp_log hR0]
  have hbq : b * (1 - μl) * (1 - μp) = μa * R₀ := by rw [hR₀]; field_simp
  have hkey : (1 - μp) * ((1 - μl) * (b * a * exp (-(c₁ * a)))) = μa * a * exp (c₂ * a) := by
    have h : exp (c₂ * a) = R₀ * exp (-(c₁ * a)) := by
      rw [← hexp, ← exp_add]
      ring_nf
    rw [h]
    linear_combination (a * exp (-(c₁ * a))) * hbq
  have hL : Tendsto (fun n : ℕ => ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 0) atTop
      (𝓝 (b * a * exp (-(c₁ * a)))) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hcont : Continuous fun s : ℝ => b * s * exp (-(c₁ * s)) := by fun_prop
    have := (hcont.tendsto a).comp hA
    refine this.congr fun n => ?_
    change b * ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 3 *
        exp (-(c₁ * ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 3)) =
      ((lpaaMap b μl μp μa c₁ c₂)^[n + 1] y) 0
    rw [iterate_succ_apply']
    rfl
  have hP : Tendsto (fun n : ℕ => ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 1) atTop
      (𝓝 ((1 - μl) * (b * a * exp (-(c₁ * a))))) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    refine (hL.const_mul (1 - μl)).congr fun n => ?_
    rw [iterate_succ_apply']
    rfl
  have hA1 : Tendsto (fun n : ℕ => ((lpaaMap b μl μp μa c₁ c₂)^[n] y) 2) atTop
      (𝓝 (μa * a * exp (c₂ * a))) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    rw [← hkey]
    refine (hP.const_mul (1 - μp)).congr fun n => ?_
    rw [iterate_succ_apply']
    rfl
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact hL
  · exact hP
  · exact hA1
  · exact hA

end Domains.Biology.Ecology.LPAATribolium
