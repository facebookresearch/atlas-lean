/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of minibatch gradient descent on a quadratic model

How do the best step size and the progress of one step of stochastic gradient descent change with
the batch size $B$? On a quadratic model the answer is exact. With the noise scale
$B_{\mathrm{noise}} = s/\langle G, HG\rangle$, the best step is
$\varepsilon_{\max}/(1 + B_{\mathrm{noise}}/B)$ and the best expected decrease is
$\Delta_{\max}/(1 + B_{\mathrm{noise}}/B)$, and the numbers of steps and of examples needed for a
given decrease trade off along a hyperbola.

Throughout, $E$ is a real inner product space, $H : E \to E$ a continuous linear map with
$\langle Hx, y\rangle = \langle x, Hy\rangle$ for all $x, y$, and
$L(w) = L(w_0) + \langle G, w - w_0\rangle + \frac{1}{2}\langle w - w_0, H(w - w_0)\rangle$. One
step from $w_0$ with the step $\varepsilon$ uses the batch gradient
$\hat g = G + \frac{1}{B}\sum_{b < B} \xi_b$, where the noises $\xi_b$ are maps from a probability
space to $E$ such that $\langle v, \xi_b\rangle$ is integrable with mean $0$ for every $v$ and $b$,
and $\langle \xi_b, H\xi_c\rangle$ is integrable with mean $0$ for $b \ne c$ and mean $s$ for
$b = c$.

* `expected_one_step_change`: for $B \ge 1$ and every real $\varepsilon$, the mean of
  $L(w_0 - \varepsilon\hat g) - L(w_0)$ is
  $-\varepsilon\|G\|^2 + \frac{\varepsilon^2}{2}(\langle G, HG\rangle + s/B)$.
* `best_step`: for real $g$, $h$, $s$ and $B > 0$ with $A = h + s/B > 0$,
  $-\varepsilon g + \frac{\varepsilon^2}{2} A \ge -g^2/(2A)$ for every real $\varepsilon$, with
  equality at $\varepsilon = g/A$; for $h > 0$, $g/A = (g/h)/(1 + (s/h)/B)$ and
  $g^2/(2A) = (g^2/(2h))/(1 + (s/h)/B)$; and for $h = 0$, $g/A = Bg/s$.
* `steps_examples_tradeoff`: for positive $D$, $\Delta$, $B_{\mathrm{noise}}$ and $B$, with
  $S = D(1 + B_{\mathrm{noise}}/B)/\Delta$, $N = BS$, $S_{\min} = D/\Delta$ and
  $N_{\min} = D B_{\mathrm{noise}}/\Delta$: $(S/S_{\min} - 1)(N/N_{\min} - 1) = 1$, $S > S_{\min}$,
  $N > N_{\min}$, and for $B = B_{\mathrm{noise}}$, $S = 2S_{\min}$ and $N = 2N_{\min}$.

**Reading.** With $g = \|G\|^2$, $h = \langle G, HG\rangle > 0$ and $s \ge 0$, the first two
theorems give the best step $\varepsilon_{\max}/(1 + B_{\mathrm{noise}}/B)$ and the best expected
decrease $\Delta_{\max}/(1 + B_{\mathrm{noise}}/B)$ of one step, with
$\varepsilon_{\max} = \|G\|^2/h$, $\Delta_{\max} = \|G\|^4/(2h)$ and $B_{\mathrm{noise}} = s/h$; for
$s > 0$ the last theorem counts the steps $S$ and the examples $N$ of a decrease $D$ made of such
steps. In one dimension with $G = H = 1$ and $s = 10$, so that $B_{\mathrm{noise}} = 10$, the best
steps for $B = 1, 10, 100$ are $1/11$, $1/2$ and $10/11$ and the best expected decreases $1/22$,
$1/4$ and $5/11$; and $(S/S_{\min}, N/N_{\min})$ is $(11, 11/10)$ for $B = 1$, $(2, 2)$ for $B = 10$
and $(5/4, 5)$ for $B = 40$.

## References

* S. McCandlish, J. Kaplan, D. Amodei and the OpenAI Dota Team, *An empirical model of large-batch
  training*, arXiv:1812.06162 (2018).
-/

@[expose] public section

namespace Cslib.MachineLearning.BatchSizeOneStep

open MeasureTheory Finset

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The change of the quadratic model after one step, as a sum of terms that are linear in each
-- noise or in each pair of noises.
private lemma change_expand (L : E → ℝ) (w₀ G : E) (H : E →L[ℝ] E)
    (hH : ∀ x y, inner ℝ (H x) y = inner ℝ x (H y))
    (hL : ∀ w, L w = L w₀ + inner ℝ G (w - w₀) + 1 / 2 * inner ℝ (w - w₀) (H (w - w₀)))
    {B : ℕ} (ξ : Fin B → E) (ε : ℝ) :
    L (w₀ - ε • (G + (B : ℝ)⁻¹ • ∑ b, ξ b)) - L w₀ =
      (-ε * ‖G‖ ^ 2 + ε ^ 2 / 2 * inner ℝ G (H G)) +
        (-ε * (B : ℝ)⁻¹) * ∑ b, inner ℝ G (ξ b) +
        (ε ^ 2 * (B : ℝ)⁻¹) * ∑ b, inner ℝ (H G) (ξ b) +
        (ε ^ 2 / 2 * (B : ℝ)⁻¹ ^ 2) * ∑ b, ∑ c, inner ℝ (ξ b) (H (ξ c)) := by
  set β := (B : ℝ)⁻¹
  set S := ∑ b, ξ b
  set u := G + β • S with hu
  have hA : L (w₀ - ε • u) - L w₀ = -ε * inner ℝ G u + ε ^ 2 / 2 * inner ℝ u (H u) := by
    rw [hL, show w₀ - ε • u - w₀ = -(ε • u) by abel, map_neg, map_smul, inner_neg_left,
      inner_neg_right, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right]
    ring
  have hB : inner ℝ G u = ‖G‖ ^ 2 + β * ∑ b, inner ℝ G (ξ b) := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sum]
  have h2 : inner ℝ (H G) S = ∑ b, inner ℝ (H G) (ξ b) := inner_sum _ _ _
  have h3 : inner ℝ S (H S) = ∑ b, ∑ c, inner ℝ (ξ b) (H (ξ c)) := by
    rw [sum_inner]
    refine sum_congr rfl fun b _ => ?_
    rw [map_sum, inner_sum]
  have h4 : inner ℝ G (H S) = inner ℝ (H G) S := (hH G S).symm
  have h5 : inner ℝ S (H G) = inner ℝ (H G) S := real_inner_comm _ _
  have hC : inner ℝ u (H u) =
      inner ℝ G (H G) + 2 * β * inner ℝ (H G) S + β ^ 2 * inner ℝ S (H S) := by
    rw [hu, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h4, h5]
    ring
  rw [hA, hB, hC, h2, h3]
  ring

/-- **On a quadratic model, the mean change of the loss after one step with a batch of $B$ noisy
gradients is $-\varepsilon\|G\|^2 + \frac{\varepsilon^2}{2}(\langle G, HG\rangle + s/B)$.** Let $E$
be a real inner product space, $H : E \to E$ a continuous linear map with
$\langle Hx, y\rangle = \langle x, Hy\rangle$ for all $x, y$, and $L : E \to \mathbb{R}$ with
$L(w) = L(w_0) + \langle G, w - w_0\rangle + \frac{1}{2}\langle w - w_0, H(w - w_0)\rangle$ for
every $w$. Let $(\Omega, \mu)$ be a probability space, $B \ge 1$, $s$ a real number and
$\xi_b : \Omega \to E$ for $b < B$, such that $\omega \mapsto \langle v, \xi_b(\omega)\rangle$ is
integrable with integral $0$ for every $v$ and $b$, and
$\omega \mapsto \langle \xi_b(\omega), H\xi_c(\omega)\rangle$ is integrable with integral $0$ for
$b \ne c$ and with integral $s$ for $b = c$. Let $\hat g = G + \frac{1}{B}\sum_{b < B} \xi_b$. Then
for every real $\varepsilon$, the integral of $L(w_0 - \varepsilon\hat g) - L(w_0)$ is
$-\varepsilon\|G\|^2 + \frac{\varepsilon^2}{2}(\langle G, HG\rangle + s/B)$.

Source: in substance, S. McCandlish, J. Kaplan, D. Amodei and the OpenAI Dota Team, *An empirical
model of large-batch training*, arXiv:1812.06162 (2018), where $s$ is the trace of $H$ times the
covariance of one noise; written here with integrals of inner products and no model of the law, and
the proof is derived here. -/
theorem expected_one_step_change (μ : Measure Ω) [IsProbabilityMeasure μ] (L : E → ℝ) (w₀ G : E)
    (H : E →L[ℝ] E) (hH : ∀ x y, inner ℝ (H x) y = inner ℝ x (H y))
    (hL : ∀ w, L w = L w₀ + inner ℝ G (w - w₀) + 1 / 2 * inner ℝ (w - w₀) (H (w - w₀)))
    {B : ℕ} (hB : 0 < B) (ξ : Fin B → Ω → E) (s : ℝ)
    (hmean : ∀ b v,
      Integrable (fun ω => inner ℝ v (ξ b ω)) μ ∧ ∫ ω, inner ℝ v (ξ b ω) ∂μ = 0)
    (hcross : ∀ b c, b ≠ c → Integrable (fun ω => inner ℝ (ξ b ω) (H (ξ c ω))) μ ∧
      ∫ ω, inner ℝ (ξ b ω) (H (ξ c ω)) ∂μ = 0)
    (hvar : ∀ b, Integrable (fun ω => inner ℝ (ξ b ω) (H (ξ b ω))) μ ∧
      ∫ ω, inner ℝ (ξ b ω) (H (ξ b ω)) ∂μ = s) (ε : ℝ) :
    ∫ ω, (L (w₀ - ε • (G + (B : ℝ)⁻¹ • ∑ b, ξ b ω)) - L w₀) ∂μ =
      -ε * ‖G‖ ^ 2 + ε ^ 2 / 2 * (inner ℝ G (H G) + s / B) := by
  have hpt := fun ω => change_expand L w₀ G H hH hL (fun b => ξ b ω) ε
  simp only [hpt]
  have hX : Integrable (fun ω => ∑ b, inner ℝ G (ξ b ω)) μ :=
    integrable_finsetSum _ fun b _ => (hmean b G).1
  have hY : Integrable (fun ω => ∑ b, inner ℝ (H G) (ξ b ω)) μ :=
    integrable_finsetSum _ fun b _ => (hmean b (H G)).1
  have hZ1 : ∀ b c, Integrable (fun ω => inner ℝ (ξ b ω) (H (ξ c ω))) μ := by
    intro b c
    by_cases hbc : b = c
    · subst hbc
      exact (hvar b).1
    · exact (hcross b c hbc).1
  have hZ : Integrable (fun ω => ∑ b, ∑ c, inner ℝ (ξ b ω) (H (ξ c ω))) μ :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hZ1 b c
  have iX : ∫ ω, ∑ b, inner ℝ G (ξ b ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun b _ => (hmean b G).1]
    exact sum_eq_zero fun b _ => (hmean b G).2
  have iY : ∫ ω, ∑ b, inner ℝ (H G) (ξ b ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun b _ => (hmean b (H G)).1]
    exact sum_eq_zero fun b _ => (hmean b (H G)).2
  have iZ : ∫ ω, ∑ b, ∑ c, inner ℝ (ξ b ω) (H (ξ c ω)) ∂μ = B * s := by
    rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hZ1 b c]
    have h1 : ∀ b, ∫ ω, ∑ c, inner ℝ (ξ b ω) (H (ξ c ω)) ∂μ = s := by
      intro b
      rw [integral_finsetSum _ fun c _ => hZ1 b c,
        sum_eq_single_of_mem b (mem_univ b) fun c _ hcb => (hcross b c (Ne.symm hcb)).2]
      exact (hvar b).2
    simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have i1 : Integrable (fun _ : Ω => -ε * ‖G‖ ^ 2 + ε ^ 2 / 2 * inner ℝ G (H G)) μ :=
    integrable_const _
  have i2 : Integrable (fun ω => -ε * ‖G‖ ^ 2 + ε ^ 2 / 2 * inner ℝ G (H G) +
      -ε * (B : ℝ)⁻¹ * ∑ b, inner ℝ G (ξ b ω)) μ := i1.add (hX.const_mul _)
  have i3 : Integrable (fun ω => -ε * ‖G‖ ^ 2 + ε ^ 2 / 2 * inner ℝ G (H G) +
      -ε * (B : ℝ)⁻¹ * ∑ b, inner ℝ G (ξ b ω) +
      ε ^ 2 * (B : ℝ)⁻¹ * ∑ b, inner ℝ (H G) (ξ b ω)) μ := i2.add (hY.const_mul _)
  have i4 : Integrable (fun ω => ε ^ 2 / 2 * (B : ℝ)⁻¹ ^ 2 *
      ∑ b, ∑ c, inner ℝ (ξ b ω) (H (ξ c ω))) μ := hZ.const_mul _
  have i5 : Integrable (fun ω => ε ^ 2 * (B : ℝ)⁻¹ * ∑ b, inner ℝ (H G) (ξ b ω)) μ :=
    hY.const_mul _
  have i6 : Integrable (fun ω => -ε * (B : ℝ)⁻¹ * ∑ b, inner ℝ G (ξ b ω)) μ := hX.const_mul _
  rw [integral_add i3 i4, integral_add i2 i5, integral_add i1 i6, integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, iX, iY, iZ]
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [probReal_univ, one_smul, mul_zero, add_zero]
  field_simp
  ring

/-- **The best step and the best decrease of $-\varepsilon g + \frac{\varepsilon^2}{2}(h + s/B)$,
through the noise scale $s/h$.** Let $g$, $h$, $s$ and $B$ be real numbers with $B > 0$ and
$A = h + s/B > 0$. Then:

1. $-\varepsilon g + \frac{\varepsilon^2}{2} A \ge -g^2/(2A)$ for every real $\varepsilon$;
2. equality holds at $\varepsilon = g/A$;
3. if $h > 0$, then $g/A = (g/h)/(1 + (s/h)/B)$ and $g^2/(2A) = (g^2/(2h))/(1 + (s/h)/B)$;
4. if $h = 0$, then $g/A = Bg/s$.

With $g = \|G\|^2$ and $h = \langle G, HG\rangle$, the quadratic is the mean change of the loss of
the theorem on one step, so that its best step is $\varepsilon_{\max}/(1 + B_{\mathrm{noise}}/B)$
and its best decrease $\Delta_{\max}/(1 + B_{\mathrm{noise}}/B)$ when $h > 0$, with
$\varepsilon_{\max} = g/h$, $\Delta_{\max} = g^2/(2h)$ and $B_{\mathrm{noise}} = s/h$, and its best
step is $Bg/s$, linear in $B$, when $h = 0$.

Source: in substance, S. McCandlish, J. Kaplan, D. Amodei and the OpenAI Dota Team, *An empirical
model of large-batch training*, arXiv:1812.06162 (2018); the algebra is derived here. -/
theorem best_step {g h s B : ℝ} (hB : 0 < B) (hA : 0 < h + s / B) :
    (∀ ε, -(g ^ 2 / (2 * (h + s / B))) ≤ -ε * g + ε ^ 2 / 2 * (h + s / B)) ∧
      -(g / (h + s / B)) * g + (g / (h + s / B)) ^ 2 / 2 * (h + s / B) =
        -(g ^ 2 / (2 * (h + s / B))) ∧
      (0 < h → g / (h + s / B) = g / h / (1 + s / h / B) ∧
        g ^ 2 / (2 * (h + s / B)) = g ^ 2 / (2 * h) / (1 + s / h / B)) ∧
      (h = 0 → g / (h + s / B) = B * g / s) := by
  refine ⟨fun ε => ?_, ?_, fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨A, hAdef⟩ : ∃ A, A = h + s / B := ⟨_, rfl⟩
    rw [← hAdef] at hA ⊢
    have h1 : 0 ≤ (ε * A - g) ^ 2 / (2 * A) := by positivity
    have h2 : (ε * A - g) ^ 2 / (2 * A) = -ε * g + ε ^ 2 / 2 * A + g ^ 2 / (2 * A) := by
      field_simp
      ring
    linarith
  · obtain ⟨A, hAdef⟩ : ∃ A, A = h + s / B := ⟨_, rfl⟩
    rw [← hAdef] at hA ⊢
    field_simp
    ring
  · constructor <;> field_simp
  · subst hh
    rw [zero_add] at hA ⊢
    have hs : s ≠ 0 := by
      rintro rfl
      simp at hA
    field_simp

/-- **The steps and the examples needed for a given decrease satisfy
$(S/S_{\min} - 1)(N/N_{\min} - 1) = 1$.** Let $D$, $\Delta$, $B_{\mathrm{noise}}$ and $B$ be
positive numbers. Let $S = D(1 + B_{\mathrm{noise}}/B)/\Delta$, the number of steps of decrease
$\Delta/(1 + B_{\mathrm{noise}}/B)$ each that make up a decrease $D$, $N = BS$ the number of
examples they use, $S_{\min} = D/\Delta$ and $N_{\min} = D B_{\mathrm{noise}}/\Delta$. Then:

1. $(S/S_{\min} - 1)(N/N_{\min} - 1) = 1$;
2. $S > S_{\min}$ and $N > N_{\min}$;
3. if $B = B_{\mathrm{noise}}$, then $S = 2S_{\min}$ and $N = 2N_{\min}$.

Source: in substance, S. McCandlish, J. Kaplan, D. Amodei and the OpenAI Dota Team, *An empirical
model of large-batch training*, arXiv:1812.06162 (2018); the algebra is derived here. -/
theorem steps_examples_tradeoff {D Δ Bn B : ℝ} (hD : 0 < D) (hΔ : 0 < Δ) (hBn : 0 < Bn)
    (hB : 0 < B) :
    let S := D * (1 + Bn / B) / Δ
    let Smin := D / Δ
    let Emin := D * Bn / Δ
    (S / Smin - 1) * (B * S / Emin - 1) = 1 ∧ Smin < S ∧ Emin < B * S ∧
      (B = Bn → S = 2 * Smin ∧ B * S = 2 * Emin) := by
  intro S Smin Emin
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · simp only [S, Smin, Emin]
    field_simp
    ring
  · simp only [S, Smin]
    rw [div_lt_div_iff_of_pos_right hΔ]
    have : 0 < D * (Bn / B) := by positivity
    nlinarith
  · simp only [S, Emin]
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right hΔ]
    have e : B * (D * (1 + Bn / B)) = D * Bn + D * B := by
      field_simp
      ring
    rw [e]
    nlinarith [mul_pos hD hB]
  · subst h
    simp only [S, Smin, Emin]
    constructor <;> field_simp <;> ring

end Cslib.MachineLearning.BatchSizeOneStep
