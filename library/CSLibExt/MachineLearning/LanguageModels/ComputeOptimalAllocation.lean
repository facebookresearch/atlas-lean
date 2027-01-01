/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Compute-optimal split of parameters and tokens for a loss E + A/N^α + B/D^β

Let the loss of a language model with $N$ parameters trained on $D$ tokens be
$L(N, D) = E + AN^{-\alpha} + BD^{-\beta}$ with $A, B, \alpha, \beta > 0$ and $E$ real, and let the
training cost be $6ND$ operations. For real $N, D > 0$ with $6ND = C$, which split of a budget
$C > 0$ has the least loss, and by how much does another split raise the loss above $E$? The loss
formula is the model fitted to training runs by Hoffmann et al., taken here as a hypothesis.

Let $G = (\alpha A/(\beta B))^{1/(\alpha+\beta)}$, $N_0 = G (C/6)^{\beta/(\alpha+\beta)}$ and
$D_0 = (C/6)/N_0$, and let $E$ be any real number.

* `best_split`: for $A, B, \alpha, \beta, C > 0$, $N_0, D_0 > 0$, $6N_0D_0 = C$, and
  $L(N, D) \ge L(N_0, D_0)$ for all real $N, D > 0$ with $6ND = C$, with equality exactly when
  $N = N_0$.
* `terms_ratio`: for $A, B, \alpha, \beta, C > 0$, $\alpha A N_0^{-\alpha} = \beta B D_0^{-\beta}$:
  at the best split the parameter term and the token term stand in the ratio $\beta : \alpha$.
* `least_loss`: for $A, B, \alpha, \beta, C > 0$,
  $L(N_0, D_0) = E + K (C/6)^{-\alpha\beta/(\alpha+\beta)}$ with
  $K = (\alpha + \beta)(A/\beta)^{\beta/(\alpha+\beta)}(B/\alpha)^{\alpha/(\alpha+\beta)}$.
* `misallocation`: for $A, B, \alpha, \beta, C > 0$ and $k > 0$, the split with $kN_0$ parameters
  and $D_0/k$ tokens has $L(kN_0, D_0/k) - E = \varphi(k)(L(N_0, D_0) - E)$ with
  $\varphi(k) = (\beta k^{-\alpha} + \alpha k^{\beta})/(\alpha + \beta) \ge 1$, equal to $1$ exactly
  when $k = 1$; the best split reaches the same loss with the compute
  $C\varphi(k)^{-(\alpha+\beta)/(\alpha\beta)}$.

**Reading.** For $A, B, \alpha, \beta, C, k > 0$, the factor by which the split $(kN_0, D_0/k)$
multiplies the loss above $E$, and the fraction of the budget with which the best split reaches the
same loss, depend only on $\alpha$, $\beta$ and $k$. With $\alpha = \beta = 1/2$ and $k = 4$ they
are $5/4$ and $256/625$.

## References

* J. Hoffmann et al., *Training Compute-Optimal Large Language Models*, NeurIPS 2022.
* J. Kaplan et al., *Scaling Laws for Neural Language Models*, arXiv:2001.08361 (2020).
-/

@[expose] public section

namespace Cslib.MachineLearning.ComputeOptimalAllocation

variable {E A B α β C : ℝ}

-- The logarithm of the best number of parameters.
private theorem log_best (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    Real.log ((α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))) =
      (Real.log α + Real.log A - Real.log β - Real.log B) / (α + β) +
        β / (α + β) * Real.log (C / 6) := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hα.ne' hA.ne', Real.log_mul hβ.ne' hB.ne']
  ring

-- At the best split the parameter term is `β/(α + β)` and the data term `α/(α + β)` of
-- `T = (α + β)(A/β)^{β/(α+β)} (B/α)^{α/(α+β)} (C/6)^{-αβ/(α+β)}`.
private theorem best_terms (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    let T := (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
      (C / 6) ^ (-(α * β / (α + β)))
    A * N₀ ^ (-α) = β / (α + β) * T ∧ B * D₀ ^ (-β) = α / (α + β) * T := by
  intro N₀ D₀ T
  have hN : 0 < N₀ := by positivity
  have hD : 0 < D₀ := by positivity
  have hT : 0 < T := by positivity
  have hlN := log_best hA hB hα hβ hC
  have hab : α + β ≠ 0 := by positivity
  have hlT : Real.log T = Real.log (α + β) +
      β / (α + β) * (Real.log A - Real.log β) + α / (α + β) * (Real.log B - Real.log α) -
        α * β / (α + β) * Real.log (C / 6) := by
    simp only [T]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity),
      Real.log_div hA.ne' hβ.ne', Real.log_div hB.ne' hα.ne']
    ring
  constructor
  · refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [Real.log_mul hA.ne' (by positivity), Real.log_rpow hN, hlN,
      Real.log_mul (by positivity) hT.ne', hlT, Real.log_div hβ.ne' hab]
    field_simp
    ring
  · refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [Real.log_mul hB.ne' (by positivity), Real.log_rpow hD, Real.log_div (by positivity) hN.ne',
      hlN, Real.log_mul (by positivity) hT.ne', hlT, Real.log_div hα.ne' hab]
    field_simp
    ring

-- `β k^{-α} + α k^β ≥ α + β` for `k > 0`, with equality exactly at `k = 1`.
private theorem factor_ge (hα : 0 < α) (hβ : 0 < β) {k : ℝ} (hk : 0 < k) :
    α + β ≤ β * k ^ (-α) + α * k ^ β ∧ (β * k ^ (-α) + α * k ^ β = α + β → k = 1) := by
  have hab : 0 < α + β := add_pos hα hβ
  have hge : α + β ≤ β * k ^ (-α) + α * k ^ β := by
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := β / (α + β)) (w₂ := α / (α + β))
      (by positivity) (by positivity) (Real.rpow_nonneg hk.le (-α)) (Real.rpow_nonneg hk.le β)
      (by field_simp; ring)
    rw [← Real.rpow_mul hk.le, ← Real.rpow_mul hk.le, ← Real.rpow_add hk,
      show -α * (β / (α + β)) + β * (α / (α + β)) = 0 by ring, Real.rpow_zero] at h
    calc α + β = (α + β) * 1 := (mul_one _).symm
      _ ≤ (α + β) * (β / (α + β) * k ^ (-α) + α / (α + β) * k ^ β) :=
          mul_le_mul_of_nonneg_left h hab.le
      _ = β * k ^ (-α) + α * k ^ β := by field_simp
  refine ⟨hge, fun heq => ?_⟩
  by_contra hk1
  rw [Real.rpow_def_of_pos hk, Real.rpow_def_of_pos hk] at heq
  have ht0 : Real.log k ≠ 0 := fun h => hk1 (by rw [← Real.exp_log hk, h, Real.exp_zero])
  have h1 := Real.add_one_le_exp (Real.log k * -α)
  have h3 := Real.add_one_lt_exp (show Real.log k * β ≠ 0 from mul_ne_zero ht0 hβ.ne')
  nlinarith

-- A model `k` times too large for the compute, with `k` times fewer tokens, has the reducible
-- loss `(β k^{-α} + α k^β)/(α + β)` times that of the best split, which is `T`.
private theorem split_loss (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    {k : ℝ} (hk : 0 < k) :
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    let T := (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
      (C / 6) ^ (-(α * β / (α + β)))
    A * (k * N₀) ^ (-α) + B * (D₀ / k) ^ (-β) = (β * k ^ (-α) + α * k ^ β) / (α + β) * T ∧
      A * N₀ ^ (-α) + B * D₀ ^ (-β) = T := by
  intro N₀ D₀ T
  have hN : 0 < N₀ := by positivity
  have hD : 0 < D₀ := by positivity
  obtain ⟨h1, h2⟩ := best_terms hA hB hα hβ hC
  have hab : α + β ≠ 0 := by positivity
  have hdiv : (D₀ / k) ^ (-β) = D₀ ^ (-β) * k ^ β := by
    rw [Real.div_rpow hD.le hk.le, Real.rpow_neg hk.le, div_inv_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [Real.mul_rpow hk.le hN.le, hdiv]
    have e1 : A * (k ^ (-α) * N₀ ^ (-α)) = k ^ (-α) * (A * N₀ ^ (-α)) := by ring
    have e2 : B * (D₀ ^ (-β) * k ^ β) = k ^ β * (B * D₀ ^ (-β)) := by ring
    rw [e1, e2, h1, h2]
    field_simp
    ring
  · rw [h1, h2, ← add_mul, ← add_div, add_comm β α, div_self hab, one_mul]

/-- **For a loss $E + AN^{-\alpha} + BD^{-\beta}$ with $A, B, \alpha, \beta > 0$ and a compute
budget $C = 6ND > 0$ with real $N, D > 0$, the unique best split is
$N_0 = (\alpha A/(\beta B))^{1/(\alpha+\beta)}(C/6)^{\beta/(\alpha+\beta)}$ and $D_0 = (C/6)/N_0$.**
Let $A, B, \alpha, \beta, C > 0$ and $E$ be real numbers, $L(N, D) = E + AN^{-\alpha} + BD^{-\beta}$
for real $N, D > 0$, $N_0 = (\alpha A/(\beta B))^{1/(\alpha+\beta)} (C/6)^{\beta/(\alpha+\beta)}$
and $D_0 = (C/6)/N_0$. Then $N_0 > 0$, $D_0 > 0$, $6N_0D_0 = C$, and for all real $N, D > 0$ with
$6ND = C$,

1. $L(N_0, D_0) \le L(N, D)$;
2. $L(N, D) = L(N_0, D_0)$ if and only if $N = N_0$.

Source: the loss law and its best split under $C = 6ND$ are those of J. Hoffmann et al., *Training
Compute-Optimal Large Language Models*, NeurIPS 2022, with the count $C \approx 6ND$ of operations
of J. Kaplan et al., *Scaling Laws for Neural Language Models*, arXiv:2001.08361 (2020). Derived
here: the equality case. -/
theorem best_split (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let L : ℝ → ℝ → ℝ := fun N D => E + A * N ^ (-α) + B * D ^ (-β)
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    0 < N₀ ∧ 0 < D₀ ∧ 6 * N₀ * D₀ = C ∧
      ∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = C →
        L N₀ D₀ ≤ L N D ∧ (L N D = L N₀ D₀ ↔ N = N₀) := by
  intro L N₀ D₀
  have hN : 0 < N₀ := by positivity
  have hD : 0 < D₀ := by positivity
  refine ⟨hN, hD, by simp only [D₀]; field_simp, fun N D hN' hD' hND => ?_⟩
  -- Write `N = k N₀`; the budget gives `D = D₀ / k`.
  set k := N / N₀ with hk
  have hkpos : 0 < k := div_pos hN' hN
  have hNk : N = k * N₀ := by rw [hk]; field_simp
  have hDk : D = D₀ / k := by
    simp only [D₀]
    rw [hk]
    field_simp
    linarith
  obtain ⟨hsplit, hbest⟩ := split_loss hA hB hα hβ hC hkpos
  obtain ⟨hge, heq1⟩ := factor_ge hα hβ hkpos
  have hT : 0 < (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
      (C / 6) ^ (-(α * β / (α + β))) := by positivity
  have hab : 0 < α + β := by positivity
  have hφ : 1 ≤ (β * k ^ (-α) + α * k ^ β) / (α + β) := by
    rw [le_div_iff₀ hab]
    linarith
  have hLN : L N D - E = (β * k ^ (-α) + α * k ^ β) / (α + β) *
      ((α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
        (C / 6) ^ (-(α * β / (α + β)))) := by
    rw [← hsplit, hNk, hDk]
    simp only [L]
    ring
  have hL0 : L N₀ D₀ - E = (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
      (C / 6) ^ (-(α * β / (α + β))) := by
    rw [← hbest]
    simp only [L]
    ring
  refine ⟨by nlinarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hφ1 : (β * k ^ (-α) + α * k ^ β) / (α + β) = 1 := by
      have : (β * k ^ (-α) + α * k ^ β) / (α + β) * ((α + β) * (A / β) ^ (β / (α + β)) *
          (B / α) ^ (α / (α + β)) * (C / 6) ^ (-(α * β / (α + β)))) =
          1 * ((α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
          (C / 6) ^ (-(α * β / (α + β)))) := by
        rw [← hLN, one_mul, ← hL0, h]
      exact mul_right_cancel₀ hT.ne' this
    have hk1 : k = 1 := heq1 (by rw [div_eq_one_iff_eq hab.ne'] at hφ1; exact hφ1)
    rw [hNk, hk1, one_mul]
  · have hk1 : k = 1 := by rw [hk, h, div_self hN.ne']
    rw [hNk, hDk, hk1, one_mul, div_one]

/-- **For a loss $E + AN^{-\alpha} + BD^{-\beta}$ with $A, B, \alpha, \beta > 0$ and a compute
budget $C = 6ND > 0$ with real $N, D > 0$, the parameter term and the token term stand in the ratio
$\beta : \alpha$ at the best split.** Let $A, B, \alpha, \beta, C > 0$ and $E$ be real numbers,
$L(N, D) = E + AN^{-\alpha} + BD^{-\beta}$ for real $N, D > 0$,
$N_0 = (\alpha A/(\beta B))^{1/(\alpha+\beta)} (C/6)^{\beta/(\alpha+\beta)}$ and $D_0 = (C/6)/N_0$.
Then $$\alpha \cdot A N_0^{-\alpha} = \beta \cdot B D_0^{-\beta}.$$

Source: derived here. -/
theorem terms_ratio (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    α * (A * N₀ ^ (-α)) = β * (B * D₀ ^ (-β)) := by
  intro N₀ D₀
  obtain ⟨h1, h2⟩ := best_terms hA hB hα hβ hC
  rw [h1, h2]
  ring

/-- **For a loss $E + AN^{-\alpha} + BD^{-\beta}$ with $A, B, \alpha, \beta > 0$ and a compute
budget $C = 6ND > 0$ with real $N, D > 0$, the least loss is
$E + K(C/6)^{-\alpha\beta/(\alpha+\beta)}$ with
$K = (\alpha + \beta)(A/\beta)^{\beta/(\alpha+\beta)}(B/\alpha)^{\alpha/(\alpha+\beta)}$.** Let
$A, B, \alpha, \beta, C > 0$ and $E$ be real numbers, $L(N, D) = E + AN^{-\alpha} + BD^{-\beta}$ for
real $N, D > 0$, $N_0 = (\alpha A/(\beta B))^{1/(\alpha+\beta)} (C/6)^{\beta/(\alpha+\beta)}$ and
$D_0 = (C/6)/N_0$. Then $$L(N_0, D_0) = E + (\alpha +
\beta)\Bigl(\frac{A}{\beta}\Bigr)^{\beta/(\alpha+\beta)}
\Bigl(\frac{B}{\alpha}\Bigr)^{\alpha/(\alpha+\beta)}
\Bigl(\frac{C}{6}\Bigr)^{-\alpha\beta/(\alpha+\beta)}.$$

Source: the power law of the least loss in the compute follows from the best split of J. Hoffmann et
al., *Training Compute-Optimal Large Language Models*, NeurIPS 2022. Derived here: the constant in
this form. -/
theorem least_loss (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    E + A * N₀ ^ (-α) + B * D₀ ^ (-β) =
      E + (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
        (C / 6) ^ (-(α * β / (α + β))) := by
  intro N₀ D₀
  have h := (split_loss hA hB hα hβ hC one_pos).2
  rw [add_assoc, h]

/-- **For a loss $E + AN^{-\alpha} + BD^{-\beta}$ with $A, B, \alpha, \beta > 0$, a compute budget
$C = 6ND > 0$ with real $N, D > 0$ and $k > 0$, the split with $kN_0$ parameters and $D_0/k$ tokens,
$(N_0, D_0)$ the best split, multiplies the loss above $E$ by
$\varphi(k) = (\beta k^{-\alpha} + \alpha k^{\beta})/(\alpha + \beta) \ge 1$, equal to $1$ exactly
for $k = 1$, and the best split reaches its loss with the compute
$C\varphi(k)^{-(\alpha+\beta)/(\alpha\beta)}$.** Let $A, B, \alpha, \beta, C > 0$ and $E$ be real
numbers, $L(N, D) = E + AN^{-\alpha} + BD^{-\beta}$ for real $N, D > 0$,
$N_0 = (\alpha A/(\beta B))^{1/(\alpha+\beta)} (C/6)^{\beta/(\alpha+\beta)}$ and $D_0 = (C/6)/N_0$.
Let $k > 0$, $\varphi = (\beta k^{-\alpha} + \alpha k^{\beta})/(\alpha + \beta)$ and, for a budget
$C' > 0$, $L^*(C') = E + K(C'/6)^{-\alpha\beta/(\alpha+\beta)}$ with
$K = (\alpha + \beta)(A/\beta)^{\beta/(\alpha+\beta)}(B/\alpha)^{\alpha/(\alpha+\beta)}$, the least
loss with that budget. Then

1. $L(kN_0, D_0/k) - E = \varphi\,(L(N_0, D_0) - E)$;
2. $\varphi \ge 1$;
3. $\varphi = 1$ if and only if $k = 1$;
4. $L^*\bigl(C\varphi^{-(\alpha+\beta)/(\alpha\beta)}\bigr) = L(kN_0, D_0/k)$.

Source: derived here. -/
theorem misallocation (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    {k : ℝ} (hk : 0 < k) :
    let L : ℝ → ℝ → ℝ := fun N D => E + A * N ^ (-α) + B * D ^ (-β)
    let N₀ := (α * A / (β * B)) ^ (1 / (α + β)) * (C / 6) ^ (β / (α + β))
    let D₀ := C / 6 / N₀
    let φ := (β * k ^ (-α) + α * k ^ β) / (α + β)
    let Lmin : ℝ → ℝ := fun C' => E + (α + β) * (A / β) ^ (β / (α + β)) *
      (B / α) ^ (α / (α + β)) * (C' / 6) ^ (-(α * β / (α + β)))
    L (k * N₀) (D₀ / k) - E = φ * (L N₀ D₀ - E) ∧ 1 ≤ φ ∧ (φ = 1 ↔ k = 1) ∧
      Lmin (C * φ ^ (-((α + β) / (α * β)))) = L (k * N₀) (D₀ / k) := by
  intro L N₀ D₀ φ Lmin
  obtain ⟨hsplit, hbest⟩ := split_loss hA hB hα hβ hC hk
  obtain ⟨hge, heq1⟩ := factor_ge hα hβ hk
  have hab : 0 < α + β := by positivity
  have hφpos : 0 < φ := by positivity
  have hLk : L (k * N₀) (D₀ / k) - E = φ * ((α + β) * (A / β) ^ (β / (α + β)) *
      (B / α) ^ (α / (α + β)) * (C / 6) ^ (-(α * β / (α + β)))) := by
    rw [← hsplit]
    simp only [L]
    ring
  have hL0 : L N₀ D₀ - E = (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
      (C / 6) ^ (-(α * β / (α + β))) := by
    rw [← hbest]
    simp only [L]
    ring
  refine ⟨by rw [hLk, hL0], ?_, ⟨fun h => heq1 ?_, fun h => ?_⟩, ?_⟩
  · simp only [φ]
    rw [le_div_iff₀ hab]
    linarith
  · simp only [φ] at h
    rwa [div_eq_one_iff_eq hab.ne'] at h
  · simp only [φ]
    rw [h, Real.one_rpow, Real.one_rpow, mul_one, mul_one, add_comm, div_self hab.ne']
  · -- The best split with the compute `C φ^{-(α+β)/(αβ)}` has the loss `E + φ T`.
    have hγ : α * β / (α + β) ≠ 0 := by positivity
    have hpow : (C * φ ^ (-((α + β) / (α * β))) / 6) ^ (-(α * β / (α + β))) =
        (C / 6) ^ (-(α * β / (α + β))) * φ := by
      rw [show C * φ ^ (-((α + β) / (α * β))) / 6 = C / 6 * φ ^ (-((α + β) / (α * β))) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hφpos.le]
      congr 1
      rw [show -((α + β) / (α * β)) * -(α * β / (α + β)) = 1 by field_simp, Real.rpow_one]
    have hLk' := hLk
    simp only [Lmin]
    rw [hpow]
    linarith

end Cslib.MachineLearning.ComputeOptimalAllocation
