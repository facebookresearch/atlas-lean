/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderMajorization
public import MathlibExt.Probability.Martingale.BurkholderZigzag

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderSharp

open MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.BeurlingAhlfors (pstar)
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Probability.Martingale.BurkholderMajorization
open MathlibExt.Probability.Martingale.BurkholderZigzag

/-!
# Burkholder's sharp martingale transform inequality

Combining the majorization property (`BurkholderMajorization`) and the zigzag property
(`BurkholderZigzag`) with the Bellman telescoping framework (`BurkholderBellman`) yields
Burkholder's sharp `L^p` martingale transform inequality (D. L. Burkholder, *Boundary value
problems and sharp inequalities for martingale transforms*, Ann. Probab. 12 (1984), 647–702)
for every `1 < p < ∞`:

`‖g_N‖_p ≤ (p* - 1) ‖f_N‖_p`, where `p* = max(p, p / (p - 1))`.

## Main results

* `burkholderSharpCertificate`: the unconditional Bellman certificate for every `p > 1`.
* `integral_rpow_le_burkholder_sharp`: `∫ |g_N|^p dμ ≤ (p* - 1)^p ∫ |f_N|^p dμ`.
* `rpow_integral_le_burkholder_sharp`: `(∫ |g_N|^p dμ)^(1/p) ≤ (p* - 1) (∫ |f_N|^p dμ)^(1/p)`.
* `eLpNorm_le_burkholder_sharp`: `eLpNorm (g N) (ENNReal.ofReal p) μ ≤
  ENNReal.ofReal (p* - 1) * eLpNorm (f N) (ENNReal.ofReal p) μ`.
-/

/- The unconditional Burkholder Bellman certificate for every `p > 1`. -/
noncomputable def burkholderSharpCertificate {p : ℝ} (hp : 1 < p) :
    BellmanCertificate fun x y => |y| ^ p - burkholderβ p ^ p * |x| ^ p :=
  burkholderCertificate hp (burkholderMajorizes hp) (burkholderZigzag hp)

/- Growth bound for the unconditional Burkholder Bellman certificate. -/
theorem burkholderSharpCertificate_growth {p : ℝ} (hp : 1 < p) :
    BellmanGrowth (burkholderSharpCertificate hp) p (burkholderK p) :=
  burkholderCertificate_growth hp (burkholderMajorizes hp) (burkholderZigzag hp)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/- **Burkholder's sharp martingale transform inequality (1984), moment form.** For every
`p > 1`, every `L^p`-bounded martingale `f` on a finite measure space, and every contractive
predictable transform `g` of `f`, `∫ |g_N|^p dμ ≤ (p* - 1)^p ∫ |f_N|^p dμ`. -/
theorem integral_rpow_le_burkholder_sharp [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder hp (burkholderMajorizes hp) (burkholderZigzag hp) hT hf hfp N

/- **Burkholder's sharp martingale transform inequality (1984), `L^p` integral-norm form.** -/
theorem rpow_integral_le_burkholder_sharp [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    (∫ ω, |g N ω| ^ p ∂μ) ^ (1 / p) ≤ (pstar p - 1) * (∫ ω, |f N ω| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hβ : 0 ≤ pstar p - 1 := by
    have := one_le_burkholderβ hp
    unfold burkholderβ at this
    linarith
  have hgf : 0 ≤ ∫ ω, |g N ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hff : 0 ≤ ∫ ω, |f N ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hle := integral_rpow_le_burkholder_sharp hp hT hf hfp N
  calc
    (∫ ω, |g N ω| ^ p ∂μ) ^ (1 / p)
        ≤ ((pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ) ^ (1 / p) :=
          Real.rpow_le_rpow hgf hle (by positivity)
    _ = ((pstar p - 1) ^ p) ^ (1 / p) * (∫ ω, |f N ω| ^ p ∂μ) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hβ _) hff
    _ = (pstar p - 1) * (∫ ω, |f N ω| ^ p ∂μ) ^ (1 / p) := by
          rw [← Real.rpow_mul hβ, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Burkholder's sharp martingale transform inequality.** Let $(f_n)_{n \ge 0}$ be a
real-valued martingale on a finite measure space $(\Omega, \mu)$ with $f_n \in L^p(\mu)$ for
all $n$ and real $p > 1$, and let $g$ be a contractive predictable transform of $f$ (so
$g_0 = \varepsilon_0 f_0$ and $g_{n+1} - g_n = \varepsilon_{n+1} (f_{n+1} - f_n)$ with
$\varepsilon_n$ predictable and $|\varepsilon_n| \le 1$). Setting $p^* = \max(p, p/(p-1))$,
for every $N \in \mathbb{N}$, $\|g_N\|_{L^p(\mu)} \le (p^* - 1)\,\|f_N\|_{L^p(\mu)}$.

Source: [Burkholder (1984), Theorem 1.1, p. 648][burkholder1984martingale]. -/
theorem eLpNorm_le_burkholder_sharp [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    eLpNorm (g N) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm (f N) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by
    simp [hp0]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hβ : 0 ≤ pstar p - 1 := by
    have := one_le_burkholderβ hp
    unfold burkholderβ at this
    linarith
  have hg_mem : MemLp (g N) (ENNReal.ofReal p) μ := hT.memLp hf hfp N
  have hf_mem : MemLp (f N) (ENNReal.ofReal p) μ := hfp N
  have hconv : ∀ u : Ω → ℝ, MemLp u (ENNReal.ofReal p) μ →
      eLpNorm u (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ ω, |u ω| ^ p ∂μ) ^ (1 / p)) := by
    intro u hu
    have hint : Integrable (fun ω => |u ω| ^ p) μ := integrable_abs_rpow hp hu
    have hnn : 0 ≤ ∫ ω, |u ω| ^ p ∂μ :=
      integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
    rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top hu.aestronglyMeasurable, eLpNorm', htoReal]
    have hlint : ∫⁻ ω, ‖u ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |u ω| ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
  rw [hconv (g N) hg_mem, hconv (f N) hf_mem, ← ENNReal.ofReal_mul hβ]
  exact ENNReal.ofReal_le_ofReal (rpow_integral_le_burkholder_sharp hp hT hf hfp N)

end MathlibExt.Probability.Martingale.BurkholderSharp
