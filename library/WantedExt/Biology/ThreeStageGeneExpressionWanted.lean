/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.ThreeStageGeneExpression
public import Mathlib.Probability.Moments.Variance

/-! # Equilibrium mRNA and protein counts for general lifetime laws -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ThreeStageGeneExpression

/-- **Means and variances in the three-stage model.** A stationary gene switches on and off
at rates $a,b\ge 0$ with $\Lambda=a+b>0$ and active fraction $\delta=a/\Lambda$.
Potential mRNAs arrive at Poisson rate $r_2\ge 0$ independently of the gene; keep those born
while it is on. Each produces proteins at Poisson rate $r_3\ge 0$ throughout its life.
The independent lifetimes have arbitrary laws $F_2,F_3$ on $[0,\infty)$ with finite positive
means $m_j$ (positivity of the real integrals excludes nonintegrability). Write
$\rho_j=r_j m_j$ and $f_j(x)=F_j((x,\infty))/m_j$.

At zero both counts $M,P$ are almost surely finite and square integrable. Their means are
$\delta\rho_2$ and $\delta\rho_2\rho_3$. Their variances are

$$
\operatorname{Var}(M)=\mathbb E M+2\rho_2^2\delta(1-\delta)
\int_0^\infty\int_0^\infty e^{-\Lambda v}f_2(u)f_2(u+v)\,du\,dv,
$$

$$
\begin{aligned}
\operatorname{Var}(P)=\mathbb E P
&+r_2\rho_3^2\delta\int_{[0,\infty)}\int_0^\infty
\left(\int_{-s}^{\min(t-s,0)}f_3(-u)\,du\right)^2 ds\,F_2(dt)\\
&+\rho_2^2\rho_3^2\delta(1-\delta)\int_{[0,\infty)^4}
e^{-\Lambda|(u_1-u_2)+(v_1-v_2)|}\prod_{i=1}^2 f_2(u_i)f_3(v_i)\,du_i\,dv_i.
\end{aligned}
$$

The first excess term for proteins accounts for mRNA lifetime and translation noise; the
switching term vanishes at $\delta=0,1$. The factor $f_3(-u)$ follows the ATLAS roadmap's
correction to (9) (not read; unverified), which the roadmap attributes to the conditional
mean before Theorem 2 (not read; unverified).

Source: [V. Fromion, E. Leoncini and P. Robert, *Stochastic Gene Expression in Cells: A Point
Process Approach* (arXiv, 2012, §2, Propositions 1–3, Theorems 1–2 and (9))
(not read; unverified)][fromion2012stochastic]. -/
theorem_wanted equilibrium_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (Y : ℝ → Ω → Bool) (a b r₂ r₃ : ℝ≥0)
    (hY : IsStationaryGene μ Y a b) (F₂ F₃ : Measure ℝ≥0)
    [IsProbabilityMeasure F₂] [IsProbabilityMeasure F₃]
    (h₂ : 0 < ∫ t, (t : ℝ) ∂F₂) (h₃ : 0 < ∫ t, (t : ℝ) ∂F₃) :
    let Q := expressionLaw μ r₂ r₃ F₂ F₃
    let M := fun ω ↦ (mrnaCount Y ω).toReal
    let P := fun ω ↦ (proteinCount Y ω).toReal
    let Λ : ℝ := a + (b : ℝ)
    let δ : ℝ := a / Λ
    let ρ₂ := (r₂ : ℝ) * ∫ t, (t : ℝ) ∂F₂
    let ρ₃ := (r₃ : ℝ) * ∫ t, (t : ℝ) ∂F₃
    let f₂ := normalizedTail F₂
    let f₃ := normalizedTail F₃
    (∀ᵐ ω ∂Q, mrnaCount Y ω ≠ ∞ ∧ proteinCount Y ω ≠ ∞) ∧
      MemLp M 2 Q ∧ MemLp P 2 Q ∧
      (∫ ω, M ω ∂Q) = δ * ρ₂ ∧
      Var[M; Q] = (∫ ω, M ω ∂Q) + 2 * ρ₂ ^ 2 * δ * (1 - δ) *
        (∫ v in Ici (0 : ℝ), ∫ u in Ici (0 : ℝ), Real.exp (-Λ * v) * f₂ u * f₂ (u + v)) ∧
      (∫ ω, P ω ∂Q) = δ * ρ₂ * ρ₃ ∧
      Var[P; Q] = (∫ ω, P ω ∂Q) + (r₂ : ℝ) * ρ₃ ^ 2 * δ *
        (∫ t, (∫ s in Ici (0 : ℝ),
          (∫ u in Icc (-s) (min ((t : ℝ) - s) 0), f₃ (-u)) ^ 2) ∂F₂) +
        ρ₂ ^ 2 * ρ₃ ^ 2 * δ * (1 - δ) *
          (∫ u₁ in Ici (0 : ℝ), ∫ v₁ in Ici (0 : ℝ), ∫ u₂ in Ici (0 : ℝ), ∫ v₂ in Ici (0 : ℝ),
            Real.exp (-Λ * |(u₁ - u₂) + (v₁ - v₂)|) * f₂ u₁ * f₃ v₁ * f₂ u₂ * f₃ v₂)

end ThreeStageGeneExpression
