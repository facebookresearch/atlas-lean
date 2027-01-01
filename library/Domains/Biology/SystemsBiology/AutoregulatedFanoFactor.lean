/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GeneRegulation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift, effective diffusion and Fano factor of an autoregulated gene

The drift and the effective diffusion coefficient of the protein density of a gene that switches
on and off, transcribes mRNA when on and translates it into protein, with gene and mRNA dynamics
fast compared with protein dynamics, without feedback and under negative or positive
autoregulation; and the Fano factor of the diffusion approximation at an equilibrium of the drift.

## Main results

* Under negative feedback the drift has exactly one positive zero, the equilibrium.
* Under negative feedback the Fano factor at the equilibrium is greater than $1/2$.
* If the gene without feedback, with the same other parameters, has the same equilibrium as under
  negative feedback, then the Fano factor under negative feedback is below the one without
  feedback and above half of it.
-/

public section

namespace Domains.Biology.SystemsBiology.AutoregulatedFanoFactor

/-- **Parameters of the autoregulated gene expression model.** The total number $M \ge 1$ of genes
and positive real rates: $\kappa_1^+$ and $\kappa_1^-$ of switching genes on and off,
$\kappa_1^\ominus$ of switching genes off per unit of protein density under negative feedback,
$\kappa_1^\oplus$ of switching genes on per unit of protein density under positive feedback,
$\kappa_2$ and $\nu_2$ of mRNA production and degradation, and $\kappa_3$ and $\nu_3$ of protein
production and degradation.

Building their ranges into the type is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Table 1 and Section 3)][czuppon2018limits] (not read; unverified). -/
structure Parameters where
  /-- The total number $M$ of genes. -/
  M : ℕ
  /-- The rate $\kappa_1^+$ of switching genes on. -/
  κOn : ℝ
  /-- The rate $\kappa_1^-$ of switching genes off. -/
  κOff : ℝ
  /-- The rate $\kappa_1^\ominus$ of switching genes off per unit of protein density. -/
  κRep : ℝ
  /-- The rate $\kappa_1^\oplus$ of switching genes on per unit of protein density. -/
  κAct : ℝ
  /-- The rate $\kappa_2$ of mRNA production. -/
  κ₂ : ℝ
  /-- The rate $\nu_2$ of mRNA degradation. -/
  ν₂ : ℝ
  /-- The rate $\kappa_3$ of protein production. -/
  κ₃ : ℝ
  /-- The rate $\nu_3$ of protein degradation. -/
  ν₃ : ℝ
  /-- There is at least one gene. -/
  M_pos : 0 < M
  /-- The rate $\kappa_1^+$ is positive. -/
  κOn_pos : 0 < κOn
  /-- The rate $\kappa_1^-$ is positive. -/
  κOff_pos : 0 < κOff
  /-- The rate $\kappa_1^\ominus$ is positive. -/
  κRep_pos : 0 < κRep
  /-- The rate $\kappa_1^\oplus$ is positive. -/
  κAct_pos : 0 < κAct
  /-- The rate $\kappa_2$ is positive. -/
  κ₂_pos : 0 < κ₂
  /-- The rate $\nu_2$ is positive. -/
  ν₂_pos : 0 < ν₂
  /-- The rate $\kappa_3$ is positive. -/
  κ₃_pos : 0 < κ₃
  /-- The rate $\nu_3$ is positive. -/
  ν₃_pos : 0 < ν₃

/-- **Feedback modes of the autoregulated gene.** At protein density $v$, a gene switches on at rate
$\kappa_1^+$ and off at rate $\kappa_1^-$ without feedback, on at rate $\kappa_1^+$ and off at rate
$\kappa_1^\ominus v$ under negative feedback, and on at rate $\kappa_1^\oplus v$ and off at rate
$\kappa_1^-$ under positive feedback, for positive rates $\kappa_1^+$, $\kappa_1^-$,
$\kappa_1^\ominus$ and $\kappa_1^\oplus$. The modes are the three regulations of a gene, here by
its own protein: none, repression for negative and activation for positive feedback.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Table 1 and Section 3)][czuppon2018limits] (not read; unverified). -/
abbrev Feedback := GeneRegulation

namespace Parameters

variable (p : Parameters)

-- The closed form of the mean is computed from the fast gene and mRNA subsystem; it equals the
-- factor before the parenthesis in the effective diffusion coefficient divided by `κ₃`.
/-- **Quasi-stationary mean mRNA level.** For parameters $M$, $\kappa_1^+$, $\kappa_1^-$,
$\kappa_1^\ominus$, $\kappa_1^\oplus$, $\kappa_2$, $\nu_2$ as above, a feedback mode and a protein
density $v$, the mean mRNA level under the quasi-stationary distribution of the fast gene and mRNA
subsystem is $\frac{M a \kappa_2}{\nu_2 (a + b)}$, where the rates $a$ of switching a gene on and
$b$ of switching it off are $\kappa_1^+$ and $\kappa_1^-$ without feedback, $\kappa_1^+$ and
$\kappa_1^\ominus v$ under negative feedback, and $\kappa_1^\oplus v$ and $\kappa_1^-$ under
positive feedback.

This closed form of the mean is introduced here. Reading the quotient as $0$ where its denominator
vanishes, which happens only at negative densities, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Theorem 1 and Eqs. 4–5)][czuppon2018limits] (not read; unverified). -/
noncomputable def meanMRNA : Feedback → ℝ → ℝ
  | .none, _ => p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κOff + p.κOn))
  | .repression, v => p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κRep * v + p.κOn))
  | .activation, v => p.M * p.κAct * p.κ₂ * v / (p.ν₂ * (p.κOff + p.κAct * v))

/-- **Drift of the protein density.** For parameters as above, a feedback mode and a protein density
$v$, the drift of the limiting protein density is $F(v) = \kappa_3 m(v) - \nu_3 v$: translation at
rate $\kappa_3$ times the quasi-stationary mean mRNA level $m(v)$, minus protein degradation at rate
$\nu_3$.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Theorem 1 and Eqs. 4–5)][czuppon2018limits] (not read; unverified). -/
noncomputable def drift (φ : Feedback) (v : ℝ) : ℝ :=
  p.κ₃ * p.meanMRNA φ v - p.ν₃ * v

/-- **Effective diffusion coefficient.** For parameters as above and a protein density $v$, the
effective diffusion coefficient is

$$c(v) = \frac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)}
\Big(\frac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v$$

without feedback,

$$c(v) = \frac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v + \kappa_1^+)}
\Big(\frac{2\kappa_1^\ominus v\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v + \kappa_1^+)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v$$

under negative feedback, and

$$c(v) = \frac{M\kappa_1^\oplus\kappa_2\kappa_3 v}{\nu_2(\kappa_1^- + \kappa_1^\oplus v)}
\Big(\frac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^\oplus v)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v$$

under positive feedback.

Reading the quotient as $0$ where its denominator vanishes, which happens only at negative
densities, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Theorem 2 and Eq. 9)][czuppon2018limits] (not read; unverified). -/
noncomputable def effectiveDiffusion : Feedback → ℝ → ℝ
  | .none, v => p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn)) *
      (2 * p.κOff * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v
  | .repression, v => p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn)) *
      (2 * p.κRep * v * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v
  | .activation, v => p.M * p.κAct * p.κ₂ * p.κ₃ * v / (p.ν₂ * (p.κOff + p.κAct * v)) *
      (2 * p.κOff * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κAct * v) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v

-- At the equilibria of the theorems in this file, `v* > 0` and `F'(v*) < 0`, so the `0` reading is
-- not used there.
/-- **Fano factor at an equilibrium.** For parameters as above, a feedback mode and an equilibrium
$v^\ast$ of the drift $F$, the Fano factor of the protein number is

$$-\frac{c(v^\ast)}{2 F'(v^\ast) v^\ast},$$

with the effective diffusion coefficient $c$ and the derivative $F'$ of the drift.

Defining the Fano factor by this formula, and reading it as $0$ at a density $v$ with $v = 0$ or
$F'(v) = 0$, is introduced here; the page identifies it, as an approximation that exchanges the
limits of long times and large system size, with the ratio $\mathbb V[X_P]/\mathbb E[X_P]$ of the
variance to the mean of the protein number $X_P$.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Eqs. 10–14)][czuppon2018limits] (not read; unverified). -/
noncomputable def fanoFactor (φ : Feedback) (v : ℝ) : ℝ :=
  -(p.effectiveDiffusion φ v / (2 * deriv (p.drift φ) v * v))

/-- **Mean mRNA level without feedback.** For parameters of the model, with $M$ genes, rates
$\kappa_1^+$ and $\kappa_1^-$ of switching a gene on and off, and rates $\kappa_2$ and $\nu_2$ of
mRNA production and degradation, the quasi-stationary mean mRNA level without feedback is
$M \kappa_1^+ \kappa_2 / (\nu_2 (\kappa_1^- + \kappa_1^+))$ at every protein density.

Source: derived here. -/
theorem meanMRNA_unregulated (v : ℝ) :
    p.meanMRNA .none v = p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κOff + p.κOn)) := by
  rw [meanMRNA]

/-- **Mean mRNA level under negative feedback.** For parameters of the model, with $M$ genes, the
rate $\kappa_1^+$ of switching a gene on, the rate $\kappa_1^\ominus$ of switching it off per unit
of protein density, and rates $\kappa_2$ and $\nu_2$ of mRNA production and degradation, the
quasi-stationary mean mRNA level under negative feedback at a protein density $v$ is
$M \kappa_1^+ \kappa_2 / (\nu_2 (\kappa_1^\ominus v + \kappa_1^+))$.

Quotients are read as $0$ where their denominators vanish.

Source: derived here. -/
theorem meanMRNA_negative (v : ℝ) :
    p.meanMRNA .repression v = p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κRep * v + p.κOn)) := by
  rw [meanMRNA]

/-- **Mean mRNA level under positive feedback.** For parameters of the model, with $M$ genes, the
rate $\kappa_1^\oplus$ of switching a gene on per unit of protein density, the rate $\kappa_1^-$ of
switching it off, and rates $\kappa_2$ and $\nu_2$ of mRNA production and degradation, the
quasi-stationary mean mRNA level under positive feedback at a protein density $v$ is
$M \kappa_1^\oplus \kappa_2 v / (\nu_2 (\kappa_1^- + \kappa_1^\oplus v))$.

Quotients are read as $0$ where their denominators vanish.

Source: derived here. -/
theorem meanMRNA_positive (v : ℝ) :
    p.meanMRNA .activation v = p.M * p.κAct * p.κ₂ * v / (p.ν₂ * (p.κOff + p.κAct * v)) := by
  rw [meanMRNA]

/-- **Drift of the protein density, unfolded.** For parameters of the model, a feedback mode and a
protein density $v$, the drift is $F(v) = \kappa_3 m(v) - \nu_3 v$, with the rates $\kappa_3$ and
$\nu_3$ of protein production and degradation and the quasi-stationary mean mRNA level $m(v)$ under
that feedback mode.

Source: derived here. -/
theorem drift_def (φ : Feedback) (v : ℝ) : p.drift φ v = p.κ₃ * p.meanMRNA φ v - p.ν₃ * v := by
  rw [drift]

/-- **Effective diffusion coefficient without feedback.** For parameters of the model, with $M$
genes, rates $\kappa_1^+$ and $\kappa_1^-$ of switching a gene on and off, and rates $\kappa_2$ and
$\nu_2$ of mRNA production and degradation, and rates $\kappa_3$ and $\nu_3$ of protein production
and degradation, the effective diffusion coefficient without feedback at a protein density $v$ is

$$c(v) = \frac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)}
\Big(\frac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^+)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v.$$

Source: derived here. -/
theorem effectiveDiffusion_unregulated (v : ℝ) :
    p.effectiveDiffusion .none v = p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn)) *
      (2 * p.κOff * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v := by
  rw [effectiveDiffusion]

/-- **Effective diffusion coefficient under negative feedback.** For parameters of the model, with
$M$ genes, the rate $\kappa_1^+$ of switching a gene on, the rate $\kappa_1^\ominus$ of switching it
off per unit of protein density, rates $\kappa_2$ and $\nu_2$ of mRNA production and degradation,
and rates $\kappa_3$ and $\nu_3$ of protein production and degradation, the effective diffusion
coefficient under negative feedback at a protein density $v$ is

$$c(v) = \frac{M\kappa_1^+\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v + \kappa_1^+)}
\Big(\frac{2\kappa_1^\ominus v\kappa_2\kappa_3}{\nu_2(\kappa_1^\ominus v + \kappa_1^+)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v.$$

Quotients are read as $0$ where their denominators vanish.

Source: derived here. -/
theorem effectiveDiffusion_negative (v : ℝ) :
    p.effectiveDiffusion .repression v = p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn)) *
      (2 * p.κRep * v * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v := by
  rw [effectiveDiffusion]

/-- **Effective diffusion coefficient under positive feedback.** For parameters of the model, with
$M$ genes, the rate $\kappa_1^\oplus$ of switching a gene on per unit of protein density, the rate
$\kappa_1^-$ of switching it off, rates $\kappa_2$ and $\nu_2$ of mRNA production and degradation,
and rates $\kappa_3$ and $\nu_3$ of protein production and degradation, the effective diffusion
coefficient under positive feedback at a protein density $v$ is

$$c(v) = \frac{M\kappa_1^\oplus\kappa_2\kappa_3 v}{\nu_2(\kappa_1^- + \kappa_1^\oplus v)}
\Big(\frac{2\kappa_1^-\kappa_2\kappa_3}{\nu_2(\kappa_1^- + \kappa_1^\oplus v)^2} +
\frac{2\kappa_3}{\nu_2} + 1\Big) + \nu_3 v.$$

Quotients are read as $0$ where their denominators vanish.

Source: derived here. -/
theorem effectiveDiffusion_positive (v : ℝ) :
    p.effectiveDiffusion .activation v =
      p.M * p.κAct * p.κ₂ * p.κ₃ * v / (p.ν₂ * (p.κOff + p.κAct * v)) *
      (2 * p.κOff * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κAct * v) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1) +
      p.ν₃ * v := by
  rw [effectiveDiffusion]

/-- **Fano factor, unfolded.** For parameters of the model, a feedback mode and a protein density
$v$, the Fano factor at $v$ is $-c(v) / (2 F'(v) v)$, with the effective diffusion coefficient $c$
and the derivative $F'$ of the drift $F$ under that feedback mode, read as $0$ where $F'(v) v = 0$.

Source: derived here. -/
theorem fanoFactor_def (φ : Feedback) (v : ℝ) :
    p.fanoFactor φ v = -(p.effectiveDiffusion φ v / (2 * deriv (p.drift φ) v * v)) := by
  rw [fanoFactor]

/-! ### Derivatives of the drift -/

/-- **Derivative of the drift without feedback.** For parameters of the model and every protein
density $v$, the drift without feedback, $F(v) = \kappa_3 m - \nu_3 v$ with the constant
quasi-stationary mean mRNA level $m$ and the rates $\kappa_3$ and $\nu_3$ of protein production and
degradation, has derivative $-\nu_3$ at $v$.

Source: derived here. -/
theorem hasDerivAt_drift_unregulated (v : ℝ) : HasDerivAt (p.drift .none) (-p.ν₃) v := by
  have hf : p.drift .none =
      fun w => p.κ₃ * (p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κOff + p.κOn))) - p.ν₃ * w := by
    funext w
    rw [drift_def, meanMRNA_unregulated]
  rw [hf]
  exact HasDerivAt.congr_deriv (HasDerivAt.sub (hasDerivAt_const v _)
    (HasDerivAt.const_mul p.ν₃ (hasDerivAt_id' (x := v)))) (by ring)

/-- **Derivative of the drift under negative feedback.** For parameters of the model and a protein
density $v \ge 0$, the drift under negative feedback has derivative

$$-\frac{\kappa_1^\ominus \kappa_3 m(v)}{\kappa_1^\ominus v + \kappa_1^+} - \nu_3$$

at $v$, with the rate $\kappa_1^+$ of switching a gene on, the rate $\kappa_1^\ominus$ of switching
it off per unit of protein density, the rates $\kappa_3$ and $\nu_3$ of protein production and
degradation, and the quasi-stationary mean mRNA level $m(v)$ under negative feedback.

Source: derived here. -/
theorem hasDerivAt_drift_negative {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (p.drift .repression)
      (-(p.κRep * (p.κ₃ * p.meanMRNA .repression v) / (p.κRep * v + p.κOn)) - p.ν₃) v := by
  have hν₂ := p.ν₂_pos
  have hs : 0 < p.κRep * v + p.κOn := by
    have := p.κRep_pos
    have := p.κOn_pos
    positivity
  have hf : p.drift .repression =
      fun w => p.κ₃ * (p.M * p.κOn * p.κ₂ / (p.ν₂ * (p.κRep * w + p.κOn))) - p.ν₃ * w := by
    funext w
    rw [drift_def, meanMRNA_negative]
  have hg : HasDerivAt (fun w => p.ν₂ * (p.κRep * w + p.κOn)) (p.ν₂ * (p.κRep * 1)) v :=
    HasDerivAt.const_mul p.ν₂
      (HasDerivAt.add_const p.κOn (HasDerivAt.const_mul p.κRep (hasDerivAt_id' (x := v))))
  have h := HasDerivAt.sub (HasDerivAt.const_mul p.κ₃
    (HasDerivAt.div (hasDerivAt_const v (p.M * p.κOn * p.κ₂ : ℝ)) hg (by positivity)))
    (HasDerivAt.const_mul p.ν₃ (hasDerivAt_id' (x := v)))
  rw [hf]
  refine HasDerivAt.congr_deriv h ?_
  rw [meanMRNA_negative]
  field_simp
  ring

/-! ### The equilibrium under negative feedback -/

-- Under negative feedback a nonnegative density is an equilibrium exactly when it solves the
-- quadratic equation `ν₂ ν₃ v (κ₁^⊖ v + κ₁^+) = κ₃ M κ₁^+ κ₂`.
private theorem drift_negative_eq_zero_iff {v : ℝ} (hv : 0 ≤ v) :
    p.drift .repression v = 0 ↔
      p.ν₂ * p.ν₃ * (v * (p.κRep * v + p.κOn)) = p.κ₃ * (p.M * p.κOn * p.κ₂) := by
  have hν₂ := p.ν₂_pos
  have hs : 0 < p.κRep * v + p.κOn := by
    have := p.κRep_pos
    have := p.κOn_pos
    positivity
  rw [drift_def, meanMRNA_negative, sub_eq_zero, mul_div_assoc', div_eq_iff (by positivity)]
  constructor <;> intro h <;> linear_combination -h

/-- **Equilibrium under negative feedback.** For parameters $M$, $\kappa_1^+$, $\kappa_1^\ominus$,
$\kappa_2$, $\nu_2$, $\kappa_3$, $\nu_3$ as above, the drift under negative feedback,

$$F(v) = \frac{M \kappa_1^+ \kappa_2 \kappa_3}{\nu_2 (\kappa_1^\ominus v + \kappa_1^+)} - \nu_3 v,$$

has exactly one positive zero.

Source: derived here from the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Theorem 1 and Eqs. 4–5)][czuppon2018limits] (not read; unverified). -/
theorem existsUnique_drift_negative_eq_zero : ∃! v : ℝ, 0 < v ∧ p.drift .repression v = 0 := by
  have hν₂ := p.ν₂_pos
  have hν₃ := p.ν₃_pos
  have hκOn := p.κOn_pos
  have hκRep := p.κRep_pos
  have hM : (0 : ℝ) < p.M := Nat.cast_pos.mpr p.M_pos
  have hκ₂ := p.κ₂_pos
  have hκ₃ := p.κ₃_pos
  have hK : 0 < p.κ₃ * (p.M * p.κOn * p.κ₂) / (p.ν₂ * p.ν₃) := by positivity
  set K := p.κ₃ * (p.M * p.κOn * p.κ₂) / (p.ν₂ * p.ν₃) with hK_def
  have hr2 : √(p.κOn ^ 2 + 4 * p.κRep * K) ^ 2 = p.κOn ^ 2 + 4 * p.κRep * K :=
    Real.sq_sqrt (by positivity)
  have hr : p.κOn < √(p.κOn ^ 2 + 4 * p.κRep * K) := by
    rw [Real.lt_sqrt hκOn.le]
    nlinarith
  set r := √(p.κOn ^ 2 + 4 * p.κRep * K)
  have hpos : 0 < (r - p.κOn) / (2 * p.κRep) := div_pos (by linarith) (by positivity)
  have hroot : p.ν₂ * p.ν₃ * ((r - p.κOn) / (2 * p.κRep) *
      (p.κRep * ((r - p.κOn) / (2 * p.κRep)) + p.κOn)) = p.κ₃ * (p.M * p.κOn * p.κ₂) := by
    have h1 : (r - p.κOn) / (2 * p.κRep) * (p.κRep * ((r - p.κOn) / (2 * p.κRep)) + p.κOn) =
        (r ^ 2 - p.κOn ^ 2) / (4 * p.κRep) := by
      field_simp
      ring
    rw [h1, hr2, hK_def]
    field_simp
    ring
  refine ⟨(r - p.κOn) / (2 * p.κRep), ⟨hpos, (p.drift_negative_eq_zero_iff hpos.le).mpr hroot⟩, ?_⟩
  rintro w ⟨hw, hwz⟩
  have h := mul_left_cancel₀ (by positivity : p.ν₂ * p.ν₃ ≠ 0)
    (((p.drift_negative_eq_zero_iff hw.le).mp hwz).trans hroot.symm)
  have h0 : (w - (r - p.κOn) / (2 * p.κRep)) *
      (p.κRep * (w + (r - p.κOn) / (2 * p.κRep)) + p.κOn) = 0 := by
    linear_combination h
  have hne : p.κRep * (w + (r - p.κOn) / (2 * p.κRep)) + p.κOn ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h0).resolve_right hne]

/-! ### The Fano factor at the equilibrium -/

-- At an equilibrium under negative feedback the Fano factor is `(B + 1) / (2 (q + 1))`, with the
-- parenthesis `B` of the effective diffusion coefficient and the fraction `q` of genes that are
-- off.
private theorem fanoFactor_negative_eq {v : ℝ} (hv : 0 < v) (hF : p.drift .repression v = 0) :
    p.fanoFactor .repression v =
      (2 * p.κRep * v * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1 +
        1) / (2 * (p.κRep * v / (p.κRep * v + p.κOn) + 1)) := by
  have hν₃ := p.ν₃_pos
  have hs : 0 < p.κRep * v + p.κOn := by
    have := p.κRep_pos
    have := p.κOn_pos
    positivity
  have hm : p.κ₃ * p.meanMRNA .repression v = p.ν₃ * v := by
    rw [drift_def] at hF
    linarith
  have hA : p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn)) = p.ν₃ * v := by
    rw [← hm, meanMRNA_negative]
    ring
  have hq : 0 < p.κRep * v / (p.κRep * v + p.κOn) + 1 := by
    have := p.κRep_pos
    positivity
  rw [fanoFactor_def, (p.hasDerivAt_drift_negative hv.le).deriv, effectiveDiffusion_negative, hm,
    hA, ← div_neg]
  have hden : -(2 * (-(p.κRep * (p.ν₃ * v) / (p.κRep * v + p.κOn)) - p.ν₃) * v) =
      2 * (p.ν₃ * (p.κRep * v / (p.κRep * v + p.κOn) + 1)) * v := by
    ring
  rw [hden, div_eq_div_iff (by positivity) (by positivity)]
  ring

-- Without feedback the Fano factor at the equilibrium is `(B + 1) / 2`, with the parenthesis `B`
-- of the effective diffusion coefficient.
private theorem fanoFactor_unregulated_eq {v : ℝ} (hv : 0 < v)
    (hF : p.drift .none v = 0) :
    p.fanoFactor .none v =
      (2 * p.κOff * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn) ^ 2) + 2 * p.κ₃ / p.ν₂ + 1 + 1) /
        2 := by
  have hν₃ := p.ν₃_pos
  have hm : p.κ₃ * p.meanMRNA .none v = p.ν₃ * v := by
    rw [drift_def] at hF
    linarith
  have hA : p.M * p.κOn * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κOff + p.κOn)) = p.ν₃ * v := by
    rw [← hm, meanMRNA_unregulated]
    ring
  rw [fanoFactor_def, (p.hasDerivAt_drift_unregulated v).deriv, effectiveDiffusion_unregulated,
    hA, ← div_neg]
  have hden : -(2 * -p.ν₃ * v) = 2 * (p.ν₃ * v) := by
    ring
  rw [hden, div_eq_div_iff (by positivity) two_ne_zero]
  ring

/-- **Limit of noise under negative feedback.** For parameters as above and the positive zero
$v^\ast$ of the drift $F$ under negative feedback, the Fano factor
$-c(v^\ast) / (2 F'(v^\ast) v^\ast)$, with the effective diffusion coefficient $c$ under negative
feedback, is greater than $1/2$ (strict here, where the page says at least $1/2$).

Source: as stated on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits [P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3, Eq. 14)][czuppon2018limits] (not read; unverified). -/
theorem one_half_lt_fanoFactor_negative {v : ℝ} (hv : 0 < v) (hF : p.drift .repression v = 0) :
    1 / 2 < p.fanoFactor .repression v := by
  have hν₂ := p.ν₂_pos
  have hκ₂ := p.κ₂_pos
  have hκ₃ := p.κ₃_pos
  have hκRep := p.κRep_pos
  have hs : 0 < p.κRep * v + p.κOn := by
    have := p.κOn_pos
    positivity
  have hq : p.κRep * v / (p.κRep * v + p.κOn) < 1 := by
    rw [div_lt_one hs]
    linarith [p.κOn_pos]
  have hB : 0 ≤ 2 * p.κRep * v * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn) ^ 2) +
      2 * p.κ₃ / p.ν₂ := by
    positivity
  rw [p.fanoFactor_negative_eq hv hF, lt_div_iff₀ (by positivity)]
  linarith

/-- **Negative feedback lowers the Fano factor by less than a factor of $2$.** For parameters as
above and $v^\ast > 0$ a zero of the drift both under negative feedback and without feedback, the
Fano factors $\Phi_\ominus$ under negative feedback and $\Phi$ without feedback at $v^\ast$ satisfy
$\Phi / 2 < \Phi_\ominus < \Phi$ (both strict here, where the page says that negative feedback
reduces the Fano factor by at most a factor of $2$).

The page's comparison with the unregulated gene of the same mean protein level is a comparison at
the same equilibrium $v^\ast$ with the gene without feedback that has the same other parameters,
which forces $\kappa_1^- = \kappa_1^\ominus v^\ast$; Czuppon and Pfaffelhuber make this comparison
in their Section 3.4 (not read; unverified).

Source: as stated on the repository page `graph/roadmap/Biology/systems-biology/`
`stochastic-biochemical-dynamics/intrinsic-and-extrinsic-gene-expression-noise/`
`noise-limits-of-autoregulated-gene-expression/`
`fano-factor-of-autoregulated-protein-expression.md`,
which credits P. Czuppon and P. Pfaffelhuber; for the comparison and its factor-two limit:
[P. Czuppon and P. Pfaffelhuber, *Limits of noise for autoregulated gene expression*
(Section 3.4, Eq. 16)][czuppon2018limits] (not read; unverified). -/
theorem fanoFactor_negative_mem_Ioo {v : ℝ} (hv : 0 < v) (hneg : p.drift .repression v = 0)
    (hunreg : p.drift .none v = 0) :
    p.fanoFactor .repression v ∈
      Set.Ioo (p.fanoFactor .none v / 2) (p.fanoFactor .none v) := by
  have hν₂ := p.ν₂_pos
  have hκ₂ := p.κ₂_pos
  have hκ₃ := p.κ₃_pos
  have hκRep := p.κRep_pos
  have hM : (0 : ℝ) < p.M := Nat.cast_pos.mpr p.M_pos
  have hs : 0 < p.κRep * v + p.κOn := by
    have := p.κOn_pos
    positivity
  have hoff : p.κOff = p.κRep * v := by
    have h : p.κ₃ * p.meanMRNA .repression v = p.κ₃ * p.meanMRNA .none v := by
      rw [drift_def] at hneg hunreg
      linarith
    have h' := mul_left_cancel₀ p.κ₃_pos.ne' h
    rw [meanMRNA_negative, meanMRNA_unregulated,
      div_eq_div_iff (by positivity) (by have := p.κOff_pos; have := p.κOn_pos; positivity)] at h'
    have h'' := mul_left_cancel₀ (by have := p.κOn_pos; positivity) h'
    have := mul_left_cancel₀ hν₂.ne' h''
    linarith
  rw [p.fanoFactor_negative_eq hv hneg, p.fanoFactor_unregulated_eq hv hunreg, hoff,
    show 2 * (p.κRep * v) * p.κ₂ * p.κ₃ = 2 * p.κRep * v * p.κ₂ * p.κ₃ by ring]
  have hq0 : 0 < p.κRep * v / (p.κRep * v + p.κOn) := by positivity
  have hq1 : p.κRep * v / (p.κRep * v + p.κOn) < 1 := by
    rw [div_lt_one hs]
    linarith [p.κOn_pos]
  have hB : 0 < 2 * p.κRep * v * p.κ₂ * p.κ₃ / (p.ν₂ * (p.κRep * v + p.κOn) ^ 2) +
      2 * p.κ₃ / p.ν₂ + 1 + 1 := by
    positivity
  constructor
  · rw [div_div, div_lt_div_iff_of_pos_left hB (by positivity) (by positivity)]
    linarith
  · rw [div_lt_div_iff_of_pos_left hB (by positivity) (by positivity)]
    linarith

end Parameters

end Domains.Biology.SystemsBiology.AutoregulatedFanoFactor
