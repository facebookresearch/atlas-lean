/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Antimicrobial resistance by mutation and horizontal gene transfer

A dimensionless model of susceptible bacteria `x` and resistant bacteria `y`, both relative to
a common carrying capacity, in which susceptible cells become resistant by mutation and by
horizontal gene transfer, and preventive measures reduce both:

  `ẋ = β_s x (1 - (x + y)) - (α + γ) x - (1 - h₁) q x - (1 - h₂) x y`,
  `ẏ = β_r y (1 - (x + y)) + (1 - h₁) q x + (1 - h₂) x y - γ y`,

with growth rates `β_s, β_r`, antibiotic killing rate `α` of susceptible cells, immune
clearance `γ`, mutation rate `q`, and efficacies `h₁, h₂` of the measures against mutation and
against transfer, held constant. The module defines the model, the triangle
`Ω = {x, y ≥ 0, x + y ≤ 1}`, the threshold quantities `R_r, R_s, h_s, h_{r1}, h_{r2}`, the
coefficients `a₂, a₁, a₀` of the quadratic for the resistant density at coexistence, and the
three equilibria named on the repository pages of this model: the bacteria-free state `P₀`, the
resistant-only state `P₁` and the coexistence state `P*`.

## Main definitions

* `Params`, `vectorField`: the model; a state is `z : Fin 2 → ℝ` with `z 0 = x` and `z 1 = y`.
* `triangle`: the triangle `Ω`.
* `Params.lossRate`, `Params.Rr`, `Params.Rs`, `Params.hs`, `Params.hr₁`, `Params.hr₂`: the
  threshold quantities.
* `Params.a₂`, `Params.a₁`, `Params.a₀`: the coefficients of `-a₂ y² + a₁ y + a₀`.
* `bacteriaFree`, `Params.resistantOnly`, `Params.coexistence`: the points `P₀`, `P₁`, `P*`.

## Main results

* `vectorField_bacteriaFree`: `P₀` is an equilibrium.
* `vectorField_resistantOnly`: `P₁` is an equilibrium, for every value of the parameters.

## Implementation notes

* `Params` carries no sign conditions: the statements that need any assume them. Division by
  zero is `0` in Lean, so `R_r = 0` when `γ = 0`; then `P₁` is the origin.
* `Params.coexistence` is the point given by the formulas of the repository page, whatever the
  parameters; that it is an equilibrium with both coordinates positive is not stated here.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.AMRMutationTransfer

/-- **Parameters of the AMR mutation–transfer model.** The growth rates $\beta_s, \beta_r$ of
susceptible and resistant bacteria, the antibiotic killing rate $\alpha$ of susceptible cells,
the immune clearance $\gamma$, the mutation rate $q$ to resistance, and the efficacies
$h_1, h_2$ of the measures reducing mutation and horizontal gene transfer. No sign condition is
imposed; the statements that need one assume it.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
structure Params where
  /-- The growth rate $\beta_s$ of susceptible bacteria. -/
  βs : ℝ
  /-- The growth rate $\beta_r$ of resistant bacteria. -/
  βr : ℝ
  /-- The antibiotic killing rate $\alpha$ of susceptible cells. -/
  α : ℝ
  /-- The immune clearance rate $\gamma$. -/
  γ : ℝ
  /-- The mutation rate $q$ to resistance. -/
  q : ℝ
  /-- The efficacy $h_1$ of the measures reducing mutation. -/
  h₁ : ℝ
  /-- The efficacy $h_2$ of the measures reducing horizontal gene transfer. -/
  h₂ : ℝ

/-- **The AMR mutation–transfer model.** At the state $z = (x, y)$, with $x = z_0$ the
susceptible and $y = z_1$ the resistant density, the right-hand side of
$\dot x = \beta_s x (1 - (x + y)) - (\alpha + \gamma) x - (1 - h_1) q x - (1 - h_2) x y$ and
$\dot y = \beta_r y (1 - (x + y)) + (1 - h_1) q x + (1 - h_2) x y - \gamma y$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def vectorField (p : Params) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p.βs * z 0 * (1 - (z 0 + z 1)) - (p.α + p.γ) * z 0 - (1 - p.h₁) * p.q * z 0
      - (1 - p.h₂) * z 0 * z 1,
    p.βr * z 1 * (1 - (z 0 + z 1)) + (1 - p.h₁) * p.q * z 0 + (1 - p.h₂) * z 0 * z 1
      - p.γ * z 1]

/-- **The triangle $\Omega$.** The states $(x, y)$ with $x \ge 0$, $y \ge 0$ and
$x + y \le 1$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
def triangle : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}

namespace Params

variable (p : Params)

/-- **Loss rate of susceptible cells.** The rate $\alpha + \gamma + q (1 - h_1)$ at which
susceptible cells are lost to antibiotic killing, immune clearance and mutation, the
denominator of $R_s$ and $h_s$. Naming this denominator is introduced here.

Source: introduced here. -/
noncomputable def lossRate : ℝ := p.α + p.γ + p.q * (1 - p.h₁)

/-- **Threshold of the resistant strain.** $R_r = \beta_r / \gamma$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def Rr : ℝ := p.βr / p.γ

/-- **Threshold of the susceptible strain.** $R_s = \beta_s / (\alpha + \gamma + q (1 - h_1))$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def Rs : ℝ := p.βs / p.lossRate

/-- **Transfer weight of the susceptible strain.** $h_s = (1 - h_2) / (\alpha + \gamma +
q (1 - h_1))$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def hs : ℝ := (1 - p.h₂) / p.lossRate

/-- **Mutation weight of the resistant strain.** $h_{r1} = (1 - h_1) / \gamma$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def hr₁ : ℝ := (1 - p.h₁) / p.γ

/-- **Transfer weight of the resistant strain.** $h_{r2} = (1 - h_2) / \gamma$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Section 3. -/
noncomputable def hr₂ : ℝ := (1 - p.h₂) / p.γ

/-- **Leading coefficient at coexistence.** $a_2 = h_{r2} (R_s + h_s) - h_s R_r$, the
coefficient of $-y^2$ in the quadratic $-a_2 y^2 + a_1 y + a_0$ whose positive root is the
resistant density $y^*$ of the coexistence state.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
noncomputable def a₂ : ℝ := p.hr₂ * (p.Rs + p.hs) - p.hs * p.Rr

/-- **Linear coefficient at coexistence.** $a_1 = h_{r2} (R_s - 1) - h_{r1} q (R_s + h_s) +
R_r - R_s$, the coefficient of $y$ in the quadratic $-a_2 y^2 + a_1 y + a_0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
noncomputable def a₁ : ℝ :=
  p.hr₂ * (p.Rs - 1) - p.hr₁ * p.q * (p.Rs + p.hs) + p.Rr - p.Rs

/-- **Constant coefficient at coexistence.** $a_0 = h_{r1} q (R_s - 1)$, the constant term of
the quadratic $-a_2 y^2 + a_1 y + a_0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
noncomputable def a₀ : ℝ := p.hr₁ * p.q * (p.Rs - 1)

/-- **The resistant-only state $P_1$.** The point $(0, (R_r - 1) / R_r)$. For $R_r > 1$ its
resistant density lies in $(0, 1)$; for $R_r = 0$ it is the origin, as division by zero is $0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
noncomputable def resistantOnly : Fin 2 → ℝ := ![0, (p.Rr - 1) / p.Rr]

/-- **The coexistence state $P^*$.** The point $(x^*, y^*)$ with
$y^* = (a_1 + \sqrt{a_1^2 + 4 a_2 a_0}) / (2 a_2)$ and
$x^* = (R_s - 1) / R_s - (R_s + h_s) y^* / R_s$, given by these formulas for every value of the
parameters. That it is an equilibrium with $x^*, y^* > 0$ is not stated here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
noncomputable def coexistence : Fin 2 → ℝ :=
  let y := (p.a₁ + √(p.a₁ ^ 2 + 4 * p.a₂ * p.a₀)) / (2 * p.a₂)
  ![(p.Rs - 1) / p.Rs - (p.Rs + p.hs) / p.Rs * y, y]

end Params

/-- **The bacteria-free state $P_0$.** The origin $(0, 0)$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`treatment-resistance-and-immune-escape/`
`antimicrobial-resistance-by-mutation-and-horizontal-gene-transfer/`
`equilibria-of-the-amr-mutation-transfer-model.md`, which credits Alissen Peterson, Jhoana P.
Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra Nasri, *Assessing the impact of
mutations and horizontal gene transfer on the AMR control: a mathematical model*,
arXiv:2302.02280 (2023), Theorem 2. -/
def bacteriaFree : Fin 2 → ℝ := ![0, 0]

/-- **The bacteria-free state is an equilibrium.** The field vanishes at $P_0 = (0, 0)$, for
every value of the parameters.

Source: derived here. -/
theorem vectorField_bacteriaFree (p : Params) : vectorField p bacteriaFree = 0 := by
  ext i
  fin_cases i <;> simp [vectorField, bacteriaFree]

/-- **The resistant-only state is an equilibrium.** The field vanishes at
$P_1 = (0, (R_r - 1) / R_r)$, for every value of the parameters: on the axis $x = 0$ the field
is $(0, y (\beta_r (1 - y) - \gamma))$, and $\beta_r (1 - y) = \gamma$ at $y = 1 - 1 / R_r$
when $R_r \ne 0$, while $P_1$ is the origin when $R_r = 0$.

Source: derived here. -/
theorem vectorField_resistantOnly (p : Params) : vectorField p p.resistantOnly = 0 := by
  ext i
  fin_cases i
  · simp [vectorField, Params.resistantOnly]
  · have key : vectorField p p.resistantOnly 1 =
        (p.Rr - 1) / p.Rr * (p.βr * (1 - (p.Rr - 1) / p.Rr) - p.γ) := by
      simp only [vectorField, Params.resistantOnly, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    change vectorField p p.resistantOnly 1 = 0
    rw [key]
    by_cases h : p.Rr = 0
    · simp [h]
    · have hβ : p.βr ≠ 0 := (div_ne_zero_iff.mp h).1
      have hγ : p.γ ≠ 0 := (div_ne_zero_iff.mp h).2
      refine mul_eq_zero_of_right _ ?_
      rw [Params.Rr]
      field_simp
      ring

end Domains.Biology.Epidemiology.AMRMutationTransfer
