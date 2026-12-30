/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Equilibria of the two-patch mating-preference model

The repository page on the two-patch mating-preference model describes two types `A` and `a` that
live in two patches and differ only in mating preference: like mates are `β` times more likely
than unlike mates to produce viable offspring, and an individual migrates at a rate proportional
to the frequency of the other type in its patch. This module defines the page's large-population
model (`Params`, `Params.Admissible`, `Params.field`) on the state
`(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})` of rescaled densities and the density `ζ = (β b - d) / c`
(`Params.zeta`), and proves:

* `Params.equilibria`: under the standing assumptions, `ζ > 0`, and the points with a single type
  in a single patch, the points `(ζ, 0, 0, ζ)`, `(0, ζ, ζ, 0)` (each type alone in its own patch)
  and `(ζ, 0, ζ, 0)`, `(0, ζ, 0, ζ)` (one type in both patches), and the symmetric mixed state with
  every coordinate `(b (β + 1) - 2 d) / (4 c) > 0` are equilibria;
* `Params.noPreference_segments`: without mating preference (`β = 1`), every point of the lines
  `(ζ - x, x, x, ζ - x)` and `(ζ - x, x, ζ - x, x)` is an equilibrium at which the derivative of the
  field vanishes along the line, so the Jacobian matrix has the eigenvalue `0` there.

The page's list of all nonzero nonnegative equilibria without preference and its two convergence
claims (to the segment points without preference, and to the isolated state `(ζ, 0, 0, ζ)` for a
small migration rate) are stated in
`WantedExt.Biology.PopulationGenetics.MatingPreferenceTwoPatchWanted`.

Conventions: a quotient by zero is read as `0`.
-/

public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch

/-- **Parameters of the two-patch mating-preference model.** A parameter set
$(b, \beta, d, c, p)$ of real numbers with $c > 0$: the birth rate $b$ between unlike mates, the
mating-preference factor $\beta$ (like mates are $\beta$ times more likely to produce viable
offspring), the intrinsic death rate $d$, the competition intensity $c$ and the migration rate $p$.
The page takes $b > 0$, $\beta \ge 1$, $0 \le d < b$ and $p > 0$; the definition does not require
them. Requiring $c > 0$ in the parameter set, with the page's other conditions in the standing
assumptions, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
structure Params where
  /-- Birth rate $b$ between unlike mates. -/
  b : ℝ
  /-- Mating-preference factor $\beta$. -/
  β : ℝ
  /-- Intrinsic death rate $d$. -/
  d : ℝ
  /-- Competition intensity $c$. -/
  c : ℝ
  /-- The competition intensity is positive, $c > 0$. -/
  c_pos : 0 < c
  /-- Migration rate $p$. -/
  p : ℝ

namespace Params

/-- **Standing assumptions of the two-patch mating-preference model.** For a parameter set
$(b, \beta, d, c, p)$ of the model, which has $c > 0$: $b > 0$, $\beta \ge 1$, $0 \le d < b$ and
$p > 0$.

Source: as defined on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
structure Admissible (P : Params) : Prop where
  b_pos : 0 < P.b
  one_le_β : 1 ≤ P.β
  d_nonneg : 0 ≤ P.d
  d_lt_b : P.d < P.b
  p_pos : 0 < P.p

/-- **Two-patch mating-preference field.** Let $(b, \beta, d, c, p)$ be a parameter set of real
numbers with $c > 0$. A state $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2}) \in \mathbb{R}^4$, in this
order, lists the rescaled densities $z_{\alpha,i}$ of the types $\alpha \in \{A, a\}$ in the
patches $i \in \{1, 2\}$. Writing $\bar\alpha$ for the other type and $\bar\imath$ for the other
patch, the component of the field for type $\alpha$ in patch $i$ is

$$z_{\alpha,i}\left[
b\,\frac{\beta z_{\alpha,i} + z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} -
d - c\,(z_{\alpha,i} + z_{\bar\alpha,i}) -
p\,\frac{z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} \right] +
p\,\frac{z_{A,\bar\imath}\, z_{a,\bar\imath}}{z_{A,\bar\imath} + z_{a,\bar\imath}},$$

the right side of the equation for $dz_{\alpha,i}/dt$, with a quotient by zero read as $0$: an
individual migrates at a rate proportional to the frequency of the other type in its patch. The
reading of a quotient by zero as $0$ is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
noncomputable def field (P : Params) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 * (P.b * (P.β * z 0 + z 1) / (z 0 + z 1) - P.d - P.c * (z 0 + z 1) -
        P.p * z 1 / (z 0 + z 1)) + P.p * z 2 * z 3 / (z 2 + z 3),
    z 1 * (P.b * (P.β * z 1 + z 0) / (z 1 + z 0) - P.d - P.c * (z 1 + z 0) -
        P.p * z 0 / (z 1 + z 0)) + P.p * z 2 * z 3 / (z 2 + z 3),
    z 2 * (P.b * (P.β * z 2 + z 3) / (z 2 + z 3) - P.d - P.c * (z 2 + z 3) -
        P.p * z 3 / (z 2 + z 3)) + P.p * z 0 * z 1 / (z 0 + z 1),
    z 3 * (P.b * (P.β * z 3 + z 2) / (z 3 + z 2) - P.d - P.c * (z 3 + z 2) -
        P.p * z 2 / (z 3 + z 2)) + P.p * z 0 * z 1 / (z 0 + z 1)]

/-- **Monomorphic patch density of the two-patch mating-preference model.** For a parameter set
$(b, \beta, d, c, p)$ of real numbers with $c > 0$, $\zeta = (\beta b - d)/c$.

Source: as defined on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
noncomputable def zeta (P : Params) : ℝ := (P.β * P.b - P.d) / P.c

variable {P : Params}

/-- **Coordinates of the two-patch mating-preference field.** Let $(b, \beta, d, c, p)$ be a
parameter set of real numbers with $c > 0$ and let
$(z_0, z_1, z_2, z_3) = (z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$ be a state in $\mathbb{R}^4$. The
four components of the two-patch mating-preference field at this state are, in this order,

$$z_0\left[b\,\frac{\beta z_0 + z_1}{z_0 + z_1} -
d - c\,(z_0 + z_1) - p\,\frac{z_1}{z_0 + z_1}\right] +
p\,\frac{z_2 z_3}{z_2 + z_3},$$

$$z_1\left[b\,\frac{\beta z_1 + z_0}{z_1 + z_0} -
d - c\,(z_1 + z_0) - p\,\frac{z_0}{z_1 + z_0}\right] +
p\,\frac{z_2 z_3}{z_2 + z_3},$$

$$z_2\left[b\,\frac{\beta z_2 + z_3}{z_2 + z_3} -
d - c\,(z_2 + z_3) - p\,\frac{z_3}{z_2 + z_3}\right] +
p\,\frac{z_0 z_1}{z_0 + z_1},$$

$$z_3\left[b\,\frac{\beta z_3 + z_2}{z_3 + z_2} -
d - c\,(z_3 + z_2) - p\,\frac{z_2}{z_3 + z_2}\right] +
p\,\frac{z_0 z_1}{z_0 + z_1},$$

with a quotient by zero read as $0$. The reading of a quotient by zero as $0$ is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem field_eq (z : Fin 4 → ℝ) : P.field z =
    ![z 0 * (P.b * (P.β * z 0 + z 1) / (z 0 + z 1) - P.d - P.c * (z 0 + z 1) -
        P.p * z 1 / (z 0 + z 1)) + P.p * z 2 * z 3 / (z 2 + z 3),
      z 1 * (P.b * (P.β * z 1 + z 0) / (z 1 + z 0) - P.d - P.c * (z 1 + z 0) -
        P.p * z 0 / (z 1 + z 0)) + P.p * z 2 * z 3 / (z 2 + z 3),
      z 2 * (P.b * (P.β * z 2 + z 3) / (z 2 + z 3) - P.d - P.c * (z 2 + z 3) -
        P.p * z 3 / (z 2 + z 3)) + P.p * z 0 * z 1 / (z 0 + z 1),
      z 3 * (P.b * (P.β * z 3 + z 2) / (z 3 + z 2) - P.d - P.c * (z 3 + z 2) -
        P.p * z 2 / (z 3 + z 2)) + P.p * z 0 * z 1 / (z 0 + z 1)] := by
  rw [field]

/-- **Monomorphic patch density of the two-patch mating-preference model, unfolded.** For a
parameter set $(b, \beta, d, c, p)$ of real numbers with $c > 0$, $\zeta = (\beta b - d)/c$.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem zeta_eq : P.zeta = (P.β * P.b - P.d) / P.c := by
  rw [zeta]

-- The component of the field for a type at density `x` beside the other type at density `y` in
-- its patch, when the two types have densities `u` and `v` in the other patch.
private noncomputable def comp (P : Params) (x y u v : ℝ) : ℝ :=
  x * (P.b * (P.β * x + y) / (x + y) - P.d - P.c * (x + y) - P.p * y / (x + y)) +
    P.p * u * v / (u + v)

private theorem field_eq_comp (z : Fin 4 → ℝ) :
    P.field z = ![P.comp (z 0) (z 1) (z 2) (z 3), P.comp (z 1) (z 0) (z 2) (z 3),
      P.comp (z 2) (z 3) (z 0) (z 1), P.comp (z 3) (z 2) (z 0) (z 1)] := rfl

private theorem field_vec_eq_zero {a₀ a₁ a₂ a₃ : ℝ} (h₀ : P.comp a₀ a₁ a₂ a₃ = 0)
    (h₁ : P.comp a₁ a₀ a₂ a₃ = 0) (h₂ : P.comp a₂ a₃ a₀ a₁ = 0)
    (h₃ : P.comp a₃ a₂ a₀ a₁ = 0) : P.field ![a₀, a₁, a₂, a₃] = 0 := by
  rw [field_eq_comp]
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private theorem zeta_pos (hP : P.Admissible) : 0 < P.zeta := by
  have h : P.b ≤ P.β * P.b := by nlinarith [hP.one_le_β, hP.b_pos]
  exact div_pos (by linarith [hP.d_lt_b]) P.c_pos

private theorem comp_absent {y u v : ℝ} (huv : u * v = 0) : P.comp 0 y u v = 0 := by
  rw [comp, mul_assoc P.p u v, huv, mul_zero P.p, zero_div]
  ring

private theorem comp_zeta_alone (hP : P.Admissible) {u v : ℝ} (huv : u * v = 0) :
    P.comp P.zeta 0 u v = 0 := by
  have hz := (zeta_pos hP).ne'
  rw [comp, mul_assoc P.p u v, huv]
  simp only [add_zero, mul_zero, zero_div, sub_zero]
  rw [← mul_assoc, mul_div_cancel_right₀ _ hz]
  have hcz : P.c * P.zeta = P.β * P.b - P.d := mul_div_cancel₀ _ P.c_pos.ne'
  linear_combination (-P.zeta) * hcz

private theorem comp_mixed (hP : P.Admissible) :
    P.comp ((P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)) ((P.b * (P.β + 1) - 2 * P.d) / (4 * P.c))
      ((P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)) ((P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)) = 0 := by
  have hc := P.c_pos.ne'
  have hm : P.b * (P.β + 1) - 2 * P.d ≠ 0 := by
    nlinarith [hP.one_le_β, hP.b_pos, hP.d_lt_b]
  rw [comp]
  field_simp
  ring

-- Without mating preference, a component vanishes when both patches have total density `ζ` and
-- the products of the two types' densities agree in the two patches.
private theorem comp_noPreference (hP : P.Admissible) (hβ : P.β = 1) {x y u v : ℝ}
    (hxy : x + y = P.zeta) (huv : u + v = P.zeta) (h : u * v = x * y) : P.comp x y u v = 0 := by
  have hz := (zeta_pos hP).ne'
  have hcz : P.c * P.zeta = P.β * P.b - P.d := mul_div_cancel₀ _ P.c_pos.ne'
  rw [hβ, one_mul] at hcz
  rw [comp, hβ, one_mul, hxy, huv, mul_assoc P.p, h, mul_div_cancel_right₀ _ hz]
  field_simp
  linear_combination (-(x * P.zeta)) * hcz

/-- **Equilibria of the two-patch mating-preference model.** Let $(b, \beta, d, c, p)$ be a
parameter set with $b > 0$, $\beta \ge 1$, $0 \le d < b$, $c > 0$ and $p > 0$, and let
$\zeta = (\beta b - d)/c$ and $m = (b(\beta + 1) - 2d)/(4c)$. Then $\zeta > 0$ and $m > 0$, and the
two-patch mating-preference field vanishes at each of the following states
$(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$:

1. the states with a single type in a single patch, $(\zeta, 0, 0, 0)$, $(0, \zeta, 0, 0)$,
   $(0, 0, \zeta, 0)$ and $(0, 0, 0, \zeta)$;
2. the states with each type alone in its own patch, $(\zeta, 0, 0, \zeta)$ and
   $(0, \zeta, \zeta, 0)$, the states with one type in both patches, $(\zeta, 0, \zeta, 0)$ and
   $(0, \zeta, 0, \zeta)$, and the symmetric mixed state $(m, m, m, m)$.

The page lists the states of item 2 for $\beta > 1$; they are equilibria for every $\beta \ge 1$.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem equilibria (hP : P.Admissible) :
    0 < P.zeta ∧ 0 < (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c) ∧
      P.field ![P.zeta, 0, 0, 0] = 0 ∧ P.field ![0, P.zeta, 0, 0] = 0 ∧
      P.field ![0, 0, P.zeta, 0] = 0 ∧ P.field ![0, 0, 0, P.zeta] = 0 ∧
      P.field ![P.zeta, 0, 0, P.zeta] = 0 ∧ P.field ![0, P.zeta, P.zeta, 0] = 0 ∧
      P.field ![P.zeta, 0, P.zeta, 0] = 0 ∧ P.field ![0, P.zeta, 0, P.zeta] = 0 ∧
      P.field (fun _ => (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)) = 0 := by
  have hm : 0 < (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c) :=
    div_pos (by nlinarith [hP.one_le_β, hP.b_pos, hP.d_lt_b]) (by linarith [P.c_pos])
  have h₁ : P.comp P.zeta 0 0 0 = 0 := comp_zeta_alone hP (by simp)
  have h₂ : P.comp P.zeta 0 0 P.zeta = 0 := comp_zeta_alone hP (by simp)
  have h₃ : P.comp P.zeta 0 P.zeta 0 = 0 := comp_zeta_alone hP (by simp)
  have a₁ : P.comp 0 0 0 0 = 0 := comp_absent (by simp)
  have a₂ : P.comp 0 P.zeta 0 0 = 0 := comp_absent (by simp)
  have a₃ : P.comp 0 0 P.zeta 0 = 0 := comp_absent (by simp)
  have a₄ : P.comp 0 0 0 P.zeta = 0 := comp_absent (by simp)
  have a₅ : P.comp 0 P.zeta 0 P.zeta = 0 := comp_absent (by simp)
  have a₆ : P.comp 0 P.zeta P.zeta 0 = 0 := comp_absent (by simp)
  refine ⟨zeta_pos hP, hm, field_vec_eq_zero h₁ a₂ a₃ a₃, field_vec_eq_zero a₂ h₁ a₄ a₄,
    field_vec_eq_zero a₃ a₃ h₁ a₂, field_vec_eq_zero a₄ a₄ a₂ h₁,
    field_vec_eq_zero h₂ a₅ a₆ h₃, field_vec_eq_zero a₆ h₃ h₂ a₅,
    field_vec_eq_zero h₃ a₆ h₃ a₆, field_vec_eq_zero a₅ h₂ a₅ h₂, ?_⟩
  have h := comp_mixed hP
  have e : (fun _ : Fin 4 => (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)) =
      ![(P.b * (P.β + 1) - 2 * P.d) / (4 * P.c), (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c),
        (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c), (P.b * (P.β + 1) - 2 * P.d) / (4 * P.c)] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact field_vec_eq_zero h h h h

private theorem differentiableAt_field {z : Fin 4 → ℝ} (h₀₁ : z 0 + z 1 ≠ 0)
    (h₂₃ : z 2 + z 3 ≠ 0) : DifferentiableAt ℝ P.field z := by
  have h₁₀ : z 1 + z 0 ≠ 0 := by rwa [add_comm]
  have h₃₂ : z 3 + z 2 ≠ 0 := by rwa [add_comm]
  have e : P.field = fun y : Fin 4 → ℝ => ![P.comp (y 0) (y 1) (y 2) (y 3),
      P.comp (y 1) (y 0) (y 2) (y 3), P.comp (y 2) (y 3) (y 0) (y 1),
      P.comp (y 3) (y 2) (y 0) (y 1)] := by
    funext y
    exact field_eq_comp y
  rw [e, differentiableAt_pi]
  intro i
  fin_cases i <;>
    simp only [comp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, div_eq_mul_inv] <;>
    fun_prop (disch := assumption)

/-- **Lines of equilibria of the two-patch mating-preference model without preference.** Let
$(b, \beta, d, c, p)$ be a parameter set with $b > 0$, $\beta = 1$, $0 \le d < b$, $c > 0$ and
$p > 0$, and let $\zeta = (b - d)/c$. For every real $x$, the two-patch mating-preference field
vanishes at the states $(\zeta - x, x, x, \zeta - x)$ and $(\zeta - x, x, \zeta - x, x)$ of
$(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$. At each of these states the field has a derivative $L$, a
linear map of $\mathbb{R}^4$, with $L(-1, 1, 1, -1) = 0$ at the first state and
$L(-1, 1, -1, 1) = 0$ at the second: $0$ is an eigenvalue of the Jacobian matrix, with an
eigenvector along the line, so these equilibria are not hyperbolic. The page takes
$x \in [0, \zeta]$; the statement holds for every real $x$.

Source: as stated on the repository page `graph/roadmap/Biology/population-genetics/`
`selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/`
`speciation-by-mating-preference/`
`equilibria-and-isolation-in-the-two-patch-mating-preference-model.md`,
which credits [C. Coron, M. Costa, H. Leman and C. Smadi, *A stochastic model for speciation by
mating preferences* (Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1,
in the numbering of the preprint arXiv:1603.01027)][coron2018stochastic] (not read;
unverified). -/
theorem noPreference_segments (hP : P.Admissible) (hβ : P.β = 1) (x : ℝ) :
    P.field ![P.zeta - x, x, x, P.zeta - x] = 0 ∧
      P.field ![P.zeta - x, x, P.zeta - x, x] = 0 ∧
      (∃ L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ,
        HasFDerivAt P.field L ![P.zeta - x, x, x, P.zeta - x] ∧ L ![-1, 1, 1, -1] = 0) ∧
      ∃ L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ,
        HasFDerivAt P.field L ![P.zeta - x, x, P.zeta - x, x] ∧ L ![-1, 1, -1, 1] = 0 := by
  have hz := (zeta_pos hP).ne'
  have seg₁ : ∀ s : ℝ, P.field ![P.zeta - s, s, s, P.zeta - s] = 0 := fun s =>
    field_vec_eq_zero (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
  have seg₂ : ∀ s : ℝ, P.field ![P.zeta - s, s, P.zeta - s, s] = 0 := fun s =>
    field_vec_eq_zero (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
      (comp_noPreference hP hβ (by ring) (by ring) (by ring))
  have hd₁ : DifferentiableAt ℝ P.field ![P.zeta - x, x, x, P.zeta - x] :=
    differentiableAt_field (by simpa using hz) (by simpa using hz)
  have hd₂ : DifferentiableAt ℝ P.field ![P.zeta - x, x, P.zeta - x, x] :=
    differentiableAt_field (by simpa using hz) (by simpa using hz)
  -- Along each line the field vanishes, so its derivative at a point of the line kills the
  -- direction of the line.
  have line₁ : ∀ s : ℝ, P.field (![P.zeta - x, x, x, P.zeta - x] + s • ![-1, 1, 1, -1]) = 0 := by
    intro s
    convert seg₁ (x + s) using 2
    funext i
    fin_cases i <;> simp <;> ring
  have line₂ : ∀ s : ℝ, P.field (![P.zeta - x, x, P.zeta - x, x] + s • ![-1, 1, -1, 1]) = 0 := by
    intro s
    convert seg₂ (x + s) using 2
    funext i
    fin_cases i <;> simp <;> ring
  refine ⟨seg₁ x, seg₂ x, ⟨_, hd₁.hasFDerivAt, ?_⟩, ⟨_, hd₂.hasFDerivAt, ?_⟩⟩
  · rw [← hd₁.lineDeriv_eq_fderiv, lineDeriv]
    simp only [line₁, deriv_const]
  · rw [← hd₂.lineDeriv_eq_fderiv, lineDeriv]
    simp only [line₂, deriv_const]

end Params

end Domains.Biology.PopulationGenetics.MatingPreferenceTwoPatch
