/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannEnergy
import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Discrete energy of the tumour adjoint variables

A step updates the three values in reverse time. The first and third forces have
squared norms controlled by the old values. The middle force may also involve the
current difference quotients of the outer variables and a square-integrable source.
Weight the gradient energies of the outer variables enough to absorb the two
difference quotients in the middle equation.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)}

/-- L² values and gradient variables at a time node. The initial middle value only
needs to be in L², so its gradient slot can start at zero. -/
public structure Node (Ω : Set (E 3)) where
  /-- First adjoint variable. -/
  p : ScalarL2 Ω
  /-- Middle adjoint variable. -/
  q : ScalarL2 Ω
  /-- Third adjoint variable. -/
  r : ScalarL2 Ω
  /-- First gradient. -/
  dp : Grad Ω
  /-- Middle gradient. -/
  dq : Grad Ω
  /-- Third gradient. -/
  dr : Grad Ω

/-- Sum of the squared spatial L² norms of the three adjoint variables. -/
@[expose] public def Node.size (x : Node Ω) : ℝ := ‖x.p‖ ^ 2 + ‖x.q‖ ^ 2 + ‖x.r‖ ^ 2

/-- Squared L² increments of all three variables, added together. -/
@[expose] public def jump (x y : Node Ω) : ℝ :=
  ‖y.p - x.p‖ ^ 2 + ‖y.q - x.q‖ ^ 2 + ‖y.r - x.r‖ ^ 2

/-- Sum of squared norms of the two outer difference quotients at time step `h`. -/
@[expose] public def speed (h : ℝ) (x y : Node Ω) : ℝ :=
  ‖h⁻¹ • (y.p - x.p)‖ ^ 2 + ‖h⁻¹ • (y.r - x.r)‖ ^ 2

/-- Three forced Neumann steps with diffusivities `a, b, 1`, time step `h` and force
bounds with coefficient `C` and squared source term `t`. The old outer gradients must be
weak gradients, while the old middle gradient is unrestricted. -/
public structure Advances (a b C h t : ℝ) (x y : Node Ω) (P Q R : ScalarL2 Ω) : Prop where
  /-- Old first gradient. -/
  oldP : HasGradient x.p x.dp
  /-- Old third gradient. -/
  oldR : HasGradient x.r x.dr
  /-- First step. -/
  p : IsStep (a * h) x.p P y.p y.dp
  /-- Middle step. -/
  q : IsStep (b * h) x.q Q y.q y.dq
  /-- Third step. -/
  r : IsStep h x.r R y.r y.dr
  /-- Old values bound the outer forces. -/
  outer : ‖P‖ ^ 2 + ‖R‖ ^ 2 ≤ C * x.size
  /-- The middle force may depend on the current outer differences. -/
  middle : ‖Q‖ ^ 2 ≤ C * (x.size + t + speed h x y)

private def weight (b C : ℝ) := 1 + (b + 2 * b ^ 2) * C

private def energy (a b C : ℝ) (x : Node Ω) :=
  x.size + weight b C * (a * ‖x.dp‖ ^ 2 + ‖x.dr‖ ^ 2)

/-- Sum of the squared jumps with weight one half, the new squared gradients with
weights twice the three step sizes, and the squared outer difference quotients times `h`. -/
@[expose] public def dissipation (a b h : ℝ) (x y : Node Ω) :=
  jump x y / 2 + 2 * h * (a * ‖y.dp‖ ^ 2 + b * ‖y.dq‖ ^ 2 + ‖y.dr‖ ^ 2) + h * speed h x y

private def growth (a b C : ℝ) := a + b + 1 + (b + 2 * b ^ 2) * C +
  (a + 2 * a ^ 2 + 3 + weight b C * (a ^ 2 + 1)) * C

variable {a b C h t : ℝ}

private theorem energy_step (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 ≤ t)
    {x y : Node Ω} {P Q R : ScalarL2 Ω} (e : Advances a b C h t x y P Q R) :
    energy a b C y + dissipation a b h x y ≤
      (1 + growth a b C * h) * energy a b C x + growth a b C * h * t := by
  have er : IsStep (1 * h) x.r R y.r y.dr := by simpa using e.r
  let w := weight b C
  let k := a + 2 * a ^ 2 + 3 + w * (a ^ 2 + 1)
  let j := (b + 2 * b ^ 2) * C
  have hw : 0 ≤ w := by unfold w weight; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have he : x.size ≤ energy a b C x := le_add_of_nonneg_right
    (mul_nonneg hw (by positivity))
  have hg : 0 ≤ growth a b C := by unfold growth weight; positivity
  have h₁ : energy a b C y + dissipation a b h x y ≤
      energy a b C x + (a + b + 1) * h * x.size + k * h * (‖P‖ ^ 2 + ‖R‖ ^ 2) +
      j * h * (x.size + t) := by
    have hq := mul_le_mul_of_nonneg_left e.middle
      (show 0 ≤ (b + 2 * b ^ 2) * h by positivity)
    have hp := mul_le_mul_of_nonneg_left (e.p.gradient_energy ha hh e.oldP) hw
    have hr := mul_le_mul_of_nonneg_left (er.gradient_energy one_pos hh e.oldR) hw
    have hv : 0 ≤ h * ((b + 1) * ‖x.p‖ ^ 2 + (a + 1) * ‖x.q‖ ^ 2 +
        (a + b) * ‖x.r‖ ^ 2) := by positivity
    have hf : 0 ≤ h * ((3 + w) * ‖P‖ ^ 2 +
        (a + 2 * a ^ 2 + w * a ^ 2) * ‖R‖ ^ 2) := by positivity
    unfold energy dissipation jump Node.size
    unfold speed Node.size at hq
    unfold speed k j
    unfold w weight at *
    linarith only [hp, hr, hq, hv, hf, e.p.energy ha hh hh', e.q.energy hb hh hh',
      er.energy one_pos hh hh']
  refine h₁.trans ?_
  have ho := mul_le_mul_of_nonneg_left e.outer (mul_nonneg hk hh.le)
  have h₂ := mul_le_mul_of_nonneg_left he (mul_nonneg hg hh.le)
  have h₃ : 0 ≤ (a + b + 1 + k * C) * h * t := by positivity
  change _ ≤ (1 + (a + b + 1 + j + k * C) * h) * _ + (a + b + 1 + j + k * C) * h * t
  unfold growth at h₂
  unfold j k w at *
  linarith only [ho, h₂, h₃]

/-- For positive outer and middle step factors `a, b`, a nonnegative force coefficient
`C`, time horizon `T`, and bound `M ≥ 0`, there is a common bound for the squared
size at a node and the dissipation up to that node, added together. This holds for any
sequence of steps with `0 < h ≤ 1`, zero initial outer gradient slots and initial size
at most `M`, up to time `T` provided the accumulated nonnegative source terms times
`h` are at most `M`. The proof uses `discrete_gronwall` on the weighted energy plus
accumulated dissipation. -/
public theorem exists_energy_bound (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    {T M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (x : ℕ → Node Ω) (z : ℕ → ℝ),
      (x 0).size ≤ M → (x 0).dp = 0 → (x 0).dr = 0 →
      (∀ i, 0 ≤ z i ∧ ∃ P Q R, Advances a b C h (z i) (x i) (x (i + 1)) P Q R) →
      ∀ m : ℕ, m * h ≤ T → h * ∑ i ∈ Finset.range m, z i ≤ M →
      (x m).size + ∑ i ∈ Finset.range m, dissipation a b h (x i) (x (i + 1)) ≤ K := by
  let k := growth a b C
  have hk : 0 ≤ k := by unfold k growth weight; positivity
  refine ⟨(M + k * M) * Real.exp (k * T), by positivity, ?_⟩
  intro h hh hh' x z hx hp hr he m hm hz
  let D (i : ℕ) := dissipation a b h (x i) (x (i + 1))
  let Y (i : ℕ) := energy a b C (x i) + ∑ j ∈ Finset.range i, D j
  have hy : Y 0 = (x 0).size := by simp [Y, energy, hp, hr]
  have hy₀ : 0 ≤ Y 0 := by rw [hy]; unfold Node.size; positivity
  have hs (i : ℕ) (_ : i ≥ 0) : Y (i + 1) ≤ (1 + k * h) * Y i + k * h * z i := by
    obtain ⟨hi, P, Q, R, e⟩ := he i
    have ht : energy a b C (x (i + 1)) + D i ≤
        (1 + k * h) * energy a b C (x i) + k * h * z i := energy_step ha hb hC hh hh' hi e
    have hn : 0 ≤ ∑ j ∈ Finset.range i, D j :=
      Finset.sum_nonneg fun j _ => by unfold D dissipation jump speed; positivity
    unfold Y
    rw [Finset.sum_range_succ]
    linarith only [ht, mul_nonneg (mul_nonneg hk hh.le) hn]
  have h₁ := discrete_gronwall (u := Y) (b := fun i => k * h * z i)
    (c := fun _ => k * h) hy₀ hs (fun _ _ => by positivity)
    (fun i _ => mul_nonneg (by positivity) (he i).1) (Nat.zero_le m)
  rw [hy, Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, mul_assoc k h, mul_left_comm (m : ℝ) k h] at h₁
  have h₂ : (x m).size ≤ energy a b C (x m) :=
    le_add_of_nonneg_right (by unfold weight; positivity)
  refine (add_le_add h₂ (le_refl (∑ i ∈ Finset.range m, D i))).trans (h₁.trans ?_)
  have h₃ : 0 ≤ (x 0).size := by unfold Node.size; positivity
  have h₄ : 0 ≤ ∑ i ∈ Finset.range m, z i := Finset.sum_nonneg fun i _ => (he i).1
  gcongr

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
