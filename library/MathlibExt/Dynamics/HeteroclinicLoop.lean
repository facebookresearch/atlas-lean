/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PoincareBendixson
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import MathlibExt.Analysis.ODE.BarrierDissipation

/-!
# A bounded heteroclinic loop in the plane

The planar system $\dot x = y + x^2 + \tfrac14 x(1 - y - 2x^2)$, $\dot y = -2x(1 + y)$
(`MathlibExt.Dynamics.HeteroclinicLoop.field`), the open lens $D = \{-1 < y < 1 - 2x^2\}$ (`lens`)
and the loop $B$ made of the arcs of the line $y = -1$ and of the parabola $y = 1 - 2x^2$ with
$-1 \le x \le 1$ (`loop`).

## Main results

* `frontier_lens`: $B$ is the boundary of $D$.
* `field_eq_zero_iff`: the zeros of the field are $(0,0)$, $(1,-1)$, $(-1,-1)$ and $(2,-1)$.
* `hasDerivWithinAt_along`: along a solution, the functions $1 + y$ and $1 - y - 2x^2$ have
  derivatives $-2x(1+y)$ and $x(2-x)(1-y-2x^2)$, and $H = x^2(1+y) + y^2/2$ has derivative
  $\tfrac12 x^2(1+y)(1-y-2x^2)$.
* `mapsTo_lens`: a solution on $[0, \infty)$ that starts in $D$ stays in $D$.
* `monotoneOn_of_mem_lens`: along such a solution, $H$ is nondecreasing.

## Implementation notes

A point of the plane is a vector $p$ with coordinates $x = p_0$ and $y = p_1$. The invariance of
$D$ comes from the derivatives of $1 + y$ and $1 - y - 2x^2$: along a solution each is the
function times a continuous factor, so each stays positive by the positivity criterion
`MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul` for scalar linear
equations on $[0, \infty)$.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Dynamics.HeteroclinicLoop

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)
open Set Filter Topology

/-- **The vector field of a bounded heteroclinic loop.** The vector field $F$ on the Euclidean
plane $\mathbb R^2$ of the autonomous system

$$\dot x = y + x^2 + \tfrac14 x(1 - y - 2x^2), \qquad \dot y = -2x(1 + y),$$

that is, $F(x, y) = \bigl(y + x^2 + \tfrac14 x(1 - y - 2x^2),\ -2x(1 + y)\bigr)$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3, first example
after Theorem 7.16 and Figure 7.9, printed p. 224) (not read; unverified)][teschl2012ode]. -/
noncomputable def field (p : Plane) : Plane :=
  !₂[p 1 + p 0 ^ 2 + p 0 * (1 - p 1 - 2 * p 0 ^ 2) / 4, -2 * p 0 * (1 + p 1)]

/-- **The lens of a bounded heteroclinic loop.** The open set
$D = \{(x, y) \in \mathbb R^2 : -1 < y < 1 - 2x^2\}$ of the Euclidean plane, between the line
$y = -1$ and the parabola $y = 1 - 2x^2$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3, first example
after Theorem 7.16 and Figure 7.9, printed p. 224) (not read; unverified)][teschl2012ode]. -/
def lens : Set Plane :=
  {p | -1 < p 1 ∧ p 1 < 1 - 2 * p 0 ^ 2}

/-- **A bounded heteroclinic loop.** The subset $B$ of the Euclidean plane made of the arc of the
line $y = -1$ and the arc of the parabola $y = 1 - 2x^2$ with $-1 \le x \le 1$:
$B = \{(x, y) : y = -1 \text{ or } y = 1 - 2x^2, \text{ and } -1 \le x \le 1\}$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§7.3, first example
after Theorem 7.16 and Figure 7.9, printed p. 224) (not read; unverified)][teschl2012ode]. -/
def loop : Set Plane :=
  {p | (p 1 = -1 ∨ p 1 = 1 - 2 * p 0 ^ 2) ∧ -1 ≤ p 0 ∧ p 0 ≤ 1}

-- The coordinates of the field.
@[simp] theorem field_apply_zero (p : Plane) :
    field p 0 = p 1 + p 0 ^ 2 + p 0 * (1 - p 1 - 2 * p 0 ^ 2) / 4 :=
  rfl

@[simp] theorem field_apply_one (p : Plane) : field p 1 = -2 * p 0 * (1 + p 1) :=
  rfl

/-- **The lens is open.** The set $D = \{(x, y) \in \mathbb R^2 : -1 < y < 1 - 2x^2\}$ is open
in the Euclidean plane. This is `isOpen_lt` specialized to the two inequalities of $D$, intersected.
-/
theorem isOpen_lens : IsOpen lens := by
  have h0 : Continuous fun p : Plane => p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : Plane => p 1 := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const h1).inter
    (isOpen_lt h1 (continuous_const.sub (continuous_const.mul (h0.pow 2))))

-- The closure of the lens: the points with `-1 ≤ y ≤ 1 - 2x²`.
theorem closure_lens : closure lens = {p : Plane | -1 ≤ p 1 ∧ p 1 ≤ 1 - 2 * p 0 ^ 2} := by
  have h0 : Continuous fun p : Plane => p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : Plane => p 1 := PiLp.continuous_apply 2 _ 1
  apply Subset.antisymm
  · refine closure_minimal (fun p hp => ⟨hp.1.le, hp.2.le⟩) ?_
    exact (isClosed_le continuous_const h1).inter
      (isClosed_le h1 (continuous_const.sub (continuous_const.mul (h0.pow 2))))
  · -- The points `(1 - ε) p`, `0 < ε < 1`, lie in the lens and tend to `p`.
    rintro p ⟨hp1, hp2⟩
    have ht : Tendsto (fun ε : ℝ => (1 - ε) • p) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous fun ε : ℝ => (1 - ε) • p := (continuous_const.sub continuous_id).smul
        continuous_const
      simpa using hc.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    simp only [lens, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor
    · nlinarith
    · have hp0 : 0 ≤ p 0 ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 1 - ε by linarith),
        mul_nonneg hε0.le hp0, mul_nonneg (mul_nonneg hε0.le (show 0 ≤ 1 - ε by linarith)) hp0]

/-- **The boundary of the lens is the heteroclinic loop.** The boundary of the open set
$D = \{(x, y) \in \mathbb R^2 : -1 < y < 1 - 2x^2\}$ is the set $B$ of the points $(x, y)$ with
$y = -1$ or $y = 1 - 2x^2$, and $-1 \le x \le 1$: the union of the arc of the line $y = -1$ and
the arc of the parabola $y = 1 - 2x^2$ with $-1 \le x \le 1$.

Source: derived here. -/
theorem frontier_lens : frontier lens = loop := by
  rw [frontier, closure_lens, isOpen_lens.interior_eq]
  ext p
  simp only [lens, loop, Set.mem_sdiff, mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h | h⟩
    · have hy : p 1 = -1 := le_antisymm h h1
      exact ⟨Or.inl hy, by nlinarith, by nlinarith⟩
    · have hy : p 1 = 1 - 2 * p 0 ^ 2 := le_antisymm h2 h
      exact ⟨Or.inr hy, by nlinarith, by nlinarith⟩
  · rintro ⟨h | h, hx1, hx2⟩
    · refine ⟨⟨h.ge, ?_⟩, Or.inl h.le⟩
      nlinarith
    · refine ⟨⟨?_, h.le⟩, Or.inr h.ge⟩
      nlinarith

/-- **Equilibria of the heteroclinic-loop field.** The zeros of the vector field
$F(x, y) = \bigl(y + x^2 + \tfrac14 x(1 - y - 2x^2),\ -2x(1 + y)\bigr)$ on the Euclidean plane are
exactly the four points $(0, 0)$, $(1, -1)$, $(-1, -1)$ and $(2, -1)$.

Source: derived here. -/
theorem field_eq_zero_iff (p : Plane) :
    field p = 0 ↔ p = 0 ∨ p = !₂[1, -1] ∨ p = !₂[-1, -1] ∨ p = !₂[2, -1] := by
  have key : field p = 0 ↔ (p 0 = 0 ∧ p 1 = 0) ∨ (p 0 = 1 ∧ p 1 = -1) ∨
      (p 0 = -1 ∧ p 1 = -1) ∨ (p 0 = 2 ∧ p 1 = -1) := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    simp only [field_apply_zero, field_apply_one, PiLp.zero_apply]
    constructor
    · rintro ⟨h0, h1⟩
      rcases mul_eq_zero.1 h1 with h | h
      · have hx : p 0 = 0 := by linarith
        left
        refine ⟨hx, ?_⟩
        rw [hx] at h0
        linarith
      · have hy : p 1 = -1 := by linarith
        rw [hy] at h0
        have hf : (p 0 - 1) * ((p 0 + 1) * (2 - p 0)) = 0 := by linarith
        rcases mul_eq_zero.1 hf with h | h
        · exact Or.inr (Or.inl ⟨by linarith, hy⟩)
        · rcases mul_eq_zero.1 h with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hy⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hy⟩))
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy] <;> norm_num
  rw [key]
  simp only [PiLp.ext_iff, Fin.forall_fin_two, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- **Derivatives along a solution of the heteroclinic-loop field.** Let $F$ be the vector field
$F(x, y) = \bigl(y + x^2 + \tfrac14 x(1 - y - 2x^2),\ -2x(1 + y)\bigr)$ on the Euclidean plane, let
$s \subseteq \mathbb R$, and let $\gamma = (x, y)\colon \mathbb R \to \mathbb R^2$ have derivative
$F(\gamma(t))$ at $t$ within $s$. Then, at $t$ within $s$, the function $1 + y$ has derivative
$-2x(t)\,(1 + y(t))$, the function $1 - y - 2x^2$ has derivative
$x(t)\,(2 - x(t))\,(1 - y(t) - 2x(t)^2)$, and the function $H = x^2(1 + y) + y^2/2$ has derivative
$\tfrac12 x(t)^2\,(1 + y(t))\,(1 - y(t) - 2x(t)^2)$.

Source: derived here. -/
theorem hasDerivWithinAt_along {γ : ℝ → Plane} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (field (γ t)) s t) :
    HasDerivWithinAt (fun t => 1 + γ t 1) (-2 * γ t 0 * (1 + γ t 1)) s t ∧
      HasDerivWithinAt (fun t => 1 - γ t 1 - 2 * γ t 0 ^ 2)
        (γ t 0 * (2 - γ t 0) * (1 - γ t 1 - 2 * γ t 0 ^ 2)) s t ∧
      HasDerivWithinAt (fun t => γ t 0 ^ 2 * (1 + γ t 1) + γ t 1 ^ 2 / 2)
        (γ t 0 ^ 2 * (1 + γ t 1) * (1 - γ t 1 - 2 * γ t 0 ^ 2) / 2) s t := by
  have hx : HasDerivWithinAt (fun t => γ t 0) (field (γ t) 0) s t :=
    (PiLp.hasFDerivAt_apply 2 (γ t) 0).comp_hasDerivWithinAt t hγ
  have hy : HasDerivWithinAt (fun t => γ t 1) (field (γ t) 1) s t :=
    (PiLp.hasFDerivAt_apply 2 (γ t) 1).comp_hasDerivWithinAt t hγ
  simp only [field_apply_zero, field_apply_one] at hx hy
  refine ⟨?_, ?_, ?_⟩
  · convert hy.const_add 1 using 1
  · convert ((hy.const_sub 1).sub ((hx.fun_pow 2).const_mul 2)) using 1
    push_cast
    ring
  · convert ((hx.fun_pow 2).fun_mul (hy.const_add 1)).add ((hy.fun_pow 2).div_const 2) using 1
    push_cast
    ring

/-- **Solutions starting in the lens stay in it.** Let $F$ be the vector field
$F(x, y) = \bigl(y + x^2 + \tfrac14 x(1 - y - 2x^2),\ -2x(1 + y)\bigr)$ on the Euclidean plane. If
$\gamma\colon \mathbb R \to \mathbb R^2$ is a solution of $\gamma' = F(\gamma)$ on $[0, \infty)$ (a
one-sided derivative at $0$) with $\gamma(0)$ in the open lens
$D = \{(x, y) : -1 < y < 1 - 2x^2\}$, then $\gamma(t) \in D$ for every $t \ge 0$.

This is `MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul` specialized
to the two barriers $1 + y$ and $1 - y - 2x^2$ along $\gamma$. -/
theorem mapsTo_lens {γ : ℝ → Plane} (hγ : IsIntegralCurveOn γ (fun _ => field) (Ici 0))
    (h0 : γ 0 ∈ lens) : MapsTo γ (Ici 0) lens := by
  have hx : ContinuousOn (fun t => γ t 0) (Ici 0) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hγ.continuousOn
  intro t ht
  have hu := MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun t => 1 + γ t 1) (g := fun t => -2 * γ t 0) (continuousOn_const.mul hx)
    (fun t ht => by simpa [mul_assoc] using (hasDerivWithinAt_along (hγ t ht)).1)
    (by simp only; linarith [h0.1]) ht
  have hw := MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
    (d := fun t => 1 - γ t 1 - 2 * γ t 0 ^ 2) (g := fun t => γ t 0 * (2 - γ t 0))
    (hx.mul (continuousOn_const.sub hx)) (fun t ht => (hasDerivWithinAt_along (hγ t ht)).2.1)
    (by simp only; linarith [h0.2]) ht
  simp only at hu hw
  exact ⟨by linarith, by linarith⟩

/-- **The function H is nondecreasing along solutions in the lens.** Let $F$ be the vector field
$F(x, y) = \bigl(y + x^2 + \tfrac14 x(1 - y - 2x^2),\ -2x(1 + y)\bigr)$ on the Euclidean plane,
and let $\gamma = (x, y)\colon \mathbb R \to \mathbb R^2$ be a solution of $\gamma' = F(\gamma)$ on
$[0, \infty)$ (a one-sided derivative at $0$) with $\gamma(0)$ in the open lens
$D = \{(x, y) : -1 < y < 1 - 2x^2\}$. Then $t \mapsto H(\gamma(t))$ is nondecreasing on
$[0, \infty)$, where $H(x, y) = x^2(1 + y) + y^2/2$.

This is Mathlib's `monotoneOn_of_hasDerivWithinAt_nonneg` specialized to $H$ along a solution in
the lens. -/
theorem monotoneOn_of_mem_lens {γ : ℝ → Plane}
    (hγ : IsIntegralCurveOn γ (fun _ => field) (Ici 0)) (h0 : γ 0 ∈ lens) :
    MonotoneOn (fun t => γ t 0 ^ 2 * (1 + γ t 1) + γ t 1 ^ 2 / 2) (Ici 0) := by
  have hc : ContinuousOn γ (Ici 0) := hγ.continuousOn
  have hx : ContinuousOn (fun t => γ t 0) (Ici 0) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hc
  have hy : ContinuousOn (fun t => γ t 1) (Ici 0) :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hc
  have hmaps := mapsTo_lens hγ h0
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => γ t 0 ^ 2 * (1 + γ t 1) * (1 - γ t 1 - 2 * γ t 0 ^ 2) / 2) (convex_Ici 0)
    ((hx.pow 2).mul (continuousOn_const.add hy) |>.add ((hy.pow 2).div_const 2))
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht ⊢
    exact (hasDerivWithinAt_along (hγ t (Ioi_subset_Ici_self ht))).2.2.mono Ioi_subset_Ici_self
  · rw [interior_Ici] at ht
    obtain ⟨h1, h2⟩ := hmaps (Ioi_subset_Ici_self ht)
    have h1y : 0 < 1 + γ t 1 := by linarith
    have hwpos : 0 < 1 - γ t 1 - 2 * γ t 0 ^ 2 := by linarith
    positivity

end MathlibExt.Dynamics.HeteroclinicLoop
