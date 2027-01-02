/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Transport with a multiplicative source: two spatial labels

The real solutions of class `C¹` on `ℝ³` of the transport equation
`u_t + 2t u_x + x u_y = 12xtu` are exactly the functions
`u(x, y, t) = exp(6xt² - 3t⁴) F(x - t², y - xt + 2t³/3)` with `F` of class `C¹` on `ℝ²`, and then
`F(x, y) = u(x, y, 0)`.

## Main results

* `MathlibExt.Analysis.PDE.TransportTwoLabels.transport_solutions`: the characterization.

## Implementation notes

The partial derivatives are the values of the Fréchet derivative at the coordinate vectors, so the
left side of the equation is the derivative of `u` along `(2t, x, 1)`. Along the characteristic
`s ↦ (c + s², d + cs + s³/3, s)` through `(c, d, 0)`, which has that velocity, the product of `u`
with `exp(-(6cs² + 3s⁴))` has zero derivative, so it is constant; this gives the formula with
`F = u(·, ·, 0)`. Conversely, the formula is constant in `F`'s arguments along the characteristic
through each point, and differentiating the exponential factor gives the equation.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.TransportTwoLabels

open Set

/-- **Transport with a multiplicative source: two spatial labels.** Consider the equation

$$u_t + 2t\,u_x + x\,u_y = 12xt\,u$$

for a real function $u$ of class $C^1$ on $\mathbb{R}^3$, with points written $(x, y, t)$ and
partial derivatives $u_x, u_y, u_t$ the values of the Fréchet derivative of $u$ at the coordinate
vectors $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$. For a function $F$ on $\mathbb{R}^2$ put

$$u_F(x, y, t) = \exp(6xt^2 - 3t^4)\, F\!\left(x - t^2,\ y - xt + \tfrac23 t^3\right).$$

Then the solutions are exactly these functions: for every $F$ of class $C^1$ on $\mathbb{R}^2$,
the function $u_F$ is of class $C^1$ and solves the equation, and every solution $u$ of class
$C^1$ equals $u_F$ for some $F$ of class $C^1$. In particular, if $u = u_F$, then
$F(x, y) = u(x, y, 0)$ for all $x, y$.

Source: [V. Ivrii, *Partial Differential Equations* (§2.2.1, Example 2.2.2, p. 41)
(not read; unverified)][ivrii2021pde]. -/
theorem transport_solutions :
    let IsSolution : (ℝ × ℝ × ℝ → ℝ) → Prop := fun u => ∀ x y t : ℝ,
      fderiv ℝ u (x, y, t) (0, 0, 1) + 2 * t * fderiv ℝ u (x, y, t) (1, 0, 0) +
        x * fderiv ℝ u (x, y, t) (0, 1, 0) = 12 * x * t * u (x, y, t)
    let uF : (ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ → ℝ := fun F p =>
      Real.exp (6 * p.1 * p.2.2 ^ 2 - 3 * p.2.2 ^ 4) *
        F (p.1 - p.2.2 ^ 2, p.2.1 - p.1 * p.2.2 + 2 / 3 * p.2.2 ^ 3)
    (∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F → ContDiff ℝ 1 (uF F) ∧ IsSolution (uF F)) ∧
      (∀ u : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ 1 u → IsSolution u →
        ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ u = uF F) ∧
      ∀ (F : ℝ × ℝ → ℝ) (u : ℝ × ℝ × ℝ → ℝ), u = uF F → ∀ x y : ℝ, F (x, y) = u (x, y, 0) := by
  intro IsSolution uF
  -- the derivative along `(a, b, 1)` in terms of the three coordinate directions
  have apply_transport : ∀ (L : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ),
      L (a, b, 1) = L (0, 0, 1) + a * L (1, 0, 0) + b * L (0, 1, 0) := fun L a b => by
    rw [show ((a, b, 1) : ℝ × ℝ × ℝ) = (0, 0, 1) + a • (1, 0, 0) + b • (0, 1, 0) by ext <;> simp,
      map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨fun F hF => ?_, fun u hu hsol => ?_, fun F u hu x y => ?_⟩
  · -- the formula gives `C¹` solutions
    have hC : ContDiff ℝ 1 (uF F) := by
      have hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ =>
          (p.1 - p.2.2 ^ 2, p.2.1 - p.1 * p.2.2 + 2 / 3 * p.2.2 ^ 3)) := by fun_prop
      have hE : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ =>
          Real.exp (6 * p.1 * p.2.2 ^ 2 - 3 * p.2.2 ^ 4)) := by fun_prop
      exact hE.mul (hF.comp hΦ)
    refine ⟨hC, fun x y t => ?_⟩
    rw [← apply_transport]
    -- the characteristic through `(x, y, t)`
    have hγ : HasDerivAt (fun s : ℝ =>
        ((x + 2 * t * s + s * s, y + x * s + t * (s * s) + s * s * s / 3, t + s) : ℝ × ℝ × ℝ))
        (2 * t, x, 1) 0 := by
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
      · exact ((((hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 * t)).const_add x).add
          ((hasDerivAt_id' (x := (0 : ℝ))).mul (hasDerivAt_id' (x := (0 : ℝ))))).congr_deriv
          (by ring)
      · exact (((((hasDerivAt_id' (x := (0 : ℝ))).const_mul x).const_add y).add
          (((hasDerivAt_id' (x := (0 : ℝ))).mul (hasDerivAt_id' (x := (0 : ℝ)))).const_mul t)).add
          ((((hasDerivAt_id' (x := (0 : ℝ))).mul (hasDerivAt_id' (x := (0 : ℝ)))).mul
            (hasDerivAt_id' (x := (0 : ℝ)))).div_const 3)).congr_deriv
          (by simp only [Pi.mul_apply]; ring)
      · exact ((hasDerivAt_id' (x := (0 : ℝ))).const_add t).congr_deriv (by ring)
    have h1 := ((hC.differentiable (by norm_num)) (x, y, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
      (by simp)
    -- along it, the arguments of `F` are constant
    have hfun : (uF F ∘ fun s : ℝ =>
        ((x + 2 * t * s + s * s, y + x * s + t * (s * s) + s * s * s / 3, t + s) : ℝ × ℝ × ℝ)) =
        fun s => Real.exp (6 * (x + 2 * t * s + s * s) * (t + s) ^ 2 - 3 * (t + s) ^ 4) *
          F (x - t ^ 2, y - x * t + 2 / 3 * t ^ 3) := by
      funext s
      change Real.exp (6 * (x + 2 * t * s + s * s) * (t + s) ^ 2 - 3 * (t + s) ^ 4) *
          F ((x + 2 * t * s + s * s) - (t + s) ^ 2,
            (y + x * s + t * (s * s) + s * s * s / 3) - (x + 2 * t * s + s * s) * (t + s) +
              2 / 3 * (t + s) ^ 3) = _
      congr 2
      exact Prod.ext (by ring) (by ring)
    have hh : HasDerivAt (fun s : ℝ => 6 * (x + 2 * t * s + s * s) * (t + s) ^ 2 - 3 * (t + s) ^ 4)
        (12 * x * t) 0 := by
      have hts : HasDerivAt (fun s : ℝ => t + s) 1 0 :=
        ((hasDerivAt_id' (x := (0 : ℝ))).const_add t).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s : ℝ => x + 2 * t * s + s * s) (2 * t) 0 :=
        ((((hasDerivAt_id' (x := (0 : ℝ))).const_mul (2 * t)).const_add x).add
          ((hasDerivAt_id' (x := (0 : ℝ))).mul (hasDerivAt_id' (x := (0 : ℝ))))).congr_deriv
          (by ring)
      refine (((hlin.const_mul 6).mul (hts.pow 2)).sub ((hts.pow 4).const_mul 3)).congr_deriv ?_
      simp only [show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl, pow_one,
        Nat.cast_ofNat, Pi.pow_apply]
      ring
    have h2 := (hh.exp.mul_const (F (x - t ^ 2, y - x * t + 2 / 3 * t ^ 3)))
    rw [← hfun] at h2
    rw [h1.unique h2]
    change _ = 12 * x * t * (Real.exp (6 * x * t ^ 2 - 3 * t ^ 4) *
      F (x - t ^ 2, y - x * t + 2 / 3 * t ^ 3))
    have h0 : 6 * (x + 2 * t * 0 + 0 * 0) * (t + 0) ^ 2 - 3 * (t + 0) ^ 4 =
        6 * x * t ^ 2 - 3 * t ^ 4 := by ring
    rw [h0]
    ring
  · -- every `C¹` solution is given by the formula with `F = u(·, ·, 0)`
    refine ⟨fun q => u (q.1, q.2, 0), hu.comp (by fun_prop), ?_⟩
    funext p
    obtain ⟨x, y, t⟩ := p
    change u (x, y, t) = Real.exp (6 * x * t ^ 2 - 3 * t ^ 4) *
      u (x - t ^ 2, y - x * t + 2 / 3 * t ^ 3, 0)
    set c := x - t ^ 2 with hc
    set d := y - x * t + 2 / 3 * t ^ 3 with hd
    have hdiff := hu.differentiable (by norm_num)
    -- the characteristic through `(c, d, 0)` and the integrating factor
    have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ =>
        ((c + s * s, d + c * s + s * s * s / 3, s) : ℝ × ℝ × ℝ)) (2 * s, c + s * s, 1) s := by
      intro s
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
      · exact (((hasDerivAt_id' (x := s)).mul (hasDerivAt_id' (x := s))).const_add c).congr_deriv
          (by ring)
      · exact ((((hasDerivAt_id' (x := s)).const_mul c).const_add d).add
          ((((hasDerivAt_id' (x := s)).mul (hasDerivAt_id' (x := s))).mul
            (hasDerivAt_id' (x := s))).div_const 3)).congr_deriv (by simp only [Pi.mul_apply]; ring)
      · exact hasDerivAt_id' (x := s)
    have hk : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(6 * c * (s * s) + 3 * ((s * s) * (s * s))))
        (-(12 * c * s + 12 * (s * s * s))) s := by
      intro s
      exact (((((hasDerivAt_id' (x := s)).mul (hasDerivAt_id' (x := s))).const_mul (6 * c)).add
        ((((hasDerivAt_id' (x := s)).mul (hasDerivAt_id' (x := s))).mul
          ((hasDerivAt_id' (x := s)).mul (hasDerivAt_id' (x := s)))).const_mul 3)).neg).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ =>
        u (c + s * s, d + c * s + s * s * s / 3, s) *
          Real.exp (-(6 * c * (s * s) + 3 * ((s * s) * (s * s))))) 0 s := by
      intro s
      have hus := (hdiff _).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have heq := hsol (c + s * s) (d + c * s + s * s * s / 3) s
      rw [← apply_transport] at heq
      refine (hus.mul (hk s).exp).congr_deriv ?_
      simp only [Function.comp_apply]
      rw [show (2 * s, c + s * s, (1 : ℝ)) = (2 * s, c + s * s, 1) from rfl, heq]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simp only [mul_zero, add_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hconst
    have hpt : ((c + t * t, d + c * t + t * t * t / 3, t) : ℝ × ℝ × ℝ) = (x, y, t) :=
      Prod.ext (show c + t * t = x by rw [hc]; ring)
        (Prod.ext (show d + c * t + t * t * t / 3 = y by rw [hc, hd]; ring) rfl)
    rw [hpt] at hconst
    have hE : Real.exp (6 * x * t ^ 2 - 3 * t ^ 4) *
        Real.exp (-(6 * c * (t * t) + 3 * ((t * t) * (t * t)))) = 1 := by
      rw [← Real.exp_add, hc]
      convert Real.exp_zero using 2
      ring
    rw [← hconst]
    linear_combination (-u (x, y, t)) * hE
  · -- `F` is the trace of `u` at `t = 0`
    subst hu
    simp [uF]

end MathlibExt.Analysis.PDE.TransportTwoLabels
