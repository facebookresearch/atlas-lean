/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Between consecutive critical points

A nonvanishing derivative cannot change sign on an interval, even when it is not continuous.
For a polynomial, the gap between consecutive critical points therefore contains at most one
root. The endpoint values determine whether such a root exists.
-/

public section

open Set

namespace Real

/-- **A nonvanishing derivative positive at one point is positive throughout an interval.**
Suppose the derivative of $f$ is nonzero at every point of $(a,b)$, and $f'(c)>0$ for some
$c\in(a,b)$. Then $f'(x)>0$ at every $x\in(a,b)$. Differentiability on $(a,b)$ is not assumed
separately: a nonzero `deriv` forces it.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.7, p. 169, which assumes $f$ differentiable on $(a,b)$; that exercise is the
special case of this statement. -/
theorem deriv_pos_on_Ioo_of_nonvanishing {a b : ℝ} {f : ℝ → ℝ}
    (hn : ∀ x ∈ Ioo a b, deriv f x ≠ 0)
    (hp : ∃ c ∈ Ioo a b, 0 < deriv f c) : ∀ x ∈ Ioo a b, 0 < deriv f x := by
  obtain ⟨c, hc, hpos⟩ := hp
  exact (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun x hx ↦ (differentiableAt_of_deriv_ne_zero (hn x hx)).hasDerivAt.hasDerivWithinAt)
      hn).resolve_left (fun hneg ↦ (hneg c hc).not_gt hpos)

/-- **A nonvanishing interior derivative forces strict monotonicity up to the endpoints.**
Let $f$ be continuous on $[a,b]$ and have nonzero derivative throughout $(a,b)$ (which forces
differentiability there). On $[a,b]$ it is either strictly increasing or strictly decreasing.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.7, p. 169, which assumes $f$ differentiable on $(a,b)$ and is the special case of
this statement; strict monotonicity on the closed interval is derived here. -/
theorem strictMonoOn_or_strictAntiOn_Icc_of_deriv_nonvanishing {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hn : ∀ x ∈ Ioo a b, deriv f x ≠ 0) : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
    (fun x hx ↦ (differentiableAt_of_deriv_ne_zero (hn x hx)).hasDerivAt.hasDerivWithinAt)
      hn with hneg | hpos
  · right; exact strictAntiOn_of_deriv_neg (convex_Icc a b) hc (by rwa [interior_Icc])
  · left; exact strictMonoOn_of_deriv_pos (convex_Icc a b) hc (by rwa [interior_Icc])

end Real

namespace Polynomial

variable {p : ℝ[X]} {a b : {x : ℝ // p.derivative.IsRoot x}}

private theorem critical_gap_mono (hab : a ⩿ b) :
    StrictMonoOn p.eval (Icc (a : ℝ) b) ∨ StrictAntiOn p.eval (Icc (a : ℝ) b) := by
  apply Real.strictMonoOn_or_strictAntiOn_Icc_of_deriv_nonvanishing p.continuousOn
  intro x hx hzero
  rw [p.deriv] at hzero
  exact hab.2 (c := ⟨x, hzero⟩) hx.1 hx.2

/-- **At most one real polynomial root lies between consecutive derivative roots.**
Let $a\le b$ be real roots of $p'$ with no root of $p'$ strictly between them. Then the open
interval $(a,b)$ contains at most one distinct real root of $p$ (none when $a=b$).

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.11, p. 170, for consecutive roots $a<b$, which is the special case `a ⋖ b`
(pass `hab.wcovBy`). -/
theorem subsingleton_roots_between_consecutive_critical_points (hab : a ⩿ b) :
    {x : ℝ | x ∈ Ioo (a : ℝ) b ∧ p.IsRoot x}.Subsingleton := by
  have hi : InjOn p.eval (Icc (a : ℝ) b) := (critical_gap_mono hab).elim
    StrictMonoOn.injOn StrictAntiOn.injOn
  rintro x ⟨hx, hpx⟩ y ⟨hy, hpy⟩
  exact hi (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (hpx.trans hpy.symm)

/-- **Endpoint signs decide whether a gap between critical points contains a root.**
Let $a\le b$ be real roots of the derivative of a real polynomial $p$ with no root of $p'$
strictly between them. There is exactly one real root of $p$ in $(a,b)$ if and only if
$p(a)p(b)<0$; when $a=b$ both sides are false.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.11, p. 170, asks for at most one root between consecutive roots $a<b$ (the special
case `a ⋖ b`, via `hab.wcovBy`); the sign criterion for existence is derived here. -/
theorem existsUnique_root_between_critical_points_iff (hab : a ⩿ b) :
    (∃! x : ℝ, x ∈ Ioo (a : ℝ) b ∧ p.IsRoot x) ↔ p.eval (a : ℝ) * p.eval (b : ℝ) < 0 := by
  have hle : (a : ℝ) ≤ b := hab.1
  constructor
  · rintro ⟨x, ⟨hx, hpx⟩, _⟩
    have hmem := Ioo_subset_Icc_self hx
    change p.eval x = 0 at hpx
    rcases critical_gap_mono hab with hm | hm
    · exact mul_neg_of_neg_of_pos (hpx ▸ hm (left_mem_Icc.mpr hle) hmem hx.1)
        (hpx ▸ hm hmem (right_mem_Icc.mpr hle) hx.2)
    · exact mul_neg_of_pos_of_neg (hpx ▸ hm (left_mem_Icc.mpr hle) hmem hx.1)
        (hpx ▸ hm hmem (right_mem_Icc.mpr hle) hx.2)
  · intro hs
    have hzero : 0 ∈ p.eval '' Ioo (a : ℝ) b := by
      rcases mul_neg_iff.mp hs with h | h
      · exact intermediate_value_Ioo' hle p.continuousOn ⟨h.2, h.1⟩
      · exact intermediate_value_Ioo hle p.continuousOn ⟨h.1, h.2⟩
    obtain ⟨x, hx, he⟩ := hzero
    exact ⟨x, ⟨hx, he⟩, fun y hy => subsingleton_roots_between_consecutive_critical_points hab
      hy ⟨hx, he⟩⟩

end Polynomial
