/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.Linarith

/-! # Centers of cancellation for symmetric interval integrals -/

public section

open MeasureTheory Set Function

namespace intervalIntegral

/-- **Vanishing of all symmetric integrals detects odd symmetry.** Let $f$ be a continuous
real function on the line and $c$ a real number. The integral of $f$ over $[c-r,c+r]$ vanishes
for every $r>0$ exactly when $f(2c-x)=-f(x)$ for every real $x$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.10(a), p. 206, asks to prove cancellation about zero for a continuous odd function.
The converse and the arbitrary center are derived here. -/
theorem forall_symmetric_integral_eq_zero_iff {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    (∀ r : ℝ, 0 < r → (∫ t in c - r..c + r, f t) = 0) ↔ ∀ x, f (2 * c - x) = -f x := by
  constructor
  · intro h
    have hall (r : ℝ) : (∫ t in c - r..c + r, f t) = 0 := by
      rcases lt_trichotomy 0 r with hr | rfl | hr
      · exact h r hr
      · simp
      · have he := h (-r) (neg_pos.mpr hr)
        simp only [sub_neg_eq_add, ← sub_eq_add_neg] at he
        rw [integral_symm, he, neg_zero]
    let F (x : ℝ) := ∫ t in c..x, f t
    have he : (fun r => F (c + r) - F (c - r)) = fun _ => (0 : ℝ) := by
      funext r
      exact (integral_interval_sub_left (hf.intervalIntegrable c (c + r))
        (hf.intervalIntegrable c (c - r))).trans (hall r)
    have hd (r : ℝ) : f (c + r) + f (c - r) = 0 := by
      have hp := (hf.integral_hasStrictDerivAt c (c + r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_add c)
      have hm := (hf.integral_hasStrictDerivAt c (c - r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_sub c)
      have hD : HasDerivAt (fun u => F (c + u) - F (c - u)) (f (c + r) + f (c - r)) r := by
        apply (hp.sub hm).congr_deriv
        simp
      rw [he] at hD
      exact hD.unique (hasDerivAt_const r 0)
    intro x
    have hh := hd (x - c)
    rw [show c + (x - c) = x by ring, show c - (x - c) = 2 * c - x by ring] at hh
    linarith
  · intro h r _
    have he := integral_comp_sub_left (a := c - r) (b := c + r) f (2 * c)
    simp_rw [h] at he
    rw [intervalIntegral.integral_neg, show 2 * c - (c + r) = c - r by ring,
      show 2 * c - (c - r) = c + r by ring] at he
    linarith

private def halfPeriods (f : ℝ → ℝ) : AddSubgroup ℝ where
  carrier := {h | Periodic f (2 * h)}
  zero_mem' := by simp [Periodic]
  add_mem' := by
    intro x y hx hy
    change Periodic f (2 * x) at hx
    change Periodic f (2 * y) at hy
    change Periodic f (2 * (x + y))
    simpa only [mul_add] using hx.add_period hy
  neg_mem' := by
    intro x hx
    change Periodic f (2 * x) at hx
    change Periodic f (2 * -x)
    simpa only [mul_neg] using hx.neg

private lemma center_iff_halfPeriod {f : ℝ → ℝ} {c : ℝ} (hc : ∀ x, f (2 * c - x) = -f x)
    (d : ℝ) : (∀ x, f (2 * d - x) = -f x) ↔ d - c ∈ halfPeriods f := by
  change _ ↔ Periodic f (2 * (d - c))
  constructor
  · intro hd x
    rw [show x + 2 * (d - c) = 2 * d - (2 * c - x) by ring, hd, hc, neg_neg]
  · intro h x
    rw [show 2 * d - x = (2 * c - x) + 2 * (d - c) by ring, h, hc]

/-- **All cancellation centers of a nonzero continuous function.** Let $f:\mathbb R\to\mathbb R$
be continuous and not identically zero. Suppose every positive-radius symmetric interval about
$c$ has integral zero. There is a spacing $h\ge0$ such that a real number $d$ has the same
property exactly when $d=c+kh$ for some integer $k$. Spacing zero means $c$ is the only center.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.10(a), p. 206, asks for the integral of a continuous odd function on an interval
symmetric about zero. The classification of all centers is derived here. -/
theorem symmetric_integral_centers_eq_lattice {f : ℝ → ℝ} (hf : Continuous f) (hne : f ≠ 0)
    {c : ℝ} (hc : ∀ r : ℝ, 0 < r → (∫ t in c - r..c + r, f t) = 0) :
    ∃ h : ℝ, 0 ≤ h ∧ ∀ d : ℝ, (∀ r : ℝ, 0 < r → (∫ t in d - r..d + r, f t) = 0) ↔
      ∃ k : ℤ, d = c + k * h := by
  have ho := (forall_symmetric_integral_eq_zero_iff hf c).mp hc
  have zeros (t : ℝ) (ht : t ∈ halfPeriods f) : f (c + t) = 0 := by
    have hh := (center_iff_halfPeriod ho (c + t)).mpr (by simpa using ht) (c + t)
    rw [show 2 * (c + t) - (c + t) = c + t by ring] at hh
    linarith
  have hnd : ¬ Dense (halfPeriods f : Set ℝ) := by
    intro h
    have he : (fun x => f (c + x)) = fun _ => 0 := Continuous.ext_on h
      (hf.comp (continuous_const.add continuous_id)) continuous_const (fun x hx => zeros x hx)
    apply hne
    funext x
    simpa using congrFun he (x - c)
  obtain ⟨g, hg⟩ := (halfPeriods f).isAddCyclic_iff_exists_zmultiples_eq.mp
    ((halfPeriods f).dense_or_isCyclic.resolve_left hnd)
  have hgen : AddSubgroup.zmultiples |g| = halfPeriods f := by
    rcases le_or_gt 0 g with hp | hn
    · simpa only [abs_of_nonneg hp] using hg
    · simpa only [abs_of_neg hn, AddSubgroup.zmultiples_neg] using hg
  refine ⟨|g|, abs_nonneg _, fun d => ?_⟩
  rw [forall_symmetric_integral_eq_zero_iff hf d, center_iff_halfPeriod ho, ← hgen,
    AddSubgroup.mem_zmultiples_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [zsmul_eq_mul] at hk; linarith
  · rw [zsmul_eq_mul]; linarith

end intervalIntegral
