/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A strip between two translates

Given mutually inverse small perturbations on a slab, we map the strip of heights
from −4 to 0 onto the tile cut out by two inverse-height inequalities in [−1, 5].
Two changes of height arrange exact translation formulas on collars of the ends.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set

variable {E : Type*}

/-- Translation by `s` in the real factor. -/
@[expose] def shift (s : ℝ) (x : E × ℝ) : E × ℝ := (x.1, x.2 + s)

@[simp] theorem shift_snd (s : ℝ) (x : E × ℝ) : (shift s x).2 = x.2 + s := rfl

variable [MetricSpace E]

private def changeHeight (f : ℝ → ℝ) (hc : Continuous f) (hm : StrictMono f)
    (hb : ∀ t, t ≤ f t ∧ f t ≤ t + 4) : (E × ℝ) ≃ₜ (E × ℝ) := by
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show y - 4 ≤ y by grind) hc.continuousOn
      (show y ∈ Icc (f (y - 4)) (f y) from ⟨by have := hb (y - 4); grind, (hb y).1⟩)
    exact ⟨x, hx⟩
  exact (Homeomorph.refl E).prodCongr (hm.orderIsoOfSurjective f hs).toHomeomorph

private def raise : (E × ℝ) ≃ₜ (E × ℝ) :=
  changeHeight (fun t => max t (min (5 * t + 12) (t + 4))) (by fun_prop)
    (fun _ _ h => max_lt_max h (min_lt_min (by linarith) (by linarith))) (by intro t; grind)

private def bend : (E × ℝ) ≃ₜ (E × ℝ) :=
  changeHeight (fun t => max t (min (5 * t + 22) (min (t + 4) ((t + 8) / 9)))) (by fun_prop)
    (fun _ _ h => max_lt_max h
      (min_lt_min (by linarith) (min_lt_min (by linarith) (by linarith)))) (by intro t; grind)

private lemma raise_snd (x : E × ℝ) :
    (raise x).2 = max x.2 (min (5 * x.2 + 12) (x.2 + 4)) := rfl

private lemma bend_snd (x : E × ℝ) :
    (bend x).2 = max x.2 (min (5 * x.2 + 22) (min (x.2 + 4) ((x.2 + 8) / 9))) := rfl

private lemma raise_low (x : E × ℝ) (h : x.2 ≤ -3) : raise x = x :=
  Prod.ext rfl (by rw [raise_snd]; grind)

private lemma raise_high (x : E × ℝ) (h : -2 ≤ x.2) : raise x = shift 4 x :=
  Prod.ext rfl (by rw [raise_snd, shift_snd]; grind)

private lemma bend_high (x : E × ℝ) (h : 1 ≤ x.2) : bend x = x :=
  Prod.ext rfl (by rw [bend_snd]; grind)

private lemma bend_low (x : E × ℝ) (h : |x.2 + 4| ≤ 1 / 10) : bend x = shift 4 x :=
  Prod.ext rfl (by rw [bend_snd, shift_snd]; grind)

private lemma raise_inv (x : E × ℝ) :
    x.2 - 4 ≤ (raise.symm x).2 ∧ (raise.symm x).2 ≤ x.2 ∧
    (-3 ≤ x.2 → -3 ≤ (raise.symm x).2) ∧ (x.2 ≤ 2 → (raise.symm x).2 ≤ -2) := by
  have h := raise_snd (raise.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  grind

private lemma bend_inv (x : E × ℝ) (hx : |x.2| ≤ 6) :
    |(bend.symm x).2| ≤ 6 ∧ (-4 ≤ (bend.symm x).2 ↔ 0 ≤ x.2) := by
  have h := bend_snd (bend.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  grind

/-- Two maps continuous on the slab of absolute height at most ten, each moving
points there by at most one tenth, with both composites the identity there. -/
structure Slab (E : Type*) [MetricSpace E] where
  f : E × ℝ → E × ℝ
  g : E × ℝ → E × ℝ
  cf : ContinuousOn f {x | |x.2| ≤ 10}
  cg : ContinuousOn g {x | |x.2| ≤ 10}
  df : ∀ x, |x.2| ≤ 10 → dist (f x) x ≤ 1 / 10
  dg : ∀ x, |x.2| ≤ 10 → dist (g x) x ≤ 1 / 10
  left : ∀ x, |x.2| ≤ 10 → g (f x) = x
  right : ∀ x, |x.2| ≤ 10 → f (g x) = x

namespace Slab

variable (p : Slab E)

theorem height_f (x : E × ℝ) (h : |x.2| ≤ 10) : |(p.f x).2 - x.2| ≤ 1 / 10 := by
  have := p.df x h
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at this
  exact this.2

theorem height_g (x : E × ℝ) (h : |x.2| ≤ 10) : |(p.g x).2 - x.2| ≤ 1 / 10 := by
  have := p.dg x h
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at this
  exact this.2

/-- Apply `f`, raise the height, apply `g`, bend the height, and apply `f` again. -/
def band (x : E × ℝ) := p.f (bend (p.g (raise (p.f x))))

/-- The reverse composition for the strip map. -/
def unband (y : E × ℝ) := p.g (raise.symm (p.f (bend.symm (p.g y))))

/-- The closed strip between heights −4 and 0. -/
@[expose] def strip (E : Type*) : Set (E × ℝ) := {x | -4 ≤ x.2 ∧ x.2 ≤ 0}

/-- Points of height in [−1, 5] where the height after `g` is nonnegative and
the height after first translating down four and then applying `g` is nonpositive. -/
@[expose] def tile : Set (E × ℝ) :=
  {y | (-1 ≤ y.2 ∧ y.2 ≤ 5) ∧ 0 ≤ (p.g y).2 ∧ (p.g (shift (-4) y)).2 ≤ 0}


theorem bottom (x : E × ℝ) (h : |x.2 + 4| ≤ 1 / 10) : p.band x = p.f (shift 4 x) := by
  have := p.height_f x (by grind)
  unfold band
  rw [raise_low _ (by grind), p.left x (by grind), bend_low x h]

theorem top (x : E × ℝ) (h : |x.2| ≤ 1 / 10) : p.band x = shift 4 (p.f x) := by
  have := p.height_f x (by grind)
  unfold band
  rw [raise_high _ (by grind)]
  have hs := shift_snd 4 (p.f x)
  have := p.height_g (shift 4 (p.f x)) (by grind)
  rw [bend_high _ (by grind), p.right _ (by grind)]

private lemma reverse_bounds (y : E × ℝ) (h : -1 ≤ y.2 ∧ y.2 ≤ 5) :
    |y.2| ≤ 10 ∧ |(bend.symm (p.g y)).2| ≤ 6 ∧
    |(raise.symm (p.f (bend.symm (p.g y)))).2| ≤ 10 := by
  have := p.height_g y (by grind)
  have hr := (bend_inv (p.g y) (by grind)).1
  have := p.height_f (bend.symm (p.g y)) (by grind)
  let v := p.f (bend.symm (p.g y))
  have := raise_inv v
  by_cases hv : v.2 ≤ -3
  · have e : raise.symm v = v := raise.symm_apply_eq.mpr (raise_low v hv).symm
    grind
  grind

theorem band_unband (y : E × ℝ) (h : -1 ≤ y.2 ∧ y.2 ≤ 5) : p.band (p.unband y) = y := by
  obtain ⟨hy, hr, hb⟩ := p.reverse_bounds y h
  unfold band unband
  rw [p.right _ hb, Homeomorph.apply_symm_apply, p.left _ (by grind),
    Homeomorph.apply_symm_apply, p.right _ hy]

theorem unband_mem_iff (y : E × ℝ) (h : -1 ≤ y.2 ∧ y.2 ≤ 5) :
    p.unband y ∈ strip E ↔ y ∈ p.tile := by
  let r := bend.symm (p.g y)
  let v := p.f r
  have hg := p.height_g y (by grind)
  have hr : |r.2| ≤ 6 ∧ (-4 ≤ r.2 ↔ 0 ≤ (p.g y).2) := bend_inv (p.g y) (by grind)
  have hv : |v.2 - r.2| ≤ 1 / 10 := p.height_f r (by grind)
  have hs := shift_snd (-4) y
  have ht := p.height_g (shift (-4) y) (by grind)
  have he : 1 ≤ r.2 → v = y := by
    intro h1
    have ha : r = p.g y := (bend_high r h1).symm.trans (bend.apply_symm_apply _)
    exact (congrArg p.f ha).trans (p.right y (by grind))
  have hq : 1 ≤ (p.g y).2 → r = p.g y := fun h1 =>
    bend.symm_apply_eq.mpr (bend_high _ h1).symm
  change (-4 ≤ (p.g (raise.symm v)).2 ∧ (p.g (raise.symm v)).2 ≤ 0) ↔
    (-1 ≤ y.2 ∧ y.2 ≤ 5) ∧ 0 ≤ (p.g y).2 ∧ (p.g (shift (-4) y)).2 ≤ 0
  by_cases low : v.2 ≤ -3
  · rw [raise.symm_apply_eq.mpr (raise_low v low).symm, show p.g v = r from p.left r (by grind)]
    grind
  by_cases high : 2 ≤ v.2
  · have e : raise.symm v = shift (-4) v := by
      apply raise.symm_apply_eq.mpr
      rw [raise_high _ (by rw [shift_snd]; grind)]
      exact Prod.ext rfl (by simp)
    rw [e, he (by grind)]
    grind
  have := raise_inv v
  have := p.height_g (raise.symm v) (by grind)
  grind

private lemma forward_bounds (x : E × ℝ) (h : x ∈ strip E) :
    |x.2| ≤ 10 ∧ |(raise (p.f x)).2| ≤ 5 ∧
    0 ≤ (bend (p.g (raise (p.f x)))).2 ∧ (bend (p.g (raise (p.f x)))).2 ≤ 42 / 10 := by
  obtain ⟨hl, hu⟩ := h
  have := p.height_f x (by grind)
  let u := raise (p.f x)
  have hu' : -41 / 10 ≤ u.2 ∧ u.2 ≤ 41 / 10 := by
    unfold u
    rw [raise_snd]
    grind
  have := p.height_g u (by grind)
  have h0 : -4 ≤ (p.g u).2 := by
    by_cases h' : (p.f x).2 ≤ -3
    · rw [show u = p.f x from raise_low _ h', p.left _ (by grind)]
      exact hl
    have : -3 ≤ u.2 := by unfold u; rw [raise_snd]; grind
    grind
  have := bend_snd (p.g u)
  grind

theorem unband_band (x : E × ℝ) (h : x ∈ strip E) : p.unband (p.band x) = x := by
  obtain ⟨hx, hu, hl, hh⟩ := p.forward_bounds x h
  unfold unband band
  rw [p.left _ (by grind), Homeomorph.symm_apply_apply, p.right _ (by grind),
    Homeomorph.symm_apply_apply, p.left _ hx]

theorem band_mem (x : E × ℝ) (h : x ∈ strip E) : p.band x ∈ p.tile := by
  obtain ⟨_, _, hl, hh⟩ := p.forward_bounds x h
  have := p.height_f (bend (p.g (raise (p.f x)))) (by grind)
  exact (p.unband_mem_iff _ (by unfold band; grind)).mp (by rw [p.unband_band x h]; exact h)


theorem continuousOn_band : ContinuousOn p.band (strip E) := by
  have hf : ContinuousOn p.f (strip E) := p.cf.mono (fun x hx => (p.forward_bounds x hx).1)
  have hg := p.cg.comp (raise.continuous.comp_continuousOn hf) (by
    intro x hx
    have := (p.forward_bounds x hx).2.1
    change |(raise (p.f x)).2| ≤ 10
    grind)
  exact p.cf.comp (bend.continuous.comp_continuousOn hg) (by
    intro x hx
    have := (p.forward_bounds x hx).2.2
    change |(bend (p.g (raise (p.f x)))).2| ≤ 10
    grind)

theorem continuousOn_unband : ContinuousOn p.unband p.tile := by
  have hg : ContinuousOn p.g p.tile := p.cg.mono (fun y hy => (p.reverse_bounds y hy.1).1)
  have hf := p.cf.comp (bend.symm.continuous.comp_continuousOn hg) (by
    intro y hy
    have := (p.reverse_bounds y hy.1).2.1
    change |(bend.symm (p.g y)).2| ≤ 10
    grind)
  exact p.cg.comp (raise.symm.continuous.comp_continuousOn hf)
    (fun y hy => (p.reverse_bounds y hy.1).2.2)

theorem dist_band (x : E × ℝ) (h : x ∈ strip E) : dist (p.band x) x ≤ 9 := by
  obtain ⟨hx, hu, hl, hh⟩ := p.forward_bounds x h
  have h₁ := p.df x hx
  have h₂ := p.dg (raise (p.f x)) (by grind)
  have h₃ := p.df (bend (p.g (raise (p.f x)))) (by grind)
  rw [Prod.dist_eq, max_le_iff] at h₁ h₂ h₃ ⊢
  constructor
  · have ha : dist (p.g (raise (p.f x))).1 (p.f x).1 ≤ 1 / 10 := h₂.1
    have hb : dist (p.band x).1 (p.g (raise (p.f x))).1 ≤ 1 / 10 := h₃.1
    linarith [dist_triangle (p.band x).1 (p.g (raise (p.f x))).1 (p.f x).1,
      dist_triangle (p.band x).1 (p.f x).1 x.1, h₁.1]
  · have := (p.band_mem x h).1
    obtain ⟨_, _⟩ := h
    rw [Real.dist_eq]
    grind

end Slab
end MathlibExt.Topology.Manifold.SphereSimplicity
