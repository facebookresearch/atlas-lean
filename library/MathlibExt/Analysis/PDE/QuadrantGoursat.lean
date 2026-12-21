/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Data.Fin.VecNotation
import MathlibExt.Analysis.ODE.SteadyCableTransfer
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# The Goursat problem on a quadrant

The values on two characteristic axes determine a solution of the homogeneous mixed
partial equation precisely when the two traces agree at the corner.
-/

open Set
open MathlibExt.Probability.FokkerPlanck (pderiv)
open MathlibExt.Biology.Biophysics.MembraneCable (eq_of_hasDerivWithinAt_zero)

namespace MathlibExt.Analysis.Goursat

private lemma horizontal {W : (Fin 2 → ℝ) → ℝ} {x y : ℝ}
    (h : ContDiffAt ℝ 2 W ![x, y]) :
    HasDerivAt (fun t => W ![t, y]) (pderiv 0 W ![x, y]) x := by
  have hd : HasDerivAt (fun t : ℝ => ![t, y]) (Pi.single 0 1) x := by
    rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp [hasDerivAt_id', hasDerivAt_const]
  exact (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x hd

private lemma verticalPartial {W : (Fin 2 → ℝ) → ℝ} {x y : ℝ}
    (h : ContDiffAt ℝ 2 W ![x, y]) :
    HasDerivAt (fun t => pderiv 0 W ![x, t]) (pderiv 1 (pderiv 0 W) ![x, y]) y := by
  have hd : HasDerivAt (fun t : ℝ => ![x, t]) (Pi.single 1 1) y := by
    rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp [hasDerivAt_id', hasDerivAt_const]
  have hp : ContDiffAt ℝ 1 (pderiv 0 W) ![x, y] :=
    (h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  exact hp.differentiableAt_one.hasFDerivAt.comp_hasDerivAt y hd

private lemma constantOnPositive {f : ℝ → ℝ} (hf : ∀ t, 0 < t → HasDerivAt f 0 t)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  have h := eq_of_hasDerivWithinAt_zero (f := f) (a := min x y) (b := max x y)
    (fun t ht => (hf t ((lt_min hx hy).trans_le ht.1)).hasDerivWithinAt)
  exact (h x ⟨min_le_left _ _, le_max_left _ _⟩).trans
    (h y ⟨min_le_right _ _, le_max_right _ _⟩).symm

private lemma extendToCorner {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (h : ∀ t, 0 < t → f t = g t) : EqOn f g (Ici 0) := by
  have he : EqOn f g (Ioi 0) := fun t ht => h t ht
  exact he.of_subset_closure hf hg Ioi_subset_Ici_self (by rw [closure_Ioi])

private lemma eqAtZero {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (h : ∀ s t, 0 < s → 0 < t → f s = f t) {x : ℝ} (hx : 0 ≤ x) : f x = f 0 := by
  have he := extendToCorner hc (continuousOn_const (c := f 1)) (fun s hs => h s 1 hs one_pos)
  exact (he hx).trans (he (show (0 : ℝ) ∈ Ici 0 from le_rfl)).symm

/-- **Compatible edge traces for the quadrant Goursat problem.** Let $g,h$ be real functions
continuous on $[0,\infty)$ and twice continuously differentiable on $(0,\infty)$. A real
solution $W$ is continuous on the closed quadrant, is $C^2$ with $W_{\xi\eta}=0$ in its
interior, and satisfies $W(\xi,0)=g(\xi)$ and $W(0,\eta)=h(\eta)$ on the positive axes.
Every solution requires $g(0)=h(0)$ and equals $g(\xi)+h(\eta)-g(0)$ throughout the closed
quadrant. Conversely, if the corner values agree, this formula gives a solution.

Source: [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
snapshot of 7 June 2021 (PDF © 2026), §2.4.2, Example 2.4.1 and (2.4.3)–(2.4.4), p. 54
(not read; unverified)][ivrii2021pde]. -/
public theorem quadrant_goursat (g h : ℝ → ℝ)
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hg₂ : ContDiffOn ℝ 2 g (Ioi 0)) (hh₂ : ContDiffOn ℝ 2 h (Ioi 0)) :
    let Q := {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1}
    let C := {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1}
    let Solves := fun W : (Fin 2 → ℝ) → ℝ =>
      ContinuousOn W C ∧ ContDiffOn ℝ 2 W Q ∧
      (∀ p ∈ Q, pderiv 1 (pderiv 0 W) p = 0) ∧
      (∀ x : ℝ, 0 < x → W ![x, 0] = g x) ∧ (∀ y : ℝ, 0 < y → W ![0, y] = h y)
    let F := fun p : Fin 2 → ℝ => g (p 0) + h (p 1) - g 0
    (∀ W, Solves W → g 0 = h 0 ∧ EqOn W F C) ∧ (g 0 = h 0 → Solves F) := by
  intro Q C Solves F
  have hQ : IsOpen Q := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
  have pair (p : Fin 2 → ℝ) : ![p 0, p 1] = p := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro W ⟨hc, hd, hm, hx, hy⟩
    have row (y : ℝ) (hy : 0 ≤ y) : ContinuousOn (fun x => W ![x, y]) (Ici 0) := by
      have hrow : Continuous (fun x : ℝ => ![x, y]) := by
        apply continuous_pi
        rw [Fin.forall_fin_two]
        exact ⟨continuous_id, continuous_const⟩
      exact hc.comp hrow.continuousOn (fun _ ht => ⟨ht, hy⟩)
    have col (x : ℝ) (hx : 0 ≤ x) : ContinuousOn (fun y => W ![x, y]) (Ici 0) := by
      have hcol : Continuous (fun y : ℝ => ![x, y]) := by
        apply continuous_pi
        rw [Fin.forall_fin_two]
        exact ⟨continuous_const, continuous_id⟩
      exact hc.comp hcol.continuousOn (fun _ ht => ⟨hx, ht⟩)
    have edge := extendToCorner (row 0 le_rfl) hg hx
    have h₀ : (0 : ℝ) ∈ Ici 0 := le_rfl
    have compat := (edge h₀).symm.trans (extendToCorner (col 0 le_rfl) hh hy h₀)
    refine ⟨compat, ?_⟩
    have smooth (x y : ℝ) (a : 0 < x) (b : 0 < y) : ContDiffAt ℝ 2 W ![x, y] :=
      hd.contDiffAt (hQ.mem_nhds ⟨a, b⟩)
    -- The horizontal partial is constant on each open vertical ray.
    have hp (x : ℝ) (a : 0 < x) (y z : ℝ) (b : 0 < y) (c : 0 < z) :
        pderiv 0 W ![x, y] = pderiv 0 W ![x, z] := by
      apply constantOnPositive (f := fun t => pderiv 0 W ![x, t]) _ b c
      intro t ht
      rw [← hm ![x, t] ⟨a, ht⟩]
      exact verticalPartial (smooth x t a ht)
    -- Differences between rows are therefore constant, even at the left edge.
    have diff (x y z : ℝ) (a : 0 ≤ x) (b : 0 < y) (c : 0 < z) :
        W ![x, y] - W ![x, z] = h y - h z := by
      rw [← hy y b, ← hy z c]
      apply eqAtZero ((row y b.le).sub (row z c.le)) _ a
      intro s r hs hr
      apply constantOnPositive (f := fun t => W ![t, y] - W ![t, z]) _ hs hr
      intro t ht
      have d := (horizontal (smooth t y ht b)).sub (horizontal (smooth t z ht c))
      rwa [hp t ht y z b c, sub_self] at d
    intro p hpC
    obtain ⟨a, b⟩ := hpC
    have limit : W ![p 0, p 1] - h (p 1) = W ![p 0, 0] - h 0 := by
      apply eqAtZero ((col (p 0) a).sub hh) _ b
      intro y z hy hz
      change W ![p 0, y] - h y = W ![p 0, z] - h z
      linarith only [diff (p 0) y z a hy hz]
    have bottom : W ![p 0, 0] = g (p 0) := edge a
    rw [pair p, bottom, ← compat] at limit
    change W p = g (p 0) + h (p 1) - g 0
    linarith only [limit]
  · intro compat
    have hd : ContDiffOn ℝ 2 F Q :=
      ((hg₂.comp (contDiffOn_apply ℝ (fun _ : Fin 2 => ℝ) 0 Q) (fun _ hp => hp.1)).add
        (hh₂.comp (contDiffOn_apply ℝ (fun _ : Fin 2 => ℝ) 1 Q) (fun _ hp => hp.2))).sub
          contDiffOn_const
    refine ⟨?_, hd, ?_, ?_, ?_⟩
    · exact ((hg.comp (continuous_apply 0).continuousOn (s := C) (fun _ hp => hp.1)).add
        (hh.comp (continuous_apply 1).continuousOn (s := C) (fun _ hp => hp.2))).sub
          continuousOn_const
    · intro p hp
      rw [← pair p]
      have smooth (y : ℝ) (b : 0 < y) : ContDiffAt ℝ 2 F ![p 0, y] :=
        hd.contDiffAt (hQ.mem_nhds ⟨hp.1, b⟩)
      apply (verticalPartial (smooth (p 1) hp.2)).unique
      apply (hasDerivAt_const (p 1) (deriv g (p 0))).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp.2] with y hy
      have dg := (hg₂.contDiffAt (Ioi_mem_nhds hp.1)).differentiableAt (by decide)
      exact (horizontal (smooth y hy)).unique ((dg.hasDerivAt.add_const (h y)).sub_const (g 0))
    · intro x _
      change g x + h 0 - g 0 = g x
      rw [compat, add_sub_cancel_right]
    · intro y _
      change g 0 + h y - g 0 = h y
      rw [add_comm, add_sub_cancel_right]

end MathlibExt.Analysis.Goursat
