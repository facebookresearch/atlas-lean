/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ChainMinimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Momentum along a minimizing chain

Vary a single interior vertex. The two adjacent edges give the change
of momentum in one time step. The derivative of the metric is evaluated
at the initial vertex of the second edge.
-/

namespace MathlibExt.Geometry.TorusCollapse.SmoothMetric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (G : SmoothMetric V)

/-- Half the derivative of the squared metric length with respect to
position, keeping the vector fixed. -/
@[expose] public noncomputable def force (x v : V) : V →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((fderiv ℝ G.g x).flip v).flip v

/-- The displacement on step `i` multiplied by the step count `n`. -/
@[expose] public noncomputable def velocity (X : ℕ → V) (n i : ℕ) :=
  (n : ℝ) • (X (i + 1) - X i)

/-- The covector obtained from the discrete velocity using the metric
at the start of the step. -/
@[expose] public noncomputable def momentum (X : ℕ → V) (n i : ℕ) :=
  G.g (X i) (velocity X n i)

variable {G} {X : ℕ → V} {n i : ℕ} {x y : V}

private theorem Minimizes.two_steps (h : G.Minimizes X n x y) (hi : i + 1 < n) (w : V) :
    G.sq (X i) (X (i + 1) - X i) + G.sq (X (i + 1)) (X (i + 2) - X (i + 1)) ≤
    G.sq (X i) (w - X i) + G.sq w (X (i + 2) - w) := by
  let Y : ℕ → V := fun j => if j = i + 1 then w else X j
  have hh := h.least Y (by simp [Y, h.start]) (by simp [Y, hi.ne', h.finish])
  let S := ((Finset.range n).erase i).erase (i + 1)
  let a := fun (Z : ℕ → V) (k : ℕ) => G.sq (Z k) (Z (k + 1) - Z k)
  have he (Z : ℕ → V) : G.action Z n = ∑ k ∈ S, a Z k + (a Z i + a Z (i + 1)) := by
    have hi' : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hj : i+1 ∈ (Finset.range n).erase i :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hi⟩
    rw [add_comm (a Z i), ← add_assoc, Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ hi']
    rfl
  have he' : ∑ k ∈ S, a X k = ∑ k ∈ S, a Y k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h'⟩ := Finset.mem_erase.mp hk
    have h₂ := (Finset.mem_erase.mp h').1
    simp [a, Y, h₁, h₂]
  rw [he, he, he', add_le_add_iff_left] at hh
  simpa [a, Y] using hh

private theorem stationary (G : SmoothMetric V) (a b c u : V)
    (h : ∀ w, G.sq a (b - a) + G.sq b (c - b) ≤ G.sq a (w - a) + G.sq w (c - w)) :
    G.g b (c - b) u - G.g a (b - a) u = G.force b (c - b) u := by
  let W := fun t : ℝ => b + t • u
  have hw : HasDerivAt W u 0 := by
    simpa [W] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add b
  have hd := ((G.smooth.differentiable (by simp) b).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hw (show b = W 0 by simp [W]))
  have hu := hw.sub_const a
  have hv := hw.const_sub c
  have hf := (((hasDerivAt_const (0 : ℝ) (G.g a)).clm_apply hu).clm_apply hu).add
    ((hd.clm_apply hv).clm_apply hv)
  have hm : IsLocalMin (fun t => G.sq a (W t-a) + G.sq (W t) (c-W t)) 0 := by
    exact Filter.Eventually.of_forall fun t => by simpa [W] using h (W t)
  have he := hm.hasDerivAt_eq_zero hf
  simp only [W, zero_smul, add_zero, Function.comp_apply, zero_apply, map_neg, add_apply, neg_apply,
    G.symm a u (b - a), G.symm b u (c - b)] at he
  change _ = (1 / 2 : ℝ) * fderiv ℝ G.g b u (c - b) (c - b)
  linarith only [he]

/-- The discrete Euler equation at an interior vertex of a minimizing
chain, written with velocities on the uniform time mesh. -/
public theorem Minimizes.equation (h : G.Minimizes X n x y) (hi : i + 1 < n) :
    (n : ℝ) • (G.momentum X n (i + 1) - G.momentum X n i) =
      G.force (X (i + 1)) (velocity X n (i + 1)) := by
  ext u
  have he := stationary G (X i) (X (i + 1)) (X (i + 2)) u (h.two_steps hi)
  change _ = (1 / 2 : ℝ) * fderiv ℝ G.g _ u _ _ at he
  simp only [momentum, force, velocity, map_smul, smul_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  linear_combination (n : ℝ) ^ 2 * he

end MathlibExt.Geometry.TorusCollapse.SmoothMetric
