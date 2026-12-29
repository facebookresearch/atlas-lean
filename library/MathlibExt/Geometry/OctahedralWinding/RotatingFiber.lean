/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.LocalDegree
public import MathlibExt.Geometry.OctahedralWinding.RayCrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Signed counts for a rotating coordinate

Over each regular zero of the fixed equations with starting value off
the real axis, one clockwise turn gives one positive-ray crossing with
the opposite Jacobian sign. The first column of the Jacobian has just
one potentially nonzero entry.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {n : ℕ}

/-- The derivative of `Fin.tail` is the same projection, by `fderiv_pi`. -/
public lemma rest_deriv (x v : Coord (n + 1)) : fderiv ℝ rest x v = rest v := by
  unfold rest
  rw [fderiv_pi (fun i : Fin n => differentiableAt_apply i.succ x)]
  ext i
  simp [(hasFDerivAt_apply ..).fderiv]

/-- Inserting an interior coordinate into an interior box point gives an
interior point of the product box. -/
public lemma box_insert {l r : ℝ} {a b : Coord n} {z : Coord (n + 1)}
    (hs : z 0 ∈ Ioo l r) (hx : Icc a b ∈ 𝓝 (rest z)) :
    Icc (put l a) (put r b) ∈ 𝓝 z := by
  have hc : Continuous (rest : Coord (n + 1) → Coord n) :=
    continuous_pi fun i => continuous_apply i.succ
  filter_upwards [(continuous_apply (0 : Fin (n + 1))).continuousAt.preimage_mem_nhds
    (Icc_mem_nhds hs.1 hs.2), hc.continuousAt.preimage_mem_nhds hx] with w hw hw'
  exact split_mem.mpr ⟨hw, hw'⟩

/-- Suppose the last coordinates of a map `F` differentiable at `z` are given
by a map `f` of the last coordinates alone, differentiable at `Fin.tail z`.
If the first component has derivative `d` along the first coordinate
through `z`, the full determinant is `d` times the determinant for `f`,
by `Matrix.det_succ_column_zero`. -/
public theorem triangular_det {F : Coord (n + 1) → Coord (n + 1)}
    {f : Coord n → Coord n} {z : Coord (n + 1)} {d : ℝ}
    (hF : DifferentiableAt ℝ F z) (hf : DifferentiableAt ℝ f (rest z))
    (ht : ∀ w, rest (F w) = f (rest w))
    (hd : HasDerivAt (fun t => F (put t (rest z)) 0) d (z 0)) :
    (fderiv ℝ F z).det = d * (fderiv ℝ f (rest z)).det := by
  have hr (x : Coord (n + 1)) : DifferentiableAt ℝ rest x :=
    differentiableAt_pi.mpr fun i => differentiableAt_apply i.succ _
  have he (v) : rest (fderiv ℝ F z v) = fderiv ℝ f (rest z) (rest v) := by
    have hh := congrArg (fun u : Coord (n + 1) → Coord n => fderiv ℝ u z v) (funext ht)
    rw [fderiv_fun_comp z (hr _) hF, fderiv_fun_comp z hf (hr _),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rest_deriv, rest_deriv] at hh
    exact hh
  have hline : HasDerivAt (fun t => put t (rest z)) (Pi.single 0 1) (z 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    cases i using Fin.cases
    · simpa using hasDerivAt_id' (z 0)
    · simp only [Matrix.cons_val_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
      exact hasDerivAt_const _ _
  have H : HasDerivAt (fun t => F (put t (rest z))) (fderiv ℝ F z (Pi.single 0 1)) (z 0) :=
    HasFDerivAt.comp_hasDerivAt _ (by rw [put, Fin.cons_self_tail]; exact hF.hasFDerivAt) hline
  have h0 := (hasDerivAt_pi.mp H 0).unique hd
  change LinearMap.det (fderiv ℝ F z).toLinearMap =
    d * LinearMap.det (fderiv ℝ f (rest z)).toLinearMap
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', Matrix.det_succ_column_zero,
    Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, h0]
    congr 2
    ext i j
    have h := congrFun (he (Pi.single j.succ 1)) i
    have e : rest (Pi.single j.succ 1 : Coord (n + 1)) = Pi.single j 1 := by
      ext k
      simp [rest, Pi.single_apply]
    rw [e] at h
    exact h
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have h := congrFun (he (Pi.single 0 1)) i
    have e : rest (Pi.single 0 1 : Coord (n + 1)) = 0 := by ext; simp [rest]
    rw [e, map_zero] at h
    rw [LinearMap.toMatrix'_apply, show (fderiv ℝ F z).toLinearMap (Pi.single 0 1) i.succ = 0
      from h, mul_zero, zero_mul]
  · simp

/-- The clockwise extension of `f` with first coordinate given by the
imaginary part of a rotating complex value. -/
@[expose] public def rotateMap (f : Coord n → Coord n) (Z : Coord n → ℂ)
    (z : Coord (n + 1)) : Coord (n + 1) :=
  put (turn (z 0) * Z (rest z)).im (f (rest z))

/-- Real part of the rotating value, used to restrict the crossing count
to the positive real ray. -/
@[expose] public def rayCut (Z : Coord n → ℂ) (z : Coord (n + 1)) : ℝ :=
  (turn (z 0) * Z (rest z)).re

variable {a b : Coord n} {f : Coord n → Coord n} {Z : Coord n → ℂ}

private lemma ray_det {z : Coord (n + 1)} (h : DifferentiableAt ℝ (rotateMap f Z) z)
    (hf : DifferentiableAt ℝ f (rest z)) :
    (fderiv ℝ (rotateMap f Z) z).det =
      -(2 * Real.pi / 3) * rayCut Z z * (fderiv ℝ f (rest z)).det := by
  apply triangular_det h hf (fun _ => Fin.tail_vecCons _ _)
  simpa only [rotateMap, Matrix.cons_val_zero, Fin.tail_vecCons, rayCut] using
    turn_deriv (Z (rest z)) (z 0)

/-- Composing the clockwise multiplier with a smooth real parameter
preserves smoothness at the point, by `ContDiffAt.cexp`. -/
@[fun_prop] public lemma smooth_turn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {z : E} (hs : ContDiffAt ℝ ∞ s z) :
    ContDiffAt ℝ ∞ (fun x => turn (s x)) z :=
  (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hs)).cexp

/-- Assume the maps `f` and `Z` are smooth at every point of a closed box.
Suppose each zero there of `f` is interior, regular and has `Z` off the real
axis. The localized mass of the clockwise extension over one turn, counted
on the positive ray, is eventually the negative of the given finite sum
of signs over the zeros of `f`. -/
public theorem rotating_mass
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x) (hz : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ Z x)
    (s : Finset (Coord n)) (hs : ∀ x, x ∈ s ↔ x ∈ Icc a b ∧ f x = 0)
    (hr : ∀ x ∈ s, Icc a b ∈ 𝓝 x ∧ (fderiv ℝ f x).det ≠ 0 ∧ (Z x).im ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord (n + 1)),
      mass (put 0 a) (put 3 b) ρ (rotateMap f Z) (rayCut Z) = -↑(∑ x ∈ s, jacSign f x) := by
  let K := Icc (put 0 a) (put 3 b)
  have hc (z : Coord (n + 1)) (h : z ∈ K) :
      ContDiffAt ℝ ∞ (fun w : Coord (n + 1) => turn (w 0) * Z (rest w)) z := by
    apply ContDiffAt.mul _ ((hz _ (split_mem.mp h).2).comp z (smooth_rest contDiffAt_id))
    exact smooth_turn (by fun_prop)
  have hF (z) (h : z ∈ K) : ContDiffAt ℝ ∞ (rotateMap f Z) z :=
    smooth_put (Complex.imCLM.contDiff.contDiffAt.comp z (hc z h))
      ((hf _ (split_mem.mp h).2).comp z (smooth_rest contDiffAt_id))
  have hG (z) (h : z ∈ K) : ContinuousAt (rayCut Z) z :=
    Complex.reCLM.continuous.continuousAt.comp (hc z h).continuousAt
  have hneg (z) (h : z ∈ K) (hg : 0 < rayCut Z z) :
      ∃ d < (0 : ℝ), (fderiv ℝ (rotateMap f Z) z).det = d * (fderiv ℝ f (rest z)).det :=
    ⟨_, mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hg,
      ray_det ((hF z h).differentiableAt (by simp))
        ((hf _ (split_mem.mp h).2).differentiableAt (by simp))⟩
  obtain ⟨t, ht, hm⟩ := regular_mass (y := 0) hF hG (by
    intro z h hg he
    rw [rotateMap, Matrix.cons_eq_zero_iff] at he
    have hin := split_mem.mp h
    have hp := hr _ ((hs _).mpr ⟨hin.2, he.2⟩)
    have hg' : 0 < rayCut Z z := hg.lt_of_ne (by
      intro h0
      have he' : turn (z 0) * Z (rest z) = 0 := Complex.ext h0.symm he.1
      exact hp.2.2 (by rw [(mul_eq_zero.mp he').resolve_left (turn_ne _), Complex.zero_im]))
    obtain ⟨u, hu, hcross⟩ := ray_cross hp.2.2
    have hi : z 0 ∈ Ioo (0 : ℝ) 3 := (hcross _ hin.1 |>.mp ⟨hg', he.1⟩).symm ▸ hu
    obtain ⟨d, hd, heq⟩ := hneg z h hg'
    exact ⟨box_insert hi hp.1, hg', heq.symm ▸ mul_ne_zero hd.ne hp.2.1⟩)
  have hx (z) (h : z ∈ t) : rest z ∈ s := by
    obtain ⟨hk, -, he⟩ := (ht z).mp h
    exact (hs _).mpr ⟨(split_mem.mp hk).2, (Matrix.cons_eq_zero_iff.mp he).2⟩
  have hsum : (∑ z ∈ t, jacSign (rotateMap f Z) z) = ∑ x ∈ s, -jacSign f x := by
    apply Finset.sum_bij (fun z _ => rest z) hx
    · intro z h w h' e
      obtain ⟨u, _, H⟩ := ray_cross (hr _ (hx z h)).2.2
      have H' (v) (hv : v ∈ t) (he : rest v = rest z) : v 0 = u := by
        obtain ⟨hi, hg, h0⟩ := (ht v).mp hv
        apply (H _ (split_mem.mp hi).1).mp
        rw [← he]
        exact ⟨hg, (Matrix.cons_eq_zero_iff.mp h0).1⟩
      exact (Fin.cons_self_tail z).symm.trans (by
        rw [H' z h rfl, ← H' w h' e.symm, e, Fin.cons_self_tail])
    · intro x h
      obtain ⟨u, hu, H⟩ := ray_cross (hr x h).2.2
      obtain ⟨hi, he⟩ := (hs _).mp h
      have hu' := Ioo_subset_Icc_self hu
      obtain ⟨hp, h0⟩ := (H u hu').mpr rfl
      refine ⟨put u x, (ht _).mpr ⟨put_mem.mpr ⟨hu', hi⟩, ?_, ?_⟩, Fin.tail_vecCons _ _⟩
      · simpa only [rayCut, Matrix.cons_val_zero, Fin.tail_vecCons] using hp
      · simp only [rotateMap, Matrix.cons_val_zero, Fin.tail_vecCons,
          Matrix.cons_eq_zero_iff, h0, he, and_self]
    · intro z h
      obtain ⟨hk, hg, -⟩ := (ht _).mp h
      obtain ⟨d, hd, he⟩ := hneg z hk hg
      rcases (hr _ (hx z h)).2.1.lt_or_gt with hlt | hgt
      · simp [jacSign, he, mul_pos_of_neg_of_neg hd hlt, hlt.not_gt]
      · simp [jacSign, he, (mul_neg_of_neg_of_pos hd hgt).not_gt, hgt]
  simpa only [hsum, Finset.sum_neg_distrib, Int.cast_neg] using hm

end MathlibExt.Geometry.OctahedralWinding
