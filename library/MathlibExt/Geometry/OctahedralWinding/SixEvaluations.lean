/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.CyclicFrames
public import MathlibExt.Geometry.OctahedralWinding.LocalDegree
public import MathlibExt.Analysis.Calculus.HadamardLemma
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-!
# Six samples of a defining function

For a smooth function use averages and divided differences on three
diameters. Integrating the derivative gives smooth divided differences
even at radius zero.
The vector of differences in ambient coordinates and the overall mean
are invariant under cyclic relabeling. The remaining two equations
transform by a third of a turn.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

/-- Values of `fderiv ℝ φ x` on the three standard basis vectors. -/
@[expose] public def components (φ : Coord 3 → ℝ) (x : Coord 3) : Coord 3 :=
  fun j => fderiv ℝ φ x (Pi.single j 1)

/-- The mean of the two values at opposite displacements. -/
@[expose] public def pairMean (φ : Coord 3 → ℝ) (z : Coord 4) (v : Coord 3) : ℝ :=
  (φ (rest z + z 0 • v) + φ (rest z - z 0 • v)) / 2

/-- The segment average of `fderiv ℝ φ` applied to the direction vector. -/
@[expose] public def slopeMean (φ : Coord 3 → ℝ) (z : Coord 4) (v : Coord 3) : ℝ :=
  segmentAverageFDeriv φ (rest z - z 0 • v) (rest z + z 0 • v) v

/-- Overall mean followed by the sum of the three averaged slopes
times the corresponding directions. -/
@[expose] public def balance (φ : Coord 3 → ℝ) (e : Fin 3 → Coord 3) (z : Coord 4) : Coord 4 :=
  put ((∑ i, pairMean φ z (e i)) / 3) (∑ i, slopeMean φ z (e i) • e i)

/-- Complex encoding of the differences among the three pair means. -/
@[expose] public def disparity (φ : Coord 3 → ℝ) (e : Fin 3 → Coord 3) (z : Coord 4) : ℂ :=
  let a := pairMean φ z (e 0)
  let b := pairMean φ z (e 1)
  let c := pairMean φ z (e 2)
  ↑(2*a-b-c) + ↑(Real.sqrt 3 * (b-c)) * Complex.I

variable {φ : Coord 3 → ℝ} {e : Fin 3 → Coord 3}

/-- At radius zero in any orthonormal frame, the balance records the
value and the components of `fderiv ℝ φ`. -/
public theorem balance_zero (φ : Coord 3 → ℝ) (he : IsFrame e) (x : Coord 3) :
    balance φ e (put 0 x) = put (φ x) (components φ x) := by
  simp only [balance, pairMean, slopeMean, Matrix.cons_val_zero, Fin.tail_vecCons,
    zero_smul, add_zero, sub_zero, segmentAverageFDeriv_self, frame_reconstruct he]
  congr 1
  simp

/-- The balance is unchanged by a unit shift at contraction time zero.
The shifted disparity is corrected by the clockwise multiplier. -/
public theorem samples_shift (φ : Coord 3 → ℝ) (s : ℝ) (z : Coord 4) :
    balance φ (frame 0 (s + 1)) z = balance φ (frame 0 s) z ∧
    turn 1 * disparity φ (frame 0 (s + 1)) z = disparity φ (frame 0 s) z := by
  simp only [balance, disparity, Fin.sum_univ_three, frame_shift, Fin.reduceAdd, turn_one]
  constructor
  · congr 1 <;> abel_nf
  · apply Complex.ext <;> simp <;> ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

/-- Vanishing of the balance and disparity for a smooth function in an
orthonormal frame forces all six sampled values to vanish. -/
public theorem zeros_of_samples (hφ : ContDiff ℝ ∞ φ) (he : IsFrame e) (z : Coord 4)
    (hb : balance φ e z = 0) (hd : disparity φ e z = 0) (i : Fin 3) :
    φ (rest z + z 0 • e i) = 0 ∧ φ (rest z - z 0 • e i) = 0 := by
  have hm := congrFun hb 0
  simp only [balance, Matrix.cons_val_zero, Pi.zero_apply, Fin.sum_univ_three] at hm
  have hr : 2 * pairMean φ z (e 0) - pairMean φ z (e 1) - pairMean φ z (e 2) = 0 := by
    simpa [disparity] using congrArg Complex.re hd
  have hi : pairMean φ z (e 1) - pairMean φ z (e 2) = 0 := by
    simpa [disparity, show Real.sqrt 3 ≠ 0 by positivity] using congrArg Complex.im hd
  have ha : pairMean φ z (e i) = 0 := by fin_cases i <;> simp <;> linarith
  have hs : slopeMean φ z (e i) = 0 := by
    have h0 : rest (0 : Coord 4) = 0 := rfl
    simpa [balance, dotProduct_sum, dotProduct_smul, he i, h0, mul_ite] using
      congrArg (fun y : Coord 4 => e i ⬝ᵥ rest y) hb
  unfold slopeMean at hs
  have h := (convex_univ : Convex ℝ (univ : Set (Coord 3))).eq_add_segmentAverageFDeriv_apply_sub
    isOpen_univ (hφ.of_le (by simp)).contDiffOn (mem_univ (rest z - z 0 • e i))
      (mem_univ (rest z + z 0 • e i))
  rw [show (rest z + z 0 • e i) - (rest z - z 0 • e i) = (2 * z 0) • e i by module,
    map_smul, hs, smul_zero, add_zero] at h
  unfold pairMean at ha
  constructor <;> linarith

-- In `ContDiffOn.segmentAverageFDeriv` the first endpoint is fixed. Here both endpoints move.
private lemma smooth_segment (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : Coord 3 × Coord 3 => segmentAverageFDeriv φ p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun q : (Coord 3 × Coord 3) × ℝ =>
      fderiv ℝ φ (q.1.1 + q.2 • (q.1.2 - q.1.1))) :=
    (hφ.fderiv_right (by simp)).comp (by fun_prop)
  exact h.parametric_intervalIntegral (μ := volume)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → Coord 4} {v : E → Fin 3 → Coord 3} {x : E}

private lemma smooth_pair (hφ : ContDiff ℝ ∞ φ) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun t => v t i) x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => pairMean φ (u t) (v t i)) x := by
  have h := hv i
  have hr := smooth_rest hu
  have h0 := contDiffAt_pi.mp hu 0
  unfold pairMean
  fun_prop

/-- Smooth inputs at a point give a smooth balance there for a smooth
defining function, including at zero radius. -/
public theorem smooth_balance (hφ : ContDiff ℝ ∞ φ) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun t => v t i) x) :
    ContDiffAt ℝ ∞ (fun t => balance φ (v t) (u t)) x := by
  apply smooth_put
  · exact (ContDiffAt.sum fun i _ => smooth_pair hφ hu hv i).div_const _
  · apply ContDiffAt.sum
    intro i _
    have hr := smooth_rest hu
    have hs := (contDiffAt_pi.mp hu 0).smul (hv i)
    have h := (smooth_segment hφ).contDiffAt.comp x ((hr.sub hs).prodMk (hr.add hs))
    exact (h.clm_apply (hv i)).smul (hv i)

/-- Smooth inputs at a point give a smooth disparity there for a smooth
defining function. -/
public theorem smooth_disparity (hφ : ContDiff ℝ ∞ φ) (hu : ContDiffAt ℝ ∞ u x)
    (hv : ∀ i, ContDiffAt ℝ ∞ (fun t => v t i) x) :
    ContDiffAt ℝ ∞ (fun t => disparity φ (v t) (u t)) x := by
  have ha := smooth_pair hφ hu hv 0
  have hb := smooth_pair hφ hu hv 1
  have hc := smooth_pair hφ hu hv 2
  have h := Complex.ofRealCLM.contDiff (𝕜 := ℝ) (n := ∞)
  exact (h.contDiffAt.comp x (((contDiffAt_const.mul ha).sub hb).sub hc)).add
    ((h.contDiffAt.comp x (contDiffAt_const.mul (hb.sub hc))).mul contDiffAt_const)

end MathlibExt.Geometry.OctahedralWinding
