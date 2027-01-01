/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannSlices
import Mathlib.MeasureTheory.Measure.Interval

/-!
# A uniform partition counting backward from the terminal time

The cells are open at the earlier end and closed at the later end. The piecewise
constant reconstruction uses the spatial L² value with the same index as the cell.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

/-- A uniform grid with positive step `h` and `count` steps filling the interval of length `T`. -/
public structure Grid (T : ℝ) where
  /-- Number of steps. -/
  count : ℕ
  /-- Mesh size. -/
  h : ℝ
  /-- Positivity of the step. -/
  pos : 0 < h
  /-- The steps fill the time interval. -/
  total : count * h = T

variable {n : ℕ} {U : Set (E n)} {T : ℝ}

namespace Grid

variable (G : Grid T)

local notation "I" => Ioo (0 : ℝ) T

/-- Time at the node `i`, counting backward from `T`. -/
@[expose] public def time (i : ℕ) := T - i * G.h

/-- The interval from node `i+1` (excluded) to node `i` (included). -/
@[expose] public def cell (i : ℕ) := Ioc (G.time (i + 1)) (G.time i)

/-- Extending the node formula past the grid gives a decreasing sequence on ℕ. -/
public theorem decreasing : StrictAnti G.time := by
  intro i j hij
  unfold time
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right (by exact_mod_cast hij) G.pos) _

/-- The first `count` cells cover every interior time. -/
public theorem cover {t : ℝ} (ht : t ∈ I) : ∃ i < G.count, t ∈ G.cell i := by
  have hx (m : ℕ) (h : G.time m < t) : ∃ i < m, t ∈ G.cell i := by
    induction m with
    | zero => simp [time, ht.2.not_gt] at h
    | succ m ih =>
      rcases lt_or_ge (G.time m) t with he | he
      · obtain ⟨i, hi, hm⟩ := ih he
        exact ⟨i, by omega, hm⟩
      · exact ⟨m, by omega, h, he⟩
  exact hx _ (by simpa [time, G.total] using ht.1)

/-- Restricting the time measure further to a cell on the grid is the same as
restricting Lebesgue measure directly to the cell. -/
public theorem restrict_cell {i : ℕ} (hi : i < G.count) :
    (volume.restrict I).restrict (G.cell i) = volume.restrict (G.cell i) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc' (measure_singleton T)),
    cell, Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left]
  refine Ioc_subset_Ioc ?_ ?_
  · simpa [time, G.total] using G.decreasing.antitone (show i + 1 ≤ G.count from hi)
  · simpa [time] using G.decreasing.antitone (Nat.zero_le i)

/-- Every cell has length equal to the step by `Real.volume_real_Ioc_of_le`. -/
public theorem length_cell (i : ℕ) : volume.real (G.cell i) = G.h := by
  rw [cell, Real.volume_real_Ioc_of_le (G.decreasing (Nat.lt_succ_self i)).le]
  simp only [time, Nat.cast_succ]
  ring

/-- A spatial L² datum on cell `i`, extended by zero to the rest of space-time. -/
public def block (i : ℕ) (v : ScalarL2 U) : SpaceTimeL2 U T :=
  tensor v (a := (G.cell i).indicator fun _ => (1 : ℝ))
    ((memLp_const 1).indicator measurableSet_Ioc.nullMeasurableSet)

/-- By `slice_tensor`, for almost every time in the interval the slice of
a block equals its spatial value inside the cell and zero outside it. -/
public theorem slice_block (i : ℕ) (v : ScalarL2 U) :
    ∀ᵐ t ∂volume.restrict I, slice (G.block i v) t = (G.cell i).indicator (fun _ => v) t := by
  unfold block
  filter_upwards [slice_tensor v (a := (G.cell i).indicator fun _ => (1 : ℝ))
    (T := T) ((memLp_const 1).indicator measurableSet_Ioc.nullMeasurableSet)] with t ht
  by_cases hx : t ∈ G.cell i <;> simp [ht, hx]

/-- Constant reconstruction on each cell using a sequence of L² values. -/
@[expose] public def piece (v : ℕ → ScalarL2 U) : SpaceTimeL2 U T :=
  ∑ i ∈ Finset.range G.count, G.block i (v i)

private theorem slice_sum (s : Finset ℕ) (v : ℕ → SpaceTimeL2 U T) :
    ∀ᵐ t ∂volume.restrict I, slice (∑ i ∈ s, v i) t = ∑ i ∈ s, slice (v i) t := by
  filter_upwards [slice_eq (Lp.coeFn_finsetSum s v), ae_all_iff.mpr fun i => slice_ae (v i)]
    with t ht hv
  apply Lp.ext
  refine ht.trans (EventuallyEq.trans ?_ (Lp.coeFn_finsetSum s (fun i => slice (v i) t)).symm)
  filter_upwards [ae_all_iff.mpr hv] with x hx
  simp [Finset.sum_apply, hx]

/-- On almost every time slice the reconstructed field agrees with the prescribed
value for any cell of the partition containing that time. -/
public theorem slice_piece (v : ℕ → ScalarL2 U) :
    ∀ᵐ t ∂volume.restrict I, ∀ i < G.count, t ∈ G.cell i → slice (G.piece v) t = v i := by
  filter_upwards [slice_sum (Finset.range G.count) (fun i => G.block i (v i)),
    ae_all_iff.mpr (fun i => G.slice_block i (v i))] with t ht hb
  intro i hi h
  rw [piece, ht, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), hb,
    indicator_of_mem h]
  intro j _ hj
  rw [hb, indicator_of_notMem]
  intro hj'
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · exact (G.decreasing.antitone (show j + 1 ≤ i from hlt)).not_gt (hj'.1.trans_le h.2)
  · exact (G.decreasing.antitone (show i + 1 ≤ j from hlt)).not_gt (h.1.trans_le hj'.2)

/-- Pairing with a single block integrates the spatial pairing over its cell within
the time interval, by `inner_tensor`. -/
public theorem inner_block (u : SpaceTimeL2 U T) (i : ℕ) (v : ScalarL2 U) :
    ⟪u, G.block i v⟫ = ∫ t in G.cell i, ⟪slice u t, v⟫ ∂volume.restrict I := by
  unfold block
  rw [(inner_tensor _ _ _).2, ← integral_indicator (show MeasurableSet (G.cell i) from
    measurableSet_Ioc)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases hx : t ∈ G.cell i <;> simp [hx]

/-- If a field has the same spatial slice almost everywhere on a grid cell,
its pairing with a block on that cell is the spatial pairing times the step size. -/
public theorem inner_block_of_eq {u : SpaceTimeL2 U T} {i : ℕ} (hi : i < G.count)
    {x : ScalarL2 U} (he : ∀ᵐ t ∂volume.restrict I, t ∈ G.cell i → slice u t = x)
    (v : ScalarL2 U) : ⟪u, G.block i v⟫ = G.h * ⟪x, v⟫ := by
  rw [G.inner_block]
  have hx := (ae_restrict_iff' (show MeasurableSet (G.cell i) from measurableSet_Ioc)).mpr he
  have h : (fun t => ⟪slice u t, v⟫) =ᵐ[(volume.restrict I).restrict (G.cell i)]
      fun _ => ⟪x, v⟫ := hx.mono fun t ht => by simp only [ht]
  rw [integral_congr_ae h, G.restrict_cell hi, setIntegral_const, G.length_cell, smul_eq_mul]

/-- The squared norm of a single block within the grid is the cell length times
the squared norm of its value, by `inner_block_of_eq`. -/
public theorem norm_block_sq {i : ℕ} (hi : i < G.count) (v : ScalarL2 U) :
    ‖G.block i v‖ ^ 2 = G.h * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  apply G.inner_block_of_eq hi
  filter_upwards [G.slice_block i v] with t ht hx
  rw [ht, indicator_of_mem hx]

/-- Pairing two reconstructions sums the spatial pairings weighted by the step size. -/
public theorem inner_piece (v w : ℕ → ScalarL2 U) :
    ⟪G.piece v, G.piece w⟫ = G.h * ∑ i ∈ Finset.range G.count, ⟪v i, w i⟫ := by
  conv_lhs => rhs; unfold piece
  rw [inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact G.inner_block_of_eq (Finset.mem_range.mp hi)
    ((G.slice_piece v).mono fun _ ht => ht i (Finset.mem_range.mp hi)) _

/-- Squared norm of a reconstruction as a weighted sum, by `inner_piece`. -/
public theorem norm_piece_sq (v : ℕ → ScalarL2 U) :
    ‖G.piece v‖ ^ 2 = G.h * ∑ i ∈ Finset.range G.count, ‖v i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, G.inner_piece]

end Grid

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
