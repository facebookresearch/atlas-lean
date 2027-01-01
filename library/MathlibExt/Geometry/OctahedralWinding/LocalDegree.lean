/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.IntegerWinding
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic

/-!
# Small perturbations of a crossing problem

For a map between real coordinate spaces of equal dimension, smooth at
each point of a closed box, every neighborhood of zero contains a target
whose preimages in that box, if any, are regular and interior. We compare
masses on opposite faces after localization at zero, allowing two
directions to have nonzero boundary terms.
-/

noncomputable section

open Matrix renaming vecCons → put
open Fin renaming tail → rest
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

variable {n : ℕ}

/-- Membership in a box with an extra first coordinate, by `Fin.cons_le_cons`. -/
@[simp] public lemma put_mem {x a b : Coord n} {s l r : ℝ} :
    put s x ∈ Icc (put l a) (put r b) ↔ s ∈ Icc l r ∧ x ∈ Icc a b := by
  simp only [put, mem_Icc, Fin.cons_le_cons]
  tauto

/-- Splitting off the first coordinate in the membership test for a box. -/
public lemma split_mem {a b : Coord n} {l r : ℝ} {x : Coord (n + 1)} :
    x ∈ Icc (put l a) (put r b) ↔ x 0 ∈ Icc l r ∧ rest x ∈ Icc a b := by
  simpa only [put, Fin.cons_self_tail] using (put_mem (x := rest x) (s := x 0) (a := a) (b := b)
    (l := l) (r := r))

/-- Adjoining a coordinate preserves the indicated order of differentiability,
by `contDiffAt_pi`. -/
@[fun_prop] public lemma smooth_put {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {s : E → ℝ} {x : E → Coord n} {z : E}
    (hs : ContDiffAt ℝ k s z) (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun y => put (s y) (x y)) z := by
  apply contDiffAt_pi.mpr
  intro i
  cases i using Fin.cases
  · simpa only [Matrix.cons_val_zero] using hs
  · simpa only [Matrix.cons_val_succ] using contDiffAt_pi.mp hx _

/-- Dropping a coordinate preserves the indicated order of differentiability,
by `contDiffAt_pi`. -/
@[fun_prop] public lemma smooth_rest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {x : E → Coord (n + 1)} {z : E} (hx : ContDiffAt ℝ k x z) :
    ContDiffAt ℝ k (fun y => rest (x y)) z :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hx i.succ

/-- If a map is smooth at each point of a closed box, every neighborhood
of zero contains a target whose preimages in the box are all interior
and regular. The fiber may be empty.
This uses `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` and
`Convex.addHaar_frontier`. -/
public theorem nearby_regular {a b : Coord n} {f : Coord n → Coord n}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x) {U : Set (Coord n)} (hu : U ∈ 𝓝 0) :
    ∃ y ∈ U, ∀ x ∈ Icc a b, f x = y → Icc a b ∈ 𝓝 x ∧ (fderiv ℝ f x).det ≠ 0 := by
  let S := {x | x ∈ Icc a b ∧ (fderiv ℝ f x).det = 0}
  have hS : volume (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ f)
      (fun x hx => ((hf x hx.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx.2)
  have hF : volume (f '' frontier (Icc a b)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (Convex.addHaar_frontier volume (convex_Icc a b))
    exact fun x hx => ((hf x (isClosed_Icc.frontier_subset hx)).differentiableAt
      (by simp)).differentiableWithinAt
  have h : ¬U ⊆ f '' S ∪ f '' frontier (Icc a b) := fun hs =>
    (volume.measure_pos_of_mem_nhds hu).ne' (measure_mono_null hs (measure_union_null hS hF))
  obtain ⟨y, hy, he⟩ := not_subset.mp h
  refine ⟨y, hy, fun x hx e => ⟨?_, fun hd => he (.inl ⟨x, ⟨hx, hd⟩, e⟩)⟩⟩
  exact mem_interior_iff_mem_nhds.mp (by
    by_contra h'
    exact he (.inr ⟨x, ⟨subset_closure hx, h'⟩, e⟩))

/-- Localized weights eventually vanish near the image of every point of a
compact set on which a continuous map avoids zero. -/
public theorem vanishes {E : Type} [TopologicalSpace E] {K : Set E} {f : E → Coord n}
    (hk : IsCompact K) (hf : ContinuousOn f K) (h : ∀ x ∈ K, f x ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord n), ∀ x ∈ K, ∀ᶠ y in 𝓝 (f x), ρ y = 0 := by
  have h0 : (0 : Coord n) ∉ f '' K := by rintro ⟨x, hx, e⟩; exact h x hx e
  obtain ⟨V, hv, hc, hs⟩ := exists_mem_nhds_isClosed_subset
    ((hk.image_of_continuousOn hf).isClosed.isOpen_compl.mem_nhds h0)
  filter_upwards [localized_support hv] with ρ hρ
  intro x hx
  have hn : f x ∉ V := fun he => hs he ⟨x, hx, rfl⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz using
    not_ne_iff.mp fun e => hz (hρ e)

/-- Some coordinate is at a specified endpoint. This predicate does not
include the requirement of box membership. -/
@[expose] public def EndCoord (a b x : Coord n) : Prop :=
  ∃ i, x i = a i ∨ x i = b i

/-- The set on which at least one coordinate is at an endpoint is closed. -/
public lemma closed_end (a b : Coord n) : IsClosed {x | EndCoord a b x} := by
  simp only [EndCoord, ofPred_exists]
  exact isClosed_iUnion_of_finite fun _ =>
    (isClosed_eq (continuous_apply _) continuous_const).union
      (isClosed_eq (continuous_apply _) continuous_const)

/-- A box point away from all coordinate endpoints belongs to its interior,
by `pi_Icc_mem_nhds`. -/
public lemma box_nhds {a b x : Coord n} (hx : x ∈ Icc a b) (he : ¬EndCoord a b x) :
    Icc a b ∈ 𝓝 x :=
  pi_Icc_mem_nhds (fun i => (hx.1 i).lt_of_ne fun e => he ⟨i, .inl e.symm⟩)
    (fun i => (hx.2 i).lt_of_ne fun e => he ⟨i, .inr e⟩)

private lemma first_face {a b : Coord n} {l r : ℝ} (ρ : Coord n → ℝ)
    (f : Coord (n + 1) → Coord n) (g : Coord (n + 1) → ℝ) (t : ℝ) :
    face (put l a) (put r b) ρ f g 0 t =
      mass a b ρ (fun x => f (put t x)) (fun x => g (put t x)) := by
  unfold face slice
  simp [Fin.insertNth_zero', Function.comp_def, put, Fin.succAbove_zero]

private lemma put_skip (t : ℝ) (x : Coord (n + 1)) :
    (Fin.insertNth 1 t x : Coord (n + 2)) = put (x 0) (put t (rest x)) := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  simp only [put, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
    Fin.insertNth_succ_cons, Fin.insertNth_zero']

private lemma second_face {a b : Coord n} {l r : ℝ} (ρ : Coord (n + 1) → ℝ)
    (f : Coord (n + 2) → Coord (n + 1)) (g : Coord (n + 2) → ℝ) (t : ℝ) :
    face (put 0 (put l a)) (put 1 (put r b)) ρ f g 1 t =
      mass (put 0 a) (put 1 b) ρ (fun x => f (put (x 0) (put t (rest x))))
        (fun x => g (put (x 0) (put t (rest x)))) := by
  unfold face slice
  simp only [put_skip]
  simp only [put, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
    Fin.cons_comp_succ_succAbove, Fin.removeNth_zero, Fin.tail_cons]

/-- For a unit-interval homotopy on an ordered box with one distinguished
coordinate in `[l,r]`, the final mass minus the initial mass equals the
mass swept out at `r` minus that at `l`, for weights sufficiently localized
at zero. The map must be smooth at every point, the cut continuous there,
and the map must avoid zero at cut zeros and on all undistinguished sides. -/
public theorem sweep {a b : Coord n} {l r : ℝ} (hab : a ≤ b) (hlr : l ≤ r)
    {f : Coord (n + 2) → Coord (n + 1)} {g : Coord (n + 2) → ℝ}
    (hf : ∀ z ∈ Icc (put 0 (put l a)) (put 1 (put r b)), ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ Icc (put 0 (put l a)) (put 1 (put r b)), ContinuousAt g z)
    (h : ∀ z ∈ Icc (put 0 (put l a)) (put 1 (put r b)),
      g z = 0 ∨ EndCoord a b (rest (rest z)) → f z ≠ 0) :
    ∀ᶠ ρ in localized (0 : Coord (n + 1)),
      mass (put l a) (put r b) ρ (fun x => f (put 1 x)) (fun x => g (put 1 x)) -
      mass (put l a) (put r b) ρ (fun x => f (put 0 x)) (fun x => g (put 0 x)) =
      mass (put 0 a) (put 1 b) ρ (fun x => f (put (x 0) (put r (rest x))))
        (fun x => g (put (x 0) (put r (rest x)))) -
      mass (put 0 a) (put 1 b) ρ (fun x => f (put (x 0) (put l (rest x))))
        (fun x => g (put (x 0) (put l (rest x)))) := by
  let A := put 0 (put l a)
  let B := put 1 (put r b)
  have hab' : A ≤ B := Fin.cons_le_cons.mpr ⟨zero_le_one, Fin.cons_le_cons.mpr ⟨hlr, hab⟩⟩
  have hc : ContinuousOn g (Icc A B) := fun x hx => (hg x hx).continuousWithinAt
  have hd : Continuous (fun z : Coord (n + 2) => rest (rest z)) := by unfold rest; fun_prop
  have hk : IsCompact (Icc A B ∩ {z | g z = 0 ∨ EndCoord a b (rest (rest z))}) := by
    rw [show {z | g z = 0 ∨ EndCoord a b (rest (rest z))} =
      g ⁻¹' {0} ∪ (fun z => rest (rest z)) ⁻¹' {x | EndCoord a b x} from rfl,
      inter_union_distrib_left]
    exact (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left).union
        (isCompact_Icc.inter_right ((closed_end a b).preimage hd))
  filter_upwards [localized_spec (0 : Coord (n + 1)), vanishes (f := f) hk
    (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => h x hx.1 hx.2)] with ρ hρ hz
  have hh := two_faces A B hab' ρ f g hρ.1 hf hg (fun z hZ e => hz z ⟨hZ, .inl e⟩)
    (fun i z hZ e => (hz z ⟨hZ, .inr ⟨i, by simpa [A, B, rest] using e⟩⟩).self_of_nhds)
  simp only [A, B, first_face, second_face] at hh
  simpa only [Matrix.cons_val_zero,
    show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, Matrix.cons_val_succ] using hh


/-- Let the map be smooth and the cut continuous at each point of an
ordered box. Both must agree at the first-coordinate endpoints for all
values of the other coordinates. If the map avoids zero at cut zeros
and on the other boundary faces, the signed integral is eventually a
fixed integer for weights localized at zero. -/
public theorem periodic_integer {a b : Coord n} {l r : ℝ} (hab : a ≤ b) (hlr : l ≤ r)
    {f : Coord (n + 1) → Coord (n + 1)} {g : Coord (n + 1) → ℝ}
    (hf : ∀ z ∈ Icc (put l a) (put r b), ContDiffAt ℝ ∞ f z)
    (hg : ∀ z ∈ Icc (put l a) (put r b), ContinuousAt g z)
    (hp : ∀ x, f (put r x) = f (put l x) ∧ g (put r x) = g (put l x))
    (h : ∀ z ∈ Icc (put l a) (put r b), g z = 0 ∨ EndCoord a b (rest z) → f z ≠ 0) :
    ∃ k : ℤ, ∀ᶠ ρ in localized (0 : Coord (n + 1)), mass (put l a) (put r b) ρ f g = k := by
  let K := Icc (put l a) (put r b)
  have hc : ContinuousOn g K := fun x hx => (hg x hx).continuousWithinAt
  have hd : Continuous (rest : Coord (n + 1) → Coord n) := by unfold rest; fun_prop
  have hk : IsCompact (K ∩ {z | g z = 0 ∨ EndCoord a b (rest z)}) := by
    rw [show {z | g z = 0 ∨ EndCoord a b (rest z)} =
      g ⁻¹' {0} ∪ rest ⁻¹' {x | EndCoord a b x} from rfl, inter_union_distrib_left]
    exact (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left).union
        (isCompact_Icc.inter_right ((closed_end a b).preimage hd))
  have hc' := (hk.image_of_continuousOn
    (f := f) (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hc'.isOpen_compl.mem_nhds (x := 0) (by rintro ⟨x, hx, e⟩; exact h x hx.1 hx.2 e))
  obtain ⟨y, hy, hy'⟩ := nearby_regular hf (Metric.ball_mem_nhds _ hδ)
  have hne (z) (hz : z ∈ K) (he : g z = 0 ∨ EndCoord a b (rest z))
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f z - t • y ≠ 0 := by
    intro e
    apply hball _ ⟨z, ⟨hz, he⟩, sub_eq_zero.mp e⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht.2) hy
  let F := fun z : Coord (n + 2) => f (rest z) - z 0 • y
  let G := fun z : Coord (n + 2) => g (rest z)
  have H := sweep hab hlr (f := F) (g := G) (fun z hz =>
    ((hf _ (split_mem.mp hz).2).comp z (smooth_rest contDiffAt_id)).sub
      (by fun_prop))
    (fun z hz => (hg _ (split_mem.mp hz).2).comp
      (continuous_pi fun i => continuous_apply i.succ).continuousAt)
    (fun z hz he => hne _ (split_mem.mp hz).2 he _ (split_mem.mp hz).1)
  obtain ⟨s, -, hs⟩ := regular_mass (f := fun z => f z - y) (y := 0)
    (fun z hz => (hf z hz).sub contDiffAt_const) hg (by
      intro z hz h0 he
      have e := sub_eq_zero.mp he
      refine ⟨(hy' z hz e).1, h0.lt_of_ne fun hg0 =>
        hne z hz (.inl hg0.symm) 1 (by simp) (by simpa using he), ?_⟩
      rw [fderiv_sub_const]
      exact (hy' z hz e).2)
  refine ⟨∑ x ∈ s, jacSign (fun z => f z - y) x, ?_⟩
  filter_upwards [H, hs] with ρ hρ hsρ
  simp only [F, G, Fin.tail_vecCons, Matrix.cons_val_zero, one_smul, zero_smul, sub_zero,
    fun x => (hp x).1, fun x => (hp x).2, sub_self, sub_eq_zero] at hρ
  exact hρ.symm.trans hsρ

end MathlibExt.Geometry.OctahedralWinding
