/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Compactness.KOmegaSequence
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-! # The increasing union of finite cubes

Pad each finite cube by zero coordinates. Give the resulting set the final topology
from the cubes, not the subspace topology from the countable product.
-/
open Set Filter Function Topology TopologicalSpace CompactGeneratingSequence
noncomputable section
namespace FiniteCubeTowerTest
private abbrev I := unitInterval
private abbrev Cube (n : ℕ) := Fin n → I
private abbrev D := Σ n, Cube n
private def pad (a : D) (i : ℕ) : I := if h : i < a.1 then a.2 ⟨i, h⟩ else 0
private def Cubes := range pad
private def q (a : D) : Cubes := ⟨pad a, a, rfl⟩
private def readout (x : Cubes) : ℕ → I := x.val
private local instance cubeTopology : TopologicalSpace Cubes := coinduced q inferInstance
private lemma quotient_q : IsQuotientMap q := ⟨⟨rfl⟩, by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩
private lemma read_cont : Continuous readout := by
  apply quotient_q.continuous_iff.mpr; apply continuous_sigma; intro n; apply continuous_pi; intro i
  change Continuous (fun a : Cube n ↦ if h : i < n then a ⟨i, h⟩ else 0)
  split_ifs <;> first | exact continuous_apply _ | exact continuous_const
private local instance cubeHaus : T2Space Cubes :=
  .of_injective_continuous (f := readout) (fun _ _ h ↦ Subtype.ext h) read_cont
private def pieces (n : ℕ) := ofExhaustion (CompactExhaustion.choice (Cube n))
private def K : CompactGeneratingSequence Cubes :=
  (CompactGeneratingSequence.sigma (Function.Embedding.refl ℕ) pieces).quotient quotient_q
private def origin : Cubes := q ⟨0, fun _ ↦ 0⟩
private def axis (i : ℕ) (t : I) : Cubes := q ⟨i + 1, fun j ↦ if j.val = i then t else 0⟩
private lemma read_axis (i j : ℕ) (t : I) : readout (axis i t) j = if j = i then t else 0 := by
  change (if h : j < i + 1 then (if j = i then t else 0) else 0) = _
  split_ifs <;> simp_all
private lemma axis_zero (i : ℕ) : axis i 0 = origin := by
  apply Subtype.ext; funext j; change readout (axis i 0) j = pad ⟨0, fun _ ↦ 0⟩ j
  rw [read_axis]; simp [pad]
private lemma c_axis (i : ℕ) : Continuous (axis i) := by
  apply quotient_q.continuous.comp; apply continuous_sigmaMk.comp; apply continuous_pi
  intro j; change Continuous (fun t : I ↦ if j.val = i then t else 0)
  split_ifs <;> first | exact continuous_id | exact continuous_const
private lemma bound {x : Cubes} {n : ℕ} (hx : x ∈ K.stage n) {j : ℕ} (hj : n ≤ j) :
    readout x j = 0 := by
  let T := CompactGeneratingSequence.sigma (Embedding.refl ℕ) pieces
  change x ∈ ((T.quotient quotient_q).stage n : Set Cubes) at hx
  rw [quotient_stage] at hx; obtain ⟨⟨k, a⟩, hk, rfl⟩ := hx
  have kle : k ≤ n := ((mem_sigma_stage _ pieces k a n).mp hk).1
  exact dite_eq_right (not_lt.mpr (kle.trans hj))
private lemma no_stage_nhds (n : ℕ) : (K.stage n : Set Cubes) ∉ 𝓝 origin := by
  intro hn
  have hnear : (axis n) ⁻¹' (K.stage n : Set Cubes) ∈ 𝓝 (0 : I) :=
    (c_axis n).continuousAt (axis_zero n ▸ hn)
  apply not_isOpen_singleton (0 : I); apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
  exact mem_of_superset hnear fun t ht ↦ by simpa [read_axis] using bound ht (j := n) le_rfl

private lemma not_lc : ¬WeaklyLocallyCompactSpace Cubes := by
  intro h; obtain ⟨C, hc, hn⟩ := exists_compact_mem_nhds origin
  obtain ⟨n, hsub⟩ := K.contains_compact hc; exact no_stage_nhds n (mem_of_superset hn hsub)

-- The familiar finite cubes give a Hausdorff kω-space, but not one with a
-- countable local base at the origin or with any compact neighborhood there.
example : IsKOmegaSpace Cubes ∧ IsKOmegaSpace (Cubes × Cubes) ∧
    ¬WeaklyLocallyCompactSpace Cubes ∧ ¬(𝓝 origin).IsCountablyGenerated := by
  have h : IsKOmegaSpace Cubes := ⟨cubeHaus, ⟨K⟩⟩
  refine ⟨h, h.prod h, not_lc, fun fc ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.stage_mem_nhds origin; exact no_stage_nhds n hn

-- An actual jointly continuous function on the direct-limit product. The finite
-- truncation bound is uniform on each compact stage, not on the whole space.
private def pairing (z : Cubes × Cubes) : ℝ :=
  ∑' j : ℕ, (readout z.1 j : ℝ) * (readout z.2 j : ℝ)
private lemma continuous_pairing : Continuous pairing := by
  apply (K.prod K).coherent.continuous_iff.mpr; rintro _ ⟨n, rfl⟩
  let F (z : Cubes × Cubes) := ∑ j ∈ Finset.range n, (readout z.1 j : ℝ) * (readout z.2 j : ℝ)
  have hc : Continuous F := by
    apply continuous_finsetSum; intro j _
    have c := continuous_subtype_val.comp ((continuous_apply j).comp read_cont)
    exact (c.comp continuous_fst).mul (c.comp continuous_snd)
  apply hc.continuousOn.congr; intro z hz
  apply tsum_eq_sum; intro j hj
  change z ∈ ((K.prod K).stage n : Set (Cubes × Cubes)) at hz
  rw [prod_stage] at hz
  have b := bound (x := z.1) (n := n) hz.1
    (j := j) (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h)))
  simp [b]
private lemma diagonal (i : ℕ) : pairing (axis i 1, axis i 1) = 1 := by
  have e : pairing (axis i 1, axis i 1) = ∑ j ∈ ({i} : Finset ℕ),
      (readout (axis i 1) j : ℝ) * (readout (axis i 1) j : ℝ) := by
    apply tsum_eq_sum; intro j hj; simp_all [read_axis]
  simpa [read_axis] using e
example : Continuous pairing ∧ ∀ i, pairing (axis i 1, axis i 1) = 1 :=
  ⟨continuous_pairing, diagonal⟩

-- Unit vectors escape all compact stages. They do converge coordinatewise to zero;
-- in the final topology the continuous diagonal pairing separates them from zero.
example : Tendsto (fun i ↦ readout (axis i 1)) atTop (𝓝 (readout origin)) ∧
    ¬Tendsto (fun i ↦ axis i 1) atTop (𝓝 origin) := by
  refine ⟨tendsto_pi_nhds.mpr (fun j ↦ ?_), fun h ↦ ?_⟩
  · apply tendsto_const_nhds.congr' ((eventually_gt_atTop j).mono ?_)
    intro i hi; rw [read_axis, ite_eq_right (Nat.ne_of_lt hi)]; rfl
  · have lim := (continuous_pairing.tendsto (origin, origin)).comp (h.prodMk_nhds h)
    have z : pairing (origin, origin) = 0 := by simp [pairing, readout, origin, q, pad]
    have e : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, diagonal, z] using lim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)
end FiniteCubeTowerTest

-- Countably many factors are genuinely different: the product of discrete copies
-- of the naturals cannot be covered by a sequence of compact sets. The nth coordinate
-- of the diagonal point misses the finite nth projection of the nth proposed stage.
example : IsKOmegaSpace ℕ ∧ ¬ IsKOmegaSpace (ℕ → ℕ) := by
  refine ⟨IsKOmegaSpace.of_locallyCompact, ?_⟩
  rintro ⟨_, ⟨K⟩⟩
  choose v hv using fun n ↦
    ((K.stage n).isCompact.image (continuous_apply n)).finite_of_discrete.exists_notMem
  obtain ⟨n, hn⟩ := K.covers v
  exact hv n (mem_image_of_mem _ hn)
