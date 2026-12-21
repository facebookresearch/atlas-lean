/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Basic

namespace InformationTheory

open Metric MeasureTheory Set
open scoped ENNReal NNReal

/-- **Variable ball masses control covering and packing numbers on both sides.**
In a metric space with its Borel measurable sets, take any measure $\mu$, a set $A$ and a
nonnegative radius $r$. Write $A_t$ for the union of all closed $t$-balls centered in $A$.
If the external $r$-covering number $N$ and the strict $r$-packing number $M$ are finite,
then $N\le M$. Moreover $\mu(A_r)\le N u$ if every closed $2r$-ball has mass at most $u$,
and $M l\le\mu(A_{r/2})$ if each closed $r/2$-ball centered in $A$ has mass at least $l$.
No invariance of the measure or attainment of its extreme ball masses is necessary. The
cross-multiplied form permits zero mass and infinite measure values.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.5, (27.37), p. 539, gives the two ball-mass comparisons for a normed
space using quotients and extremal ball masses. The finite-number metric version with arbitrary
upper and lower mass bounds, including zero radius and infinite mass, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ball_mass_covering_packing {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (A : Set X) (r : ℝ≥0) (N M : ℕ)
    (cover : externalCoveringNumber r A = N) (pack : packingNumber r A = M)
    (u l : ℝ≥0∞) (hi : ∀ x : X, μ (closedBall x (2*r)) ≤ u)
    (lo : ∀ x ∈ A, l ≤ μ (closedBall x (r/2))) :
    let thick := fun t : ℝ => ⋃ x ∈ A, closedBall x t
    N ≤ M ∧ μ (thick r) ≤ N*u ∧ M*l ≤ μ (thick (r/2)) := by
  classical
  intro thick
  have le := (externalCoveringNumber_le_coveringNumber r A).trans
    (coveringNumber_le_packingNumber r A)
  rw [cover,pack] at le
  refine ⟨by exact_mod_cast le,?_,?_⟩
  · let S := {C : Set X // IsCover r A C}
    have : Nonempty S := ⟨⟨A,IsCover.refl _ _⟩⟩
    obtain ⟨C,eq⟩ := ENat.exists_eq_iInf (fun c : S => c.1.encard)
    have en : C.1.encard=N := by rw [eq];simpa [S,externalCoveringNumber,iInf_subtype] using cover
    have fin : C.1.Finite := encard_ne_top_iff.mp (en ▸ ENat.natCast_ne_top N)
    let K := fin.toFinset
    have cnt : K.card=N := by exact_mod_cast (fin.encard_eq_coe_toFinset_card.symm.trans en)
    have sub : thick r ⊆ ⋃ x ∈ K, closedBall x (2*r) := by
      intro z hz;obtain ⟨y,hy,zy⟩ := mem_iUnion₂.mp hz
      obtain ⟨x,hx,yx⟩ := C.2 hy
      have dxy : dist y x≤r := by exact_mod_cast yx
      exact mem_iUnion₂.mpr ⟨x,fin.mem_toFinset.mpr hx,(dist_triangle z y x).trans
        (by change dist z y ≤ r at zy; linarith)⟩
    calc μ (thick r) ≤ _ := measure_mono sub
         _ ≤ _ := measure_biUnion_finset_le K _
         _ ≤ ∑ _ ∈ K,u := Finset.sum_le_sum fun i _ => hi i
         _ = _ := by simp [cnt,nsmul_eq_mul]
  · obtain ⟨C,hC,fin,sep,en⟩ := exists_set_encard_eq_packingNumber (pack ▸ ENat.natCast_ne_top M)
    have cnt : fin.toFinset.card=M := by
      exact_mod_cast fin.encard_eq_coe_toFinset_card.symm.trans (en.trans pack)
    have dis : PairwiseDisjoint (↑fin.toFinset : Set X) (fun x => closedBall x ((r:ℝ)/2)) := by
      intro x hx y hy ne
      have h := sep (fin.mem_toFinset.mp hx) (fin.mem_toFinset.mp hy) ne
      change (r:ℝ≥0∞) < edist x y at h
      rw [edist_nndist,ENNReal.coe_lt_coe] at h
      have lt : (r:ℝ)<dist x y := h
      exact closedBall_disjoint_closedBall (by linarith)
    calc (M:ℝ≥0∞)*l = ∑ _ ∈ fin.toFinset,l := by simp [cnt,nsmul_eq_mul]
         _ ≤ ∑ x ∈ fin.toFinset,μ (closedBall x ((r:ℝ)/2)) := Finset.sum_le_sum fun x hx =>
           lo x (hC (fin.mem_toFinset.mp hx))
         _ = _ := (measure_biUnion_finset dis (fun _ _ => measurableSet_closedBall)).symm
         _ ≤ μ (thick (r/2)) := measure_mono (by
           intro x hx;obtain ⟨y,hy,xy⟩ := mem_iUnion₂.mp hx
           exact mem_iUnion₂.mpr ⟨y,hC (fin.mem_toFinset.mp hy),xy⟩)

end InformationTheory
