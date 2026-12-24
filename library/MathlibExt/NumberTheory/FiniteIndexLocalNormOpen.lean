/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# Finite-index local norm groups are open

The algebra norm is continuous as a determinant. Bounded powers in the compact integer
ball show that the norm takes integer units to integer units. Strict contraction is
preserved as well, by convergence of powers to zero; thus no nonunit can map to an
integer unit. The integer-unit norm image is compact and has finite index in the base
integer units when the full norm group has finite index.
-/

namespace MathlibExt.NumberTheory
open Filter Topology Metric

private def ballMon (K : Type*) [NormedField K] : Submonoid K where
  carrier := {x | ‖x‖≤1}
  one_mem' := by simp
  mul_mem' {x y} hx hy :=
    (norm_mul x y).le.trans <|
      (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans (by simpa using hy)
private lemma memU {K : Type*} [NormedField K] (x : Kˣ) : x∈(ballMon K).units ↔ ‖(x:K)‖=1 := by
  change (‖(x:K)‖≤1 ∧ ‖((x⁻¹:Kˣ):K)‖≤1) ↔ _
  simp only [Units.val_inv_eq_inv_val,norm_inv]; rw [inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
  exact le_antisymm_iff.symm
private lemma compactU (K : Type*) [NormedField K] [ProperSpace K] :
    IsCompact ((ballMon K).units : Set Kˣ) := by
  apply Submonoid.units_isCompact; simpa [ballMon,Metric.closedBall,dist_zero_right] using
    isCompact_closedBall (0:K) 1
private lemma openU (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsOpen ((ballMon K).units : Set Kˣ) := by
  have eq : ((ballMon K).units : Set Kˣ)=(Units.val : Kˣ → K) ⁻¹' sphere 0 1 := by
    ext x; simpa [Metric.mem_sphere,dist_zero_right] using memU x
  rw [eq]; exact (IsUltrametricDist.isOpen_sphere (0:K) one_ne_zero).preimage Units.continuous_val

/-- **A finite-index norm image in the multiplicative group of a local field is open.**
For a finite extension of nonarchimedean local fields, the field norms of the integer
units are exactly those norms having absolute value one. If the full norm group has
finite index in the base multiplicative group, it is open in that group.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 27,
Lemma 27.6, pp. 4–5, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes27.pdf>.
This states the nonarchimedean case. The proof of the unit criterion by powers is derived here. -/
public theorem finite_index_local_norm_open (K L : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L] [ProperSpace L] :
    let N := Units.map (Algebra.norm K (S := L))
    N '' {u : Lˣ | ‖(u:L)‖=1} = (N.range : Set Kˣ) ∩ {u : Kˣ | ‖(u:K)‖=1} ∧
      (N.range.FiniteIndex → IsOpen (N.range : Set Kˣ)) := by
  classical
  intro N
  let b := Module.Free.chooseBasis K L
  have cont : Continuous (Algebra.norm K : L → K) := by
    simp_rw [show (Algebra.norm K : L → K)=fun x ↦ (Algebra.leftMulMatrix b x).det from
      funext (Algebra.norm_eq_matrix_det b)]
    exact (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.matrix_det
  have nc : Continuous N := cont.units_map _
  have le1 (x : L) (hx : ‖x‖≤1) : ‖Algebra.norm K x‖≤1 := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:L) 1).bddAbove_image cont.norm.continuousOn
    by_contra! bad; obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B bad
    have inB : x^n∈closedBall (0:L) 1 := by
      simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hx (n := n)
    exact hn.not_ge (by simpa [map_pow,norm_pow] using hB (Set.mem_image_of_mem _ inB))
  have lt1 (x : L) (hx : ‖x‖<1) : ‖Algebra.norm K x‖<1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    have v := cont.continuousAt.tendsto.comp (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hx)
    simpa [Function.comp_def,map_pow] using v
  have criterion (u : Lˣ) : ‖(N u:K)‖=1 ↔ ‖(u:L)‖=1 := by
    change ‖Algebra.norm K (u:L)‖=1 ↔ _; constructor
    · intro e; rcases lt_trichotomy ‖(u:L)‖ 1 with h|h|h
      · exact ((lt1 _ h).ne e).elim
      · exact h
      · have x := lt1 ((u:L)⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
        rw [Algebra.norm_inv,norm_inv,e,inv_one] at x; exact (lt_irrefl _ x).elim
    · intro e; apply le_antisymm (le1 _ e.le)
      have h := le1 ((u:L)⁻¹) (by rw [norm_inv,e,inv_one]); rw [Algebra.norm_inv,norm_inv] at h
      exact (inv_le_one₀ (norm_pos_iff.mpr (Units.ne_zero (N u)))).mp h
  let U := (ballMon K).units; let V := (ballMon L).units
  have eq : N '' {u : Lˣ | ‖(u:L)‖=1}=(N.range : Set Kˣ) ∩ {u : Kˣ | ‖(u:K)‖=1} := by
    ext y; constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,rfl⟩,(criterion u).mpr hu⟩
    · rintro ⟨⟨u,rfl⟩,hu⟩; exact ⟨u,(criterion u).mp hu,rfl⟩
  refine ⟨eq,fun idx ↦ ?_⟩
  let H := N.range.comap U.subtype
  have fin : H.FiniteIndex := inferInstanceAs (N.range.comap U.subtype).FiniteIndex
  have closed : IsClosed (H : Set U) := by
    have eq' : (H : Set U)=Subtype.val ⁻¹' (N '' (V : Set Lˣ)) := by
      ext y; change y.val∈N.range ↔ _
      constructor
      · rintro ⟨u,hu⟩; exact ⟨u,(memU u).mpr ((criterion u).mp (hu ▸ (memU y.val).mp y.prop)),hu⟩
      · rintro ⟨u,_,hu⟩; exact ⟨u,hu⟩
    rw [eq']; exact ((compactU L).image nc).isClosed.preimage continuous_subtype_val
  have op := H.isOpen_of_isClosed_of_finiteIndex closed
  have image := (openU K).isOpenMap_subtype_val _ op
  apply N.range.isOpen_of_mem_nhds (g := 1)
  apply Filter.mem_of_superset (image.mem_nhds ⟨1,H.one_mem,rfl⟩)
  rintro _ ⟨y,hy,rfl⟩; exact hy

end MathlibExt.NumberTheory
