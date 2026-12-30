/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Step
import MathlibExt.Analysis.CStarAlgebra.IdealQuotient
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.lpSpace

/-! # The limit in the bounded-family quotient -/

noncomputable section

namespace SpecifiedJiangSuModelsWanted

open Filter Topology OriginalJiangSu
open scoped ENNReal ComplexOrder

variable (c : SourceChoices)

local instance familyCStar : CStarAlgebra (BoundedFamilies c) where

private lemma null_left (x y : BoundedFamilies c) (hy : y ∈ vanishing c) :
    x * y ∈ vanishing c := by
  change Tendsto (fun n => ‖x n * y n‖) atTop (𝓝 0)
  change Tendsto (fun n => ‖y n‖) atTop (𝓝 0) at hy
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) x n) (norm_nonneg _)))
  simpa only [mul_zero] using hy.const_mul ‖x‖

private lemma null_star (x : BoundedFamilies c) (hx : x ∈ vanishing c) :
    star x ∈ vanishing c := by
  change Tendsto (fun n => ‖star (x n)‖) atTop (𝓝 0)
  simp only [norm_star]
  exact hx

private lemma null_closed : IsClosed (vanishing c : Set (BoundedFamilies c)) := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun n => ‖x n‖) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  change Tendsto (fun n => ‖y n‖) atTop (𝓝 0) at hy
  rw [dist_eq_norm] at hxy
  filter_upwards [hy.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq, sub_zero, abs_norm]
  have hl : ‖x n - y n‖ ≤ ‖x - y‖ := lp.norm_apply_le_norm (by simp) (x - y) n
  change ‖y n‖ < ε / 2 at hn
  linarith [norm_le_norm_sub_add (x n) (y n)]

private def nullIdeal : ClosedStarIdeal (BoundedFamilies c) where
  carrier := {
    carrier := vanishing c
    zero_mem' := (vanishing c).zero_mem
    add_mem' := (vanishing c).add_mem
    smul_mem' := fun z {_} hx => (vanishing c).smul_mem z hx
    mul_mem' := fun {x y} _ hy => null_left c x y hy
    star_mem' := fun {x} hx => null_star c x hx }
  isTwoSided := {
    mul_mem_left := fun a {x} hx => null_left c a x hx
    mul_mem_right := fun {x} hx a => by
      have h := null_star c _ (null_left c (star a) _ (null_star c x hx))
      rw [star_mul, star_star, star_star] at h
      exact h }
  isClosed := null_closed c

private lemma same_tail {x y : BoundedFamilies c} (h : ∀ᶠ n in atTop, x n = y n) :
    quotientMk c x = quotientMk c y := by
  apply (Submodule.Quotient.eq (vanishing c)).mpr
  change Tendsto (fun n => ‖x n - y n‖) atTop (𝓝 0)
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [h] with n hn
  simp [hn]

private lemma limsup_norm (x : BoundedFamilies c) :
    ‖(Submodule.Quotient.mk x : BoundedFamilies c ⧸ vanishing c)‖ =
      limsup (fun n => ‖x n‖) atTop := by
  apply le_antisymm
  · have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖x n‖) :=
      ⟨‖x‖, eventually_map.mpr <| Eventually.of_forall fun n =>
        lp.norm_apply_le_norm (by simp) x n⟩
    apply le_limsup_of_le hb
    intro b h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have hb₀ := (norm_nonneg _).trans (hN N le_rfl)
    let y (n : ℕ) : Stage c n := if N ≤ n then x n else 0
    have hle (n : ℕ) : ‖y n‖ ≤ b := by
      unfold y
      split
      · exact hN n ‹_›
      · simpa only [norm_zero] using hb₀
    let z : BoundedFamilies c := ⟨y, memℓp_infty ⟨b, by rintro _ ⟨n, rfl⟩; exact hle n⟩⟩
    have hz : (Submodule.Quotient.mk x : BoundedFamilies c ⧸ vanishing c) =
        Submodule.Quotient.mk z := by
      apply same_tail c (x := x) (y := z)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (ite_eq_left hn).symm
    rw [hz]
    exact (Submodule.Quotient.norm_mk_le (vanishing c) z).trans
      (lp.norm_le_of_forall_le hb₀ hle)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hy'⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk x : BoundedFamilies c ⧸ vanishing c) (half_pos hε)
    have h : Tendsto (fun n => ‖x n - y n‖) atTop (𝓝 0) :=
      (Submodule.Quotient.eq (vanishing c)).mp hy.symm
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => norm_nonneg (x n))
    filter_upwards [h.eventually (gt_mem_nhds (half_pos hε))] with n hn
    change ‖x n - y n‖ < ε / 2 at hn
    linarith [norm_le_norm_sub_add (x n) (y n), lp.norm_apply_le_norm (by simp) y n]

local instance quotientStructure : CStarAlgebra (FamilyQuotient c) :=
  (nullIdeal c).unitalQuotientCStarAlgebra

private def projection : BoundedFamilies c →⋆ₐ[ℂ] FamilyQuotient c :=
  (nullIdeal c).unitalQuotientMap

private lemma projection_tail {x y : BoundedFamilies c} (h : ∀ᶠ n in atTop, x n = y n) :
    projection c x = projection c y := same_tail c h

private lemma seq_succ {n m : ℕ} (h : n ≤ m) (a : Stage c n) :
    sequenceHom c (step c) (Nat.le.step h) a = step c m (sequenceHom c (step c) h a) := by
  unfold sequenceHom
  rw [Nat.leRecOn_succ h]
  rfl

private lemma seq_norm {n m : ℕ} (h : n ≤ m) (a : Stage c n) :
    ‖sequenceHom c (step c) h a‖ = ‖a‖ := by
  induction h with
  | refl => rw [sequenceHom, Nat.leRecOn_self]; rfl
  | @step m h ih => rw [seq_succ c h, NonUnitalStarAlgHom.norm_map _ (step_injective c m), ih]

private lemma seq_comp {n m k : ℕ} (h : n ≤ m) (g : m ≤ k) (a : Stage c n) :
    sequenceHom c (step c) g (sequenceHom c (step c) h a) =
      sequenceHom c (step c) (h.trans g) a := by
  induction g with
  | refl => rw [sequenceHom, Nat.leRecOn_self]; rfl
  | step g ih => rw [seq_succ c g, seq_succ c (h.trans g), ih]

private def tail (n : ℕ) (a : Stage c n) : BoundedFamilies c :=
  stageFamily c (step c) (fun h a => (seq_norm c h a).le) n a

private lemma tail_at {n m : ℕ} (h : n ≤ m) (a : Stage c n) :
    tail c n a m = sequenceHom c (step c) h a := dite_eq_left h

private def stageMap (n : ℕ) : Stage c n →⋆ₐ[ℂ] FamilyQuotient c where
  toFun a := projection c (tail c n a)
  map_zero' := by
    rw [← map_zero (projection c)]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    rw [tail_at c h, map_zero]; rfl
  map_one' := by
    rw [← map_one (projection c)]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    rw [tail_at c h, map_one]; rfl
  map_add' a b := by
    rw [← map_add]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    change _ = tail c n a m + tail c n b m
    rw [tail_at c h, tail_at c h, tail_at c h, map_add]
  map_mul' a b := by
    rw [← map_mul]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    change _ = tail c n a m * tail c n b m
    rw [tail_at c h, tail_at c h, tail_at c h, map_mul]
  map_star' a := by
    rw [← map_star]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    change _ = star (tail c n a m)
    rw [tail_at c h, tail_at c h, map_star]
  commutes' z := by
    rw [← (projection c).commutes]
    apply projection_tail c
    filter_upwards [eventually_ge_atTop n] with m h
    rw [tail_at c h]
    exact (sequenceHom c (step c) h).commutes z

private lemma nested : Monotone fun n => (stageMap c n).range := by
  intro n m h x hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨sequenceHom c (step c) h a, ?_⟩
  change quotientMk c (tail c m _) = quotientMk c (tail c n a)
  apply same_tail c
  filter_upwards [eventually_ge_atTop m] with k g
  rw [tail_at c g, tail_at c (h.trans g), seq_comp]

private def closedUnion {E : Type} [CStarAlgebra E] (s : ℕ → StarSubalgebra ℂ E) :
    StarSubalgebra ℂ E := (iSup s).topologicalClosure

private lemma closedUnion_eq {E : Type} [CStarAlgebra E] (s : ℕ → StarSubalgebra ℂ E)
    (hs : Monotone s) : (closedUnion s : Set E) = closure (⋃ n, (s n : Set E)) := by
  rw [closedUnion, StarSubalgebra.topologicalClosure_coe,
    StarSubalgebra.coe_iSup_of_directed hs.directed_le]

/-- The prescribed limit model, with the quotient by norm-null families, the isometric
connecting maps and the closed union of their stage images. -/
public def inductiveModel : InductiveModel c where
  step := step c
  step_apply := step_apply c
  step_injective := step_injective c
  map_norm := seq_norm c
  quotientCStar := quotientStructure c
  mk_zero := map_zero (projection c)
  mk_add := map_add (projection c)
  mk_smul := map_smul (projection c)
  mk_mul := map_mul (projection c)
  mk_star := map_star (projection c)
  mk_one := map_one (projection c)
  norm_mk := limsup_norm c
  stage := stageMap c
  stage_apply _ _ := rfl
  limitAlgebra := closedUnion fun n => (stageMap c n).range
  limit_carrier := by
    rw [closedUnion_eq _ (nested c)]
    congr 1
    ext x
    rw [Set.mem_iUnion]
    rfl

end SpecifiedJiangSuModelsWanted
