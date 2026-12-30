/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.WeightedVoteVCDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# VC dimension of positive sets of a linear space of functions

`exists_shattered_positiveClass_iff` characterises the sizes of shattered finite
sets, including for infinite-dimensional spaces where `vcDim` returns zero.
`homogeneousHalfspaceClass_vcDim` gives the dimension and a shattering witness
for homogeneous halfspaces.
For affine halfspaces the companion results are `halfspaceClass_vcDim` and
`halfspaceClass_shatters` in `HalfspaceVCDim`, with `halfspaceWitness` consisting
of the origin and the standard basis.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open Module

variable {X : Type*} (F : Submodule ℝ (X → ℝ))

/-- The classifiers of the form `x ↦ [f x > 0]` with `f` in the real function space `F`.
In particular a zero value gives the label `false`. -/
noncomputable def positiveClass : ConceptClass X Bool :=
  Set.range fun f : F => fun x => decide (0 < f.val x)

private theorem shatters_of_interpolation {s : Set X}
    (h : ∀ y : X → ℝ, ∃ f : F, ∀ x ∈ s, f.val x = y x) :
    SetShatters (positiveClass F) s := by
  classical
  intro t ht
  obtain ⟨f, hf⟩ := h (fun x => if x ∈ t then 1 else 0)
  refine ⟨_, ⟨f, rfl⟩, ?_⟩
  ext x
  by_cases hx : x ∈ s
  · by_cases hxt : x ∈ t <;> simp [hx, hf x hx, hxt]
  · simp [hx, mt (@ht x) hx]

-- A kernel vector lets us prescribe a new value without changing the old ones.
private theorem exists_interpolating_finset (n : ℕ) (hn : n ≤ Module.rank ℝ F) :
    ∃ s : Finset X, s.card = n ∧ ∀ y : X → ℝ, ∃ f : F, ∀ x ∈ s, f.val x = y x := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, fun _ => ⟨0, by simp⟩⟩
  | succ n ih =>
    rw [Nat.cast_succ, Cardinal.natCast_add_one_le_iff] at hn
    obtain ⟨s, hs, h⟩ := ih hn.le
    let E : F →ₗ[ℝ] (s → ℝ) := (LinearMap.funLeft ℝ ℝ Subtype.val).comp F.subtype
    have hker : E.ker ≠ ⊥ := by
      intro hk
      have hle := E.rank_le_of_injective (LinearMap.ker_eq_bot.mp hk)
      rw [← Module.finrank_eq_rank ℝ (s → ℝ), Module.finrank_pi, Fintype.card_coe, hs] at hle
      exact hn.not_ge hle
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hgs (x) (hx : x ∈ s) : g.val x = 0 := congrFun (LinearMap.mem_ker.mp hg) ⟨x, hx⟩
    obtain ⟨a, ha⟩ : ∃ a, g.val a ≠ 0 := by
      by_contra! hz
      exact hg0 (Subtype.ext (funext hz))
    refine ⟨insert a s, (Finset.card_insert_of_notMem (mt (hgs a) ha)).trans (by rw [hs]), ?_⟩
    intro y
    obtain ⟨f, hf⟩ := h y
    refine ⟨f + ((y a - f.val a) / g.val a) • g, fun x hx => ?_⟩
    change f.val x + (y a - f.val a) / g.val a * g.val x = y x
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [div_mul_cancel₀ _ ha, add_sub_cancel]
    · rw [hgs x hx, mul_zero, add_zero, hf x hx]

private theorem independent_eval_of_shatters {s : Finset X}
    (hs : SetShatters (positiveClass F) ↑s) :
    LinearIndependent ℝ (fun i : s => (LinearMap.proj i.val).comp F.subtype) := by
  let e : s → Dual ℝ F := fun i => (LinearMap.proj i.val).comp F.subtype
  -- No relation has a positive coefficient: realize exactly the positive indices.
  have hle (c : s → ℝ) (hc : ∑ i, c i • e i = 0) (j : s) : c j ≤ 0 := by
    by_contra! hj
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := hs (Subtype.val '' {i : s | 0 < c i}) Set.image_val_subset
    have hsign (i : s) : 0 < f.val i ↔ 0 < c i := by
      simpa [i.property, Set.mem_image, Subtype.val_injective.eq_iff] using Set.ext_iff.mp hf i.val
    have hz : ∑ i : s, c i * f.val i = 0 := by
      simpa [LinearMap.sum_apply, e] using DFunLike.congr_fun hc f
    apply hz.not_gt
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, mul_pos hj ((hsign j).2 hj)⟩
    by_cases hi : 0 < c i
    · exact (mul_pos hi ((hsign i).2 hi)).le
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hi) (not_lt.mp (mt (hsign i).1 hi))
  change LinearIndependent ℝ e
  refine Fintype.linearIndependent_iff.mpr fun c hc i => le_antisymm (hle c hc i) ?_
  have hneg : ∑ j, (-c) j • e j = 0 := by
    rw [← neg_zero, ← hc, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => neg_smul (c j) (e j)
  simpa using hle (-c) hneg i

/-- For any real vector subspace `F` of the functions on `X`, its strict positive sets
shatter an `n`-point set exactly when `n` is at most the rank of `F`. In particular an
infinite-dimensional space gives shattered finite sets of every size. -/
theorem exists_shattered_positiveClass_iff (n : ℕ) :
    (∃ s : Finset X, s.card = n ∧ SetShatters (positiveClass F) ↑s) ↔ n ≤ Module.rank ℝ F := by
  constructor
  · rintro ⟨s, rfl, hs⟩
    by_contra! h
    have := Module.rank_lt_aleph0_iff.mp (h.trans Cardinal.natCast_lt_aleph0)
    have hle := (independent_eval_of_shatters F hs).fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hle
    rw [← Module.finrank_eq_rank] at h
    exact h.not_ge (Nat.cast_le.mpr hle)
  · intro hn
    obtain ⟨s, hs, h⟩ := exists_interpolating_finset F n hn
    exact ⟨s, hs, shatters_of_interpolation F h⟩

/-- If `F` is a finite-dimensional real vector subspace of the functions `X → ℝ`, the
class of its strict positive sets has finite VC dimension equal to the dimension of `F`,
including when this dimension is zero. -/
theorem vcDim_positiveClass [FiniteDimensional ℝ F] :
    HasFiniteVCDim (positiveClass F) ∧ vcDim (positiveClass F) = finrank ℝ F := by
  have h (n : ℕ) : (∃ s : Finset X, s.card = n ∧ SetShatters (positiveClass F) ↑s) ↔
      n ≤ finrank ℝ F := by
    rw [exists_shattered_positiveClass_iff, ← Module.finrank_eq_rank, Nat.cast_le]
  have hmax : IsGreatest {n : ℕ | ∃ s : Finset X, s.card = n ∧ SetShatters (positiveClass F) ↑s}
      (finrank ℝ F) := ⟨(h _).2 le_rfl, fun n => (h n).1⟩
  exact ⟨hmax.bddAbove, hmax.csSup_eq⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : V →ₗ[ℝ] (X → ℝ))

/-- For a linear map `Φ` into the real functions on `X`, the positive sets of its image
are exactly the classifiers `x ↦ [Φ v x > 0]` as the parameter `v` varies.
This is a special case of Mathlib's `Function.Surjective.range_comp`. -/
theorem positiveClass_range :
    positiveClass Φ.range = {c | ∃ v, c = fun x => decide (0 < Φ v x)} := by
  rw [positiveClass, ← Φ.surjective_rangeRestrict.range_comp]
  ext c
  exact exists_congr fun _ => eq_comm

variable [FiniteDimensional ℝ V]

/-- For a linear parametrisation by a finite-dimensional real space `V`, the size of
every finite sample shattered by the strict positive sets of `Φ v` is at most the
dimension of the image of `Φ`, which is at most the dimension of `V`. -/
theorem positiveClass_range_card_le {s : Finset X}
    (hs : SetShatters (positiveClass Φ.range) ↑s) :
    s.card ≤ finrank ℝ Φ.range ∧ finrank ℝ Φ.range ≤ finrank ℝ V := by
  have h := (exists_shattered_positiveClass_iff Φ.range s.card).1 ⟨s, rfl, hs⟩
  rw [← Module.finrank_eq_rank, Nat.cast_le] at h
  exact ⟨h, Φ.finrank_range_le⟩

/-- Suppose `Φ` is linear on a real space of dimension `n` and evaluating `Φ v` at
`n` points is surjective onto `ℝⁿ`. Then the image has dimension `n`, its strict
positive sets have finite VC dimension `n`, and they shatter those points. -/
theorem vcDim_positiveClass_range_of_surjective {n : ℕ} (hd : finrank ℝ V = n) (x : Fin n → X)
    (h : Function.Surjective (fun v i => Φ v (x i))) :
    finrank ℝ Φ.range = n ∧ HasFiniteVCDim (positiveClass Φ.range) ∧
      vcDim (positiveClass Φ.range) = n ∧ SetShatters (positiveClass Φ.range) (Set.range x) := by
  let E := (LinearMap.funLeft ℝ ℝ x).comp Φ.range.subtype
  have hE : Function.Surjective E := by
    intro y
    obtain ⟨v, hv⟩ := h y
    exact ⟨Φ.rangeRestrict v, hv⟩
  have hdim : finrank ℝ Φ.range = n := by
    refine le_antisymm (Φ.finrank_range_le.trans_eq hd) ?_
    simpa using LinearMap.finrank_le_finrank_of_surjective hE
  obtain ⟨hfin, hvc⟩ := vcDim_positiveClass Φ.range
  refine ⟨hdim, hfin, hvc.trans hdim, shatters_of_interpolation _ ?_⟩
  intro y
  obtain ⟨f, hf⟩ := hE (y ∘ x)
  exact ⟨f, by rintro _ ⟨i, rfl⟩; exact congrFun hf i⟩

/-- Homogeneous halfspaces `w · x > 0` on `ℝᵈ` have finite VC dimension `d` and
shatter the standard basis, which is empty for `d = 0`. -/
theorem homogeneousHalfspaceClass_vcDim (d : ℕ) :
    HasFiniteVCDim (homogeneousHalfspaceClass d) ∧ vcDim (homogeneousHalfspaceClass d) = d ∧
      SetShatters (homogeneousHalfspaceClass d)
        (Set.range fun i : Fin d => Pi.single i (1 : ℝ)) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] ((Fin d → ℝ) → ℝ) := LinearMap.pi (dotProductBilin ℝ ℝ).flip
  have hclass : homogeneousHalfspaceClass d = positiveClass L.range := (positiveClass_range L).symm
  rw [hclass]
  refine (vcDim_positiveClass_range_of_surjective L (n := d) (by simp)
    (fun i => Pi.single i 1) ?_).2
  exact fun y => ⟨y, funext (dotProduct_single_one y)⟩

end Cslib.MachineLearning.PACLearning
