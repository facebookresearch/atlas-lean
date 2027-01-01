/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.OrbitBound

/-!
# Coordinate maps on square-summable functions
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

variable {X Y G I J : Type}

open scoped ENNReal

private theorem sq_sel_le (x : Sq X) (e : Y → X) (he : Function.Injective e) :
    (∑' i, ‖x (e i)‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have h := (sq_hasSum x).summable.comp_injective he
  exact ((Summable.tsum_le_tsum_of_inj (f := fun j => ‖x (e j)‖ ^ 2)
    (g := fun i => ‖x i‖ ^ 2) e he (fun i _ => sq_nonneg ‖x i‖)
    (fun _ => le_rfl) h (sq_hasSum x).summable).trans_eq (sq_hasSum x).tsum_eq)

-- Restriction along an injection of index sets.
def sqSel (e : Y → X) (he : Function.Injective e) : Sq X →L[ℂ] Sq Y :=
  let f : Sq X →ₗ[ℂ] Sq Y :=
    { toFun := fun x => ⟨fun i => x (e i), sq_mem.mpr
        ((sq_hasSum x).summable.comp_injective he)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  f.mkContinuous 1 fun x => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (sq_hasSum (f x)).tsum_eq]
    exact sq_sel_le x e he

-- Evaluation of the restriction along an injection.
theorem sqSel_apply (e : Y → X) (he : Function.Injective e) (x : Sq X) (i : Y) :
    sqSel e he x i = x (e i) := rfl

private theorem sqSel_norm (e : Y → X) (he : Function.Injective e) (x : Sq X) :
    ‖sqSel e he x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (sq_hasSum (sqSel e he x)).tsum_eq]
  exact sq_sel_le x e he

-- Projection to one row, with the adjoint giving insertion into that row.
def coord (i : I) : Sq (I × G) →L[ℂ] Sq G := sqSel (Prod.mk i) (fun _ _ h => (Prod.mk.inj h).2)

private theorem coord_apply (i : I) (v : Sq (I × G)) (g : G) : coord i v g = v (i, g) := rfl

open ContinuousLinearMap
open scoped InnerProductSpace

-- Insertion into one row as the adjoint of coordinate projection.
def injectRow (i : I) : Sq G →L[ℂ] Sq (I × G) := adjoint (coord i)

-- Row insertion is zero on all other rows.
theorem injectRow_apply [DecidableEq I] (i : I) (v : Sq G) (j : I) (g : G) :
    injectRow i v (j, g) = if i = j then v g else 0 := by
  classical
  let d : Sq (I × G) := lp.single 2 (j, g) 1
  have he : injectRow i v (j, g) = ⟪coord i d, v⟫_ℂ := by
    rw [← adjoint_inner_right]
    simp only [d, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    rfl
  rw [he]
  by_cases h : i = j
  · have h' : coord i d = lp.single 2 g 1 := by
      apply lp.ext
      funext x
      simp [d, coord_apply, lp.single_apply, Pi.single_apply, h]
    rw [h', lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, ite_eq_left h]
  · have h' : coord i d = 0 := by
      apply lp.ext
      funext x
      simp [d, coord_apply, lp.single_apply, h]
    rw [h', inner_zero_left, ite_eq_right h]

-- Assemble a finite family of square-summable rows.
def rows [Fintype I] (v : I → Sq G) : Sq (I × G) := ∑ i, injectRow i (v i)

-- The assembled function agrees with the specified function on each row.
theorem rows_apply [Fintype I] (v : I → Sq G) (i : I) (g : G) : rows v (i, g) = v i g := by
  classical
  simp only [rows, lp.coeFn_sum, Finset.sum_apply, injectRow_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

-- A permutation preserving a subspace in both directions acts isometrically on it.
theorem sqPerm_sub (p : Equiv.Perm X) (W : Submodule ℂ (Sq X))
    (hp : ∀ v ∈ W, sqPerm p v ∈ W) (hq : ∀ v ∈ W, sqPerm p.symm v ∈ W) :
    ∃ U : W ≃ₗᵢ[ℂ] W, ∀ x : W, (U x).val = sqPerm p x.val := by
  let U : W ≃ₗᵢ[ℂ] W :=
    { toFun := fun v => ⟨sqPerm p v, hp _ v.2⟩
      invFun := fun v => ⟨sqPerm p.symm v, hq _ v.2⟩
      left_inv := fun v => Subtype.ext ((sqPerm p).symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext ((sqPerm p).apply_symm_apply v.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun v => (sqPerm p).norm_map v.val }
  exact ⟨U, fun _ => rfl⟩

-- Keep only coordinates in a prescribed subset.
def mask (s : Set X) (v : Sq X) : Sq X := by
  classical
  refine ⟨s.indicator v, sq_mem.mpr ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (sq_hasSum v).summable
  by_cases h : i ∈ s <;> simp [h]

-- Coordinate formula for restriction by an indicator.
theorem mask_apply (s : Set X) (v : Sq X) (i : X) : mask s v i = s.indicator v i := rfl

-- Discarding coordinates does not increase the Hilbert norm.
theorem mask_norm (s : Set X) (v : Sq X) : ‖mask s v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (sq_hasSum (mask s v)).tsum_eq,
    ← (sq_hasSum v).tsum_eq]
  refine (sq_hasSum _).summable.tsum_le_tsum (fun i => ?_) (sq_hasSum _).summable
  by_cases h : i ∈ s <;> simp [mask_apply, h]

-- The adjoint of restriction reproduces the original entries on the image.
theorem sqPush_apply (e : Y → X) (he : Function.Injective e) (v : Sq Y) (i : Y) :
    adjoint (sqSel e he) v (e i) = v i := by
  classical
  have h : sqSel e he (lp.single 2 (e i) 1) = lp.single 2 i 1 := by
    apply lp.ext
    funext j
    simp only [sqSel_apply, lp.single_apply, Pi.single_apply, he.eq_iff]
  have h' := adjoint_inner_right (sqSel e he) (lp.single 2 (e i) 1) v
  simpa only [h, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using h'

-- The adjoint of restriction vanishes off the image.
theorem sqPush_zero (e : Y → X) (he : Function.Injective e) (v : Sq Y) (i : X)
    (hi : i ∉ Set.range e) : adjoint (sqSel e he) v i = 0 := by
  classical
  have h : sqSel e he (lp.single 2 i 1) = 0 := by
    apply lp.ext
    funext j
    have hne : e j ≠ i := fun h => hi ⟨j, h⟩
    simp [sqSel_apply, lp.single_apply, hne]
  have h' := adjoint_inner_right (sqSel e he) (lp.single 2 i 1) v
  simpa only [h, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
    inner_zero_left] using h'

-- Left multiplication on the group coordinate of a product.
def leftPerm [Group G] (I : Type) (g : G) : Equiv.Perm (I × G) :=
  Equiv.prodCongr (Equiv.refl I) (Equiv.mulLeft g)

-- The first coordinate is fixed and the second is multiplied on the left.
theorem leftPerm_apply [Group G] (i : I) (g x : G) : leftPerm I g (i, x) = (i, g * x) := rfl

-- The inverse permutation is given by the inverse group element.
theorem leftPerm_symm [Group G] (I : Type) (g : G) :
    (leftPerm I g).symm = leftPerm I g⁻¹ := by
  apply Equiv.ext
  rintro ⟨i, x⟩
  apply (leftPerm I g).injective
  rw [Equiv.apply_symm_apply, leftPerm_apply, leftPerm_apply, mul_inv_cancel_left]

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
