/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Dimension comparison for equivariant maps of square-summable functions
-/

@[expose] public section

noncomputable section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

-- Complex square-summable functions on a discrete set.
abbrev Sq (X : Type) := lp (fun _ : X => ℂ) 2

variable {X Y H I J : Type}

open scoped InnerProductSpace ComplexOrder ENNReal
open ContinuousLinearMap

section Polar

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem dense_factor (P : E →L[ℂ] E) (T : E →L[ℂ] F)
    (hp : DenseRange P) (hn : ∀ x, ‖P x‖ = ‖T x‖) :
    ∃ A : E →ₗᵢ[ℂ] F, ∀ x, A (P x) = T x := by
  let S := P.toLinearMap.range
  obtain ⟨g, hg⟩ := P.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    P.toLinearMap.range_rangeRestrict
  have hPg (y : S) : P (g y) = y.val := congrArg Subtype.val (LinearMap.congr_fun hg y)
  let L : S →ₗᵢ[ℂ] F :=
    { T.toLinearMap.comp g with norm_map' := fun y => (hn _).symm.trans (congrArg norm (hPg y)) }
  have hd : DenseRange S.subtypeL := by
    intro x
    apply closure_mono (s := Set.range P) _ (hp x)
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨P a, ⟨a, rfl⟩⟩, rfl⟩
  let U := L.toContinuousLinearMap.extend S.subtypeL
  have hu (y : S) : U (S.subtypeL y) = L y :=
    L.toContinuousLinearMap.extend_eq hd S.subtypeₗᵢ.isometry.isUniformInducing y
  have hu' (x : E) : U (P x) = T x := by
    let y : S := ⟨P x, ⟨x, rfl⟩⟩
    refine (hu y).trans ?_
    change T (g y) = T x
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← hn, map_sub, hPg]
    simp [y]
  have hn' (x : E) : ‖U x‖ = ‖x‖ := by
    refine hp.induction_on x (isClosed_eq U.continuous.norm continuous_norm) fun a => ?_
    rw [hu', hn]
  exact ⟨⟨U.toLinearMap, hn'⟩, hu'⟩

private theorem polar (T : E →L[ℂ] F) (ht : Function.Injective T) :
    ∃ A : E →ₗᵢ[ℂ] F, ∀ (U : E ≃ₗᵢ[ℂ] E) (V : F ≃ₗᵢ[ℂ] F),
      (∀ x, T (U x) = V (T x)) → ∀ x, A (U x) = V (A x) := by
  let B := adjoint T ∘L T
  have hB : 0 ≤ B := nonneg_iff_isPositive.mpr T.isPositive_adjoint_comp_self
  let P := CFC.sqrt B
  have hp : 0 ≤ P := CFC.sqrt_nonneg B
  have hpp : P * P = B := CFC.sqrt_mul_sqrt_self B hB
  have hs : adjoint P = P := (nonneg_iff_isPositive.mp hp).isSelfAdjoint
  have hn : ∀ x, ‖P x‖ = ‖T x‖ := by
    intro x
    have he : ⟪P x, P x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
      rw [← adjoint_inner_right, ← adjoint_inner_right T, hs]
      exact congrArg (inner ℂ x) (DFunLike.congr_fun hpp x)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    exact_mod_cast he
  have hi : Function.Injective P := by
    intro x y h
    apply ht
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← hn, map_sub, h, sub_self, norm_zero]
  have hd : DenseRange P := by
    have h : P.toLinearMap.range.topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range, hs]
      exact LinearMap.ker_eq_bot.mpr hi
    intro x
    change x ∈ P.toLinearMap.range.topologicalClosure
    rw [h]; trivial
  obtain ⟨A, hA⟩ := dense_factor P T hd hn
  refine ⟨A, fun U V hu x => ?_⟩
  have hb : U.conjStarAlgEquiv B = B := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← U.apply_symm_apply z,
      ← U.apply_symm_apply y]
    simp only [U.symm_apply_apply, U.inner_map_map, B, comp_apply, adjoint_inner_right,
      hu, V.inner_map_map]
  have he : P = U.conjStarAlgEquiv P := by
    refine CFC.sqrt_unique (a := B) (b := U.conjStarAlgEquiv P) ?_ ?_
    · rw [← map_mul, hpp, hb]
    · have hpos := CFC.sqrt_mul_sqrt_self P hp
      have hself : star (CFC.sqrt P) = CFC.sqrt P :=
        (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSelfAdjoint
      have hrep : U.conjStarAlgEquiv P = star (U.conjStarAlgEquiv (CFC.sqrt P)) *
          U.conjStarAlgEquiv (CFC.sqrt P) := by rw [← map_star, hself, ← map_mul, hpos]
      rw [hrep]
      exact star_mul_self_nonneg _
  have hc : ∀ x, U (P x) = P (U x) := by
    intro z
    have h := DFunLike.congr_fun he (U z)
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, eq_comm] at h
  refine hd.induction_on x (isClosed_eq (A.continuous.comp U.continuous)
    (V.continuous.comp A.continuous)) fun a => ?_
  rw [hc, hA, hA, hu]

end Polar

-- The sum of squared coordinate norms is the squared Hilbert norm.
theorem sq_hasSum (x : Sq X) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

-- Square summability in terms of the squared norms of the coordinates.
theorem sq_mem {f : X → ℂ} : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  simpa using (memℓp_gen_iff (p := 2) (E := fun _ : X => ℂ) (by norm_num) (f := f))

-- Pullback along a permutation as an isometric linear equivalence.
def sqPerm (e : Equiv.Perm X) : Sq X ≃ₗᵢ[ℂ] Sq X where
  toFun v := ⟨fun i => v (e i), sq_mem.mpr ((sq_hasSum v).summable.comp_injective e.injective)⟩
  invFun v := ⟨fun i => v (e.symm i), sq_mem.mpr
    ((sq_hasSum v).summable.comp_injective e.symm.injective)⟩
  left_inv v := Subtype.ext (funext fun i => congrArg v (e.apply_symm_apply i))
  right_inv v := Subtype.ext (funext fun i => congrArg v (e.symm_apply_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (sq_hasSum _).unique (e.hasSum_iff.mpr (sq_hasSum v))

-- The pullback evaluates at the permuted coordinate.
theorem sqPerm_apply (e : Equiv.Perm X) (v : Sq X) (i : X) : sqPerm e v i = v (e i) := rfl

private theorem sq_sum_reindex [Fintype I] (x : Sq X) (e : I × H → X)
    (he : Function.Bijective e) : ‖x‖ ^ 2 = ∑ i, ∑' h : H, ‖x (e (i, h))‖ ^ 2 := by
  have h := (Equiv.ofBijective e he).hasSum_iff.mpr (sq_hasSum x)
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  rfl

private theorem sq_sum_le [Fintype I] (x : Sq X) (e : I × H → X)
    (he : Function.Injective e) : (∑ i, ∑' h : H, ‖x (e (i, h))‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have h : Summable (fun j => ‖x (e j)‖ ^ 2) := (sq_hasSum x).summable.comp_injective he
  have hle := Summable.tsum_le_tsum_of_inj (f := fun j => ‖x (e j)‖ ^ 2)
    (g := fun i => ‖x i‖ ^ 2) e he (fun i _ => sq_nonneg ‖x i‖)
    (fun _ => le_rfl) h (sq_hasSum x).summable
  rw [h.tsum_prod, tsum_fintype, (sq_hasSum x).tsum_eq] at hle
  exact hle

private theorem sq_compare [Fintype I] [Fintype J]
    (a : I × H → X) (b : J × H → Y) (ha : Function.Injective a) (hb : Function.Bijective b)
    (v : I → Sq Y) (u : J → Sq X) (hu : ∀ j, ‖u j‖ ≤ 1)
    (he : ∀ i j h, ‖v i (b (j, h))‖ = ‖u j (a (i, h))‖) :
    ∑ i, ‖v i‖ ^ 2 ≤ Fintype.card J := by
  simp_rw [fun i => sq_sum_reindex (v i) b hb, he]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _ : J, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          (sq_sum_le (u j) a ha).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hu j) 2)
       _ = _ := by simp

private theorem sq_adj_coord {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [DecidableEq X] (A : E →ₗᵢ[ℂ] Sq X) (x : X) (z : E) :
    ⟪adjoint A.toContinuousLinearMap (lp.single 2 x 1), z⟫_ℂ = A z x := by
  rw [adjoint_inner_left, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rfl

private theorem sq_adj_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [DecidableEq X] (A : E →ₗᵢ[ℂ] Sq X) (x : X) :
    ‖adjoint A.toContinuousLinearMap (lp.single 2 x 1)‖ ≤ 1 := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [adjoint.norm_map, lp.norm_single (by norm_num), norm_one, mul_one]
  exact A.norm_toContinuousLinearMap_le

-- A dimension bound for an equivariant injection on a closed subspace, for finite I and J.
theorem orbit_bound [Fintype I] [Fintype J]
    (p : H → Equiv.Perm X) (q : H → Equiv.Perm Y)
    (a : I → X) (b : J → Y)
    (ha : Function.Injective (fun z : I × H => p z.2 (a z.1)))
    (hb : Function.Bijective (fun z : J × H => q z.2 (b z.1)))
    (W : Submodule ℂ (Sq X)) [CompleteSpace W]
    (T : W →L[ℂ] Sq Y) (hinj : Function.Injective T)
    (hinter : ∀ h : H, ∃ U : W ≃ₗᵢ[ℂ] W, ∀ w : W,
      (∀ x, (U w).val x = w.val (p h x)) ∧ (∀ y, T (U w) (q h y) = T w y))
    (w : I → W) (C : ℝ) (hC : ∀ i, ‖w i‖ ≤ C) :
    ∑ i, ‖(w i).val (a i)‖ ^ 2 ≤ C ^ 2 * Fintype.card J := by
  classical
  obtain ⟨A, hA⟩ := polar T hinj
  let v : I → W := fun i => adjoint W.subtypeₗᵢ.toContinuousLinearMap (lp.single 2 (a i) 1)
  let z : J → W := fun j => adjoint A.toContinuousLinearMap (lp.single 2 (b j) 1)
  have hv : ∀ i (x : W), ⟪v i, x⟫_ℂ = x.val (a i) := fun i x =>
    sq_adj_coord W.subtypeₗᵢ _ x
  have hA' (h : H) : ∃ U : W ≃ₗᵢ[ℂ] W, ∀ x : W,
      (∀ t, (U x).val t = x.val (p h t)) ∧ (∀ y, A (U x) (q h y) = A x y) := by
    obtain ⟨U, hU⟩ := hinter h
    have ht : ∀ x, T (U x) = sqPerm (q h).symm (T x) := by
      intro x
      apply Subtype.ext
      funext i
      obtain ⟨y, rfl⟩ := (q h).surjective i
      change T (U x) (q h y) = sqPerm (q h).symm (T x) (q h y)
      rw [(hU x).2, sqPerm_apply, Equiv.symm_apply_apply]
    exact ⟨U, fun x => ⟨(hU x).1, fun y => by
      rw [hA U _ ht x, sqPerm_apply, Equiv.symm_apply_apply]⟩⟩
  have hsum : ∑ i, ‖A (v i)‖ ^ 2 ≤ Fintype.card J := by
    refine sq_compare _ _ ha hb (fun i => A (v i)) (fun j => (z j).val)
      (fun j => sq_adj_norm A (b j)) ?_
    intro i j h
    obtain ⟨U, hu⟩ := hA' h
    change ‖A (v i) (q h (b j))‖ = ‖(z j).val (p h (a i))‖
    have he := (hu (U.symm (v i))).2 (b j)
    rw [U.apply_symm_apply] at he
    rw [he, ← (hu (z j)).1, ← hv, ← sq_adj_coord]
    change ‖⟪z j, U.symm (v i)⟫_ℂ‖ = ‖⟪v i, U (z j)⟫_ℂ‖
    rw [← U.inner_map_map (z j), U.apply_symm_apply, norm_inner_symm]
  calc
    _ ≤ ∑ i, C ^ 2 * ‖A (v i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [A.norm_map, ← mul_pow, ← hv]
      rw [mul_comm C]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (norm_inner_le_norm (𝕜 := ℂ) (v i) (w i)).trans
        (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
