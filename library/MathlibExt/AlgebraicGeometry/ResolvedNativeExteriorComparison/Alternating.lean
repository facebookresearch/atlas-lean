/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

/-!
# Splitting exterior multiplication

For a simplicial de Rham model over a simplicial commutative `k`-algebra, the tensor
swap interchanges the two one-forms. When the commutative ring `k` is a ℚ-algebra,
the alternating section splits exterior multiplication after normalization. The
resulting projector is half the difference of the identity and the normalized swap.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (M : SimplicialDRModel R)
    {n : SimplexCategoryᵒᵖ}

local notation "U" => family M 1
local notation "V" => family M 2
local notation "Y" => Family.tensor U U
local notation "t" => Family.tmul U U

/-- For a simplicial de Rham model over a simplicial commutative algebra, swap the factors in
the levelwise tensor square of one-forms. -/
def swap : (Y).Hom Y := Family.lift (t).transpose

/-- In a simplicial de Rham model over a simplicial commutative algebra, the swap interchanges
the entries of each pure tensor of one-forms. -/
theorem swap_apply (x y : (U).val.obj n) :
    (swap M).val.app n ((t).app n x y) = (t).app n y x :=
  Family.lift_tmul (t).transpose x y

private def differential (n : SimplexCategoryᵒᵖ) :
    Ω[R.obj n⁄k] ≃ₗ[R.obj n] (U).val.obj n :=
  ((equiv M 1 n).trans (exteriorPower.oneEquiv _ _)).symm

private theorem project_word (v : Fin 2 → Ω[R.obj n⁄k]) :
    equiv M 2 n ((project M).val.app n ((t).app n
      (differential M n (v 0)) (differential M n (v 1)))) = exteriorPower.ιMulti _ 2 v := by
  rw [project_apply]
  simp only [differential, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
  have hv : Fin.append (fun _ : Fin 1 ↦ v 0) (fun _ : Fin 1 ↦ v 1) = v := by
    funext i
    fin_cases i <;> rfl
  refine Subtype.ext ((ExteriorAlgebra.ιMulti_mul_ιMulti
    (fun _ : Fin 1 ↦ v 0) (fun _ : Fin 1 ↦ v 1)).trans ?_)
  exact congrArg (ExteriorAlgebra.ιMulti (R.obj n) 2) hv

private def skew (n : SimplexCategoryᵒᵖ) :
    Ω[R.obj n⁄k] [⋀^Fin 2]→ₗ[R.obj n] (Y).val.obj n where
  toFun v := (t).app n (differential M n (v 0)) (differential M n (v 1)) -
    (t).app n (differential M n (v 1)) (differential M n (v 0))
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, LinearMap.add_apply] <;> abel
  map_update_smul' v i r x := by
    fin_cases i <;> simp [Function.update, LinearMap.smul_apply, smul_sub]
  map_eq_zero_of_eq' v i j he hne := by
    fin_cases i <;> fin_cases j <;> simp_all

private theorem project_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((project M).val.app n) := by
  suffices hs : Function.Surjective
      ((equiv M 2 n).toLinearMap.comp ((project M).app n)) by
    intro z
    obtain ⟨x, hx⟩ := hs (equiv M 2 n z)
    exact ⟨x, (equiv M 2 n).injective hx⟩
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← exteriorPower.ιMulti_span (R.obj n) 2 (Ω[R.obj n⁄k]), Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact ⟨_, project_word M v⟩

private theorem project_swap (z : (Y).val.obj n) :
    (project M).val.app n ((swap M).val.app n z) = -(project M).val.app n z := by
  induction z using Family.tensor_induction with
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | tmul x y =>
    obtain ⟨x, rfl⟩ := (differential M n).surjective x
    obtain ⟨y, rfl⟩ := (differential M n).surjective y
    apply (equiv M 2 n).injective
    rw [swap_apply, map_neg]
    let v : Fin 2 → Ω[R.obj n⁄k] := ![x, y]
    erw [project_word M (n := n) (v ∘ Equiv.swap 0 1), project_word M (n := n) v]
    exact (exteriorPower.ιMulti _ 2).map_swap v (by decide : (0 : Fin 2) ≠ 1)

variable [Algebra ℚ k]
local notation "h" => algebraMap ℚ k (1 / 2 : ℚ)

private def split (n : SimplexCategoryᵒᵖ) : (V).val.obj n ⟶ (Y).val.obj n :=
  ModuleCat.ofHom (h • (((exteriorPower.alternatingMapLinearEquiv (skew M n)).comp
    (equiv M 2 n).toLinearMap).restrictScalars k))

private theorem split_project (z : (Y).val.obj n) :
    split M n ((project M).val.app n z) = h • (z - (swap M).val.app n z) := by
  induction z using Family.tensor_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_sub_add_comm, smul_add]
  | tmul x y =>
    obtain ⟨x, rfl⟩ := (differential M n).surjective x
    obtain ⟨y, rfl⟩ := (differential M n).surjective y
    change h • (exteriorPower.alternatingMapLinearEquiv (skew M n))
      (equiv M 2 n ((project M).val.app n _)) = _
    erw [project_word M (n := n) ![x, y], exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      swap_apply]
    rfl

private theorem project_split (z : (V).val.obj n) :
    (project M).val.app n (split M n z) = z := by
  obtain ⟨x, rfl⟩ := project_surjective M n z
  have hh : h + h = 1 := by rw [← map_add]; norm_num
  rw [split_project, map_smul, map_sub, project_swap, sub_neg_eq_add, smul_add, ← add_smul,
    hh, one_smul]

/-- For a simplicial de Rham model over a simplicial commutative algebra with commutative
ℚ-algebra base, half the alternating tensor on Kähler differentials gives a simplicial map from
two-forms to the tensor square of one-forms. -/
@[no_expose] def alternating : (V).val ⟶ (Y).val where
  app := split M
  naturality n m f := by
    ext z
    obtain ⟨x, rfl⟩ := project_surjective M n z
    simp only [ModuleCat.comp_apply, ← NatTrans.naturality_apply (project M).val,
      split_project, map_smul, map_sub, NatTrans.naturality_apply (swap M).val]

/-- For a simplicial de Rham model over a simplicial commutative algebra with commutative
ℚ-algebra base, the normalized alternating section is a right inverse to normalized exterior
multiplication. -/
theorem alternating_project :
    Moore.map (alternating M) ≫ Moore.map (project M).val = 𝟙 _ := by
  ext i x
  by_cases hi : 0 < i
  · rw [Moore.pos hi x, map_zero, map_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply Moore.incl_injective (V).val n
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, Moore.incl_map, Moore.incl_map]
  exact project_split M _

/-- For a simplicial de Rham model over a simplicial commutative algebra with commutative
ℚ-algebra base, exterior multiplication followed by its section on the normalized tensor square
gives half the identity minus half the normalized swap. -/
theorem project_alternating :
    Moore.map (project M).val ≫ Moore.map (alternating M) =
      h • (𝟙 _ - Moore.map (swap M).val) := by
  ext i x
  by_cases hi : 0 < i
  · rw [Moore.pos hi x, map_zero, map_zero]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply Moore.incl_injective (Y).val n
  change Moore.incl _ n ((Moore.map (alternating M)).f _
    ((Moore.map (project M).val).f _ x)) =
    Moore.incl _ n (h • (x - (Moore.map (swap M).val).f _ x))
  rw [Moore.incl_map, Moore.incl_map, map_smul, map_sub, Moore.incl_map]
  exact split_project M _

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms
