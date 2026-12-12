/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Hermitian matrices over finite fields by rank

A rank-`r` Hermitian matrix is determined by its image and a nonsingular Hermitian matrix on
that image, in chosen coordinates. To count nonsingular matrices, split on the first diagonal
entry. A nonzero entry gives a Schur complement. When the entry is zero, normalize the rest
of the first row to a coordinate vector and remove a nonsingular two-dimensional block.
-/

namespace Matrix.HermCount

section Image

open Module

variable {K : Type*} [Field K] {n r : ℕ}

/-- Choose coordinates on `W` and extend their inverse to the ambient space. -/
private theorem exists_frame (W : Submodule K (Fin n → K)) (hW : finrank K W = r) :
    ∃ (P : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin r) (Fin n) K),
      LinearMap.range P.mulVecLin = W ∧ L * P = 1 := by
  let e := (finBasisOfFinrankEq K W hW).equivFun.symm
  let p := W.subtype.comp e.toLinearMap
  obtain ⟨l, hl⟩ := p.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective))
  refine ⟨p.toMatrix', l.toMatrix', ?_, ?_⟩
  · change LinearMap.range (Matrix.toLin' p.toMatrix') = W
    rw [Matrix.toLin'_toMatrix']
    exact (LinearMap.range_comp_of_range_eq_top _ e.range).trans W.range_subtype
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]

section Frame

variable [StarRing K] (P : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin r) (Fin n) K)
  (hLP : L * P = 1)

include hLP

private theorem compress_expand (X : Matrix (Fin r) (Fin r) K) :
    L * (P * X * Pᴴ) * Lᴴ = X := by
  calc
    _ = (L * P) * X * (L * P)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = X := by simp [hLP]

private theorem expand_compress {A : Matrix (Fin n) (Fin n) K} (hA : A.IsHermitian)
    (hr : LinearMap.range A.mulVecLin = LinearMap.range P.mulVecLin) :
    P * (L * A * Lᴴ) * Pᴴ = A := by
  have h : P * L * A = A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : A *ᵥ x ∈ LinearMap.range P.mulVecLin := hr ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    change P *ᵥ y = A *ᵥ x at hy
    change (P * L * A) *ᵥ x = A *ᵥ x
    rw [← mulVec_mulVec, ← hy, mulVec_mulVec, Matrix.mul_assoc, hLP, Matrix.mul_one]
  calc
    _ = (P * L * A) * (P * L)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = A := by rw [h]; simpa only [conjTranspose_mul, hA.eq] using congrArg conjTranspose h

/-- `P` is injective and `Pᴴ` is surjective, so only `X` can shrink the image. -/
private theorem range_expand (X : Matrix (Fin r) (Fin r) K) :
    LinearMap.range (P * X * Pᴴ).mulVecLin = LinearMap.range P.mulVecLin ↔ X.det ≠ 0 := by
  have hleft : Function.LeftInverse L.mulVec P.mulVec := fun x ↦ by
    rw [mulVec_mulVec, hLP, one_mulVec]
  have hinj : Function.Injective P.mulVecLin := hleft.injective
  have htop : LinearMap.range Pᴴ.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr
    (mulVec_surjective_iff_exists_right_inverse.mpr ⟨Lᴴ, by
      rw [← conjTranspose_mul, hLP, conjTranspose_one]⟩)
  rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ htop, mulVecLin_mul,
    LinearMap.range_comp, ← Submodule.map_top P.mulVecLin,
    (Submodule.map_injective_of_injective hinj).eq_iff, LinearMap.range_eq_top]
  change Function.Surjective X.mulVec ↔ X.det ≠ 0
  rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end Frame

private theorem image_count [StarRing K] (W : Submodule K (Fin n → K)) (hW : finrank K W = r) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.IsHermitian ∧ LinearMap.range A.mulVecLin = W} =
      Nat.card {B : Matrix (Fin r) (Fin r) K // B.IsHermitian ∧ B.det ≠ 0} := by
  obtain ⟨P, L, rfl, hLP⟩ := exists_frame W hW
  apply Nat.card_congr
  refine {
    toFun := fun ⟨A, hA, hr⟩ ↦ ⟨L * A * Lᴴ, isHermitian_mul_mul_conjTranspose L hA, ?_⟩
    invFun := fun ⟨B, hB, hd⟩ ↦ ⟨P * B * Pᴴ, isHermitian_mul_mul_conjTranspose P hB,
      (range_expand P L hLP B).mpr hd⟩
    left_inv := fun ⟨_, hA, hr⟩ ↦ Subtype.ext (expand_compress P L hLP hA hr)
    right_inv := fun ⟨B, _, _⟩ ↦ Subtype.ext (compress_expand P L hLP B) }
  apply (range_expand P L hLP _).mp
  rwa [expand_compress P L hLP hA hr]

private theorem split_image (K : Type*) [Field K] [StarRing K] [Finite K] (n r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // A.IsHermitian ∧ A.rank = r} =
      MathlibExt.gaussBinom (Nat.card K) n r *
        Nat.card {B : Matrix (Fin r) (Fin r) K // B.IsHermitian ∧ B.det ≠ 0} := by
  classical
  let T := {W : Submodule K (Fin n → K) // finrank K W = r}
  let fiber (W : T) := {A : Matrix (Fin n) (Fin n) K //
    A.IsHermitian ∧ LinearMap.range A.mulVecLin = W.val}
  let e : (Σ W : T, fiber W) ≃ {A : Matrix (Fin n) (Fin n) K // A.IsHermitian ∧ A.rank = r} := {
    toFun := fun ⟨W, A, hA, hr⟩ ↦ ⟨A, hA, (show finrank K (LinearMap.range A.mulVecLin) = r by
      rw [hr]; exact W.2)⟩
    invFun := fun ⟨A, hA, hr⟩ ↦ ⟨⟨LinearMap.range A.mulVecLin, hr⟩, A, hA, rfl⟩
    left_inv := by
      rintro ⟨⟨W, hw⟩, A, hA, hr⟩
      change LinearMap.range A.mulVecLin = W at hr
      subst W
      rfl
    right_inv := fun _ ↦ rfl }
  let _ : Fintype T := Fintype.ofFinite T
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (fun W _ ↦ image_count W.1 W.2),
    Finset.card_univ, Fintype.card_eq_nat_card]
  congr 1
  simpa only [finrank_fin_fun] using Submodule.card_submodule_finrank_eq_gaussBinom K (Fin n → K) r

end Image

private abbrev Idx (n : ℕ) := Unit ⊕ (Unit ⊕ Fin n)

private def row {J K : Type*} (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) : J → K :=
  fun j => A (.inl ()) (.inr j)

private def std (n : ℕ) (K : Type*) [Field K] : Unit ⊕ Fin n → K :=
  Sum.elim (fun _ => 1) (fun _ => 0)

section StandardRow

variable {n : ℕ} {K : Type*} [Field K] [StarRing K]

private def pack (a : K) (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) :
    Matrix (Idx n) (Idx n) K
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inl _) => 1
  | .inl _, .inr (.inr _) => 0
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl _), .inr (.inl _) => a
  | .inr (.inl _), .inr (.inr j) => u j
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr (.inl _) => star (u i)
  | .inr (.inr i), .inr (.inr j) => C i j

private theorem hermitian_pack {a : K} (ha : star a = a) (u : Fin n → K)
    {C : Matrix (Fin n) (Fin n) K} (hC : C.IsHermitian) : (pack a u C).IsHermitian := by
  apply IsHermitian.ext
  rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) <;>
    first | exact hC.apply _ _ | simp [pack, ha]

private theorem row_pack (a : K) (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) :
    row (pack a u C) = std n K := by
  funext j
  cases j <;> rfl

private theorem det_pack (a : K) (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) :
    (pack a u C).det = -C.det := by
  let p : Idx n := .inl ()
  let q : Idx n := .inr (.inl ())
  -- After swapping columns p and q, both diagonal blocks split triangularly.
  let v : Matrix (Unit ⊕ Fin n) Unit K := fun i _ => Sum.elim (fun _ => a) (fun k => star (u k)) i
  let w : Matrix Unit (Fin n) K := fun _ j => u j
  have hs : (pack a u C).submatrix id (Equiv.swap p q) =
      fromBlocks (1 : Matrix Unit Unit K) 0 v (fromBlocks (1 : Matrix Unit Unit K) w 0 C) := by
    apply Matrix.ext
    rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) <;>
      simp [p, q, submatrix_apply, Equiv.swap_apply_def, pack, fromBlocks, v, w]
  have hd := det_permute' (Equiv.swap p q) (pack a u C)
  rw [hs, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at hd
  simpa [p, q, det_unique] using congrArg (fun x : K => -x) hd.symm

private def pivot (A : Matrix (Idx n) (Idx n) K) : K := A (.inr (.inl ())) (.inr (.inl ()))

private def tailRow (A : Matrix (Idx n) (Idx n) K) (j : Fin n) : K :=
  A (.inr (.inl ())) (.inr (.inr j))

private def corner (A : Matrix (Idx n) (Idx n) K) : Matrix (Fin n) (Fin n) K :=
  A.submatrix (fun i => .inr (.inr i)) (fun j => .inr (.inr j))

private theorem pack_parts {A : Matrix (Idx n) (Idx n) K} (h : A.IsHermitian)
    (hz : A (.inl ()) (.inl ()) = 0) (hr : row A = std n K) :
    pack (pivot A) (tailRow A) (corner A) = A := by
  have h₁ : A (.inl ()) (.inr (.inl ())) = 1 := congrFun hr (.inl ())
  have h₀ (j : Fin n) : A (.inl ()) (.inr (.inr j)) = 0 := congrFun hr (.inr j)
  apply Matrix.ext
  rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j))
  · exact hz.symm
  · exact h₁.symm
  · exact (h₀ _).symm
  · change 1 = A (.inr (.inl ())) (.inl ())
    simpa only [h₁, star_one] using h.apply (.inr (.inl ())) (.inl ())
  · rfl
  · rfl
  · change 0 = A (.inr (.inr i)) (.inl ())
    simpa only [h₀, star_zero] using h.apply (.inr (.inr i)) (.inl ())
  · exact h.apply _ _
  · rfl

private theorem std_count (K : Type*) [Field K] [StarRing K] (n : ℕ) :
    Nat.card {A : Matrix (Idx n) (Idx n) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = std n K} =
      Nat.card {a : K // star a = a} * Nat.card K ^ n *
        Nat.card {C : Matrix (Fin n) (Fin n) K // C.IsHermitian ∧ C.det ≠ 0} := by
  let e : {A : Matrix (Idx n) (Idx n) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = std n K} ≃
      ({a : K // star a = a} × (Fin n → K)) ×
        {C : Matrix (Fin n) (Fin n) K // C.IsHermitian ∧ C.det ≠ 0} := {
    toFun := fun ⟨A, ⟨h, hd⟩, hz, hr⟩ =>
      ⟨⟨⟨pivot A, h.apply _ _⟩, tailRow A⟩, corner A, h.submatrix _, by
        have he := det_pack (pivot A) (tailRow A) (corner A)
        rw [pack_parts h hz hr] at he
        simpa only [he, neg_ne_zero] using hd⟩
    invFun := fun ⟨⟨a, u⟩, C⟩ => ⟨pack a.val u C.val,
      ⟨hermitian_pack a.property u C.property.1, by
        simpa only [det_pack, neg_ne_zero] using C.property.2⟩,
      rfl, row_pack _ _ _⟩
    left_inv := fun ⟨_, ⟨h, _⟩, hz, hr⟩ => Subtype.ext (pack_parts h hz hr)
    right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin]

end StandardRow

section FirstRow

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

private theorem row_ne_zero (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K)
    (h₀ : A (.inl ()) (.inl ()) = 0) (hd : A.det ≠ 0) : row A ≠ 0 := by
  intro h
  apply hd (det_eq_zero_of_row_eq_zero (.inl ()) ?_)
  rintro (⟨⟩ | j)
  · exact h₀
  · exact congrFun h j

omit [Fintype J] [DecidableEq J] in
private theorem exists_row_equiv (u v : J → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ e : (J → K) ≃ₗ[K] (J → K), e u = v := by
  let a := LinearEquiv.toSpanNonzeroSingleton K (J → K) u hu
  let b := LinearEquiv.toSpanNonzeroSingleton K (J → K) v hv
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e, ?_⟩
  have h := (he (a 1)).symm
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [a, b] using h

/-- Right multiplication by the lower block acts on row coordinates as `e`. -/
private noncomputable def rowBlock (e : (J → K) ≃ₗ[K] (J → K)) :
    Matrix (Unit ⊕ J) (Unit ⊕ J) K :=
  fromBlocks 1 0 0 (LinearMap.toMatrix' e.toLinearMap).transpose

private theorem rowBlock_mul_inv (e : (J → K) ≃ₗ[K] (J → K)) :
    rowBlock e * rowBlock e.symm = 1 := by
  simp [rowBlock, fromBlocks_multiply, ← transpose_mul, ← LinearMap.toMatrix'_comp]

private theorem rowBlock_det_ne_zero (e : (J → K) ≃ₗ[K] (J → K)) :
    (rowBlock e).det ≠ 0 := by
  intro h
  simpa [det_mul, h] using congrArg Matrix.det (rowBlock_mul_inv e)

variable [StarRing K]

private theorem row_congr_apply (e : (J → K) ≃ₗ[K] (J → K))
    (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) :
    row ((rowBlock e).conjTranspose * A * rowBlock e) = e (row A) := by
  change _ = e.toLinearMap (row A)
  rw [← LinearMap.toMatrix'_mulVec e.toLinearMap (row A)]
  funext j
  simp [row, rowBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Fintype.sum_sum_type, mulVec, dotProduct, mul_comm]

private theorem corner_congr_apply (e : (J → K) ≃ₗ[K] (J → K))
    (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) :
    ((rowBlock e).conjTranspose * A * rowBlock e) (.inl ()) (.inl ()) = A (.inl ()) (.inl ()) := by
  simp [rowBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]

private theorem row_congr_cancel (e : (J → K) ≃ₗ[K] (J → K))
    (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) :
    (rowBlock e.symm).conjTranspose * ((rowBlock e).conjTranspose * A * rowBlock e) *
      rowBlock e.symm = A := by
  calc
    _ = (rowBlock e * rowBlock e.symm).conjTranspose * A * (rowBlock e * rowBlock e.symm) := by
      simp only [conjTranspose_mul, mul_assoc]
    _ = A := by simp [rowBlock_mul_inv]

private theorem row_count (u v : J → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = u} =
    Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = v} := by
  obtain ⟨e, he⟩ := exists_row_equiv u v hu hv
  let fiber (w : J → K) := {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
    (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = w}
  let transport {w z : J → K} (g : (J → K) ≃ₗ[K] (J → K)) (hg : g w = z)
      (a : fiber w) : fiber z :=
    ⟨(rowBlock g).conjTranspose * a.val * rowBlock g,
      ⟨isHermitian_conjTranspose_mul_mul _ a.property.1.1,
        by simp [det_mul, det_conjTranspose, rowBlock_det_ne_zero, a.property.1.2]⟩,
      (corner_congr_apply g a.val).trans a.property.2.1,
      by rw [row_congr_apply, a.property.2.2, hg]⟩
  apply Nat.card_congr
  exact { toFun := transport e he
          invFun := transport e.symm (e.symm_apply_eq.mpr he.symm)
          left_inv := fun a => Subtype.ext (row_congr_cancel e a.val)
          right_inv := fun a => Subtype.ext (row_congr_cancel e.symm a.val) }

end FirstRow

private theorem sum_rows (K : Type*) [Field K] [StarRing K] [Finite K] (n : ℕ) :
    Nat.card {A : Matrix (Idx n) (Idx n) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0} =
    (Nat.card K ^ (n + 1) - 1) * Nat.card {A : Matrix (Idx n) (Idx n) K //
      (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = std n K} := by
  classical
  let S := {A : Matrix (Idx n) (Idx n) K // (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0}
  let U := {u : Unit ⊕ Fin n → K // u ≠ 0}
  let F (a : S) : U := ⟨row a.val, row_ne_zero _ a.2.2 a.2.1.2⟩
  let C := Nat.card {A : Matrix (Idx n) (Idx n) K //
    (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0 ∧ row A = std n K}
  have hstd : std n K ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
  have hF (u : U) : Nat.card {a : S // F a = u} = C := by
    refine (Nat.card_congr ?_).trans (row_count u.val (std n K) u.property hstd)
    exact {
      toFun := fun a => ⟨a.val.val, a.val.property.1, a.val.property.2, congrArg Subtype.val a.2⟩
      invFun := fun a => ⟨⟨a.val, a.property.1, a.property.2.1⟩, Subtype.ext a.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype U := Fintype.ofFinite U
  have hU : Nat.card U = Nat.card K ^ (n + 1) - 1 := by
    simp [U, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Nat.add_comm]
  change Nat.card S = _ * C
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma,
    Finset.sum_const_nat (fun u _ => hF u), Finset.card_univ, Fintype.card_eq_nat_card, hU]

namespace NonzeroPivot

open scoped Matrix

variable {K J : Type*} [Field K] [StarRing K]

private def corner (a : K) : Matrix Unit Unit K := of fun _ _ ↦ a

private def block (a : K) (u : J → K) (D : Matrix J J K) : Matrix (Unit ⊕ J) (Unit ⊕ J) K :=
  fromBlocks (corner a) (replicateRow Unit u) (replicateRow Unit u)ᴴ D

private def correction (a : K) (u : J → K) : Matrix J J K :=
  (replicateRow Unit u)ᴴ * corner a⁻¹ * replicateRow Unit u

private theorem corner_hermitian {a : K} (ha : star a = a) : (corner a).IsHermitian :=
  IsHermitian.ext fun _ _ ↦ ha

private theorem correction_hermitian {a : K} (ha : star a = a) (u : J → K) :
    (correction a u).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _ (corner_hermitian (by rw [star_inv₀, ha]))

private theorem det_block [Fintype J] [DecidableEq J] {a : K} (ha : a ≠ 0) (u : J → K)
    (D : Matrix J J K) : (block a u D).det = a * (D - correction a u).det := by
  let _ : Invertible (corner a) := {
    invOf := corner a⁻¹
    invOf_mul_self := by ext i j; simp [Matrix.mul_apply, corner, ha]
    mul_invOf_self := by ext i j; simp [Matrix.mul_apply, corner, ha] }
  unfold block
  rw [det_fromBlocks₁₁, det_unique]
  rfl

private theorem rebuild (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) (hA : A.IsHermitian) :
    block (A (.inl ()) (.inl ())) (fun j ↦ A (.inl ()) (.inr j)) A.toBlocks₂₂ = A := by
  ext i j
  cases i with
  | inl i => cases i; cases j <;> rfl
  | inr i =>
    cases j with
    | inl j => exact hA.apply (.inr i) (.inl ())
    | inr j => rfl

private abbrev Fixed (K : Type*) [Star K] := {a : K // star a = a}
private abbrev FixedNZ (K : Type*) [Field K] [StarRing K] :=
  {a : Fixed K // a ≠ ⟨0, star_zero K⟩}
private abbrev Nonsing (K J : Type*) [Field K] [StarRing K] [Fintype J] [DecidableEq J] :=
  {C : Matrix J J K // C.IsHermitian ∧ C.det ≠ 0}
private abbrev Pivot (K J : Type*) [Field K] [StarRing K] [Fintype J] [DecidableEq J] :=
  {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
    (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) ≠ 0}

variable [Fintype J] [DecidableEq J]

private def assemble : FixedNZ K × (J → K) × Nonsing K J → Pivot K J
  | (a, u, C) => by
    have ha : a.1.1 ≠ 0 := fun h ↦ a.2 (Subtype.ext h)
    refine ⟨block a.1.1 u (C.1 + correction a.1.1 u), ⟨?_, ?_⟩, ha⟩
    · exact (corner_hermitian a.1.2).fromBlocks rfl (C.2.1.add (correction_hermitian a.1.2 u))
    · rw [det_block ha, add_sub_cancel_right]
      exact mul_ne_zero ha C.2.2

private theorem assemble_bijective : Function.Bijective (assemble (K := K) (J := J)) := by
  constructor
  · rintro ⟨a, u, C⟩ ⟨b, v, D⟩ h
    have hM := congrArg Subtype.val h
    obtain rfl : a = b := Subtype.ext (Subtype.ext (congrArg (fun M ↦ M (.inl ()) (.inl ())) hM))
    obtain rfl : u = v := funext fun j ↦ congrArg (fun M ↦ M (.inl ()) (.inr j)) hM
    have hD : C.val + correction a.1.1 u = D.val + correction a.1.1 u :=
      congrArg Matrix.toBlocks₂₂ hM
    obtain rfl : C = D := Subtype.ext (add_right_cancel hD)
    rfl
  · rintro ⟨A, ⟨hH, hdet⟩, ha⟩
    let a := A (.inl ()) (.inl ())
    let u := fun j ↦ A (.inl ()) (.inr j)
    have hfix : star a = a := hH.apply _ _
    have hblock : block a u A.toBlocks₂₂ = A := rebuild A hH
    let C := A.toBlocks₂₂ - correction a u
    have hC : C.IsHermitian := (hH.submatrix Sum.inr).sub (correction_hermitian hfix u)
    have hd : a * C.det ≠ 0 := by rwa [← det_block ha u A.toBlocks₂₂, hblock]
    refine ⟨(⟨⟨a, hfix⟩, fun h ↦ ha (congrArg Subtype.val h)⟩, u, ⟨C, hC, right_ne_zero_of_mul hd⟩),
      Subtype.ext ?_⟩
    change block a u (C + correction a u) = A
    simpa only [C, sub_add_cancel] using hblock

private theorem pivot_count (K J : Type*) [Field K] [StarRing K] [Finite K] [Fintype J]
    [DecidableEq J] :
    Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
        (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) ≠ 0} =
      (Nat.card {a : K // star a = a} - 1) * Nat.card K ^ Fintype.card J *
        Nat.card {C : Matrix J J K // C.IsHermitian ∧ C.det ≠ 0} := by
  classical
  have hNZ : Nat.card (FixedNZ K) = Nat.card (Fixed K) - 1 := by
    let _ := Fintype.ofFinite (Fixed K)
    simp only [FixedNZ, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  change Nat.card (Pivot K J) = _
  rw [← Nat.card_congr (Equiv.ofBijective _ (assemble_bijective (K := K) (J := J))),
    Nat.card_prod, Nat.card_prod, hNZ, Nat.card_fun, Nat.card_eq_fintype_card (α := J), mul_assoc]

end NonzeroPivot

private abbrev Nonsing (I K : Type*) [Field K] [StarRing K] [Fintype I] [DecidableEq I] :=
  {A : Matrix I I K // A.IsHermitian ∧ A.det ≠ 0}

private theorem reindex_card {I J K : Type*} [Field K] [StarRing K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) : Nat.card (Nonsing I K) = Nat.card (Nonsing J K) :=
  Nat.card_congr ((reindex e e).subtypeEquiv fun A => by
    change (A.IsHermitian ∧ A.det ≠ 0) ↔ (reindex e e A).IsHermitian ∧ (reindex e e A).det ≠ 0
    rw [isHermitian_reindex_iff, det_reindex_self])

private theorem full_zero (K : Type*) [Field K] [StarRing K] :
    Nat.card (Nonsing (Fin 0) K) = 1 := by
  have : Nonempty (Nonsing (Fin 0) K) := ⟨⟨1, isHermitian_one, by simp⟩⟩
  exact Nat.card_unique

private theorem full_one (K : Type*) [Field K] [StarRing K] [Finite K] :
    Nat.card (Nonsing (Fin 1) K) = Nat.card {a : K // star a = a} - 1 := by
  classical
  let F := {a : K // star a = a}
  let e : Nonsing (Fin 1) K ≃ {a : F // a.val ≠ 0} := {
    toFun := fun A => ⟨⟨A.1 0 0, A.2.1.apply 0 0⟩, by simpa [Matrix.det_fin_one] using A.2.2⟩
    invFun := fun a => ⟨fun _ _ => a.val.val, IsHermitian.ext fun _ _ => a.val.2,
      fun h => a.2 ((Matrix.det_fin_one (Matrix.of fun _ _ : Fin 1 => a.val.val)).symm.trans h)⟩
    left_inv := by intro A; apply Subtype.ext; ext i j; fin_cases i; fin_cases j; rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  let z : F := ⟨0, star_zero _⟩
  have h : ∀ a : F, a.val ≠ 0 ↔ a ≠ z := fun _ =>
    not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  let _ : Fintype F := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = z), Fintype.card_subtype_eq,
    Fintype.card_eq_nat_card]

private theorem corner_partition {J K : Type*} [Field K] [StarRing K] [Finite K]
    [Fintype J] [DecidableEq J] :
    Nat.card (Nonsing (Unit ⊕ J) K) =
      Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
        (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) ≠ 0} +
      Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
        (A.IsHermitian ∧ A.det ≠ 0) ∧ A (.inl ()) (.inl ()) = 0} := by
  classical
  let M := Matrix (Unit ⊕ J) (Unit ⊕ J) K
  let S (A : M) := A.IsHermitian ∧ A.det ≠ 0
  let p (A : M) := A (.inl ()) (.inl ()) = 0
  let e := Equiv.sumCompl (fun A : {A : M // S A} => p A.val)
  rw [← Nat.card_congr e, Nat.card_sum, Nat.add_comm]
  exact congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S (fun A => ¬p A)))
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S p))

private def factor (q i : ℕ) := if Even i then q ^ (i + 1) - 1 else q ^ (i + 1) + 1

private def full (q n : ℕ) := q ^ n.choose 2 * ∏ i ∈ Finset.range n, factor q i

private theorem full_step (q n : ℕ) : full q (n + 1) = full q n * q ^ n * factor q n := by
  rw [full, full, Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add, Finset.prod_range_succ]
  ac_rfl

private theorem full_rec (q n : ℕ) (hq : 1 ≤ q) :
    full q (n + 2) = (q - 1) * (q ^ 2) ^ (n + 1) * full q (n + 1) +
      ((q ^ 2) ^ (n + 1) - 1) * (q * (q ^ 2) ^ n * full q n) := by
  rw [full_step q (n + 1), full_step q n]
  have hsq (k : ℕ) : (q ^ 2) ^ k = (q ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hsq, hsq, pow_succ q n]
  have hp : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  have ht : 1 ≤ q ^ n * q := Nat.mul_pos hp hq
  have ht₂ : 1 ≤ (q ^ n * q) ^ 2 := Nat.pow_pos ht
  have htq : 1 ≤ q ^ n * q * q := Nat.mul_pos ht hq
  by_cases he : Even n
  · simp only [factor, Nat.even_add_one, he, not_true_eq_false, ite_false, ite_true,
      pow_succ q (n + 1), pow_succ q n]
    zify [hq, ht, ht₂]
    ring
  · simp only [factor, Nat.even_add_one, he, not_false_eq_true, ite_false, ite_true,
      pow_succ q (n + 1), pow_succ q n]
    zify [hq, htq, ht₂]
    ring

section Frobenius

variable (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]

open Polynomial in
private theorem pow_card_eq_self_iff (x : L) :
    x ^ Nat.card K = x ↔ x ∈ Set.range (algebraMap K L) := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  let p : K[X] := X ^ Fintype.card K - X
  have hdeg : p.natDegree = Fintype.card K := natDegree_X_pow_sub_X Fintype.one_lt_card
  have hroots : p.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X K
  have hmap := roots_map_of_injective_of_card_eq_natDegree (algebraMap K L).injective
    (p := p) (by simp [hroots, hdeg])
  have hp : p ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  calc
    x ^ Fintype.card K = x ↔ x ∈ (p.map (algebraMap K L)).roots := by
      rw [mem_roots_map_of_injective (algebraMap K L).injective hp]
      simp [p, sub_eq_zero]
    _ ↔ x ∈ Set.range (algebraMap K L) := by
      rw [← hmap, hroots]
      simp [Set.mem_range]

variable [FiniteDimensional K L] (h : Module.finrank K L = 2)

include h in
private theorem extension_card : Nat.card L = Nat.card K ^ 2 := by
  have : Finite L := Module.finite_of_finite K
  rw [Module.natCard_eq_pow_finrank (K := K), h]

/-- The nontrivial conjugation of a quadratic extension of finite fields. -/
@[instance_reducible] private noncomputable def qStar (h : Module.finrank K L = 2) :
    StarRing L := by
  letI := Fintype.ofFinite K
  haveI : Finite L := Module.finite_of_finite K
  letI := Fintype.ofFinite L
  refine { star := fun x : L ↦ x ^ Nat.card K, star_involutive := ?_,
           star_mul := ?_, star_add := ?_ }
  · intro x
    change (x ^ Nat.card K) ^ Nat.card K = x
    rw [← pow_mul, ← sq, ← extension_card K L h, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  · intro x y
    rw [mul_pow, mul_comm]
  · intro x y
    rw [Nat.card_eq_fintype_card]
    exact map_add (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x y

private theorem fixed_card :
    letI := qStar K L h
    Nat.card {x : L // star x = x} = Nat.card K := by
  let _ : StarRing L := qStar K L h
  change Nat.card {x : L // x ^ Nat.card K = x} = Nat.card K
  let f (a : K) : {x : L // x ^ Nat.card K = x} :=
    ⟨algebraMap K L a, (pow_card_eq_self_iff K L _).2 ⟨a, rfl⟩⟩
  refine (Nat.card_eq_of_bijective f ⟨?_, ?_⟩).symm
  · intro a b hab
    exact (algebraMap K L).injective (congrArg Subtype.val hab)
  · intro x
    obtain ⟨a, ha⟩ := (pow_card_eq_self_iff K L x.val).1 x.property
    exact ⟨a, Subtype.ext ha⟩

private theorem isHermitian_iff_pow {ι : Type*} (A : Matrix ι ι L) :
    letI := qStar K L h
    A.IsHermitian ↔ ∀ i j, A j i ^ Nat.card K = A i j := by
  let _ : StarRing L := qStar K L h
  exact IsHermitian.ext_iff

end Frobenius

private theorem full_count (L : Type*) [Field L] [StarRing L] [Finite L] (q : ℕ)
    (hq : 1 ≤ q) (hf : Nat.card {a : L // star a = a} = q) (hL : Nat.card L = q ^ 2) (r : ℕ) :
    Nat.card (Nonsing (Fin r) L) = full q r := by
  classical
  induction r using Nat.twoStepInduction with
  | zero => rw [full_zero]; simp [full]
  | one => rw [full_one, hf]; simp [full, factor]
  | more n hin hin' =>
    let e : Fin (n + 2) ≃ Idx n := Fintype.equivOfCardEq (by simp [Idx]; omega)
    let e' : (Unit ⊕ Fin n) ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp; omega)
    rw [reindex_card e, corner_partition, NonzeroPivot.pivot_count, sum_rows, std_count]
    change _ * Nat.card L ^ Fintype.card (Unit ⊕ Fin n) * Nat.card (Nonsing (Unit ⊕ Fin n) L) +
      _ * (_ * Nat.card L ^ n * Nat.card (Nonsing (Fin n) L)) = _
    rw [reindex_card e', hin', hin, hf, hL, full_rec q n hq]
    simp [Nat.add_comm]

end Matrix.HermCount

namespace Matrix

open MathlibExt HermCount

/-- **Rank distribution of Hermitian matrices over a finite field.** Let $L/K$ be a quadratic
extension of finite fields, with $|K|=q$. Conjugation on $L$ is $x\mapsto x^q$. For every
$n,r\ge0$, the number of Hermitian $n\times n$ matrices of rank $r$ is

$$\binom{n}{r}_{q^2}\,q^{r(r-1)/2}\prod_{i=1}^r(q^i+(-1)^i).$$

This includes characteristic two, rank zero and the empty matrix. If $r>n$ the count is zero.

Source: K.-U. Schmidt, *Hermitian rank distance codes*, Designs, Codes and Cryptography 86 (2018),
no. 7, 1469–1481, [DOI](https://doi.org/10.1007/s10623-017-0407-8), read in
[arXiv:1702.02793v2](https://arxiv.org/pdf/1702.02793v2), §2, pp. 2–3, and Appendix A,
(15), p. 13. Schmidt gives the count for $0\le r\le n$ using Gaussian coefficients at $-q$,
citing Carlitz and Hodges [3] or Stanton [21] for odd $q$, and Mercier [17] for general $q$.
The positive Gaussian form, empty dimension and out-of-range case are derived here. -/
public theorem natCard_hermitian_rank (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (h : Module.finrank K L = 2) (n r : ℕ) :
    let q := Nat.card K
    Nat.card {A : Matrix (Fin n) (Fin n) L // (∀ i j, A j i ^ q = A i j) ∧ A.rank = r} =
      gaussBinom (q ^ 2) n r * (q ^ r.choose 2 *
        ∏ i ∈ Finset.range r, if Even i then q ^ (i + 1) - 1 else q ^ (i + 1) + 1) := by
  let _ := qStar K L h
  have : Finite L := Module.finite_of_finite K
  let q := Nat.card K
  have e : {A : Matrix (Fin n) (Fin n) L // (∀ i j, A j i ^ q = A i j) ∧ A.rank = r} ≃
      {A : Matrix (Fin n) (Fin n) L // A.IsHermitian ∧ A.rank = r} :=
    Equiv.subtypeEquivRight fun A => and_congr (isHermitian_iff_pow K L h A).symm Iff.rfl
  refine (Nat.card_congr e).trans ((split_image L n r).trans ?_)
  rw [extension_card K L h]
  exact congrArg (gaussBinom (q ^ 2) n r * ·)
    (full_count L q (Nat.card_pos (α := K)) (fixed_card K L h) (extension_card K L h) r)

end Matrix
