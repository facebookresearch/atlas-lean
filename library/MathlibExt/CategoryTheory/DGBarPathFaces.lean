/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGBarDiagonalModels
import MathlibExt.Algebra.BigOperators.CyclicAlternatingSum

/-!
# Faces and total differential of the two-sided DG bar

The face relations are proved before totalizing. The alternating boundary commutes with the
internal differential, which enters the total differential with the sign of the column.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels

namespace MathlibExt.CategoryTheory.DGBar

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (x : C) (y : Cᵒᵖ)

private abbrev H (a b : C) := dgHomComplex k a b

private def join (a b c : C) (R : Cochains k) : H a b ⊗ H b c ⊗ R ⟶ H a c ⊗ R :=
  (α_ _ _ _).inv ≫ (eComp (Cochains k) a b c ⊗ₘ 𝟙 R)

private lemma join_naturality (a b c : C) {R S : Cochains k} (f : R ⟶ S) :
    join a b c R ≫ (𝟙 _ ⊗ₘ f) = (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ f) ≫ join a b c S := by
  unfold join
  rw [associator_inv_naturality_assoc, Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id]

private lemma join_assoc (a b c d : C) (R : Cochains k) :
    join a b c (H c d ⊗ R) ≫ join a c d R =
      (𝟙 _ ⊗ₘ join b c d R) ≫ join a b d R := by
  have he := congrArg (fun f => f ▷ R) (e_assoc (Cochains k) a b c d)
  simp only [comp_whiskerRight] at he
  unfold join
  rw [Category.assoc, ← id_tensorHom_id (H c d) R, associator_inv_naturality_assoc,
    tensorHom_id (eComp _ a b c), tensorHom_id, tensorHom_id, ← pentagon_inv_assoc,
    he]
  rw [id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← id_tensorHom (H a b) (eComp _ b c d ⊗ₘ 𝟙 R), associator_inv_naturality_assoc]
  simp only [tensorHom_id, id_tensorHom]

private def cut (a b : C) (xs : List C) (i : ℕ) (hi : i < xs.length) :=
  contractVertex C a xs ⟨i, hi⟩ b

private def twice (a b : C) (xs : List C) (i j : ℕ) (hi : i < xs.length)
    (hj : j + 1 < xs.length) :
    pathTensor C a xs b ⟶ pathTensor C a ((xs.eraseIdx i).eraseIdx j) b :=
  cut a b xs i hi ≫ cut a b (xs.eraseIdx i) j (by rw [List.length_eraseIdx_of_lt hi]; omega)

private lemma twice_succ (a b c : C) (xs : List C) (i j : ℕ) (hi : i < xs.length)
    (hj : j + 1 < xs.length) :
    twice a b (c :: xs) (i + 1) (j + 1) (by simp; omega) (by simp; omega) =
      𝟙 (H a c) ⊗ₘ twice c b xs i j hi hj := by
  unfold twice
  change (𝟙 (H a c) ⊗ₘ cut c b xs i hi) ≫ (𝟙 (H a c) ⊗ₘ cut c b _ j _) = _
  rw [tensorHom_comp_tensorHom, Category.comp_id]

private lemma twice_first (a b c d : C) (xs : List C) :
    twice a b (c :: d :: xs) 0 0 (by simp) (by simp) =
      twice a b (c :: d :: xs) 1 0 (by simp) (by simp) := by
  cases xs with
  | nil => exact join_assoc a c d b (𝟙_ _)
  | cons e xs => exact join_assoc a c d e (pathTensor C e xs b)

private lemma twice_order (a b : C) (xs : List C) (i j : ℕ) (h : i ≤ j)
    (hj : j + 1 < xs.length) :
    ∃ e : (xs.eraseIdx i).eraseIdx j = (xs.eraseIdx (j + 1)).eraseIdx i,
      twice a b xs i j (by omega) hj ≫ eqToHom (congrArg (fun t => pathTensor C a t b) e) =
        twice a b xs (j + 1) i hj (by omega) := by
  induction xs generalizing a i j with
  | nil => simp at hj
  | cons c xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hj
      | cons d xs =>
        cases j with
        | zero => exact ⟨rfl, (Category.comp_id _).trans (twice_first a b c d xs)⟩
        | succ j =>
          refine ⟨rfl, (Category.comp_id _).trans ?_⟩
          exact join_naturality a c d (cut d b xs j (by simp at hj; omega))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.length_cons] at hj
        obtain ⟨e, he⟩ := ih c i j (by omega) (by omega)
        refine ⟨congrArg (c :: ·) e, ?_⟩
        rw [twice_succ _ _ _ _ i j (by omega) (by omega),
          twice_succ _ _ _ _ (j + 1) i (by omega) (by omega), ← he]
        have ht : ∀ (s t : List C) (e : s = t),
            eqToHom (congrArg (fun l => pathTensor C a (c :: l) b) e) =
            𝟙 (H a c) ⊗ₘ eqToHom (congrArg (fun l => pathTensor C c l b) e) := by
          rintro s _ rfl
          exact (id_tensorHom_id ..).symm
        rw [← Category.comp_id (𝟙 (H a c)), ← tensorHom_comp_tensorHom]
        exact congrArg (_ ≫ ·) (ht _ _ e)

private lemma face_face (n : ℕ) (i j : Fin (n + 2)) (h : i ≤ j) :
    diagonalBarFace C (n + 1) x y i.castSucc ≫ diagonalBarFace C n x y j =
      diagonalBarFace C (n + 1) x y j.succ ≫ diagonalBarFace C n x y i := by
  apply Sigma.hom_ext
  intro v
  obtain ⟨e, he⟩ := twice_order y.unop x v.val i.val j.val h (by rw [v.property]; omega)
  let s := deletedVertices C n (deletedVertices C (n + 1) v i.castSucc) j
  let t := deletedVertices C n (deletedVertices C (n + 1) v j.succ) i
  let W (u : PathVertices C n) := pathTensor C y.unop u.val x
  have ht : s = t := Subtype.ext e
  have hc : eqToHom (congrArg W ht) ≫ Sigma.ι W t = Sigma.ι W s := by
    generalize s = s' at ht ⊢
    subst s'
    simp
  simp only [diagonalBarFace, diagonalBarTerm, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc,
    Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (_ ≫ ·) hc.symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Sigma.ι W t) he))

private lemma face_augmentation :
    diagonalBarFace C 0 x y 0 ≫ diagonalAugmentationBar C x y =
      diagonalBarFace C 0 x y 1 ≫ diagonalAugmentationBar C x y := by
  apply Sigma.hom_ext
  rintro ⟨_ | ⟨c, _ | ⟨d, xs⟩⟩, h⟩ <;> simp at h
  subst xs
  simp only [diagonalBarFace, diagonalAugmentationBar, diagonalBarTerm,
    Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (ρ_ (H y.unop x)).hom) (twice_first y.unop x c d [])).trans (Category.assoc _ _ _))

/-- The alternating external differential from column `n + 1` to column `n`. -/
def boundary (n : ℕ) : diagonalBarTerm C (n + 1) x y ⟶ diagonalBarTerm C n x y :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • diagonalBarFace C n x y i

open Preadditive in
/-- Two consecutive bar boundaries compose to zero, by the face relations and
`TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero`. -/
lemma boundary_boundary (n : ℕ) : boundary x y (n + 1) ≫ boundary x y n = 0 := by
  unfold boundary
  rw [sum_comp]
  simp only [zsmul_comp]
  simp only [comp_sum, comp_zsmul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j => diagonalBarFace C (n + 1) x y i ≫ diagonalBarFace C n x y j)
    (fun i j h => (face_face x y n i j h).symm)

/-- The boundary from column one to column zero followed by the bar augmentation is zero. -/
lemma boundary_augmentation : boundary x y 0 ≫ diagonalAugmentationBar C x y = 0 := by
  simp [boundary, Fin.sum_univ_two, Preadditive.add_comp, face_augmentation]

/-- In degree `i`, the linear map underlying the bar boundary from column `n + 1` is the sum of
the degree-`i` face maps with coefficients `(-1)^l` for `0 ≤ l < n + 2`. -/
lemma boundary_f (n : ℕ) (i : ℤ) : ((boundary x y n).f i).hom =
    ∑ l : Fin (n + 2), (-1 : ℤ) ^ l.val • ((diagonalBarFace C n x y l).f i).hom := by
  rw [← HomologicalComplex.eval_map, boundary, Functor.map_sum, ModuleCat.hom_sum]
  simp only [Functor.map_zsmul, ModuleCat.hom_zsmul]
  rfl

/-- Include a vector of internal degree `i = r + n` from column `n` in total degree `r`. -/
def put (n : ℕ) (i r : ℤ) (e : r + n = i) :
    (diagonalBarTerm C n x y).X i →ₗ[k] DiagonalValues C x y r :=
  (includeDiagonal C x y r n).comp (degreeCast _ e.symm)

/-- On column zero in total degree `r`, the diagonal differential applies the internal
differential and includes the result in column zero in total degree `r + 1`. -/
lemma diff_zero (i r : ℤ) (e : r + ↑(0 : ℕ) = i) (z : (diagonalBarTerm C 0 x y).X i) :
    diagonalDifferential C x y r (put x y 0 i r e z) =
      put x y 0 (i + 1) (r + 1) (by omega) ((diagonalBarTerm C 0 x y).d i (i + 1) z) := by
  subst i
  simp only [put, includeDiagonal, diagonalDifferential, diagonalInternalBlock, diagonalFaceBlock,
    LinearMap.comp_apply, DirectSum.toModule_lof, pow_zero, one_smul, add_zero]
  rfl

/-- On column `n + 1` in internal degree `r + (n + 1)`, the diagonal differential adds the
internal differential with sign `(-1)^(n+1)` in that column to the bar boundary in column `n`,
both in total degree `r + 1`. -/
lemma diff_succ (n : ℕ) (i r : ℤ) (e : r + ↑(n + 1) = i)
    (z : (diagonalBarTerm C (n + 1) x y).X i) :
    diagonalDifferential C x y r (put x y (n + 1) i r e z) =
      (-1 : ℤ) ^ (n + 1) • put x y (n + 1) (i + 1) (r + 1) (by omega)
        ((diagonalBarTerm C (n + 1) x y).d i (i + 1) z) +
      put x y n i (r + 1) (by omega) ((boundary x y n).f i z) := by
  subst i
  simp only [put, includeDiagonal, diagonalDifferential, diagonalInternalBlock, diagonalFaceBlock,
    LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, LinearMap.smul_apply,
    boundary_f]
  rfl

private lemma dd {K : Cochains k} {i : ℤ} (z : K.X i) :
    K.d (i + 1) (i + 1 + 1) (K.d i (i + 1) z) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d]
  rfl

private lemma d_boundary (n : ℕ) (i : ℤ) (z : (diagonalBarTerm C (n + 1) x y).X i) :
    (diagonalBarTerm C n x y).d i (i + 1) ((boundary x y n).f i z) =
      (boundary x y n).f (i + 1) ((diagonalBarTerm C (n + 1) x y).d i (i + 1) z) := by
  rw [← ConcreteCategory.comp_apply, (boundary x y n).comm, ConcreteCategory.comp_apply]

private lemma boundary_sq (n : ℕ) (i : ℤ) (z : (diagonalBarTerm C (n + 2) x y).X i) :
    (boundary x y n).f i ((boundary x y (n + 1)).f i z) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, boundary_boundary]
  rfl

/-- Two successive diagonal differentials, from total degree `r` to `r + 1` and then to `r + 2`,
compose to zero. -/
lemma differential_squared (r : ℤ) :
    ModuleCat.ofHom (diagonalDifferential C x y r) ≫
      ModuleCat.ofHom (diagonalDifferential C x y (r + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext k
  intro n
  apply LinearMap.ext
  intro z
  change diagonalDifferential C x y (r + 1)
    (diagonalDifferential C x y r (put x y n _ r rfl z)) = 0
  match n with
  | 0 => rw [diff_zero, diff_zero, dd, map_zero]
  | 1 =>
    rw [diff_succ, map_add, map_zsmul, diff_succ, diff_zero, dd, map_zero, smul_zero,
      zero_add (put _ _ _ _ _ _ _), d_boundary, pow_one, neg_one_smul, neg_add_cancel]
  | n + 2 =>
    rw [diff_succ, map_add, map_zsmul, diff_succ, diff_succ, dd, map_zero, smul_zero,
      zero_add, boundary_sq, map_zero, add_zero, d_boundary, pow_succ, mul_neg_one,
      neg_smul, neg_add_cancel]

/-- The direct-sum cochain total of the two-sided bar. -/
def total : Cochains k :=
  CochainComplex.of (fun r => ModuleCat.of k (DiagonalValues C x y r))
    (fun r => ModuleCat.ofHom (diagonalDifferential C x y r)) (differential_squared x y)

/-- By `CochainComplex.of_d`, the differential from total degree `r` to `r + 1` is
exactly `diagonalDifferential`. -/
lemma total_d (r : ℤ) : (total x y).d r (r + 1) =
    ModuleCat.ofHom (diagonalDifferential C x y r) := by
  exact CochainComplex.of_d (fun i => ModuleCat.of k (DiagonalValues C x y i))
    (fun i => ModuleCat.ofHom (diagonalDifferential C x y i)) r

end MathlibExt.CategoryTheory.DGBar
