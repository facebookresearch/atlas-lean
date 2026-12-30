/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.FaceComposition
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Crossover
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The signed Alexander–Whitney coface rule

A degreewise pairing of cosimplicial objects that commutes with every coface
induces a pairing of the corresponding alternating coface complexes. The
differential of the front/back product obeys the Leibniz rule with sign
`(-1)^p` on the differential of the degree-`q` factor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicTopology MonoidalCategory
open scoped BigOperators

namespace AlgebraicTopology.CosimplicialCup

open AlgebraicTopology.AlexanderWhitney

private theorem backInclusion_eq_subinterval (p q n : ℕ) (h : p + q = n) :
    backInclusion p q n h = SimplexCategory.subinterval (n := n) p q (by omega) := by
  ext k
  rfl

private theorem backInclusion_comp_delta (p q : ℕ) (i : Fin (q + 2)) :
    SimplexCategory.δ i ≫
        backInclusion p (q + 1) (p + q + 1) (by omega) =
      backInclusion p q (p + q) rfl ≫
        SimplexCategory.δ (⟨p + i.val, by omega⟩ : Fin (p + q + 2)) := by
  simpa only [backInclusion_eq_subinterval] using
    SimplexCategory.δ_comp_subinterval (j := p) (l := q) (n := p + q)
      (by omega) i

private theorem backInclusion_succ_left (p q : ℕ) (i : Fin (p + 1)) :
    backInclusion (p + 1) q (p + q + 1) (by omega) =
      backInclusion p q (p + q) rfl ≫
        SimplexCategory.δ (⟨i.val, by omega⟩ : Fin (p + q + 2)) := by
  ext k
  have hk : k.val ≤ q := by simpa using Nat.le_of_lt_succ k.isLt
  change k.val + (p + 1) = ((⟨i.val, by omega⟩ : Fin (p + q + 2)).succAbove
    (⟨k.val + p, by omega⟩ : Fin (p + q + 1))).val
  rw [Fin.succAbove_of_le_castSucc]
  · simp; omega
  · apply Fin.le_iff_val_le_val.mpr; simp; omega

private theorem backInclusion_zero_crossover (p q : ℕ) :
    backInclusion (p + 1) q (p + q + 1) (by omega) =
      SimplexCategory.δ (⟨0, by omega⟩ : Fin (q + 2)) ≫
        backInclusion p (q + 1) (p + q + 1) (by omega) := by
  ext i
  change i.val + (p + 1) = (Fin.succ i).val + p
  simp
  omega

universe vC uC
variable {C : Type uC} [Category.{vC} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
variable (A B D : CosimplicialObject C)
variable (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶
  D.obj (SimplexCategory.mk n))
variable (hm : ∀ n (i : Fin (n + 2)),
  (A.δ i ⊗ₘ B.δ i) ≫ m (n + 1) = m n ≫ D.δ i)

include hm

omit [Preadditive C] [MonoidalPreadditive C] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem awPair_comp_delta_left (p q : ℕ) (i : Fin (p + 1)) :
    AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
        D.δ (⟨i.val, by omega⟩ : Fin (p + q + 2)) =
      (A.δ i.castSucc ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1)
              (by omega))) ≫
            m (p + q + 1) := by
  let j : Fin (p + q + 2) := ⟨i.val, by omega⟩
  have hf : A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p q (p + q) rfl) ≫ A.δ j =
      A.δ i.castSucc ≫ A.map
        (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1) (by omega)) := by
    exact (A.map_comp _ _).symm.trans
      ((congrArg A.map
        (AlgebraicTopology.AlexanderWhitney.frontInclusion_comp_delta p q i.castSucc).symm).trans
          (A.map_comp _ _))
  have hg : B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p q (p + q) rfl) ≫ B.δ j =
      B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1) (by omega)) :=
    (B.map_comp _ _).symm.trans
      (congrArg B.map (backInclusion_succ_left p q i).symm)
  unfold AlgebraicTopology.CosimplicialCup.awPair
  rw [Category.assoc, ← hm (p + q) j, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, hf, hg]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]


omit [Preadditive C] [MonoidalPreadditive C] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem awPair_comp_delta_right (p q : ℕ) (j : Fin (q + 1)) :
    AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
        D.δ (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 2)) =
      (𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ B.δ j.succ) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1)
              (by omega))) ≫
            m (p + q + 1) := by
  let i : Fin (p + q + 2) := ⟨p + 1 + j.val, by omega⟩
  have hf : A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p q (p + q) rfl) ≫ A.δ i =
      A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1) (by omega)) :=
    (A.map_comp _ _).symm.trans
      (congrArg A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion_succ_right p q j).symm)
  have hg : B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p q (p + q) rfl) ≫ B.δ i =
      B.δ j.succ ≫ B.map
        (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1) (by omega)) := by
    have he : (⟨p + j.succ.val, by omega⟩ : Fin (p + q + 2)) = i := by
      apply Fin.ext
      change p + (j.val + 1) = p + 1 + j.val
      omega
    have hi : SimplexCategory.δ j.succ ≫
        AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1) (by omega) =
      AlgebraicTopology.AlexanderWhitney.backInclusion p q (p + q) rfl ≫ SimplexCategory.δ i :=
      (backInclusion_comp_delta p q j.succ).trans
        (congrArg (fun k => AlgebraicTopology.AlexanderWhitney.backInclusion p q (p + q) rfl ≫
          SimplexCategory.δ k) he)
    exact (B.map_comp _ _).symm.trans ((congrArg B.map hi.symm).trans (B.map_comp _ _))
  unfold AlgebraicTopology.CosimplicialCup.awPair
  rw [Category.assoc, ← hm (p + q) i, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, hf, hg]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit hm [Preadditive C] [MonoidalPreadditive C] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem awPair_crossover (p q : ℕ) :
    (A.δ (Fin.last (p + 1)) ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1)
              (by omega))) ≫
            m (p + q + 1) =
      (𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ B.δ (0 : Fin (q + 2))) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1)
              (by omega))) ≫
            m (p + q + 1) := by
  have hf : A.δ (Fin.last (p + 1)) ≫
        A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1) (by omega)) =
      A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1) (by omega)) :=
    (A.map_comp _ _).symm.trans
      (congrArg A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion_last_crossover p q))
  have hg :
      B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1) (by omega)) =
      B.δ (0 : Fin (q + 2)) ≫
        B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1) (by omega)) :=
    (congrArg B.map (backInclusion_zero_crossover p q)).trans
      (B.map_comp _ _)
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp]
  rw [hf, hg]

set_option backward.isDefEq.respectTransparency.types false in
/-- The signed alternating coface differential obeys the Alexander–Whitney Leibniz law. -/
theorem awPair_leibniz (p q : ℕ) :
    AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫ AlternatingCofaceMapComplex.objD D (p + q) =
      (AlternatingCofaceMapComplex.objD A p ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1)
              (by omega))) ≫
            m (p + q + 1) +
      ((-1 : ℤ) ^ p) •
        ((𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ AlternatingCofaceMapComplex.objD B q) ≫
          (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1)
              (by omega)) ⊗ₘ
            B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1)
                (by omega))) ≫
              m (p + q + 1)) := by
  let l (i : Fin (p + 2)) := (A.δ i ⊗ₘ 𝟙 (B.obj (SimplexCategory.mk q))) ≫
    (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1) (by omega)) ⊗ₘ
      B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1) (by omega))) ≫
          m (p + q + 1)
  let r (j : Fin (q + 2)) := (𝟙 (A.obj (SimplexCategory.mk p)) ⊗ₘ B.δ j) ≫
    (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1) (by omega)) ⊗ₘ
      B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1) (by omega))) ≫
          m (p + q + 1)
  have hx : l (Fin.last (p + 1)) = r 0 := awPair_crossover A B D m p q
  have hl (i : Fin (p + 1)) : AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
      D.δ (⟨i.val, by omega⟩ : Fin (p + q + 2)) = l i.castSucc :=
    awPair_comp_delta_left A B D m hm p q i
  have hr (j : Fin (q + 1)) : AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫
      D.δ (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 2)) = r j.succ :=
    awPair_comp_delta_right A B D m hm p q j
  let z (i : Fin (p + q + 2)) := (-1 : ℤ) ^ i.val •
    (AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫ D.δ i)
  have hz : (∑ i : Fin (p + q + 2), z i) =
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • l i.castSucc) +
        ∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • r j.succ := by
    let f : Fin ((p + 1) + (q + 1)) → (A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk q) ⟶
      D.obj (SimplexCategory.mk (p + q + 1))) := fun i => z (i.cast (by omega))
    have hsplit := Fin.sum_univ_add f
    have he : (∑ i, f i) = ∑ i, z i := Fin.sum_congr' z (by omega)
    rw [he] at hsplit
    refine hsplit.trans (congrArg₂ (· + ·) ?_ ?_)
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only [f, z]
      have hi : ((i.castAdd (q + 1)).cast (by omega) : Fin (p + q + 2)) =
          (⟨i.val, by omega⟩ : Fin (p + q + 2)) := by apply Fin.ext; rfl
      rw [hi, hl]
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [f, z]
      have hj : ((j.natAdd (p + 1)).cast (by omega) : Fin (p + q + 2)) =
          (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 2)) := by apply Fin.ext; rfl
      rw [hj, hr]
  have hsign (j : Fin (q + 1)) :
      (-1 : ℤ) ^ (p + 1 + j.val) • r j.succ =
        (-1 : ℤ) ^ p • ((-1 : ℤ) ^ j.succ.val • r j.succ) := by
    rw [smul_smul, ← pow_add]
    congr 2
    simp only [Fin.val_succ]
    omega
  have hc : (-1 : ℤ) ^ (p + 1) • l (Fin.last (p + 1)) +
      (-1 : ℤ) ^ p • r 0 = 0 := by
    rw [hx, pow_succ, mul_neg_one, neg_smul]
    exact neg_add_cancel _
  change AlgebraicTopology.CosimplicialCup.awPair A B D m p q (p + q) rfl ≫ (∑ i : Fin (p + q + 2), (-1 : ℤ) ^ i.val • D.δ i) = _
  rw [Preadditive.comp_sum]
  simp_rw [Preadditive.comp_zsmul]
  change (∑ i, z i) = _
  rw [hz]
  let L : (A.obj (SimplexCategory.mk p) ⟶ A.obj (SimplexCategory.mk (p + 1))) →+
      (A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk q) ⟶
          D.obj (SimplexCategory.mk (p + q + 1))) :=
    { toFun := fun f => (f ⊗ₘ 𝟙 _) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion (p + 1) q (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion (p + 1) q (p + q + 1)
              (by omega))) ≫ m (p + q + 1)
      map_zero' := by simp
      map_add' := by intros; simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp] }
  let R : (B.obj (SimplexCategory.mk q) ⟶ B.obj (SimplexCategory.mk (q + 1))) →+
      (A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk q) ⟶
          D.obj (SimplexCategory.mk (p + q + 1))) :=
    { toFun := fun f => (𝟙 _ ⊗ₘ f) ≫
        (A.map (AlgebraicTopology.AlexanderWhitney.frontInclusion p (q + 1) (p + q + 1)
            (by omega)) ⊗ₘ
          B.map (AlgebraicTopology.AlexanderWhitney.backInclusion p (q + 1) (p + q + 1)
              (by omega))) ≫ m (p + q + 1)
      map_zero' := by simp
      map_add' := by intros; simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp] }
  have hL : L (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • A.δ i) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • l i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact L.map_zsmul ((-1 : ℤ) ^ i.val) (A.δ i)
  have hR : R (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • B.δ j) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • r j := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact R.map_zsmul ((-1 : ℤ) ^ j.val) (B.δ j)
  change _ = L (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • A.δ i) +
    (-1 : ℤ) ^ p • R (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • B.δ j)
  rw [hL, hR]
  have hls : (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • l i) =
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • l i.castSucc) +
        (-1 : ℤ) ^ (p + 1) • l (Fin.last (p + 1)) :=
    Fin.sum_univ_castSucc _
  have hrs : (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val • r j) =
      r 0 + ∑ j : Fin (q + 1), (-1 : ℤ) ^ j.succ.val • r j.succ := by
    have h := Fin.sum_univ_succ (fun j : Fin (q + 2) => (-1 : ℤ) ^ j.val • r j)
    simpa only [Fin.val_zero, pow_zero, one_zsmul] using h
  let source : C := A.obj (SimplexCategory.mk p) ⊗ B.obj (SimplexCategory.mk q)
  let target : C := D.obj (SimplexCategory.mk (p + q + 1))
  let scale : (source ⟶ target) →+ (source ⟶ target) :=
    { toFun := fun f => (-1 : ℤ) ^ p • f
      map_zero' := smul_zero _
      map_add' := fun f g => smul_add _ f g }
  have hscale : (-1 : ℤ) ^ p • (∑ j : Fin (q + 1), (-1 : ℤ) ^ j.succ.val • r j.succ) =
      ∑ j : Fin (q + 1), (-1 : ℤ) ^ p • ((-1 : ℤ) ^ j.succ.val • r j.succ) :=
    _root_.map_sum scale (fun j : Fin (q + 1) => (-1 : ℤ) ^ j.succ.val • r j.succ) Finset.univ
  rw [hls, hrs, smul_add, hscale]
  have hs : (∑ j : Fin (q + 1), (-1 : ℤ) ^ p • ((-1 : ℤ) ^ j.succ.val • r j.succ)) =
      ∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • r j.succ := by
    apply Finset.sum_congr rfl
    intro j _
    exact (hsign j).symm
  rw [hs]
  have hn : (-1 : ℤ) ^ (p + 1) • l (Fin.last (p + 1)) = -((-1 : ℤ) ^ p • r 0) :=
    eq_neg_of_add_eq_zero_left hc
  rw [hn]
  abel

end AlgebraicTopology.CosimplicialCup
