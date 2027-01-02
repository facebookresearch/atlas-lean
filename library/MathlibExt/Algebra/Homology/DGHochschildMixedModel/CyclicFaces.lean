/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.Algebra.Homology.DGHochschildMixedModel.ConnesOperator
public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclic identities for sums of signed faces

In a preadditive category, let `c n` be the sum of the signed interior faces and `b n` the full
boundary, including the wraparound face. For rotations satisfying the interior face identities
and the full-turn identity, the rotation difference and cyclic norm intertwine `c` and `b`.
If unit insertion contracts the interior boundary, `s (n + 1) ≫ c (n + 1) + c n ≫ s n = 𝟙 _`,
the Connes operator of the family anticommutes with `b`.
-/

@[expose] public section

namespace MathlibExt.Algebra.Homology.DGHochschildMixedModel

open _root_.CategoryTheory Preadditive

variable {C : Type*} [Category* C] {X Y : C}

private lemma signed_map_comp {Z : C} [Preadditive C] (j : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    signedMap j (f ≫ g) = signedMap j f ≫ signedMap 0 g := by
  simp [signedMap, zsmul_comp]

/-- The signs turn the rotation past an interior face into an unsigned composition identity. -/
theorem signed_slide [Preadditive C] (m i : ℕ) (t : X ⟶ X) (u : Y ⟶ Y) (a b : X ⟶ Y)
    (h : t ≫ a = b ≫ u) : signedMap (m + 1) t ≫ signedMap (i + 1) a =
      signedMap i b ≫ signedMap m u := by
  simp only [signedMap, comp_zsmul, zsmul_comp, smul_smul, h]
  congr 1
  simp only [pow_succ]; ring

/-- Opposite signs occur when unit insertion shifts an internal face by one place. -/
theorem signed_extra {Z W : C} [Preadditive C] (i : ℕ) (s' : Z ⟶ W) (a : W ⟶ Y)
    (b : Z ⟶ X) (s : X ⟶ Y) (h : s' ≫ a = b ≫ s) :
    s' ≫ signedMap (i + 1) a = -(signedMap i b ≫ s) := by
  rw [signedMap, signedMap, comp_zsmul, zsmul_comp, h, pow_succ, mul_neg_one, neg_smul]

/-- Splitting a signed face sum at its wraparound term. -/
theorem split_signed_sum [Preadditive C] (n : ℕ) (f : Fin (n + 2) → (X ⟶ Y))
    (g : Fin (n + 1) → (X ⟶ Y)) (t : X ⟶ X) (h : ∀ i, f i.castSucc = g i)
    (h' : f (Fin.last (n + 1)) = t ≫ g 0) :
    (∑ i, signedMap i.val (f i)) = (∑ i, signedMap i.val (g i)) +
      signedMap (n + 1) t ≫ signedMap 0 (g 0) := by
  rw [Fin.sum_univ_castSucc]
  simp only [h, h', Fin.val_castSucc, Fin.val_last, signed_map_comp]

/-- The composition power of an endomorphism, as a morphism in its original category. -/
def rotationPower (t : X ⟶ X) (j : ℕ) : X ⟶ X := (End.of t ^ j).asHom

private lemma power_zero (t : X ⟶ X) : rotationPower t 0 = 𝟙 X := rfl

private lemma power_succ (t : X ⟶ X) (j : ℕ) :
    rotationPower t (j + 1) = rotationPower t j ≫ t := by
  simp only [rotationPower, pow_succ', End.mul_asHom]

private lemma power_succ_left (t : X ⟶ X) (j : ℕ) :
    rotationPower t (j + 1) = t ≫ rotationPower t j := by
  simp only [rotationPower, pow_succ, End.mul_asHom]

variable (t : X ⟶ X) (u : Y ⟶ Y) {n : ℕ} (f : Fin (n + 1) → (X ⟶ Y))
  (slide : ∀ i : Fin n, t ≫ f i.succ = f i.castSucc ≫ u)

include slide in
private lemma slide_power (i : Fin (n + 1)) :
    rotationPower t i.val ≫ f i = f 0 ≫ rotationPower u i.val := by
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero, power_zero, Category.id_comp, Category.comp_id]
  | succ i ih =>
    rw [Fin.val_succ, power_succ, Category.assoc, slide, ← Category.assoc, ← Fin.val_castSucc i,
      ih, Category.assoc, ← power_succ]

include slide in
private lemma slide_end (ht : rotationPower t (n + 2) = 𝟙 X)
    (hu : rotationPower u (n + 1) = 𝟙 Y) : t ≫ t ≫ f 0 = f (Fin.last n) ≫ u := by
  have h := slide_power t u f slide (Fin.last n)
  rw [Fin.val_last] at h
  calc
    t ≫ t ≫ f 0 = t ≫ t ≫ f 0 ≫ rotationPower u (n + 1) := by rw [hu, Category.comp_id]
    _ = t ≫ t ≫ rotationPower t n ≫ f (Fin.last n) ≫ u := by
      rw [power_succ, ← Category.assoc (f 0), ← h, Category.assoc]
    _ = f (Fin.last n) ≫ u := by
      rw [← Category.assoc t (rotationPower t n), ← power_succ_left,
        ← Category.assoc t (rotationPower t (n + 1)), ← power_succ_left, ht, Category.id_comp]

include slide in
/-- The rotation difference intertwines the full signed boundary with its interior part. -/
theorem rotation_sub_faces [Preadditive C] (ht : rotationPower t (n + 2) = 𝟙 X)
    (hu : rotationPower u (n + 1) = 𝟙 Y) :
    (𝟙 X - t) ≫ ((∑ i, f i) + t ≫ f 0) = (∑ i, f i) ≫ (𝟙 Y - u) := by
  have he := slide_end t u f slide ht hu
  have hs : t ≫ (∑ i, f i) = t ≫ f 0 + (∑ i : Fin n, f i.castSucc) ≫ u := by
    rw [Fin.sum_univ_succ f, comp_add, comp_sum, sum_comp]; simp only [slide]
  rw [sub_comp, Category.id_comp, comp_add, hs, he, comp_sub, Category.comp_id]
  conv_rhs => rhs; rw [Fin.sum_univ_castSucc f, add_comp]
  abel

private lemma absorb_power_left (N : X ⟶ X) (h : N ≫ t = N) (j : ℕ) :
    N ≫ rotationPower t j = N := by
  induction j with
  | zero => rw [power_zero, Category.comp_id]
  | succ j ih => rw [power_succ_left, ← Category.assoc, h, ih]

include slide in
private lemma norm_face (N : X ⟶ X) (ht : N ≫ t = N) (i : Fin (n + 1)) :
    N ≫ f i = N ≫ f 0 ≫ rotationPower u i.val := by
  rw [← slide_power t u f slide i, ← Category.assoc, absorb_power_left t N ht]

include slide in
private lemma face_norm_rev (P : Y ⟶ Y) (hu : u ≫ P = P) (i : Fin (n + 1)) :
    f i.rev ≫ P = rotationPower t i.val ≫ f (Fin.last n) ≫ P := by
  induction i using Fin.induction with
  | zero => rw [Fin.rev_zero, Fin.val_zero, power_zero, Category.id_comp]
  | succ i ih =>
    rw [Fin.rev_castSucc] at ih
    rw [Fin.rev_succ, Fin.val_succ, power_succ_left, Category.assoc, ← Fin.val_castSucc i, ← ih,
      ← Category.assoc, slide, Category.assoc, hu]

include slide in
/-- The norm intertwines the interior signed boundary with the full boundary. -/
theorem norm_faces [Preadditive C] (N : X ⟶ X) (P : Y ⟶ Y) (ht : N ≫ t = N) (hu : u ≫ P = P)
    (hN : N = ∑ i : Fin (n + 2), rotationPower t i.val)
    (hP : P = ∑ i : Fin (n + 1), rotationPower u i.val) :
    N ≫ (∑ i, f i) = ((∑ i, f i) + t ≫ f 0) ≫ P := by
  have left : N ≫ (∑ i, f i) = N ≫ f 0 ≫ P := by
    rw [comp_sum, hP, comp_sum, comp_sum]
    exact Finset.sum_congr rfl (fun i _ => norm_face t u f slide N ht i)
  have right : (∑ i, f i) ≫ P =
      (∑ i : Fin (n + 1), rotationPower t i.val) ≫ f (Fin.last n) ≫ P := by
    rw [sum_comp, sum_comp, ← Equiv.sum_comp Fin.revPerm (fun i => f i ≫ P)]
    exact Finset.sum_congr rfl (fun i _ => face_norm_rev t u f slide P hu i)
  have last := face_norm_rev t u f slide P hu (Fin.last n)
  rw [Fin.rev_last, Fin.val_last] at last
  have hN' : N = (∑ i : Fin (n + 1), rotationPower t i.val) + rotationPower t (n + 1) :=
    hN.trans (Fin.sum_univ_castSucc _)
  rw [left, add_comp, right, Category.assoc, last, ← Category.assoc t (rotationPower t n),
    ← power_succ_left, ← add_comp, ← hN', ← Category.assoc N (rotationPower t n),
    absorb_power_left t N ht]

section Family

variable [Preadditive C] (K : ℕ → C) (T N : ∀ n, K (n + 1) ⟶ K (n + 1))
  (s : ∀ n, K (n + 1) ⟶ K (n + 2)) (f : ∀ n, Fin (n + 1) → (K (n + 2) ⟶ K (n + 1)))
  (b : ∀ n, K (n + 2) ⟶ K (n + 1))

/-- The mixed boundary relation for a column family, from the interior rotation identities,
the wraparound face formula, and the contraction of the interior boundary. -/
theorem family_anticomm
    (hf : ∀ n (i : Fin n), T (n + 1) ≫ f n i.succ = f n i.castSucc ≫ T n)
    (hb : ∀ n, b n = (∑ i, f n i) + T (n + 1) ≫ f n 0)
    (ht : ∀ n, rotationPower (T n) (n + 1) = 𝟙 _)
    (hn : ∀ n, N n = ∑ i : Fin (n + 1), rotationPower (T n) i.val)
    (hl : ∀ n, T n ≫ N n = N n) (hr : ∀ n, N n ≫ T n = N n)
    (hc : ∀ n, s (n + 1) ≫ (∑ i, f (n + 1) i) + (∑ i, f n i) ≫ s n = 𝟙 _)
    (B : ∀ n, K (n + 1) ⟶ K (n + 2)) (hB : ∀ n, B n = connesComposite (N n) (s n) (T (n + 1)))
    (n : ℕ) : B (n + 1) ≫ b (n + 1) + b n ≫ B n = 0 := by
  rw [hB, hB]
  apply connesComposite_anticomm (c := ∑ i, f n i) (c' := ∑ i, f (n + 1) i)
  · rw [hb]
    exact rotation_sub_faces _ _ _ (hf (n + 1)) (ht (n + 2)) (ht (n + 1))
  · rw [hb]
    exact (norm_faces _ _ _ (hf n) _ _ (hr (n + 1)) (hl n) (hn (n + 1)) (hn n)).symm
  · exact hc n
  · rw [comp_sub, Category.comp_id, hr, sub_self]

end Family

end MathlibExt.Algebra.Homology.DGHochschildMixedModel
