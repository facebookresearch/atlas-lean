/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Interpolation for congruence classes of central characters

Over a local coefficient ring, distinct residues have unit difference. Two finite products
therefore suffice to select a whole congruence class, without choosing a single element
whose residues separate all classes and without completing the coefficient ring.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open IsLocalRing

variable {R A ι : Type*} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]

private theorem separate_pair (f g : A →ₐ[R] R) {a : A}
    (h : residue R (f a) ≠ residue R (g a)) : ∃ y : A, f y = 1 ∧ g y = 0 := by
  have hu : IsUnit (f a - g a) := (residue_ne_zero_iff_isUnit _).mp <| by
    rw [map_sub]
    exact sub_ne_zero.mpr h
  obtain ⟨u, hu⟩ := hu
  refine ⟨algebraMap R A (↑u⁻¹ : R) * (a - algebraMap R A (g a)), ?_, ?_⟩
  · simp [← hu]
  · simp

/-- **Idempotent selecting a residue class.** Let $R$ be a commutative local ring with
residue field $k$, let $A$ be a commutative $R$-algebra and let $(f_i:A\to R)_{i\in I}$
be a finite family of $R$-algebra maps which jointly distinguish elements of $A$. Fix
$j\in I$. There is an idempotent $e\in A$ such that $f_i(e)=1$ when $f_i$ and $f_j$
have equal reductions $A\to k$, and $f_i(e)=0$ otherwise. The witness is obtained by
multiplying affine linear separators of pairs with unequal reductions.

Source: Algebraic interpolation form of the block criterion in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (equation (11.14) and Corollary 11.16)][dade1971blocknotes]. -/
public theorem exists_residue_class_idempotent [Finite ι] (f : ι → A →ₐ[R] R) (j : ι)
    (hsep : Function.Injective (fun a : A ↦ fun i ↦ f i a)) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ i,
      ((∀ a, residue R (f i a) = residue R (f j a)) → f i e = 1) ∧
      ((¬ ∀ a, residue R (f i a) = residue R (f j a)) → f i e = 0) := by
  classical
  let B : Set ι := {i | ∀ a, residue R (f i a) = residue R (f j a)}
  let C : Set ι := Bᶜ
  have hp (i : B) (l : C) : ∃ y : A, f i y = 1 ∧ f l y = 0 := by
    have hne : ¬ ∀ a, residue R (f l a) = residue R (f i a) := fun h ↦
      l.property (fun a ↦ (h a).trans (i.property a))
    obtain ⟨a, ha⟩ := not_forall.mp hne
    exact separate_pair _ _ (Ne.symm ha)
  choose y hy₁ hy₀ using hp
  let instIn : Fintype B := Fintype.ofFinite B
  let instOut : Fintype C := Fintype.ofFinite C
  let s (i : B) : A := ∏ l : C, y i l
  have hs₁ (i : B) : f i (s i) = 1 := by simp [s, hy₁]
  have hs₀ (l : C) (i : B) : f l (s i) = 0 := by
    simp only [s, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (hy₀ i l)
  let e : A := 1 - ∏ i : B, (1 - s i)
  have he₁ (i : B) : f i e = 1 := by
    simp only [e, map_sub, map_one, map_prod, sub_eq_self]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr (hs₁ i).symm)
  have he₀ (l : C) : f l e = 0 := by simp [e, hs₀ l]
  refine ⟨e, hsep (funext fun i ↦ ?_), fun i ↦ ⟨fun h ↦ he₁ ⟨i, h⟩, fun h ↦ he₀ ⟨i, h⟩⟩⟩
  change f i (e * e) = f i e
  by_cases hi : i ∈ B
  · simp [he₁ ⟨i, hi⟩]
  · simp [he₀ ⟨i, hi⟩]

end MathlibExt.GroupTheory.GlaubermanZStar
