/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Set

/-!
# Nullity under a principal pivot transform

The principal pivot transform exchanges input and output coordinates on the pivot set. Make
this exchange on the graph of the original matrix, imposing the zero coordinates that describe
a submatrix kernel. Keeping track of which zeros change sides gives the symmetric difference
in Brijder's nullity theorem, also for submatrices with different row and column sets.
-/

open Matrix
open scoped symmDiff

namespace Matrix

/-- **Principal pivot transform.** Partition $A$ into blocks $P,Q,R,S$, in reading order, on
$Z$ and its complement. When $P$ is nonsingular, replace these blocks by $P^{-1}$, $-P^{-1}Q$,
$RP^{-1}$ and $S-RP^{-1}Q$, respectively. This formula uses the total matrix inverse; the
nullity theorem requires the pivot block to be invertible.

Source: R. Brijder, *The nullity theorem for principal pivot transform*, Linear Algebra Appl.
439 (2013), no. 11, 3638–3642 (https://doi.org/10.1016/j.laa.2013.09.014), recalls the block
formula for a finite index set in
[arXiv:1307.4272v1, §3, Eq. (1), p. 2](https://arxiv.org/pdf/1307.4272v1#page=2).
Allowing any ambient index type in the definition is derived here: only the pivot indices
are summed over. -/
@[expose] public noncomputable def principalPivotTransform {ι K : Type*}
     [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (Z : Finset ι) : Matrix ι ι K :=
  let f : Z → ι := Subtype.val
  let g : {i : ι // i ∉ Z} → ι := Subtype.val
  let P := A.submatrix f f
  let Q := A.submatrix f g
  let R := A.submatrix g f
  let S := A.submatrix g g
  let e := (Equiv.sumCompl (fun i : ι ↦ i ∈ Z)).symm
  (Matrix.fromBlocks P⁻¹ (-(P⁻¹ * Q)) (R * P⁻¹) (S - R * P⁻¹ * Q)).submatrix e e

end Matrix

namespace PivotNullity

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private def mix (Z : Finset ι) (x y : ι → K) (i : ι) : K := if i ∈ Z then x i else y i

private def paths (A : Matrix ι ι K) (X Y : Finset ι) : Submodule K ((ι → K) × (ι → K)) where
  carrier := {p | A *ᵥ p.1 = p.2 ∧ (∀ i, i ∉ Y → p.1 i = 0) ∧ (∀ i, i ∈ X → p.2 i = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u, v⟩ ⟨w, z⟩ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    dsimp only at h1 h2 h3 g1 g2 g3
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · change A *ᵥ (u + w) = v + z
      rw [mulVec_add, h1, g1]
    · change u i + w i = 0
      rw [h2 i hi, g2 i hi, add_zero]
    · change v i + z i = 0
      rw [h3 i hi, g3 i hi, add_zero]
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · change A *ᵥ (c • u) = c • v
      rw [mulVec_smul, h1]
    · change c * u i = 0
      rw [h2 i hi, mul_zero]
    · change c * v i = 0
      rw [h3 i hi, mul_zero]

private abbrev restricted (A : Matrix ι ι K) (X Y : Finset ι) :=
  (A.submatrix ((↑) : X → ι) ((↑) : Y → ι)).mulVecLin

private lemma pivot_relation_blocks {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Field K] (P : Matrix m m K) (Q : Matrix m n K) (R : Matrix n m K) (S : Matrix n n K)
    (hP : IsUnit P.det) (x s : m → K) (y t : n → K) :
    fromBlocks P Q R S *ᵥ Sum.elim x y = Sum.elim s t ↔
      fromBlocks P⁻¹ (-(P⁻¹ * Q)) (R * P⁻¹) (S - R * P⁻¹ * Q) *ᵥ Sum.elim s y =
        Sum.elim x t := by
  have heq (a c : m → K) (b d : n → K) :
      Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d := by
    simp [funext_iff, Sum.forall]
  rw [fromBlocks_mulVec, fromBlocks_mulVec, heq, heq]
  change (P *ᵥ x + Q *ᵥ y = s ∧ R *ᵥ x + S *ᵥ y = t) ↔
    (P⁻¹ *ᵥ s + (-(P⁻¹ * Q)) *ᵥ y = x ∧
      (R * P⁻¹) *ᵥ s + (S - R * P⁻¹ * Q) *ᵥ y = t)
  simp only [neg_mulVec, ← sub_eq_add_neg, sub_mulVec, ← mulVec_mulVec]
  have top : P *ᵥ x + Q *ᵥ y = s ↔ P⁻¹ *ᵥ s - P⁻¹ *ᵥ (Q *ᵥ y) = x := by
    constructor
    · rintro rfl
      rw [mulVec_add, mulVec_mulVec x, P.nonsing_inv_mul hP, one_mulVec]
      abel
    · intro h
      rw [← h, mulVec_sub, mulVec_mulVec s, mulVec_mulVec (Q *ᵥ y), P.mul_nonsing_inv hP,
        one_mulVec, one_mulVec]
      abel
  rw [top]
  apply and_congr_right
  intro h
  rw [← h, mulVec_sub]
  abel_nf

/- Brijder's equation (2): pivoting interchanges the input and output on `Z` and leaves
both unchanged on its complement. -/
private lemma pivot_relation {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (Z : Finset ι)
    (hZ : IsUnit (A.submatrix ((↑) : Z → ι) ((↑) : Z → ι)).det) (u v : ι → K) :
    A *ᵥ u = v ↔ (A.principalPivotTransform Z) *ᵥ mix Z v u = mix Z u v := by
  let f : Z → ι := Subtype.val
  let g : {i : ι // i ∉ Z} → ι := Subtype.val
  let e := Equiv.sumCompl (fun i : ι ↦ i ∈ Z)
  let P := A.submatrix f f
  let Q := A.submatrix f g
  let R := A.submatrix g f
  let S := A.submatrix g g
  have transport (M : Matrix ι ι K) (x y : ι → K) :
      M *ᵥ x = y ↔ M.submatrix e e *ᵥ (x ∘ e) = y ∘ e := by
    rw [submatrix_mulVec_equiv]
    have hc : (x ∘ e) ∘ e.symm = x := funext fun i ↦ congrArg x (e.apply_symm_apply i)
    rw [hc]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i)⟩
  have hA : A.submatrix e e = fromBlocks P Q R S := by
    ext (i | i) (j | j) <;> rfl
  let B := fromBlocks P⁻¹ (-(P⁻¹ * Q)) (R * P⁻¹) (S - R * P⁻¹ * Q)
  have hB : (A.principalPivotTransform Z).submatrix e e = B := by
    change (B.submatrix e.symm e.symm).submatrix e e = B
    ext i j
    simp [submatrix_apply]
  have splitVec (x : ι → K) : x ∘ e = Sum.elim (x ∘ f) (x ∘ g) := by
    funext i
    cases i <;> rfl
  have splitMix (x y : ι → K) : mix Z x y ∘ e = Sum.elim (x ∘ f) (y ∘ g) := by
    funext i
    rcases i with i | i <;> simp [Function.comp_apply, e, mix, i.property, f, g]
  rw [transport A, transport (A.principalPivotTransform Z), hA, hB, splitVec, splitVec,
    splitMix, splitMix]
  exact pivot_relation_blocks P Q R S hZ (u ∘ f) (v ∘ f) (u ∘ g) (v ∘ g)

/- Extending a kernel vector by zero identifies it with a constrained pair on the graph of `A`. -/
private noncomputable def kernelPaths (A : Matrix ι ι K) (X Y : Finset ι) :
    LinearMap.ker (restricted A X Y) ≃ₗ[K] paths A X Y := by
  let pad (w : Y → K) (i : ι) : K := if hi : i ∈ Y then w ⟨i, hi⟩ else 0
  have row (u : ι → K) (w : Y → K) (onY : ∀ j : Y, u j = w j)
      (offY : ∀ j ∉ Y, u j = 0) (i : X) : (A *ᵥ u) i = restricted A X Y w i := by
    change (∑ j, A i j * u j) = ∑ j : Y, A i j * w j
    calc
      _ = ∑ j ∈ Y, A i j * u j := (Finset.sum_subset (Finset.subset_univ Y)
        (fun j _ hj ↦ by rw [offY j hj, mul_zero])).symm
      _ = ∑ j : Y, A i j * u j := (Finset.sum_coe_sort Y (fun j ↦ A i j * u j)).symm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ congrArg (A i j * ·) (onY j)
  -- Restriction is pointwise linear; its explicit inverse extends by zero.
  refine LinearEquiv.symm
    { toFun := fun p ↦ ⟨fun j ↦ p.val.1 j, ?_⟩
      invFun := fun w ↦ ⟨(pad w.val, A *ᵥ pad w.val), ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  · apply LinearMap.mem_ker.mpr
    funext i
    rw [← row p.val.1 _ (fun _ ↦ rfl) p.property.2.1 i, p.property.1]
    exact p.property.2.2 i i.property
  · refine ⟨rfl, fun i hi ↦ by simp [pad, hi], fun i hi ↦ ?_⟩
    exact (row (pad w.val) w.val (fun j ↦ by simp [pad, j.property])
      (fun j hj ↦ by simp [pad, hj]) ⟨i, hi⟩).trans
      (congrFun (LinearMap.mem_ker.mp w.property) ⟨i, hi⟩)
  · intro p
    have h : pad (fun j ↦ p.val.1 j) = p.val.1 := by
      funext i
      by_cases hi : i ∈ Y
      · simp [pad, hi]
      · simp [pad, hi, p.property.2.1 i hi]
    exact Subtype.ext (Prod.ext h ((congrArg (A *ᵥ ·) h).trans p.property.1))
  · intro w
    apply Subtype.ext
    funext j
    exact dite_eq_left j.property

/- Swapping input and output on `Z` identifies the two constrained path spaces. -/
private noncomputable def swapPaths {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A B : Matrix ι ι K) (Z X Y : Finset ι)
    (hrel : ∀ u v : ι → K, A *ᵥ u = v ↔ B *ᵥ mix Z v u = mix Z u v) :
    paths B X Y ≃ₗ[K] paths A (X ∆ (Z \ (X ∆ Y))) (Y ∆ (Z \ (X ∆ Y))) := by
  let swap (p : (ι → K) × (ι → K)) := (mix Z p.2 p.1, mix Z p.1 p.2)
  have invol : Function.Involutive swap := by
    intro p
    ext i <;> by_cases hi : i ∈ Z <;> simp [swap, mix, hi]
  let e : ((ι → K) × (ι → K)) ≃ₗ[K] ((ι → K) × (ι → K)) :=
    { toFun := swap
      invFun := swap
      left_inv := invol
      right_inv := invol
      map_add' p q := by ext i <;> by_cases hi : i ∈ Z <;> simp [swap, mix, hi]
      map_smul' c p := by ext i <;> by_cases hi : i ∈ Z <;> simp [swap, mix, hi] }
  apply e.ofSubmodules
  apply Submodule.ext
  rintro ⟨u, v⟩
  rw [Submodule.mem_map_equiv]
  change (B *ᵥ mix Z v u = mix Z u v ∧
      (∀ i, i ∉ Y → mix Z v u i = 0) ∧ (∀ i, i ∈ X → mix Z u v i = 0)) ↔
    A *ᵥ u = v ∧ (∀ i, i ∉ Y ∆ (Z \ (X ∆ Y)) → u i = 0) ∧
      (∀ i, i ∈ X ∆ (Z \ (X ∆ Y)) → v i = 0)
  rw [← hrel u v]
  apply and_congr_right'
  rw [← forall_and, ← forall_and]
  apply forall_congr'
  intro i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> by_cases hz : i ∈ Z <;>
    simp [Finset.mem_symmDiff, Finset.mem_sdiff, mix, hx, hy, hz, and_comm]

end PivotNullity

open PivotNullity in
/-- **Nullity theorem for the principal pivot transform.** Let $A$ be a square matrix over a
field, indexed by a finite set, and suppose $A[Z,Z]$ is invertible. For any row set $X$ and
column set $Y$, put $R=Z\setminus(X\mathbin{\triangle}Y)$. The right nullity of $(A*Z)[X,Y]$
equals the right nullity of $A[X\mathbin{\triangle}R,Y\mathbin{\triangle}R]$.

Source: R. Brijder, *The nullity theorem for principal pivot transform*, Linear Algebra Appl.
439 (2013), no. 11, 3638–3642 (https://doi.org/10.1016/j.laa.2013.09.014), read in
[arXiv:1307.4272v1, §4, Theorem 1, Eq. (4), p. 2](https://arxiv.org/pdf/1307.4272v1#page=2). -/
public theorem Matrix.finrank_ker_principalPivotTransform_submatrix
    {ι K : Type*} [Finite ι] [DecidableEq ι] [Field K] (A : Matrix ι ι K) (Z X Y : Finset ι)
    (hZ : IsUnit (A.submatrix ((↑) : Z → ι) ((↑) : Z → ι)).det) :
    let R := Z \ (X ∆ Y)
    Module.finrank K (LinearMap.ker
      (((A.principalPivotTransform Z).submatrix ((↑) : X → ι) ((↑) : Y → ι)).mulVecLin)) =
    Module.finrank K (LinearMap.ker
      ((A.submatrix ((↑) : (X ∆ R : Finset ι) → ι) ((↑) : (Y ∆ R : Finset ι) → ι)).mulVecLin)) := by
  let := Fintype.ofFinite ι
  let R := Z \ (X ∆ Y)
  let e := (kernelPaths (A.principalPivotTransform Z) X Y).trans
    ((swapPaths A (A.principalPivotTransform Z) Z X Y (pivot_relation A Z hZ)).trans
      (kernelPaths A (X ∆ R) (Y ∆ R)).symm)
  exact e.finrank_eq
