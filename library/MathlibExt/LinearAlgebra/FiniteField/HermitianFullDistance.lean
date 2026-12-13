/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Hermitian matrices at full rank distance

The block lift keeps the input matrix in the lower-left corner. Two lifted words differ by a
matrix with invertible off-diagonal blocks and zero upper-left block. One additional word has
invertible difference from every lift. Multiplication matrices of a finite field extension supply
the input family, so no assumption about the existence of a rank-distance code is needed.
-/

namespace Matrix

/-- **Hermitian block code.** For a set $Z$ of square $m\times m$ matrices over $\mathbb F_{q^2}$,
write $A^*_{ij}=A_{ji}^q$. Take the matrices with block rows $(I,A^*)$ and $(A,AA^*)$ for $A\in Z$,
and adjoin the block diagonal matrix with diagonal blocks $0,I$.

Source: K.-U. Schmidt, *Hermitian rank distance codes*, Designs, Codes and Cryptography 86 (2018),
no. 7, 1469–1481, [DOI](https://doi.org/10.1007/s10623-017-0407-8), read in
[arXiv:1702.02793v2](https://arxiv.org/pdf/1702.02793v2#page=11), §4, Theorem 6, p. 11. This
is the displayed block family; the entrywise-power construction for any field is defined here. -/
@[expose] public noncomputable def hermitianBlockCode {F : Type*} [Field F] {m : ℕ} (q : ℕ)
    (Z : Set (Matrix (Fin m) (Fin m) F)) : Set (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :=
  insert (fromBlocks 0 0 0 1) ((fun A : Matrix (Fin m) (Fin m) F =>
    let t := Matrix.of fun i j => A j i ^ q
    fromBlocks 1 t A (A * t)) '' Z)

namespace FullDistance

private abbrev Mat (F : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) F
private abbrev Big (F : Type*) (m : ℕ) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F

variable {F : Type*} [Field F] {m : ℕ}

private def extra : Big F m := fromBlocks 0 0 0 1

private theorem offDiagonal {B C D : Mat F m} (hB : IsUnit B) (hC : IsUnit C) :
    IsUnit (fromBlocks (0 : Mat F m) B C D) := by
  let swap : Big F m := fromBlocks 0 1 1 0
  have he : fromBlocks (0 : Mat F m) B C D * swap = fromBlocks B 0 D C := by
    simp [swap, fromBlocks_multiply]
  have hn : (fromBlocks (0 : Mat F m) B C D * swap).det ≠ 0 := by
    rw [he, det_fromBlocks_zero₁₂]
    exact mul_ne_zero (B.isUnit_iff_isUnit_det.mp hB).ne_zero
      (C.isUnit_iff_isUnit_det.mp hC).ne_zero
  rw [det_mul] at hn
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn))

section Star

variable [StarRing F]
open scoped Matrix

private def lift (A : Mat F m) : Big F m := fromBlocks 1 Aᴴ A (A * Aᴴ)

private theorem herm_lift (A : Mat F m) : (lift A).IsHermitian := by
  simp [IsHermitian, lift, fromBlocks_conjTranspose]

private theorem herm_extra : (extra : Big F m).IsHermitian := by
  simp [IsHermitian, extra, fromBlocks_conjTranspose]

private theorem lift_inj : Function.Injective (lift (F := F) (m := m)) := by
  intro A B he; ext i j
  exact congrArg (fun M : Big F m => M (.inr i) (.inl j)) he

private theorem extra_ne (hm : 0 < m) (A : Mat F m) : lift A ≠ extra := by
  intro he; let i : Fin m := ⟨0, hm⟩
  have h := congrArg (fun M : Big F m => M (.inl i) (.inl i)) he
  simp [lift, extra] at h

private theorem diff_lifts {A B : Mat F m} (h : IsUnit (A - B)) : IsUnit (lift A - lift B) := by
  have he : lift A - lift B = fromBlocks (0 : Mat F m) (A - B)ᴴ (A - B) (A * Aᴴ - B * Bᴴ) := by
    ext (i | i) (j | j) <;> simp [lift, conjTranspose_sub]
  rw [he]; exact offDiagonal ((isUnit_conjTranspose _).mpr h) h

private theorem diff_extra (A : Mat F m) : IsUnit (lift A - extra) := by
  have he : lift A - extra = fromBlocks 1 Aᴴ A (A * Aᴴ - 1) := by
    ext (i | i) (j | j) <;> simp [lift, extra]
  rw [he, isUnit_iff_isUnit_det, det_fromBlocks_one₁₁, sub_right_comm, sub_self, zero_sub]
  exact (isUnit_iff_isUnit_det _).mp (isUnit_one.neg)

private theorem lift_properties [Finite F] (hm : 0 < m) (Z : Set (Mat F m))
    (hZ : Z.Pairwise fun A B => IsUnit (A - B)) :
    let Y := insert extra (lift '' Z)
    Y.ncard = Z.ncard + 1 ∧ (∀ A ∈ Y, A.IsHermitian) ∧ Y.Pairwise fun A B => IsUnit (A - B) := by
  classical
  have hn : extra ∉ lift '' Z := by rintro ⟨A, _, he⟩; exact extra_ne hm A he
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem hn, Set.ncard_image_of_injective _ lift_inj]
  · rintro A (rfl | ⟨a, _, rfl⟩)
    · exact herm_extra
    · exact herm_lift a
  · intro A hA B hB ne
    rcases hA with rfl | ⟨a, ha, rfl⟩ <;> rcases hB with rfl | ⟨b, hb, rfl⟩
    · exact (ne rfl).elim
    · simpa only [neg_sub] using (diff_extra b).neg
    · exact diff_extra a
    · exact diff_lifts (hZ ha hb (fun h => ne (congrArg lift h)))

end Star

private noncomputable abbrev frobStar (K F : Type*) [Field K] [Finite K] [Field F] [Algebra K F]
    [FiniteDimensional K F] (hd : Module.finrank K F = 2) : StarRing F := by
  let _ := Fintype.ofFinite K
  let _ : Finite F := Module.finite_of_finite K
  let _ := Fintype.ofFinite F
  refine { star := fun x => x ^ Nat.card K, star_involutive := ?_, star_mul := ?_, star_add := ?_ }
  · intro x
    change (x ^ Nat.card K) ^ Nat.card K = x
    have hc := Module.natCard_eq_pow_finrank (K := K) (V := F)
    rw [hd] at hc
    rw [← pow_mul, ← sq, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · intro x y; rw [mul_pow, mul_comm]
  · intro x y; change (x + y) ^ Nat.card K = x ^ Nat.card K + y ^ Nat.card K
    rw [Nat.card_eq_fintype_card]; exact (FiniteField.frobeniusAlgHom K F).map_add x y

private theorem seed (F : Type*) [Field F] [Finite F] (m : ℕ) (hm : 0 < m) :
    ∃ Z : Set (Mat F m), Z.ncard = Nat.card F ^ m ∧ Z.Pairwise fun A B => IsUnit (A - B) := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨_, hprime, _⟩ := FiniteField.card F p
  let _ : Fact p.Prime := ⟨hprime⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let E := FiniteField.Extension F p m
  let b := (Module.finBasis F E).reindex (finCongr (FiniteField.finrank_extension F p m))
  let ρ := Algebra.leftMulMatrix b
  have inj : Function.Injective ρ := Algebra.leftMulMatrix_injective b
  refine ⟨Set.range ρ, ?_, ?_⟩
  · exact (Set.ncard_range_of_injective inj).trans (FiniteField.natCard_extension F p m)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hn
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun he => hn (congrArg ρ he)))).map ρ

end FullDistance

open FullDistance Module

/-- **A block lift with full Hermitian rank distance.** Let $F/K$ be a quadratic extension of a
finite field of order $q$, and let $Z$ be a set of $m\times m$ matrices over $F$, with $m>0$.
If all differences of distinct matrices in $Z$ are invertible, the block code has $|Z|+1$ members,
all Hermitian for $x\mapsto x^q$, and every difference of distinct codewords is invertible.

Source: K.-U. Schmidt, *Hermitian rank distance codes*, Designs, Codes and Cryptography 86 (2018),
no. 7, 1469–1481, [DOI](https://doi.org/10.1007/s10623-017-0407-8), read in
[arXiv:1702.02793v2](https://arxiv.org/pdf/1702.02793v2#page=11), §4, Theorem 6, p. 11.
Schmidt states the construction for $|Z|=q^{2m}$; the statement for arbitrary input size is proved
here. -/
public theorem hermitianBlockCode_fullDistance (K F : Type*) [Field K] [Finite K] [Field F]
    [Algebra K F] [FiniteDimensional K F] (hd : finrank K F = 2) {m : ℕ} (hm : 0 < m)
    (Z : Set (Matrix (Fin m) (Fin m) F)) (hZ : Z.Pairwise fun A B => IsUnit (A - B)) :
    let Y := hermitianBlockCode (Nat.card K) Z
    Y.ncard = Z.ncard + 1 ∧ (∀ A ∈ Y, ∀ i j, A i j = A j i ^ Nat.card K) ∧
      Y.Pairwise fun A B => IsUnit (A - B) := by
  classical
  let _ : Finite F := Module.finite_of_finite K
  let _ := frobStar K F hd
  obtain ⟨hc, hh, hp⟩ := lift_properties hm Z hZ
  exact ⟨hc, fun A h i j => (congrArg (fun M : Big F m => M i j) (hh A h)).symm, hp⟩

/-- **Existence of a Hermitian code of size $q^{2m}+1$ at full distance.** Let $F/K$ be a
quadratic extension of a finite field of order $q$ and $m\ge1$. There is a set of $q^{2m}+1$
Hermitian $2m\times2m$ matrices over $F$, using the $q$-Frobenius as conjugation, such that
all differences of distinct matrices in the set are invertible.

Source: K.-U. Schmidt, *Hermitian rank distance codes*, Designs, Codes and Cryptography 86 (2018),
no. 7, 1469–1481, [DOI](https://doi.org/10.1007/s10623-017-0407-8), read in
[arXiv:1702.02793v2](https://arxiv.org/pdf/1702.02793v2#page=10), §4, pp. 10–11. Schmidt
notes a finite-field construction for the input set (as attributed to [6]) and gives the
Hermitian code in Theorem 6. -/
public theorem exists_hermitian_fullDistance_code (K F : Type*) [Field K] [Finite K] [Field F]
    [Algebra K F] [FiniteDimensional K F] (hd : finrank K F = 2) (m : ℕ) (hm : 0 < m) :
    ∃ Y : Set (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F),
      Y.ncard = Nat.card K ^ (2 * m) + 1 ∧ (∀ A ∈ Y, ∀ i j, A i j = A j i ^ Nat.card K) ∧
        Y.Pairwise fun A B => IsUnit (A - B) := by
  let _ : Finite F := Module.finite_of_finite K
  obtain ⟨Z, hcard, hZ⟩ := seed F m hm
  obtain ⟨hc, hh, hp⟩ := hermitianBlockCode_fullDistance K F hd hm Z hZ
  refine ⟨_, hc.trans ?_, hh, hp⟩
  rw [hcard, Module.natCard_eq_pow_finrank (K := K) (V := F), hd, pow_mul]

end Matrix
