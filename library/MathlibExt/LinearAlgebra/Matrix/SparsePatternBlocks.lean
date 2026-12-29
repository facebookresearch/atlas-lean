/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Extension.Linear
public import MathlibExt.LinearAlgebra.Matrix.SparseGenericDeterminant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Block decompositions of sparse generic matrices

A transversal makes the pattern determinant nonzero. After moving a transversal to the
diagonal, the support components give the irreducible factors, up to order and units.
-/

@[expose] public section

open Matrix Finset Relation

namespace MetaMathlibExt.Matrix

/-- The symbolic matrix of a zero pattern has a separate indeterminate in each permitted
position and a zero in every other position. The row is the target and the column the source.

Sources: Lin, Antoneli and Wang, *Automated Classification of Homeostasis Structure in
Input-Output Networks*, §2.1, paragraph after Definition 2.5, doi:10.1007/s11538-026-01679-3. -/
noncomputable def patternMatrix {ι : Type*} (allowed : ι → ι → Prop) :
    Matrix ι ι (MvPolynomial (ι × ι) ℝ) := by
  classical exact of fun i j ↦ if allowed i j then MvPolynomial.X (i, j) else 0

/-- A structural determinant is nonzero precisely when the allowed positions contain a
permutation transversal (one allowed entry in every row and every column).

Sources: Lin, Antoneli and Wang, §2.1, paragraph after Definition 2.5; the exact
transversal criterion here follows from determinant expansion and specialization. -/
theorem pattern_det_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (allowed : ι → ι → Prop) :
    (patternMatrix allowed).det ≠ 0 ↔ ∃ σ : Equiv.Perm ι, ∀ j, allowed (σ j) j := by
  classical
  constructor
  · contrapose!
    intro h
    rw [det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨j, hj⟩ := h σ
    rw [Finset.prod_eq_zero (f := fun i ↦ patternMatrix allowed (σ i) i) (mem_univ j)
      (by simp [patternMatrix, hj]), smul_zero]
  · rintro ⟨σ, hσ⟩ hz
    let M := (1 : Matrix ι ι ℝ).submatrix id σ
    let ev := MvPolynomial.eval (fun p : ι × ι ↦ M p.1 p.2)
    have hm : ev.mapMatrix (patternMatrix allowed) = M := by
      ext i j
      by_cases h : allowed i j
      · simp [ev, patternMatrix, h]
      · have hij : i ≠ σ j := fun e ↦ h (e ▸ hσ j)
        simp [ev, patternMatrix, h, M, Matrix.one_apply, hij]
    have hd := congrArg Matrix.det hm
    rw [← RingHom.map_det, hz, map_zero] at hd
    have hs : (Equiv.Perm.sign σ : ℝ) ≠ 0 :=
      ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom ℝ)).ne_zero
    exact hs (by simpa [M, det_permute'] using hd.symm)

/-- Nonzero off-diagonal entries give directed steps from row to column after aligning a
transversal.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.5. -/
private def stepRel {ι R : Type*} [Zero R] (A : Matrix ι ι R) (i j : ι) : Prop :=
  i ≠ j ∧ A i j ≠ 0

/-- For a square matrix whose rows and columns are identified by a matching, label an index
by all indices that reach it in the nonzero support. Equal labels are the strongly connected
components. The linear extension of inclusion only chooses an order among unrelated blocks.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (Frobenius–König
block form); the labels implement the reachability order. -/
noncomputable def blockLabel {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) (i : ι) :
    LinearExtension (Finset ι) := by
  classical exact toLinearExtension (univ.filter fun j ↦
    ReflTransGen (fun u v ↦ u ≠ v ∧ A u v ≠ 0) j i)

private theorem label_mono {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R} {i j : ι}
    (h : ReflTransGen (stepRel A) i j) : blockLabel A i ≤ blockLabel A j := by
  classical
  have hs {x y} (hxy : ReflTransGen (stepRel A) x y) :
      (univ.filter fun k ↦ ReflTransGen (stepRel A) k x) ⊆
        (univ.filter fun k ↦ ReflTransGen (stepRel A) k y) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans hxy⟩
  exact toLinearExtension.monotone (hs h)

private theorem label_eq_iff {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R} {i j : ι} :
    blockLabel A i = blockLabel A j ↔
      ReflTransGen (stepRel A) i j ∧ ReflTransGen (stepRel A) j i := by
  classical
  constructor
  · intro h
    change (univ.filter fun k ↦ ReflTransGen (stepRel A) k i) =
      (univ.filter fun k ↦ ReflTransGen (stepRel A) k j) at h
    have mem (k : ι) : ReflTransGen (stepRel A) k i ↔ ReflTransGen (stepRel A) k j := by
      simpa using (Finset.ext_iff.mp h k)
    exact ⟨(mem i).mp .refl, (mem j).mpr .refl⟩
  · rintro ⟨h, h'⟩
    exact le_antisymm (label_mono h) (label_mono h')

/-- The reachability-component labels put the matrix in block upper triangular form.

Sources: Lin, Antoneli and Wang, §2.1, following Definition 2.5. -/
theorem blockTriangular_blockLabel {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) :
    A.BlockTriangular (blockLabel A) := by
  intro i j hij
  by_contra hn
  have hne : i ≠ j := fun e ↦ (e ▸ hij).false
  exact hij.not_ge (label_mono (.single ⟨hne, hn⟩))

private theorem lift_path {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R}
    {k : LinearExtension (Finset ι)} {i j : ι} (hi : blockLabel A i = k)
    (p : ReflTransGen (stepRel A) i j) (hj : blockLabel A j = k) :
    ReflTransGen (stepRel (A.toSquareBlock (blockLabel A) k)) ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction p with
  | refl => exact .refl
  | @tail u v p huv ih =>
    have h₁ := label_mono p
    have h₂ := label_mono (ReflTransGen.single huv)
    rw [hi] at h₁
    rw [hj] at h₂
    have hu := le_antisymm h₂ h₁
    exact (ih hu).tail ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩

/-- After matching the columns to rows by `σ` and reindexing the rows accordingly, the
support components form an upper triangular decomposition with support-irreducible diagonal
blocks. The product of their determinants is the original determinant times the row sign.
The decomposition works for any row permutation; a transversal gives nonzero diagonal entries.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (block form).
The sign records the unsorted row and column orders explicitly. -/
theorem sparseBlockDecomposition {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (σ : Equiv.Perm ι) :
    let A := H.submatrix σ id
    let b := blockLabel A
    A.BlockTriangular b ∧ (∀ k, MetaMathlibExt.Matrix.IsSupportIrreducible (A.toSquareBlock b k)) ∧
      (Equiv.Perm.sign σ : R) * H.det = ∏ k ∈ univ.image b, (A.toSquareBlock b k).det := by
  dsimp only
  let A := H.submatrix σ id
  refine ⟨blockTriangular_blockLabel A, ?_,
    (det_permute σ H).symm.trans (blockTriangular_blockLabel A).det⟩
  intro k i j
  exact lift_path i.property ((label_eq_iff.mp (i.property.trans j.property.symm)).1) j.property

/-- Evaluating the formal partial derivatives at a numerical matrix respecting the zero
pattern gives its actual determinant, even if some allowed partials vanish at this point.

Sources: derived here by determinant functoriality; compare Wang, Huang, Antoneli and
Golubitsky, §1.5, equations (1.11)–(1.12). -/
theorem eval_pattern_det {ι : Type*} [Fintype ι] [DecidableEq ι] (allowed : ι → ι → Prop)
    (M : Matrix ι ι ℝ) (h : ∀ i j, ¬allowed i j → M i j = 0) :
    MvPolynomial.eval (fun p : ι × ι ↦ M p.1 p.2) (patternMatrix allowed).det = M.det := by
  classical
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases ha : allowed i j
  · simp [patternMatrix, ha]
  · simp [patternMatrix, ha, h i j ha]

/-- Align any transversal of the symbolic homeostasis matrix with the diagonal. The
nonempty diagonal blocks of the resulting component order have irreducible determinants.
Their multiset of determinants agrees, up to order and multiplication by units, with every
irreducible factorization of the original determinant.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.5, Theorem 1.11 and equation (1.12). -/
theorem unique_sparse_det_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (allowed : ι → ι → Prop) (σ : Equiv.Perm ι) (hσ : ∀ j, allowed (σ j) j) :
    let H := patternMatrix allowed
    let A := H.submatrix σ id
    let b := blockLabel A
    let factors := (univ.image b).val.map (fun k ↦ (A.toSquareBlock b k).det)
    (∀ f ∈ factors, Irreducible f) ∧ Associated factors.prod H.det ∧
      ∀ g : Multiset _, (∀ f ∈ g, Irreducible f) → Associated g.prod H.det →
        Multiset.Rel Associated factors g := by
  classical
  dsimp only
  let H := patternMatrix allowed
  let A := H.submatrix σ id
  let b := blockLabel A
  let factors := (univ.image b).val.map (fun k ↦ (A.toSquareBlock b k).det)
  have hirr : ∀ f ∈ factors, Irreducible f := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hf
    obtain ⟨i, _, hi⟩ := mem_image.mp hk
    let I := {a // b a = k}
    let _ : Nonempty I := ⟨⟨i, hi⟩⟩
    let e : I × I ↪ ι × ι :=
      ⟨fun p ↦ (σ p.1.val, p.2.val), fun _ _ eq ↦ Prod.ext
        (Subtype.ext (σ.injective (congrArg Prod.fst eq))) (Subtype.ext (congrArg Prod.snd eq))⟩
    apply MetaMathlibExt.Matrix.irreducible_det_of_generic_support e
    · intro i j
      change patternMatrix allowed (σ i.val) j.val = 0 ∨ _
      by_cases h : allowed (σ i.val) j.val
      · right
        change patternMatrix allowed (σ i.val) j.val = MvPolynomial.X (σ i.val, j.val)
        simp [patternMatrix, h]
      · exact Or.inl (by simp [patternMatrix, h])
    · intro j
      change patternMatrix allowed (σ j.val) j.val ≠ 0
      simp [patternMatrix, hσ]
    · exact (sparseBlockDecomposition H σ).2.1 k
  have hassoc : Associated factors.prod H.det := by
    change Associated (∏ k ∈ univ.image b, (A.toSquareBlock b k).det) H.det
    rw [← (sparseBlockDecomposition H σ).2.2]
    exact associated_unit_mul_left _ _ ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _))
  exact ⟨hirr, hassoc, fun g hg ht ↦ UniqueFactorizationMonoid.factors_unique hirr hg
    (hassoc.trans ht.symm)⟩

open Filter in
/-- Keep a singular block fixed in a matrix whose transversal has been moved onto the
main diagonal. Adding the same scalar to the other matched entries makes *every* other
block nonsingular, apart from finitely many scalar values. Thus even a simultaneous
vanishing can be approached by single-block vanishing without activating forbidden entries.

Sources: derived here from the block criterion of Wang, Huang, Antoneli and Golubitsky,
§1.5, Definition 1.12, using the characteristic polynomials of the other blocks. -/
theorem single_block_along_matched_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (b : ι → κ) (k : κ)
    (hk : (A.toSquareBlock b k).det = 0) : ∀ᶠ t : ℝ in cofinite, ∀ l,
      ((A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b l).det = 0 ↔ l = k := by
  classical
  apply eventually_all.mpr
  intro l
  by_cases hl : l = k
  · subst l
    apply Eventually.of_forall
    intro t
    have h : (A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b k =
        A.toSquareBlock b k := by
      ext i j
      simp [toSquareBlock_def, diagonal_apply, i.property]
    simp [h, hk]
  · let B := A.toSquareBlock b l
    filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite (-B).charpoly_monic.ne_zero]
      with t ht
    have h : (A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b l =
        Matrix.scalar _ t - (-B) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [B, toSquareBlock_def, i.property, hl, Matrix.scalar_apply, add_comm]
      · have hne : i.val ≠ j.val := fun e ↦ hij (Subtype.ext e)
        simp [B, toSquareBlock_def, Matrix.scalar_apply, diagonal_apply, hij, hne]
    rw [Matrix.eval_charpoly] at ht
    rw [h]
    exact iff_of_false ht hl

end MetaMathlibExt.Matrix
