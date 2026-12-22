/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases

/-!
# Extending nonsingular principal submatrices

Eliminating a nonsingular principal block leaves a symmetric Schur complement. A nonzero diagonal
entry gives a one-coordinate extension. If the chosen diagonal entry vanishes, a nonzero entry in
its row gives a two-coordinate extension. This argument works also in characteristic two.
-/

namespace Matrix

variable {K ι m n q : Type*} [Field K]

omit [Field K] in
private theorem fromBlocks_submatrix_sum_map
    (U : Matrix m m K) (V : Matrix m n K) (W : Matrix n m K) (Z : Matrix n n K)
    (e : q → n) :
    (fromBlocks U V W Z).submatrix (Sum.map id e) (Sum.map id e) =
      fromBlocks U (V.submatrix id e) (W.submatrix e id) (Z.submatrix e e) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

private theorem det_schur_submatrix [Fintype m] [DecidableEq m] [Fintype q] [DecidableEq q]
    (U : Matrix m m K) (V : Matrix m n K) (W : Matrix n m K) (Z : Matrix n n K)
    (hU : U.det ≠ 0) (e : q → n) :
    ((fromBlocks U V W Z).submatrix (Sum.map id e) (Sum.map id e)).det =
      U.det * ((Z - W * U⁻¹ * V).submatrix e e).det := by
  let _ : Invertible U := invertibleOfIsUnitDet U (isUnit_iff_ne_zero.mpr hU)
  rw [fromBlocks_submatrix_sum_map, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2

private theorem schur_isSymm [Fintype m] [DecidableEq m]
    {U : Matrix m m K} (hU : U.IsSymm) (V : Matrix m n K)
    {Z : Matrix n n K} (hZ : Z.IsSymm) : (Z - Vᵀ * U⁻¹ * V).IsSymm := by
  apply hZ.sub
  change (Vᵀ * U⁻¹ * V)ᵀ = Vᵀ * U⁻¹ * V
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hU.eq, transpose_transpose]
  exact (Matrix.mul_assoc _ _ _).symm

private theorem exists_small_nonsingular_submatrix [Fintype n] [DecidableEq n]
    {Z : Matrix n n K} (hZ : Z.IsSymm) (hdet : Z.det ≠ 0) (x : n) :
    ∃ (k : ℕ) (e : Fin k ↪ n), k ≤ 2 ∧ x ∈ Set.range e ∧ (Z.submatrix e e).det ≠ 0 := by
  classical
  by_cases hx : Z x x = 0
  · have hrow : ∃ y, Z x y ≠ 0 := by
      by_contra! hzero
      have hmul := congrArg (fun A : Matrix n n K => A x x)
        (mul_nonsing_inv Z (isUnit_iff_ne_zero.mpr hdet))
      rw [Matrix.mul_apply] at hmul
      simp [hzero] at hmul
    obtain ⟨y, hy⟩ := hrow
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    let e : Fin 2 ↪ n := ⟨![x, y], by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hxy]⟩
    refine ⟨2, e, le_rfl, ⟨0, rfl⟩, ?_⟩
    rw [det_fin_two]
    change Z x x * Z y y - Z x y * Z y x ≠ 0
    rw [hx, zero_mul, zero_sub, hZ.apply x y]
    exact neg_ne_zero.mpr (mul_ne_zero hy hy)
  · let e : Fin 1 ↪ n := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
    refine ⟨1, e, by decide, ⟨0, rfl⟩, ?_⟩
    rwa [det_fin_one]

omit [Field K] in
private theorem isSymm_submatrix_compl_blocks [DecidableEq ι] (A : Matrix ι ι K)
    (hs : A.IsSymm) (s : Finset ι) :
    A.submatrix (Equiv.sumCompl (fun i => i ∈ s)) (Equiv.sumCompl (fun i => i ∈ s)) =
      fromBlocks (A.submatrix (fun x : s => x.val) (fun x : s => x.val))
        (A.submatrix (fun x : s => x.val) (fun x : {i // i ∉ s} => x.val))
        (A.submatrix (fun x : s => x.val) (fun x : {i // i ∉ s} => x.val))ᵀ
        (A.submatrix (fun x : {i // i ∉ s} => x.val) (fun x : {i // i ∉ s} => x.val)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · change A i.val j.val = A j.val i.val
    exact hs.apply j.val i.val
  · rfl

/-- **A prescribed coordinate extends a nonsingular principal submatrix by at most two.**
Let $A$ be a nonsingular symmetric matrix on a finite index set over a field, and let $s$ index a
nonsingular principal submatrix. For each index $x$ outside $s$, there is a larger index set $t$
containing $s$ and $x$, with $|t|\le |s|+2$, whose principal submatrix is nonsingular.
The field may have characteristic two. -/
public theorem IsSymm.exists_nonsingular_principalExtension [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (hs : A.IsSymm) (hA : A.det ≠ 0) (s : Finset ι)
    (hdet : (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det ≠ 0)
    {x : ι} (hx : x ∉ s) :
    ∃ t : Finset ι, s ⊆ t ∧ x ∈ t ∧ t.card ≤ s.card + 2 ∧
      (A.submatrix (fun i : t => i.val) (fun i : t => i.val)).det ≠ 0 := by
  classical
  let u := (s : Set ι)ᶜ
  let U := A.submatrix (fun i : s => i.val) (fun i : s => i.val)
  let V := A.submatrix (fun i : s => i.val) (fun i : u => i.val)
  let Z := A.submatrix (fun i : u => i.val) (fun i : u => i.val)
  let D := Z - Vᵀ * U⁻¹ * V
  let E := Equiv.sumCompl (fun i => i ∈ s)
  have hsplit : A.submatrix E E = Matrix.fromBlocks U V Vᵀ Z :=
    isSymm_submatrix_compl_blocks A hs s
  have hn : (Matrix.fromBlocks U V Vᵀ Z).det ≠ 0 := by
    rwa [← hsplit, det_submatrix_equiv_self]
  have hD : D.det ≠ 0 := by
    let _ : Invertible U := invertibleOfIsUnitDet U (isUnit_iff_ne_zero.mpr hdet)
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hn
    exact right_ne_zero_of_mul hn
  have hDs : D.IsSymm := schur_isSymm (hs.submatrix _) V (hs.submatrix _)
  obtain ⟨k, e, hk, ⟨j, hj⟩, he⟩ := exists_small_nonsingular_submatrix hDs hD ⟨x, hx⟩
  have hmap : Function.Injective (Sum.map (id : s → s) e) :=
    Function.Injective.sumMap (fun _ _ h => h) e.injective
  let f : s ⊕ Fin k ↪ ι := ⟨E ∘ Sum.map id e, E.injective.comp hmap⟩
  let t : Finset ι := Finset.univ.map f
  have hmem : ∀ i, i ∈ t ↔ i ∈ Set.range f := by
    intro i
    simp [t, Set.mem_range]
  let g : (s ⊕ Fin k) ≃ t := Equiv.ofBijective
    (fun i => ⟨f i, (hmem _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨a, ha⟩ := (hmem _).mp i.property
      exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨t, fun i hi => (hmem _).mpr ⟨Sum.inl ⟨i, hi⟩, rfl⟩,
    (hmem _).mpr ⟨Sum.inr j, congrArg Subtype.val hj⟩, ?_, ?_⟩
  · simpa [t] using Nat.add_le_add_left hk s.card
  · have hsmall : (A.submatrix f f).det ≠ 0 := by
      change ((A.submatrix E E).submatrix (Sum.map id e) (Sum.map id e)).det ≠ 0
      rw [hsplit, det_schur_submatrix U V Vᵀ Z hdet e]
      exact mul_ne_zero hdet he
    intro hz
    apply hsmall
    have hd := det_submatrix_equiv_self g (A.submatrix (fun i : t => i.val) (fun i : t => i.val))
    exact hd.trans hz

-- Generalize `block_unitary_complement` in `UnitaryComplementaryMinors.lean` from a unitary
-- matrix and its conjugate transpose to a nonsingular matrix and its inverse. Filling the left
-- columns with inverse columns makes the product upper block triangular.
private theorem det_toBlocks₂₂_eq_det_mul_det_inv_toBlocks₁₁
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix (m ⊕ n) (m ⊕ n) K) (hA : A.det ≠ 0) :
    A.toBlocks₂₂.det = A.det * A⁻¹.toBlocks₁₁.det := by
  let I : Matrix (m ⊕ n) (m ⊕ n) K := 1
  have hmul : A * fromCols A⁻¹.toCols₁ I.toCols₂ = fromCols I.toCols₁ A.toCols₂ := by
    rw [mul_fromCols]
    change fromCols (A * A⁻¹).toCols₁ (A * 1).toCols₂ = _
    rw [mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have hleft : fromCols A⁻¹.toCols₁ I.toCols₂ =
      fromBlocks A⁻¹.toBlocks₁₁ 0 A⁻¹.toBlocks₂₁ 1 := by
    ext (i | i) (j | j) : 1 <;> simp [I, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁]
  have hright : fromCols I.toCols₁ A.toCols₂ =
      fromBlocks 1 A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    ext (i | i) (j | j) : 1 <;> simp [I, Matrix.one_apply, toBlocks₁₂, toBlocks₂₂]
  rw [hleft, hright] at hmul
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    det_one, mul_one, one_mul] using (congrArg det hmul).symm

/-- **Complementary principal determinants of an inverse.** For an invertible matrix $A$ over a
field, the principal determinant on the complement of a set of indices $s$ is the determinant
of $A$ times the principal determinant of $A^{-1}$ on $s$. The index set is finite. -/
public theorem det_principal_compl_eq_det_mul_det_inv [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (hA : A.det ≠ 0) (s : Finset ι) :
    (A.submatrix (fun i : {i // i ∉ s} => i.val) (fun i : {i // i ∉ s} => i.val)).det =
      A.det * (A⁻¹.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  let e := Equiv.sumCompl (fun i => i ∈ s)
  have h : (A.submatrix e e).det ≠ 0 := by simpa only [det_submatrix_equiv_self] using hA
  have hp := det_toBlocks₂₂_eq_det_mul_det_inv_toBlocks₁₁ (A.submatrix e e) h
  rw [det_submatrix_equiv_self, inv_submatrix_equiv] at hp
  exact hp

/-- **Delete one or two coordinates outside a nonsingular principal submatrix.** Let $A$ be a
nonsingular symmetric matrix over a field on a finite index set. If a proper set $s$ of
protected indices has a nonsingular principal submatrix, there is a proper subset containing
$s$, with at most two indices removed, whose principal submatrix is nonsingular. -/
public theorem IsSymm.exists_nonsingular_principalDeletion [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (hs : A.IsSymm) (hA : A.det ≠ 0) (s : Finset ι)
    (hproper : s ≠ Finset.univ)
    (hsdet : (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det ≠ 0) :
    ∃ t : Finset ι, s ⊆ t ∧ t ≠ Finset.univ ∧ (Finset.univ \ t).card ≤ 2 ∧
      (A.submatrix (fun i : t => i.val) (fun i : t => i.val)).det ≠ 0 := by
  classical
  let u := {i : ι // i ∉ s}
  obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => hproper (Finset.Subset.antisymm
    (Finset.subset_univ s) h))
  have hxs : x ∉ s := (Finset.mem_sdiff.mp hx).2
  have hAi : A⁻¹.det ≠ 0 := by
    intro hz
    have h := det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr hA)
    simp [hz] at h
  have hsi : A⁻¹.IsSymm := by
    change A⁻¹ᵀ = A⁻¹
    rw [transpose_nonsing_inv, hs.eq]
  let W : Matrix u u K := A⁻¹.submatrix Subtype.val Subtype.val
  have hW : W.det ≠ 0 := by
    change (A⁻¹.submatrix (fun i : u => i.val) (fun i : u => i.val)).det ≠ 0
    rw [det_principal_compl_eq_det_mul_det_inv A⁻¹ hAi s,
      nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]
    exact mul_ne_zero hAi hsdet
  obtain ⟨k, e, hk, ⟨j, hj⟩, he⟩ :=
    exists_small_nonsingular_submatrix (hsi.submatrix Subtype.val) hW ⟨x, hxs⟩
  let f : Fin k ↪ ι := ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
  let r : Finset ι := Finset.univ.map f
  have hmem : ∀ i, i ∈ r ↔ i ∈ Set.range f := by
    intro i
    simp [r, Set.mem_range]
  let g : Fin k ≃ r := Equiv.ofBijective
    (fun i => ⟨f i, (hmem _).mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg (fun y : r => y.val) h), fun i => by
      obtain ⟨a, ha⟩ := (hmem _).mp i.property
      exact ⟨a, Subtype.ext ha⟩⟩
  have hminor : (A⁻¹.submatrix (fun i : r => i.val) (fun i : r => i.val)).det ≠ 0 := by
    intro hz
    apply he
    have hd := det_submatrix_equiv_self g (A⁻¹.submatrix (fun i : r => i.val) (fun i : r => i.val))
    exact hd.trans hz
  let t := Finset.univ \ r
  have hsub : s ⊆ t := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    rintro hr
    obtain ⟨a, rfl⟩ := (hmem i).mp hr
    exact (e a).property hi
  have hxr : x ∈ r := (hmem _).mpr ⟨j, congrArg Subtype.val hj⟩
  have ht : t ≠ Finset.univ := fun h =>
    (Finset.mem_sdiff.mp (h ▸ (Finset.mem_univ x) : x ∈ t)).2 hxr
  have hcompl : Finset.univ \ t = r := by
    ext i
    simp [t]
  let eC : t ≃ {i : ι // i ∉ r} := Equiv.subtypeEquivRight (fun i => by simp [t])
  have hdet : (A.submatrix (fun i : t => i.val) (fun i : t => i.val)).det ≠ 0 := by
    have h := det_principal_compl_eq_det_mul_det_inv A hA r
    rw [← det_submatrix_equiv_self eC] at h
    change (A.submatrix (fun i : t => i.val) (fun i : t => i.val)).det = _ at h
    rw [h]
    exact mul_ne_zero hA hminor
  exact ⟨t, hsub, ht, by simpa [hcompl, r] using hk, hdet⟩

/-- **Independent columns extend to an invertible principal submatrix.** Let $A$ be a symmetric
matrix over a field on a finite index set, not necessarily invertible. Any set of linearly
independent columns extends to a set $t$ of independent columns spanning all columns of $A$.
The principal submatrix on $t$ is nonsingular. -/
public theorem IsSymm.exists_nonsingular_principal_of_linearIndepOn
    [Finite ι] [DecidableEq ι] {A : Matrix ι ι K} (hs : A.IsSymm)
    (s : Finset ι) (hi : LinearIndepOn K A.col (s : Set ι)) :
    ∃ t : Finset ι, s ⊆ t ∧ LinearIndepOn K A.col (t : Set ι) ∧
      Submodule.span K (A.col '' (t : Set ι)) = Submodule.span K (Set.range A.col) ∧
      (A.submatrix (fun i : t => i.val) (fun i : t => i.val)).det ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let u := hi.extend (Set.subset_univ (s : Set ι))
  let t := u.toFinset
  have htu : (t : Set ι) = u := Set.coe_toFinset _
  have htspan : Submodule.span K (A.col '' (t : Set ι)) =
      Submodule.span K (Set.range A.col) := by
    rw [htu, hi.span_image_extend_eq_span_image, Set.image_univ]
  have hti : LinearIndepOn K A.col (t : Set ι) :=
    htu.symm ▸ hi.linearIndepOn_extend (Set.subset_univ _)
  refine ⟨t, Finset.coe_subset.mp (htu.symm ▸ hi.subset_extend (Set.subset_univ _)),
    hti, htspan, ?_⟩
  let B := A.submatrix (fun i : t => i.val) (fun i : t => i.val)
  let C := A.submatrix id (fun i : t => i.val)
  have hCi : Function.Injective C.mulVec := mulVec_injective_iff.mpr hti
  apply isUnit_iff_ne_zero.mp
  apply (isUnit_iff_isUnit_det B).mp
  apply mulVec_injective_iff_isUnit.mp
  change Function.Injective B.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  change B.mulVec w = 0 at hw
  let L : (ι → K) →ₗ[K] K :=
    { toFun := fun v => w ⬝ᵥ (v ∘ (fun i : t => i.val))
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hL (i : ι) : L (A.col i) = C.mulVec w i := by
    change (∑ j : t, w j * A j.val i) = ∑ j : t, A i j.val * w j
    exact Finset.sum_congr rfl (fun j _ => by rw [hs.apply i j.val, mul_comm])
  have hker : Submodule.span K (Set.range A.col) ≤ L.ker := by
    rw [← htspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [hL]
    exact congrFun hw ⟨i, hi⟩
  apply hCi
  rw [Matrix.mulVec_zero]
  funext i
  have hh := LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self i)))
  exact (hL i).symm.trans hh

end Matrix
