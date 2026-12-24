/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Hyperdeterminantal relations on principal minors

The eight principal minors on any three-dimensional face of the subset cube of a real
symmetric matrix satisfy Cayley's quartic. These face relations do not suffice for a
prescribed vector of principal minors to have a symmetric realization.
-/

public noncomputable section
namespace Matrix.PrincipalMinorCube
open Matrix Finset Polynomial
open scoped Matrix Polynomial

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- **Principal minor on a finite index set.** Restrict both matrix indices to $S$ and take
its determinant, with the empty determinant equal to one.

Source: O. Holtz and B. Sturmfels, *Hyperdeterminantal relations among symmetric principal
minors*, Journal of Algebra 316 (2007), no. 2, 634–648,
[DOI](https://doi.org/10.1016/j.jalgebra.2007.01.039), read in
[arXiv:math/0604374v2](https://arxiv.org/pdf/math/0604374v2), §1, p. 1. -/
@[expose] def minor (A : Matrix ι ι R) (s : Finset ι) : R :=
  (A.submatrix (Subtype.val : s → ι) Subtype.val).det

/-- **Cayley's quartic on a three-dimensional face.** Choose a base $I$ and three distinct
outside indices $u_0,u_1,u_2$. The eight inputs are $v(I\cup u(S))$ for $S\subseteq\{0,1,2\}$.
Write $a,b,c,d,e,f,g,h$ for the inputs at $\varnothing,0,1,2,12,02,01,012$, respectively,
where a string denotes its set of indices. With $x=(ah,be,cf,dg)$ the quartic is
$2\sum_i x_i^2-(\sum_i x_i)^2+4(aefg+bcdh)$.

Source: O. Holtz and B. Sturmfels, *Hyperdeterminantal relations among symmetric principal
minors*, Journal of Algebra 316 (2007), no. 2, 634–648,
[DOI](https://doi.org/10.1016/j.jalgebra.2007.01.039), read in
[arXiv:math/0604374v2](https://arxiv.org/pdf/math/0604374v2), §1, (2)–(3), p. 2.
Holtz and Sturmfels identify (2) with the $2\times2\times2$ hyperdeterminant and refer to
Gelʹfand, Kapranov and Zelevinsky [4, Prop. 14.B.1.7] (as attributed, not read). -/
@[expose] def faceQuartic (v : Finset ι → R) (I : Finset ι) (u : Fin 3 ↪ ι) : R :=
  let v (S : Finset (Fin 3)) := v (I ∪ S.map u)
  let a := v ∅; let b := v {0}; let c := v {1}; let d := v {2}
  let e := v {1, 2}; let f := v {0, 2}; let g := v {0, 1}; let h := v univ
  (a * h) ^ 2 + (b * e) ^ 2 + (c * f) ^ 2 + (d * g) ^ 2 +
    4 * (a * g * f * e + b * c * d * h) - 2 *
      (a * h * b * e + a * h * c * f + a * h * d * g + b * e * c * f + b * e * d * g + c * f * d *
      g)

private abbrev quartic (v : Finset (Fin 3) → R) := faceQuartic v ∅ (Function.Embedding.refl _)

private lemma unpack (v : Finset ι → R) (I : Finset ι) (u : Fin 3 ↪ ι) :
    faceQuartic v I u = quartic (fun S ↦ v (I ∪ S.map u)) := by simp [quartic, faceQuartic]

private lemma quartic_scale (c : R) (v : Finset (Fin 3) → R) :
    quartic (fun s ↦ c * v s) = c ^ 4 * quartic v := by simp [quartic, faceQuartic]; ring

private lemma minor_empty (A : Matrix ι ι R) : minor A ∅ = 1 := det_isEmpty

private lemma minor_single (A : Matrix ι ι R) (i : ι) : minor A {i} = A i i := by
  unfold minor; rw [det_unique]; simp [submatrix_apply]

private lemma minor_pair (A : Matrix ι ι R) {i j : ι} (ne : i ≠ j) :
    minor A {i, j} = A i i * A j j - A i j * A j i := by
  let pick : Fin 2 → ({i, j} : Finset ι) := ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have bij : Function.Bijective pick := by
    constructor
    · intro x y; fin_cases x <;> fin_cases y <;> simp [pick, ne, Ne.symm ne]
    · rintro ⟨z, hz⟩; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let e := Equiv.ofBijective pick bij
  unfold minor; rw [← det_submatrix_equiv_self e, det_fin_two]; rfl

private lemma minor_univ {α} [Fintype α] [DecidableEq α] (A : Matrix α α R) : minor A univ =
  A.det :=
  det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun x : α ↦ mem_univ x)) A
-- For an empty core, substituting the one-, two- and three-row determinants proves
-- the quartic identity in the six independent entries of a symmetric matrix.

private lemma three (A : Matrix (Fin 3) (Fin 3) R) (h : A.IsSymm) : quartic (minor A) = 0 := by
  simp only [quartic, faceQuartic, Finset.empty_union, Finset.map_refl, minor_empty, minor_single,
    minor_univ, minor_pair A (by decide : (0:Fin 3) ≠ 1),
    minor_pair A (by decide : (0:Fin 3) ≠ 2), minor_pair A (by decide : (1:Fin 3) ≠ 2),
      det_fin_three]
  rw [h.apply 0 1, h.apply 1 2, h.apply 0 2]; ring

-- Reindex the principal submatrix on I ∪ u(S) by the disjoint sum of its two parts.

private def splitEquiv (I : Finset ι) (u : Fin 3 ↪ ι) (out : ∀ j, u j ∉ I) (S : Finset (Fin 3)) :
    I ⊕ S ≃ ↥(I ∪ S.map u) := by
  let f : I ⊕ S → ↥(I ∪ S.map u) := Sum.elim
    (fun i ↦ ⟨i.val, mem_union_left _ i.prop⟩)
    (fun j ↦ ⟨u j.val, mem_union_right _ (mem_map.mpr ⟨_, j.prop, rfl⟩)⟩)
  apply Equiv.ofBijective f
  constructor
  · intro x y eq; have val := congrArg Subtype.val eq
    rcases x with i|i <;> rcases y with j|j
    · exact congrArg Sum.inl (Subtype.ext val)
    · change i.val = u j.val at val; exact (out j (val ▸ i.prop)).elim
    · change u i.val = j.val at val; exact (out i (val.symm ▸ j.prop)).elim
    · exact congrArg Sum.inr (Subtype.ext (u.injective val))
  · rintro ⟨t, ht⟩; rcases mem_union.mp ht with h|h
    · exact ⟨.inl ⟨_, h⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp h; exact ⟨.inr ⟨_, hj⟩, rfl⟩

private lemma schur_face (A : Matrix ι ι ℝ) (h : A.IsSymm) (I : Finset ι) (u : Fin 3 ↪ ι)
    (out : ∀ i, u i ∉ I) (nz : minor A I ≠ 0) : faceQuartic (minor A) I u = 0 := by
  let K : Matrix I I ℝ := A.submatrix Subtype.val Subtype.val
  let U := A.submatrix (Subtype.val : I → ι) u
  let D := A.submatrix u u
  let C := D - Uᵀ * K⁻¹ * U
  let := invertibleOfIsUnitDet K (isUnit_iff_ne_zero.mpr nz)
  have ks : K.IsSymm := h.submatrix _
  have cs : C.IsSymm := by
    unfold C; change (D - Uᵀ * K⁻¹ * U)ᵀ = _
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, ks.inv.eq,
      ← Matrix.mul_assoc, (h.submatrix u).eq]
  have id (S : Finset (Fin 3)) : minor A (I ∪ S.map u) = minor A I * minor C S := by
    let f := (Subtype.val : S → Fin 3)
    let B := U.submatrix _root_.id f
    let Z := D.submatrix f f
    let E := splitEquiv I u out S
    let M : Matrix ↥(I ∪ S.map u) ↥(I ∪ S.map u) ℝ := A.submatrix Subtype.val Subtype.val
    have block : M.submatrix E E = fromBlocks K B Bᵀ Z := by
      ext i j; cases i with
      | inl i => cases j <;> rfl
      | inr i => cases j with
        | inl j => exact h.apply _ _
        | inr j => rfl
    have eq : Z - Bᵀ * ⅟K * B = C.submatrix f f := by
      rw [invOf_eq_nonsing_inv]; ext i j; rfl
    change M.det = _; rw [← det_submatrix_equiv_self E, block, det_fromBlocks₁₁, eq]; rfl
  rw [unpack]; simp_rw [id]; rw [quartic_scale, three C cs, mul_zero]

private lemma map_face {T : Type*} [CommRing T] (f : R →+* T) (A : Matrix ι ι R)
    (I : Finset ι) (u : Fin 3 ↪ ι) : f (faceQuartic (minor A) I u) =
      faceQuartic (minor (A.map f)) I u := by
  have norm (s : Finset ι) : f (minor A s) = minor (A.map f) s := by
    rw [minor, f.map_det]; rfl
  simp only [faceQuartic, map_add, map_mul, map_sub, map_pow, map_ofNat, norm]

/-- **Hyperdeterminantal relations among symmetric principal minors.** Let $A$ be real
symmetric, let $I$ be a finite set of indices, and choose three distinct indices outside
$I$. The eight principal minors $\det A[I\cup S]$, for $S$ contained in that triple, satisfy
Cayley's homogeneous quartic relation. No minor, including $\det A[I]$, need be nonzero.

Source: O. Holtz and B. Sturmfels, *Hyperdeterminantal relations among symmetric principal
minors*, Journal of Algebra 316 (2007), no. 2, 634–648,
[DOI](https://doi.org/10.1016/j.jalgebra.2007.01.039), read in
[arXiv:math/0604374v2](https://arxiv.org/pdf/math/0604374v2), Theorem 2, (2)–(3), p. 2,
and proof in §2, p. 4. Theorem 2 is stated for finite matrices. Here the ambient index type may
be infinite; only the finite principal block on the chosen face is used.
Holtz and Sturmfels identify (2) with the $2\times2\times2$ hyperdeterminant and refer to
Gelʹfand, Kapranov and Zelevinsky [4, Prop. 14.B.1.7] (as attributed, not read). -/
theorem faceQuartic_minor_eq_zero (A : Matrix ι ι ℝ) (hs : A.IsSymm) (I : Finset ι)
    (u : Fin 3 ↪ ι) (out : ∀ i, u i ∉ I) : faceQuartic (minor A) I u = 0 := by
  let K : Matrix I I ℝ := A.submatrix Subtype.val Subtype.val
  -- Only the core determinant must be nonzero. The shift has finitely many bad parameters.
  let B := A.map Polynomial.C + (X : ℝ[X]) • (1 : Matrix ι ι ℝ[X])
  let F := faceQuartic (minor B) I u
  have ev (t : ℝ) : B.map (evalRingHom t) = A + t • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases h : i = j <;> simp [B, h]
  have base (t : ℝ) : (-K).charpoly.eval t = minor (A + t • (1 : Matrix ι ι ℝ)) I := by
    rw [eval_charpoly, minor]; congr 1; ext i j
    by_cases h : i = j
    · subst j; simp [K, submatrix_apply, scalar_apply, add_comm]
    · have val : i.val ≠ j.val := fun h' ↦ h (Subtype.ext h')
      simp [K, submatrix_apply, scalar_apply, h, val]
  have test (t : ℝ) : F.eval t = faceQuartic (minor (A + t • (1 : Matrix ι ι ℝ))) I u := by
    change evalRingHom t _ = _; rw [map_face, ev]
  have ident : F = 0 := by
    apply F.eq_zero_of_infinite_isRoot
    apply ((finite_setOfPred_isRoot (-K).charpoly_monic.ne_zero).infinite_compl).mono
    intro t ht; change (-K).charpoly.eval t ≠ 0 at ht
    change F.eval t = 0; rw [test]; apply schur_face _ _ _ _ out ((base t) ▸ ht)
    exact hs.add (isSymm_one.smul t)
  have z := test 0; simpa [ident] using z.symm

-- Four indices: all face equations hold, but no symmetric matrix realizes the data.

private def tips (s : Finset (Fin 4)) : ℝ := if s=∅ then 1 else if s = univ then -1 else 0

private lemma tips_faces (I : Finset (Fin 4)) (u : Fin 3 ↪ Fin 4) (out : ∀ i, u i ∉ I) :
    faceQuartic tips I u = 0 := by
  classical
  let v (s : Finset (Fin 3)) := tips (I ∪ s.map u)
  have mid (s : Finset (Fin 3)) (pos : s.Nonempty) (miss : s ≠ univ) : v s = 0 := by
    obtain ⟨i, hi⟩ := pos
    have non : (I ∪ s.map u).Nonempty := ⟨u i, mem_union_right _ (mem_map.mpr ⟨i, hi, rfl⟩)⟩
    have proper : I ∪ s.map u ≠ univ := by
      intro eq; apply miss; apply eq_univ_of_forall; intro j
      have mem : u j ∈ I ∪ s.map u := eq ▸ mem_univ _
      obtain ⟨l, hl, ej⟩ := mem_map.mp ((mem_union.mp mem).resolve_left (out j))
      rwa [← u.injective ej]
    simp only [v, tips, ite_eq_right non.ne_empty, ite_eq_right proper]
  have ends : v ∅ = 0 ∨ v univ = 0 := by
    by_cases h : I = ∅
    · right; have nz : (univ.map u : Finset (Fin 4)) ≠ ∅ := by
        apply Finset.Nonempty.ne_empty; exact ⟨u 0, mem_map.mpr ⟨0, mem_univ _, rfl⟩⟩
      have notfull : (univ.map u : Finset (Fin 4)) ≠ univ := by
        intro eq; have card := congrArg Finset.card eq; simp at card
      simp only [v, tips, h, empty_union, ite_eq_right nz, ite_eq_right notfull]
    · left; have ne : I ≠ univ := fun e ↦ out 0 (e ▸ mem_univ _)
      simp [v, tips, h, ne]
  have b := mid {0} (by decide) (by decide); have c := mid {1} (by decide) (by decide)
  have d := mid {2} (by decide) (by decide); have e := mid {1, 2} (by decide) (by decide)
  have f := mid {0, 2} (by decide) (by decide); have g := mid {0, 1} (by decide) (by decide)
  change quartic v = 0
  rcases ends with he|he <;> simp [quartic, faceQuartic, b, c, d, e, f, g, he]

/-- **Four indices: all face equations hold, but no symmetric matrix realizes the data.**
Set $v(\varnothing)=1$, $v(\{0,1,2,3\})=-1$, and every other entry to zero. All its
three-dimensional face quartics vanish, but no real symmetric $4\times4$ matrix has these
principal minors.

Source: O. Holtz and B. Sturmfels, *Hyperdeterminantal relations among symmetric principal
minors*, Journal of Algebra 316 (2007), no. 2, 634–648,
[DOI](https://doi.org/10.1016/j.jalgebra.2007.01.039), read in
[arXiv:math/0604374v2](https://arxiv.org/pdf/math/0604374v2), Example 3, p. 2, specialized
to four indices. -/
theorem four_face_equations_not_sufficient :
    let v (s : Finset (Fin 4)) : ℝ := if s = ∅ then 1 else if s = univ then -1 else 0
    (∀ (I : Finset (Fin 4)) (u : Fin 3 ↪ Fin 4), (∀ j, u j ∉ I) → faceQuartic v I u = 0) ∧
      ¬ ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.IsSymm ∧ ∀ s, minor A s = v s := by
  refine ⟨tips_faces, ?_⟩; rintro ⟨A, sym, realizes⟩
  have diag (i : Fin 4) : A i i = 0 := by
    have eq := realizes {i}; rw [minor_single] at eq
    have ne : ({i} : Finset (Fin 4)) ≠ univ := by
      intro e; have := congrArg Finset.card e; simp at this
    simpa [tips, ne] using eq
  have zero : A = 0 := by
    ext i j; by_cases eq : i = j
    · subst j; exact diag i
    · have ne : ({i, j} : Finset (Fin 4)) ≠ univ := by
        intro e; have := congrArg Finset.card e; simp [eq] at this
      have val := realizes {i, j}; rw [minor_pair A eq, diag i, diag j, sym.apply i j] at val
      change A i j = 0; simpa [tips, ne, ← sq] using val
  have eq := realizes univ; rw [minor_univ, zero, det_zero] at eq
  norm_num [tips, show (univ : Finset (Fin 4)) ≠ ∅ by decide] at eq

end Matrix.PrincipalMinorCube
