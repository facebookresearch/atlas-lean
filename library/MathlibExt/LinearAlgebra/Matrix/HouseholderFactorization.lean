/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HouseholderQR
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Rectangular QR by Householder reflections

For any real vector `u`, write `H(u) = I - 2uuᵀ`. The QR algorithm for an `m × n` matrix with
`n ≤ m` uses unit normals or the zero vector: a unit normal gives the reflection in its
orthogonal hyperplane, and zero gives the identity. Each normal is stored in full row
coordinates with zeros before its pivot, so its matrix has an identity leading block.
All matrix relations below are in exact real arithmetic; they are not rounding-error bounds.

## References

* J. W. Demmel, Math 221 (Applied Numerical Linear Algebra), UC Berkeley, Fall 2024,
  Lecture 7 (4 October 2024), Householder QR and the cost of the trailing updates:
  https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_07.txt
-/

@[expose] public section

open Matrix WithLp

namespace MathlibExt.LinearAlgebra.Matrix.QR

variable {m n : ℕ}

/-- For any real vector `u`, this is the matrix `H(u) = I - 2uuᵀ`. When `u` has Euclidean norm
one, `H(u)` reflects in the hyperplane perpendicular to `u`. The same formula gives the identity
when `u = 0`. For a nonzero vector of norm different from one, `H(u)` is not orthogonal. -/
noncomputable def householderMatrix (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 : ℝ) • vecMulVec u u

@[simp] theorem householderMatrix_zero : householderMatrix (0 : Fin m → ℝ) = 1 := by
  ext i j
  simp [householderMatrix]

private theorem first_normal {d : ℕ} (x : Fin (d + 1) → ℝ) :
    ∃ u : Fin (d + 1) → ℝ, (u = 0 ∨ ‖toLp 2 u‖ = 1) ∧
      (∀ i ≠ 0, x i = 0 → u i = 0) ∧
      ∃ c : ℝ, householderMatrix u *ᵥ x = c • Pi.single 0 1 := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, Or.inl rfl, by simp, 0, by simp⟩
  obtain ⟨hsigned, hsign⟩ := (householder_reflection_maps_to_first d).2 x hx
  let c := -(if x 0 < 0 then -1 else 1 : ℝ) * ‖toLp 2 x‖
  let y := x - c • Pi.single 0 1
  obtain ⟨hu, hmap⟩ := hsigned c hsign.1 hsign.2.1
  refine ⟨‖toLp 2 y‖⁻¹ • y, Or.inr hu, ?_, c, hmap⟩
  intro i hi hxi
  simp [y, Pi.single_eq_of_ne hi, hxi]

/-- For all real vectors `u` and `x` and every coordinate `i`, the `i`-th entry of
`(I - 2uuᵀ)x` is `xᵢ - 2 (uᵀx) uᵢ`. This uses one dot product and does not require a unit
normal or an explicitly formed matrix. -/
theorem householderMatrix_mulVec_apply (u x : Fin m → ℝ) (i : Fin m) :
    (householderMatrix u *ᵥ x) i = x i - 2 * ((u ⬝ᵥ x) * u i) := by
  simp [householderMatrix, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

private theorem pivot_normal {d : ℕ} (p : Fin (d + 1)) (x : Fin (d + 1) → ℝ) :
    ∃ u : Fin (d + 1) → ℝ, (u = 0 ∨ ‖toLp 2 u‖ = 1) ∧
      (∀ i ≠ p, x i = 0 → u i = 0) ∧ (∀ i ≠ p, (householderMatrix u *ᵥ x) i = 0) := by
  let e := Equiv.swap (0 : Fin (d + 1)) p
  have he : e p = 0 := Equiv.swap_apply_right ..
  obtain ⟨v, hv, hs, c, hc⟩ := first_normal (x ∘ e.symm)
  refine ⟨v ∘ e, hv.elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr ?_), ?_, ?_⟩
  · exact ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).norm_map (toLp 2 v)).trans h
  · intro i hi hx
    exact hs (e i) (he ▸ e.injective.ne hi) (by simpa using hx)
  · intro i hi
    have hi' : e i ≠ 0 := he ▸ e.injective.ne hi
    have h := congrFun hc (e i)
    simp only [householderMatrix_mulVec_apply, Pi.smul_apply, Pi.single_eq_of_ne hi',
      smul_zero, Function.comp_apply, Equiv.symm_apply_apply] at h
    rw [householderMatrix_mulVec_apply, ← dotProduct_comp_equiv_symm]
    exact h

/-- On a matrix, a normal supported on rows `k, …, m - 1` needs only the dot product on
those rows. In particular each column of the trailing submatrix is updated independently. -/
lemma householderMatrix_mul_apply_of_support (u : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hs : ∀ i : Fin m, i.val < k → u i = 0) (i : Fin m) (j : Fin n) :
    (householderMatrix u * A) i j = A i j -
      2 * ((∑ r ∈ Finset.univ.filter (fun r : Fin m => k ≤ r.val), u r * A r j) * u i) := by
  rw [show (householderMatrix u * A) i j = (householderMatrix u *ᵥ A.col j) i from rfl,
    householderMatrix_mulVec_apply, Finset.sum_filter]
  congr 3
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : k ≤ r.val
  · simp [hr]
  · simp [hr, hs r (by omega)]

private theorem exists_step {k : ℕ} (hk : k < m) (j : Fin n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : Fin m → ℝ, (u = 0 ∨ ‖toLp 2 u‖ = 1) ∧
      (∀ i : Fin m, i.val < k → u i = 0) ∧
      ∀ i : Fin m, k < i.val → (householderMatrix u * A) i j = 0 := by
  cases m with
  | zero => omega
  | succ d =>
    let p : Fin (d + 1) := ⟨k, hk⟩
    let x (i : Fin (d + 1)) := if k ≤ i.val then A i j else 0
    obtain ⟨u, hu, hs, hmap⟩ := pivot_normal p x
    have hs' (i : Fin (d + 1)) (hi : i.val < k) : u i = 0 :=
      hs i (fun h => hi.ne (congrArg Fin.val h)) (by simp [x, Nat.not_le.mpr hi])
    refine ⟨u, hu, hs', ?_⟩
    intro i hi
    have he := hmap i (fun h => hi.ne (congrArg Fin.val h).symm)
    rw [householderMatrix_mulVec_apply] at he
    rw [householderMatrix_mul_apply_of_support u A k hs', Finset.sum_filter]
    have hd : ∑ r : Fin (d + 1), (if k ≤ r.val then u r * A r j else 0) = u ⬝ᵥ x := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : k ≤ r.val <;> simp [x, hr]
    simpa only [hd, x, ite_eq_left hi.le] using! he

private abbrev ReducedBefore (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), j.val < k → j.val < i.val → A i j = 0

private theorem unchanged_outside {k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    (hA : ReducedBefore k A) (hs : ∀ i : Fin m, i.val < k → u i = 0)
    (i : Fin m) (j : Fin n) (h : i.val < k ∨ j.val < k) :
    (householderMatrix u * A) i j = A i j := by
  rw [householderMatrix_mul_apply_of_support u A k hs]
  rcases h with hi | hj
  · simp [hs i hi]
  · have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin m => k ≤ r.val), u r * A r j = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hkr := (Finset.mem_filter.mp hr).2
      simp [hA r j hj (lt_of_lt_of_le hj hkr)]
    simp [hz]

/-- A sequence of zero-padded Householder normals in chronological order, starting at column `k`.
Each unit (or zero) normal vanishes above its pivot. Applied to the **current** matrix, it fixes
every entry outside the trailing rectangle and sends the active subcolumn to a multiple of its
first coordinate vector. Each step, including an identity step, has both a row and a column at
index `k`; the next step acts on the updated matrix at index `k + 1`. -/
def IsHouseholderRun (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : List (Fin m → ℝ) → Prop
  | [] => True
  | u :: us =>
    (u = 0 ∨ ‖toLp 2 u‖ = 1) ∧ (∀ i : Fin m, i.val < k → u i = 0) ∧
    (∀ (i : Fin m) (j : Fin n), i.val < k ∨ j.val < k → (householderMatrix u * A) i j = A i j) ∧
    (∃ (p : Fin m) (j : Fin n), p.val = k ∧ j.val = k ∧ ∀ i : Fin m, p ≤ i →
      (householderMatrix u * A) i j = if i = p then (householderMatrix u * A) p j else 0) ∧
    IsHouseholderRun (k + 1) (householderMatrix u * A) us

private theorem extend_run {k : ℕ} (hk : k < m) (hj : k < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ReducedBefore k A) :
    ∃ u : Fin m → ℝ, ReducedBefore (k + 1) (householderMatrix u * A) ∧
      ∀ us, IsHouseholderRun (k + 1) (householderMatrix u * A) us →
        IsHouseholderRun k A (u :: us) := by
  let j : Fin n := ⟨k, hj⟩
  let p : Fin m := ⟨k, hk⟩
  obtain ⟨u, hu, hs, he⟩ := exists_step hk j A
  have hout := unchanged_outside hA hs
  refine ⟨u, ?_, fun _ ht => ⟨hu, hs, hout, ⟨p, j, rfl, rfl, ?_⟩, ht⟩⟩
  · intro i l hl hli
    by_cases h : l.val < k
    · rw [hout i l (Or.inr h), hA i l h hli]
    · have hlj : l = j := Fin.ext (by dsimp [j]; omega)
      subst l
      exact he i hli
  · intro i hi
    by_cases hip : i = p
    · simp [hip]
    · have hpi : p < i := lt_of_le_of_ne hi (Ne.symm hip)
      rw [ite_eq_right hip, he i hpi]

private theorem exists_run (k t : ℕ) (ht : k + t ≤ min (m - 1) n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ReducedBefore k A) :
    ∃ us : List (Fin m → ℝ), us.length = t ∧ IsHouseholderRun k A us ∧
      ReducedBefore (k + t) ((us.map householderMatrix).reverse.prod * A) := by
  induction t generalizing k A with
  | zero => exact ⟨[], rfl, trivial, by simpa using hA⟩
  | succ t ih =>
    obtain ⟨u, hnext, hcons⟩ := extend_run (by omega : k < m) (by omega : k < n) A hA
    obtain ⟨us, hl, hr, hz⟩ := ih (k + 1) (by omega) _ hnext
    refine ⟨u :: us, by simp [hl], hcons _ hr, ?_⟩
    rw [show k + t.succ = k + 1 + t by omega]
    simpa only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_assoc] using hz

private theorem reflector_properties (u : Fin m → ℝ) (hu : u = 0 ∨ ‖toLp 2 u‖ = 1) :
    (householderMatrix u)ᵀ = householderMatrix u ∧
      householderMatrix u * householderMatrix u = 1 := by
  rcases hu with rfl | hu
  · simp
  cases m with
  | zero => exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
  | succ d =>
    obtain ⟨hs, hi, _⟩ := (householder_reflection_maps_to_first d).1 u hu
    exact ⟨hs, by simpa only [householderMatrix, hs] using hi⟩

/-- Zero padding makes the leading block the identity and the two off-diagonal blocks zero. -/
theorem householderMatrix_apply_of_lt {k : ℕ} {u : Fin m → ℝ}
    (hs : ∀ i : Fin m, i.val < k → u i = 0) (i j : Fin m) (h : i.val < k ∨ j.val < k) :
    householderMatrix u i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  rcases h with hi | hj <;> simp [householderMatrix, vecMulVec_apply, hs _ (by assumption)]

/-- Restricting a zero-padded vector to the trailing rows preserves its Euclidean norm.
In particular the local normal of a nonidentity step is a unit vector in the trailing space. -/
theorem norm_toLp_comp_natAdd {k d : ℕ} (u : Fin (k + d) → ℝ)
    (hs : ∀ i : Fin (k + d), i.val < k → u i = 0) :
    ‖toLp 2 (u ∘ Fin.natAdd k : Fin d → ℝ)‖ = ‖toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  have hz (i : Fin k) : u (Fin.castAdd d i) = 0 := hs _ i.isLt
  simp [hz]

@[deprecated (since := "2026-12-03")] alias norm_trailingNormal := norm_toLp_comp_natAdd

/-- For any real vector `u`, restricting `I - 2uuᵀ` to its last `d` rows and columns gives the
same formula with `u` restricted to its last `d` coordinates. -/
theorem householderMatrix_submatrix_natAdd {k d : ℕ} (u : Fin (k + d) → ℝ) :
    (householderMatrix u).submatrix (Fin.natAdd k) (Fin.natAdd k) =
      householderMatrix (u ∘ Fin.natAdd k : Fin d → ℝ) := by
  ext i j
  simp [householderMatrix, Matrix.one_apply, vecMulVec_apply, Function.comp_def]

@[deprecated (since := "2026-12-03")] alias householderMatrix_trailingBlock :=
  householderMatrix_submatrix_natAdd

private theorem run_products {k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {us : List (Fin m → ℝ)}
    (hr : IsHouseholderRun k A us) :
    let hs := us.map householderMatrix
    hs.prodᵀ = hs.reverse.prod ∧ hs.prod * hs.reverse.prod = 1 ∧ hs.reverse.prod * hs.prod = 1 := by
  induction us generalizing k A with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hT, hI⟩ := reflector_properties u hr.1
    obtain ⟨ht, hl, hr'⟩ := ih hr.2.2.2.2
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append,
      List.prod_nil, Matrix.mul_one, Matrix.transpose_mul, hT, ht]
    constructor
    · trivial
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (householderMatrix u), hl, Matrix.one_mul, hI]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (householderMatrix u), hI, Matrix.one_mul, hr']

/-- **QR factorization by Householder reflections.** Every real `m × n` matrix with `n ≤ m`,
without a rank assumption, has a run of exactly `min (m - 1) n` steps. The normals give the
orthogonal factor in forward order and reduce `A` to upper trapezoidal form in reverse order.
Zero normals represent identity steps and count toward the length; an empty product is the
identity. The rectangular zero condition includes all rows below the square leading part. -/
theorem exists_householder_qr (A : Matrix (Fin m) (Fin n) ℝ) (hmn : n ≤ m) :
    ∃ us : List (Fin m → ℝ), us.length = min (m - 1) n ∧ IsHouseholderRun 0 A us ∧
      let hs := us.map householderMatrix
      let Q := hs.prod
      let R := hs.reverse.prod * A
      Qᵀ = hs.reverse.prod ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * R ∧
        (∀ (i : Fin m) (j : Fin n), j.val < i.val → R i j = 0) ∧
        (R.submatrix (Fin.castLE hmn) id).IsUpperTriangular := by
  obtain ⟨us, hl, hr, hz⟩ := exists_run 0 (min (m - 1) n) (by simp) A (by intro i j h; omega)
  obtain ⟨ht, hL, hR⟩ := run_products hr
  have htri (i : Fin m) (j : Fin n) (hj : j.val < i.val) :=
    hz i j (by have := i.isLt; have := j.isLt; omega) hj
  refine ⟨us, hl, hr, ht, ht ▸ hR, ht ▸ hL, ?_, htri, ?_⟩
  · rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  · intro i j hj
    exact htri (Fin.castLE hmn i) j hj

end MathlibExt.LinearAlgebra.Matrix.QR
