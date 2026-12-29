/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.GradedMatrixInvariants
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import MathlibExt.LinearAlgebra.Matrix.HomogeneousDeterminant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Matrices of substitution columns

Each row can be separated from all the others by multiplying coordinate differences.
In the span of the homogeneous columns this gives a diagonal matrix of nonzero determinant.
Replacing its columns one at a time gives a matrix of homogeneous substitution columns
whose determinant is nonzero. No division by the subgroup order is needed.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial

variable {p n : ℕ} {G : Subgroup (GL (Fin n) (ZMod p))}

local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))

/-- The column with entry at `g` given by substitution by the matrix `g`. -/
def column (G : Gr) : S →ₐ[ZMod p] (G → S) where
  toFun f g := substBy g f
  map_zero' := funext fun g => map_zero (substBy g)
  map_one' := funext fun g => map_one (substBy g)
  map_add' a b := funext fun g => map_add (substBy g) a b
  map_mul' a b := funext fun g => map_mul (substBy g) a b
  commutes' r := funext fun g => (substBy g).commutes r

/-- The polynomial span of all substitution columns arising from homogeneous polynomials. -/
def columnSpan (G : Gr) : Submodule S (G → S) :=
  Submodule.span S {v | ∃ (b : S) (d : ℕ), b.IsHomogeneous d ∧ column G b = v}

/-- The column of an arbitrary polynomial lies in the span of homogeneous columns. -/
theorem column_mem (G : Gr) (f : S) : column G f ∈ columnSpan G := by
  rw [← sum_homogeneousComponent f, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨homogeneousComponent i f, i, homogeneousComponent_isHomogeneous i f, rfl⟩

/-- The polynomial span of the homogeneous columns is closed under entrywise products. -/
theorem columnSpan_mul {v w : G → S} (hv : v ∈ columnSpan G) (hw : w ∈ columnSpan G) :
    v * w ∈ columnSpan G := by
  unfold columnSpan at hv hw
  induction hv, hw using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, _, _, rfl⟩ := hx
    obtain ⟨b, _, _, rfl⟩ := hy
    rw [← map_mul]
    exact column_mem _ _
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | add_right _ _ _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

/-- Two different subgroup elements differ in the substitution of some coordinate. -/
theorem exists_separator {g h : G} (hne : g ≠ h) :
    ∃ i : Fin n, substBy g (X i) ≠ substBy h (X i) := by
  by_contra! he
  apply hne
  apply Subtype.ext
  apply Units.ext
  ext i j
  have eq := congrArg (fun f : S => f.coeff (Finsupp.single j 1)) (he i)
  simpa [substBy_X, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using eq

/-- The matrix columns are substitution columns of a family of polynomials indexed by `G`. -/
def orbitMatrix (b : G → S) : Matrix G G S := Matrix.of fun g j => substBy g (b j)

variable [Fintype G] [DecidableEq G]

private theorem det_of_span {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (s : Set (ι → R)) (M : Matrix ι ι R) (h : M.det ≠ 0)
    (mem : ∀ i, M.col i ∈ Submodule.span R s) :
    ∃ N : Matrix ι ι R, N.det ≠ 0 ∧ ∀ i, N.col i ∈ s := by
  suffices ∀ t : Finset ι, ∃ N : Matrix ι ι R, N.det ≠ 0 ∧
      (∀ i, N.col i ∈ Submodule.span R s) ∧ ∀ i ∈ t, N.col i ∈ s by
    obtain ⟨N, hn, _, hN⟩ := this Finset.univ
    exact ⟨N, hn, fun i => hN i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨M, h, mem, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨N, hn, hN, ht⟩ := ih
    have sel : ∃ v ∈ s, N.cramer v i ≠ 0 := by
      by_contra! hx
      have hz : ∀ v ∈ Submodule.span R s, N.cramer v i = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv => exact hx v hv
        | zero => simp
        | add a b _ _ ha hb => simp [map_add, ha, hb]
        | smul a b _ hb => simp [map_smul, hb]
      have hc := hz _ (hN i)
      rw [N.cramer_row_self (N.col i) i (fun _ => rfl), Pi.single_eq_same] at hc
      exact hn hc
    obtain ⟨v, hv, hvi⟩ := sel
    rw [Matrix.cramer_apply] at hvi
    have same (j : ι) (hj : j ≠ i) : (N.updateCol i v).col j = N.col j :=
      funext fun _ => Matrix.updateCol_ne hj
    have here : (N.updateCol i v).col i = v := funext fun _ => Matrix.updateCol_self
    refine ⟨N.updateCol i v, hvi, fun j => ?_, fun j hj => ?_⟩
    · by_cases e : j = i
      · rw [e, here]; exact Submodule.subset_span hv
      · rw [same j e]; exact hN j
    · rcases Finset.mem_insert.mp hj with rfl | h'
      · rwa [here]
      · rw [same j (by rintro rfl; contradiction)]; exact ht j h'

/-- When the polynomial inputs are homogeneous of prescribed degrees, their orbit determinant
is homogeneous of the sum of these degrees, by `Matrix.isHomogeneous_det_of_row`. -/
theorem orbit_det_homogeneous {b : G → S} {d : G → ℕ} (hb : ∀ j, (b j).IsHomogeneous (d j)) :
    (orbitMatrix b).det.IsHomogeneous (∑ j, d j) := by
  rw [← Matrix.det_transpose]
  exact Matrix.isHomogeneous_det_of_row _ _ fun i j => substBy_homogeneous j (hb i)

/-- Substitution by `g` multiplies the orbit determinant by the sign of right multiplication
by `g` on the rows, by `Matrix.det_permute`. -/
theorem substBy_orbit_det (g : G) (b : G → S) :
    substBy g (orbitMatrix b).det =
      ((Equiv.Perm.sign (Equiv.mulRight g) : ℤ) : S) * (orbitMatrix b).det := by
  change (substBy g).toRingHom (orbitMatrix b).det = _
  rw [RingHom.map_det, ← Matrix.det_permute]
  congr 1
  exact Matrix.ext fun i j => (substBy_mul i g (b j)).symm

/-- The product of two orbit determinants for the same finite group is invariant. -/
theorem orbit_det_mul_mem (b c : G → S) :
    (orbitMatrix b).det * (orbitMatrix c).det ∈ fixedRing G := by
  rw [mem_fixedRing]
  intro g
  rw [map_mul, substBy_orbit_det, substBy_orbit_det, mul_mul_mul_comm,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- Each Cramer numerator for a substitution column is an orbit determinant with one input
replaced, by `Matrix.cramer_apply`. -/
theorem cramer_column (b : G → S) (f : S) (j : G) :
    (orbitMatrix b).cramer (column G f) j = (orbitMatrix (Function.update b j f)).det := by
  rw [Matrix.cramer_apply]
  congr 1
  ext i k
  rw [Matrix.updateCol_apply]
  by_cases h : k = j
  · subst k; simp [orbitMatrix, column]
  · simp [h, orbitMatrix]

/-- The identity row of `Matrix.mulVec_cramer` expresses the determinant times a polynomial
as a combination of the input polynomials with Cramer numerators as coefficients. -/
theorem cramer_sum (b : G → S) (f : S) :
    ∑ j, b j * (orbitMatrix b).cramer (column G f) j = (orbitMatrix b).det * f := by
  simpa [Matrix.mulVec, dotProduct, orbitMatrix, column] using
    congrFun ((orbitMatrix b).mulVec_cramer (column G f)) 1

variable [Fact p.Prime]

/-- Over the prime field the span contains a nonzero column supported on any prescribed row.
Its entry there is a product of nonzero homogeneous linear forms. -/
theorem isolate_row (g : G) :
    ∃ l : G → S, (∀ h ≠ g, l h ≠ 0 ∧ (l h).IsHomogeneous 1) ∧
      Pi.single g (∏ h ∈ Finset.univ.erase g, l h) ∈ columnSpan G := by
  have hone : (1 : G → S) ∈ columnSpan G := by simpa using column_mem G 1
  have sep (h : G) : ∃ v ∈ columnSpan G, h ≠ g → v h = 0 ∧ v g ≠ 0 ∧ (v g).IsHomogeneous 1 := by
    by_cases e : h = g
    · exact ⟨1, hone, fun h => (h e).elim⟩
    obtain ⟨i, hi⟩ := exists_separator (Ne.symm e)
    let f : S := X i
    refine ⟨column G f - substBy h f • (1 : G → S),
      Submodule.sub_mem _ (column_mem G f) (Submodule.smul_mem _ _ hone), fun _ => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact ⟨sub_self _, sub_ne_zero.mpr hi, (substBy_homogeneous g (isHomogeneous_X _ i)).sub
      (substBy_homogeneous h (isHomogeneous_X _ i))⟩
  choose v hv hz using sep
  refine ⟨fun h => v h g, fun h hh => (hz h hh).2, ?_⟩
  have he : Pi.single g (∏ h ∈ Finset.univ.erase g, v h g) = ∏ h ∈ Finset.univ.erase g, v h := by
    funext k
    rw [Finset.prod_apply]
    by_cases hk : k = g
    · subst k; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk]
      symm
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      exact (hz k hk).1
  rw [he]
  exact Finset.prod_induction v (· ∈ columnSpan G) (fun _ _ => columnSpan_mul) hone
    (fun i _ => hv i)

/-- For a subgroup of invertible matrices over a prime field, there are homogeneous
polynomials whose substitution columns form a matrix with nonzero determinant. -/
theorem exists_orbit_basis (G : Gr) [Fintype G] [DecidableEq G] :
    ∃ (b : G → S) (d : G → ℕ), (∀ j, (b j).IsHomogeneous (d j)) ∧ (orbitMatrix b).det ≠ 0 := by
  classical
  choose l hl hm using isolate_row (G := G)
  let a (g : G) := ∏ h ∈ Finset.univ.erase g, l g h
  have ha (g : G) : a g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h hh =>
    (hl g h (Finset.mem_erase.mp hh).1).1
  have hdet : (Matrix.diagonal a).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => ha g
  have hmem (g : G) : (Matrix.diagonal a).col g ∈ columnSpan G := by
    have he : (Matrix.diagonal a).col g = Pi.single g (a g) := by
      ext i : 1
      by_cases hi : i = g
      · subst i; simp
      · simp [Matrix.col, hi]
    rw [he]
    exact hm g
  obtain ⟨N, hn, hN⟩ := det_of_span _ _ hdet hmem
  choose b d hb he using hN
  have eq : orbitMatrix b = N := Matrix.ext fun i j => congrFun (he j) i
  exact ⟨b, d, hb, eq.symm ▸ hn⟩

end MathlibExt.OrbitSeries
