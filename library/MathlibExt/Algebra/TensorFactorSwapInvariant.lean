/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A determinant invariant of four-by-four-by-eight tensors

Write `E = U ⊗ V` and let `F : W* → E` be the slice map. For `H = F ⊗ id_E`, place `H` and
`(3s + t)H` side by side, where `s` exchanges the two `U` factors of `E ⊗ E`, and `t` exchanges
the two copies of `E`. The resulting matrix is 256 by 256. Both swaps commute with the action
on its rows; the induced row and column changes have determinant one. Its determinant is a
homogeneous polynomial of degree 256 in the tensor entries. Nonvanishing is certified by sparse
row elimination over the field of eleven elements on a single integer specialization.

The coordinate action and existence statement are from D. Cooper's question in J. Delp,
D. Hoffoss and J. F. Manning, *Problems in Groups, Geometry, and Three-Manifolds* (2015),
item 2.2 (arXiv:1512.04620), cataloged in ulamai/UnsolvedMath v1.8.0, CC BY 4.0, as
UM-10900007 (`AMR-108-0007`). Cooper asks for a nonzero polynomial, but nonzero constants are
invariant.
Here the intended reading is a polynomial in the 128 complex coordinates that takes two different
values, with invariance as equality of polynomial functions.
-/

public section

namespace MathlibExt.Algebra.TensorInvariantPolynomialFourFourEightAMR108Problem0007Wanted

open Matrix
open scoped Kronecker

private abbrev V := Fin 4 × Fin 4
private abbrev W := Fin 8
private abbrev Rows := V × V
private abbrev Half := W × V
private abbrev Cols := Half ⊕ Half

private def swapFirst : Rows ≃ Rows where
  toFun r := ((r.2.1, r.1.2), (r.1.1, r.2.2))
  invFun r := ((r.2.1, r.1.2), (r.1.1, r.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def swapBoth : Rows ≃ Rows := Equiv.prodComm V V

private def legSwap {R : Type*} [CommRing R] (M : Matrix Rows Half R) : Matrix Rows Half R :=
  3 • M.submatrix swapFirst id + M.submatrix swapBoth id

private def flatten {R : Type*} (T : Fin 4 × Fin 4 × W → R) : Matrix V W R :=
  fun i a => T (i.1, i.2, a)

private def frame {R : Type*} [CommRing R] (F : Matrix V W R) : Matrix Rows Cols R :=
  let H := F ⊗ₖ (1 : Matrix V V R)
  fromCols H (legSwap H)

private def rowNumber : Rows ≃ Fin 256 :=
  ((finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)

private def halfNumber : Half ≃ Fin 128 :=
  (((Equiv.refl W).prodCongr finProdFinEquiv).trans finProdFinEquiv)

private def colNumber : Cols ≃ Fin 256 :=
  (halfNumber.sumCongr halfNumber).trans finSumFinEquiv

private def square {R : Type*} [CommRing R] (F : Matrix V W R) : Matrix (Fin 256) (Fin 256) R :=
  (frame F).submatrix rowNumber.symm colNumber.symm

private theorem swap_mul {R : Type*} [CommRing R] (K : Matrix Rows Rows R)
    (s : Rows ≃ Rows) (hs : K.submatrix s s = K) (H : Matrix Rows Half R) :
    (K * H).submatrix s id = K * H.submatrix s id := by
  rw [← submatrix_mul_equiv K H s s id, hs]

private theorem legSwap_left {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R)
    (H : Matrix Rows Half R) :
    let G := A ⊗ₖ B
    legSwap ((G ⊗ₖ G) * H) = (G ⊗ₖ G) * legSwap H := by
  let G := A ⊗ₖ B
  have h₁ : (G ⊗ₖ G).submatrix swapFirst swapFirst = G ⊗ₖ G := by
    ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨p,q⟩,⟨r,s⟩⟩
    change (A k r * B j q) * (A i p * B l s) = (A i p * B j q) * (A k r * B l s)
    ac_rfl
  have h₂ : (G ⊗ₖ G).submatrix swapBoth swapBoth = G ⊗ₖ G := by
    ext ⟨u,v⟩ ⟨w,x⟩
    exact mul_comm (G v x) (G u w)
  change legSwap ((G ⊗ₖ G) * H) = (G ⊗ₖ G) * legSwap H
  simp only [legSwap, Matrix.mul_add, Matrix.mul_smul, swap_mul _ _ h₁, swap_mul _ _ h₂]

private theorem legSwap_right {R : Type*} [CommRing R] (H : Matrix Rows Half R)
    (D : Matrix Half Half R) : legSwap (H * D) = legSwap H * D := by
  simp only [legSwap, Matrix.add_mul, Matrix.smul_mul]
  congr 1

private theorem frame_covariant (A B : Matrix (Fin 4) (Fin 4) ℂ) (C : Matrix W W ℂ)
    (F : Matrix V W ℂ) (G' : Matrix V V ℂ) (hi : (A ⊗ₖ B) * G' = 1) :
    let G := A ⊗ₖ B
    let D := C ⊗ₖ G'
    frame (G * F * C) = (G ⊗ₖ G) * frame F * fromBlocks D 0 0 D := by
  let G := A ⊗ₖ B
  let D := C ⊗ₖ G'
  let H := F ⊗ₖ (1 : Matrix V V ℂ)
  have h : (G * F * C) ⊗ₖ (1 : Matrix V V ℂ) = (G ⊗ₖ G) * H * D := by
    dsimp [H, D]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hi]
  change fromCols _ _ = _
  simp only [frame, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero]
  change fromCols _ _ = fromCols ((G ⊗ₖ G) * H * D) ((G ⊗ₖ G) * legSwap H * D)
  rw [h, legSwap_right, legSwap_left]

/-- The action of `(A, B, C) ∈ SL₄(ℂ) × SL₄(ℂ) × SL₈(ℂ)` on `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁸`, in the coordinates
`T (i, j, k)` of a tensor: `(A ⊗ B ⊗ C) T`. -/
@[expose] def tensorAction (A B : Matrix.SpecialLinearGroup (Fin 4) ℂ)
    (C : Matrix.SpecialLinearGroup (Fin 8) ℂ) (T : Fin 4 × Fin 4 × Fin 8 → ℂ) :
    Fin 4 × Fin 4 × Fin 8 → ℂ :=
  fun p => ∑ i, ∑ j, ∑ k, (A : Matrix (Fin 4) (Fin 4) ℂ) p.1 i *
    (B : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 j * (C : Matrix (Fin 8) (Fin 8) ℂ) p.2.2 k * T (i, j, k)

/-- Cooper's question (Delp–Hoffoss–Manning, Problems in Groups, Geometry, and Three-Manifolds,
item 2.2), answered: there is a non-constant polynomial function on `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁸` invariant under
`SL₄(ℂ) × SL₄(ℂ) × SL₈(ℂ)`. -/
@[expose] def nonconstantInvariantExists : Prop :=
  ∃ P : MvPolynomial (Fin 4 × Fin 4 × Fin 8) ℂ,
    (∀ A B C T, MvPolynomial.eval (tensorAction A B C T) P = MvPolynomial.eval T P) ∧
      ∃ T₁ T₂, MvPolynomial.eval T₁ P ≠ MvPolynomial.eval T₂ P

private theorem flatten_action (A B : SpecialLinearGroup (Fin 4) ℂ)
    (C : SpecialLinearGroup W ℂ) (T : Fin 4 × Fin 4 × W → ℂ) :
    flatten (tensorAction A B C T) =
      (A.val ⊗ₖ B.val) * (flatten T * C.val.transpose) := by
  ext ⟨u,v⟩ a
  simp only [Matrix.mul_apply, flatten, tensorAction, Fintype.sum_prod_type, kronecker_apply,
    transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

private theorem square_det_invariant (A B : SpecialLinearGroup (Fin 4) ℂ)
    (C : SpecialLinearGroup W ℂ) (T : Fin 4 × Fin 4 × W → ℂ) :
    (square (flatten (tensorAction A B C T))).det = (square (flatten T)).det := by
  let G := A.val ⊗ₖ B.val
  let L := G ⊗ₖ G
  let G' := (A⁻¹).val ⊗ₖ (B⁻¹).val
  let D := C.val.transpose ⊗ₖ G'
  let U := fromBlocks D 0 0 D
  have hi : G * G' = 1 := by
    simp only [G, G', ← mul_kronecker_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_kronecker_one]
  have hL : L.det = 1 := by simp [L, G, det_kronecker]
  have hU : U.det = 1 := by
    simp only [U, D, G', det_fromBlocks_zero₂₁, det_kronecker, det_transpose,
      SpecialLinearGroup.det_coe, one_pow, mul_one]
  rw [flatten_action, ← Matrix.mul_assoc]
  change ((frame _).submatrix rowNumber.symm colNumber.symm).det = _
  rw [frame_covariant _ _ _ _ G' hi]
  change ((L * frame (flatten T) * U).submatrix rowNumber.symm colNumber.symm).det = _
  rw [← submatrix_mul_equiv _ _ _ colNumber.symm colNumber.symm,
      ← submatrix_mul_equiv _ _ _ rowNumber.symm colNumber.symm,
      det_mul, det_mul, det_submatrix_equiv_self, det_submatrix_equiv_self, hL, hU, one_mul,
      mul_one]
  rfl


private theorem map_square {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : Matrix V W R) : (square F).map f = square (F.map f) := by
  have hh (x : Rows) (y : Half) :
      f ((F ⊗ₖ (1 : Matrix V V R)) x y) = (F.map f ⊗ₖ (1 : Matrix V V S)) x y := by
    simp [kroneckerMap_apply, Matrix.one_apply, apply_ite f]
  have hf : (frame F).map f = frame (F.map f) := by
    ext i (j | j)
    · exact hh i j
    · change f (3 • _ + _) = 3 • _ + _
      simp only [map_add, map_nsmul, submatrix_apply, id_eq, hh]
  exact congrArg (fun M => M.submatrix rowNumber.symm colNumber.symm) hf

/-- The determinant of `[H | 3sH + tH]`, where `F[(i,j),a] = X_(i,j,a)`, `H = F ⊗ I₁₆`,
and `sH` and `tH` read row `(k,j,i,l)` and `(k,l,i,j)`, respectively, at row `(i,j,k,l)`.
All indices start at zero. Row `(i,j,k,l)` has number `64i + 16j + 4k + l`; column `(a,p,q)`
has number `16a + 4p + q` in the first block and `128 + 16a + 4p + q` in the second.
These orders fix the sign of the polynomial. -/
@[expose] noncomputable def factorSwapInvariant : MvPolynomial (Fin 4 × Fin 4 × Fin 8) ℂ :=
  let E := Fin 4 × Fin 4
  let F : Matrix E (Fin 8) (MvPolynomial (Fin 4 × Fin 4 × Fin 8) ℂ) :=
    fun u a => MvPolynomial.X (u.1, u.2, a)
  let H := F ⊗ₖ (1 : Matrix E E _)
  let s (r : E × E) := ((r.2.1, r.1.2), (r.1.1, r.2.2))
  let rows : E × E ≃ Fin 256 := (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv
  let half : Fin 8 × E ≃ Fin 128 :=
    ((Equiv.refl (Fin 8)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  let cols := (half.sumCongr half).trans finSumFinEquiv
  ((fromCols H (3 • H.submatrix s id + H.submatrix Prod.swap id)).submatrix rows.symm cols.symm).det

private theorem factorSwapInvariant_eq_square :
    factorSwapInvariant = (square (flatten MvPolynomial.X)).det := rfl

private theorem eval_factorSwap (T : Fin 4 × Fin 4 × W → ℂ) :
    MvPolynomial.eval T factorSwapInvariant = (square (flatten T)).det := by
  rw [factorSwapInvariant_eq_square, RingHom.map_det]
  change ((square (flatten MvPolynomial.X)).map (MvPolynomial.eval T)).det = _
  rw [map_square]
  congr 2
  ext i j
  exact MvPolynomial.eval_X _


private abbrev Sparse (K : Type*) := List (ℕ × K)

private def value {K : Type*} [Field K] (r : Sparse K) (v : ℕ → K) : K :=
  (r.map fun e => e.2 * v e.1).sum

private def addTerm {K : Type*} [Field K] [DecidableEq K] (i : ℕ) (c : K) : Sparse K → Sparse K
  | [] => if c = 0 then [] else [(i,c)]
  | (j,d) :: xs => if i < j then (i,c) :: (j,d) :: xs else if i = j then
      if c+d = 0 then xs else (j,c+d) :: xs
    else (j,d) :: addTerm i c xs

private theorem value_addTerm {K : Type*} [Field K] [DecidableEq K] (i : ℕ) (c : K)
    (r : Sparse K) (v : ℕ → K) : value (addTerm i c r) v = c * v i + value r v := by
  induction r with
  | nil => by_cases h : c = 0 <;> simp [addTerm, value, h]
  | cons hd tl ih =>
    obtain ⟨j,d⟩ := hd
    simp only [addTerm]
    split
    · simp [value]
    · split
      · subst j
        split
        · rename_i h
          have hx : c * v i + d * v i = 0 := by rw [← add_mul, h, zero_mul]
          simp [value, ← add_assoc, hx]
        · simp [value, add_mul, add_assoc]
      · change d * v j + value (addTerm i c tl) v = c * v i + (d * v j + value tl v)
        rw [ih, add_left_comm]

private def addScaled {K : Type*} [Field K] [DecidableEq K] (c : K) (p r : Sparse K) : Sparse K :=
  p.foldr (fun x t => addTerm x.1 (c*x.2) t) r

private theorem value_addScaled {K : Type*} [Field K] [DecidableEq K] (c : K) (p r : Sparse K)
    (v : ℕ → K) : value (addScaled c p r) v = c * value p v + value r v := by
  induction p with
  | nil => simp [value, addScaled]
  | cons x xs ih =>
    change value (addTerm x.1 (c*x.2) (addScaled c xs r)) v = _
    rw [value_addTerm, ih]
    simp [value, mul_add, mul_assoc, add_assoc]

-- On arbitrary input the checks below may fail; a success only uses genuine row combinations.
private def clearPivot {K : Type*} [Field K] [DecidableEq K] (i : ℕ) (a : K) (p : Sparse K)
    (r : Sparse K) : Sparse K :=
  match r with
  | [] => []
  | (k,b)::xs => if k = i then addScaled (-(b/a)) p xs else r

private theorem clearPivot_sound {K : Type*} [Field K] [DecidableEq K] (i : ℕ) (a : K)
    (p r : Sparse K) (v : ℕ → K) (ha : a ≠ 0) (hp : value ((i,a)::p) v = 0)
    (hr : value r v = 0) : value (clearPivot i a p r) v = 0 := by
  cases r with
  | nil => exact hr
  | cons x xs =>
    obtain ⟨k,b⟩ := x
    by_cases h : k = i
    · subst k
      simp only [clearPivot, ↓reduceIte, value_addScaled]
      change a * v i + value p v = 0 at hp
      change b * v i + value xs v = 0 at hr
      rw [eq_neg_of_add_eq_zero_right hp, eq_neg_of_add_eq_zero_right hr]
      field_simp
      ring
    · simpa [clearPivot, h] using hr

private def pivots {K : Type*} [Field K] [DecidableEq K] (i : ℕ) : ℕ → List (Sparse K) → Bool
  | 0, _ => true
  | k+1, rows =>
    match rows.find? (fun r => match r with | (j,a)::_ => j == i && a != 0 | _ => false) with
    | some ((j,a)::p) => j == i && a != 0 && p.all (fun t => i < t.1 && t.1 < i+k+1) &&
        pivots (i+1) k (rows.map (clearPivot i a p))
    | _ => false

private theorem pivots_sound {K : Type*} [Field K] [DecidableEq K] (i k : ℕ)
    (rows : List (Sparse K)) (v : ℕ → K) (hp : pivots i k rows = true)
    (hz : ∀ r ∈ rows, value r v = 0) : ∀ j, i ≤ j → j < i+k → v j = 0 := by
  induction k generalizing i rows with
  | zero => omega
  | succ k ih =>
    unfold pivots at hp
    split at hp
    · rename_i j a p hf
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
        decide_eq_true_eq] at hp
      obtain ⟨⟨⟨hj, ha⟩, htail⟩, hnext⟩ := hp
      subst j
      have hr := hz _ (List.mem_of_find?_eq_some hf)
      have hn := ih (i+1) _ hnext (by
        intro x hx
        obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hx
        exact clearPivot_sound _ _ _ _ _ ha hr (hz _ hmem))
      intro t ht hb
      by_cases he : t = i
      · subst t
        have ht0 : value p v = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          have ⟨hu₁,hu₂⟩ := htail u hu
          rw [hn u.1 (by omega) (by omega), mul_zero]
        change a * v i + value p v = 0 at hr
        simpa [ht0, ha] using hr
      · exact hn t (by omega) (by omega)
    · contradiction

-- Each position in a four-by-four slice occurs in exactly one of the eight slices.
private def supportData (r : V) : W × ℕ :=
  (![(2,2), (4,1), (0,4), (7,4), (5,1), (2,1), (1,1), (3,2),
     (3,1), (1,2), (5,5), (6,1), (7,1), (0,1), (6,2), (4,5)] : Fin 16 → W × ℕ)
    (finProdFinEquiv r)

private def specializedTensor (p : Fin 4 × Fin 4 × W) : ℤ :=
  let d := supportData (p.1,p.2.1)
  if d.1 = p.2.2 then (d.2 : ℤ) else 0

private abbrev K := ZMod 11
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def cLeft (r : Rows) : Fin 256 := colNumber (.inl ((supportData r.1).1,r.2))
private def cRight (r : Rows) : Fin 256 := colNumber (.inr ((supportData r.1).1,r.2))
private def coeff (r : Rows) : K := (supportData r.1).2

private def certRow (i : Fin 256) : Sparse K :=
  let r := rowNumber.symm i
  addTerm (cLeft r) (coeff r) <|
    addTerm (cRight (swapFirst r)) (3 * coeff (swapFirst r)) <|
      addTerm (cRight (swapBoth r)) (coeff (swapBoth r)) []

set_option maxRecDepth 65536 in
-- The kernel reduces all 256 sparse pivot steps on the concrete tensor.
private theorem sparseCheck : pivots 0 256 (List.ofFn certRow) = true := by decide +kernel

private abbrev witnessMatrix := square ((flatten specializedTensor).map (Int.castRingHom K))

private theorem halfEntry (r : Rows) (h : Half) :
    (((flatten specializedTensor).map (Int.castRingHom K)) ⊗ₖ (1 : Matrix V V K)) r h =
      if ((supportData r.1).1,r.2) = h then coeff r else 0 := by
  obtain ⟨⟨i,j⟩, v⟩ := r
  obtain ⟨a, w⟩ := h
  change ((if (supportData (i,j)).1 = a then ((supportData (i,j)).2 : ℤ) else 0 : ℤ) : K) *
    (1 : Matrix V V K) v w = _
  by_cases h₁ : (supportData (i,j)).1 = a <;> by_cases h₂ : v = w <;>
    simp [coeff, h₁, h₂, Matrix.one_apply]

private def impulse (c : Fin 256) (a : K) (j : Fin 256) : K := if c = j then a else 0

private theorem frameEntry (i j : Fin 256) :
    let r := rowNumber.symm i
    witnessMatrix i j = impulse (cLeft r) (coeff r) j +
      3 * impulse (cRight (swapFirst r)) (coeff (swapFirst r)) j +
      impulse (cRight (swapBoth r)) (coeff (swapBoth r)) j := by
  generalize hr : rowNumber.symm i = r
  change frame _ (rowNumber.symm i) (colNumber.symm j) = _
  rw [hr]
  have hc (x : Cols) : colNumber x = j ↔ x = colNumber.symm j := colNumber.eq_symm_apply.symm
  cases hj : colNumber.symm j with
  | inl h =>
    simp only [frame, fromCols_apply_inl, halfEntry]
    simp [cLeft, cRight, impulse, hc, hj]
  | inr h =>
    simp only [frame, fromCols_apply_inr, legSwap, Matrix.add_apply, Matrix.smul_apply,
      submatrix_apply, id_eq, halfEntry, nsmul_eq_mul]
    simp [cLeft, cRight, impulse, hc, hj]

private theorem certRow_value (i : Fin 256) (v : Fin 256 → K) :
    value (certRow i) (fun j => v (Fin.ofNat 256 j)) = (witnessMatrix *ᵥ v) i := by
  let r := rowNumber.symm i
  have hi (c : Fin 256) (a : K) : ∑ j, impulse c a j * v j = a * v c := by
    simp [impulse, ite_mul]
  simp only [certRow, value_addTerm]
  have hnil : value ([] : Sparse K) (fun j => v (Fin.ofNat 256 j)) = 0 := rfl
  rw [hnil, add_zero]
  change _ = ∑ j, witnessMatrix i j * v j
  simp_rw [frameEntry, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hi]
  simp [add_assoc]

private theorem witness_mod_ne_zero : witnessMatrix.det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_injective_iff_isUnit.mp
  intro v w eqv
  have h₀ : witnessMatrix *ᵥ (v - w) = 0 := by rw [mulVec_sub, eqv, sub_self]
  have hv := pivots_sound 0 256 _ (fun j => (v-w) (Fin.ofNat 256 j)) sparseCheck (by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    rw [certRow_value]
    exact congrFun h₀ i)
  funext i
  exact sub_eq_zero.mp (by simpa using hv i.val (Nat.zero_le _) i.isLt)

private theorem det_specialization_map {S : Type*} [CommRing S] (f : ℤ →+* S) :
    f (square (flatten specializedTensor)).det =
      (square ((flatten specializedTensor).map f)).det := by
  rw [f.map_det]
  exact congrArg Matrix.det (map_square f _)

private theorem witness_nonzero :
    (square ((flatten specializedTensor).map (Int.castRingHom ℂ))).det ≠ 0 := by
  have hm := witness_mod_ne_zero
  have hz : (square (flatten specializedTensor)).det ≠ 0 := by
    intro h
    apply hm
    rw [← det_specialization_map, h, map_zero]
  rw [← det_specialization_map]
  exact Int.cast_ne_zero.mpr hz

/-- For every complex tensor `T`, every `A, B ∈ SL₄(ℂ)` and every `C ∈ SL₈(ℂ)`, the
factor-swap polynomial has the same value at `(A ⊗ B ⊗ C) T` as at `T`. -/
theorem factorSwapInvariant_invariant (A B : SpecialLinearGroup (Fin 4) ℂ)
    (C : SpecialLinearGroup (Fin 8) ℂ) (T : Fin 4 × Fin 4 × Fin 8 → ℂ) :
    MvPolynomial.eval (tensorAction A B C T) factorSwapInvariant =
      MvPolynomial.eval T factorSwapInvariant := by
  simpa only [eval_factorSwap] using square_det_invariant A B C T

/-- There are two four-by-four-by-eight complex tensors at which the factor-swap polynomial
takes different values. -/
theorem factorSwapInvariant_nonconstant :
    ∃ T₁ T₂, MvPolynomial.eval T₁ factorSwapInvariant ≠
      MvPolynomial.eval T₂ factorSwapInvariant := by
  refine ⟨fun i => (specializedTensor i : ℂ), 0, ?_⟩
  rw [eval_factorSwap, eval_factorSwap]
  have hzero : flatten (R := ℂ) 0 = 0 := rfl
  rw [hzero]
  have hs : square (0 : Matrix V W ℂ) = 0 := by
    simp [square, frame, legSwap, submatrix_zero]
  rw [hs, det_zero]
  exact witness_nonzero

/--
Resolved true: by Bryan–Reichstein–Van Raamsdonk, Corollary 3.3 (Sato–Kimura), a semisimple group
acting on a space of larger dimension has a non-constant invariant polynomial (`ℂ[V]^G ≠ ℂ`,
Corollary 3.2); `SL₄ × SL₄ × SL₈` has dimension `93 < 128`. Source: J. Delp, D. Hoffoss and J. F.
Manning, Problems in Groups, Geometry, and Three-Manifolds (2015), arXiv:1512.04620, item 2.2 (D.
Cooper); resolution: J. Bryan, Z. Reichstein and M. Van Raamsdonk, Existence of locally maximally
entangled quantum states via geometric invariant theory, Ann. Henri Poincaré 19 (2018),
arXiv:1708.01645 (after M. Sato and T. Kimura, Nagoya Math. J. 65 (1977), §3, Proposition 1),
Corollary 3.3: for a representation V of a semisimple linear algebraic group G with dim V > dim G,
P(V)//G ≠ ∅, and by Corollary 3.2 ((c) ⟺ (d)) this means ℂ[V]^G ≠ ℂ; here G = SL₄ × SL₄ × SL₈ has
dimension 15 + 15 + 63 = 93 < 128 = dim(ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁸), https://arxiv.org/abs/1708.01645.
-/
theorem nonconstantInvariantExists_holds : nonconstantInvariantExists :=
  ⟨factorSwapInvariant, factorSwapInvariant_invariant, factorSwapInvariant_nonconstant⟩

end MathlibExt.Algebra.TensorInvariantPolynomialFourFourEightAMR108Problem0007Wanted
