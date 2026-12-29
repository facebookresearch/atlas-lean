/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Unipotent

/-!
# Bordered matrices

`pad` places a matrix between two coordinates carrying a shear. For a translated relation that
vanishes with final exponent zero and `c + j ≠ 0` throughout the sum, `border_relation` uses a
Schur complement to replace the border by a rank-one perturbation of the enclosed matrix and a
scalar factor in each summand.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border

open Matrix Row Flags

variable {K F : Type} [Field K] [Field F] {n p k r : ℕ}

/-- Include an index among the interior coordinates of a bordered matrix. -/
def inner (i : Fin n) : Fin (n + 2) := i.succ.castSucc

private lemma first_ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp

private lemma inner_ne (i : Fin n) : inner i ≠ Fin.last (n + 1) := Fin.castSucc_lt_last _ |>.ne

private lemma inner_pos (i : Fin n) : inner i ≠ 0 := by
  intro he
  have : i.val+1 = 0 := congrArg Fin.val he
  omega

private lemma middle {α : Type} {f : Fin (n + 2) → α} [AddCommMonoid α] :
    ∑ i, f i = (f 0 + ∑ i, f (inner i)) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]; rfl

private lemma whole {α : Type} {f : Fin (n + 2) → α} [CommMonoid α] :
    ∏ i, f i = (f 0 * ∏ i, f (inner i)) * f (Fin.last (n + 1)) := by
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ]; rfl

private lemma schur (A : Mat (n + 2) K) (B : Mat n K) (ha : A 0 0 ≠ 0)
    (hb : ∀ i j, B i j = A (inner i) (inner j) - A (inner i) 0 * (A 0 0)⁻¹ * A 0 (inner j))
    (k : Fin n) : front (inner k) A = A 0 0 * front k B := by
  classical
  rw [front_eq, front_eq]
  let g : Fin 1 ⊕ Set.Iic k → Set.Iic (inner k) := Sum.elim
    (fun _ => ⟨0,Set.mem_Iic.mpr (Fin.zero_le _)⟩)
    (fun i => ⟨inner i.val,Set.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr
      (Fin.succ_le_succ_iff.mpr i.2))⟩)
  have hi : Function.Injective g := by
    rintro (i|i) (j|j) h
    · rw [Subsingleton.elim i j]
    · exact (inner_pos j.val (congrArg Subtype.val h.symm)).elim
    · exact (inner_pos i.val (congrArg Subtype.val h)).elim
    have h' : inner i.val = inner j.val := congrArg Subtype.val h
    simp only [inner, Fin.castSucc_inj, Fin.succ_inj] at h'
    exact congrArg Sum.inr (Subtype.ext h')
  have hc : Fintype.card (Fin 1 ⊕ Set.Iic k) = Fintype.card (Set.Iic (inner k)) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_Iic,Fintype.card_Iic,
      Fin.card_Iic,Fin.card_Iic]
    simp [inner,add_comm]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩)
  let a := A 0 0
  let L : Mat 1 K := diagonal (fun _ => a)
  let C := replicateCol (Fin 1) (fun i : Set.Iic k => A (inner i.val) 0)
  let R := replicateRow (Fin 1) (fun i : Set.Iic k => A 0 (inner i.val))
  let H := A.submatrix (fun i : Set.Iic k => inner i.val) (fun i : Set.Iic k => inner i.val)
  let V := A.submatrix (fun i : Set.Iic (inner k) => i.val) (fun i : Set.Iic (inner k) => i.val)
  have hL : L.det = a := by simp [L]
  let : Invertible L := {
    invOf := diagonal (fun _ => a⁻¹)
    invOf_mul_self := by rw [diagonal_mul_diagonal]; simp [show a ≠ 0 from ha]
    mul_invOf_self := by unfold L; rw [diagonal_mul_diagonal]; simp [show a ≠ 0 from ha] }
  have hv : V.submatrix e e = fromBlocks L R C H := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rw [fromBlocks_apply₁₁,show L i j = a from by simp [L,Subsingleton.elim i j]]; rfl
    all_goals rfl
  have hs : H - C * ⅟L * R = B.submatrix (fun i : Set.Iic k => i.val)
    (fun i : Set.Iic k => i.val) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.mul_apply, Fintype.sum_unique,
        submatrix_apply,hb]
    change A _ _ - A _ _ * diagonal (fun _ : Fin 1 => a⁻¹) default default * A _ _ = _
    rw [diagonal_apply_eq]
  change V.det = _
  rw [← det_submatrix_equiv_self e V, hv, det_fromBlocks₁₁, hL, hs]

private lemma first_minor (A : Mat (n + 2) K) : front 0 A = A 0 0 := by
  let e : Fin 1 ≃ Set.Iic (0 : Fin (n+2)) := {
    toFun _ := ⟨0,Set.mem_Iic.mpr le_rfl⟩
    invFun _ := 0
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun x => Subtype.ext (le_antisymm (Fin.zero_le _)
      (show x.val ≤ 0 from x.2)) }
  rw [front_eq,← det_submatrix_equiv_self e,det_fin_one]; rfl

private def frame (x y : K) (a b : Fin n → K) (M : Mat n K) : Mat (n + 2) K :=
  Matrix.of (Fin.lastCases (fun _ => 0) (Fin.cases
    (Fin.lastCases y (Fin.cases x b))
    (fun i => Fin.lastCases 0 (Fin.cases (a i) (fun j => M i j)))))

/-- A two-coordinate extension acting by the indicated shear on the border. -/
def pad (M : Mat n K) (t : K) : Mat (n + 2) K :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 (fun _ => 0)) (Fin.cases
    (Fin.lastCases t (Fin.cases 1 (fun _ => 0)))
    (fun i => Fin.lastCases 0 (Fin.cases 0 (fun j => M i j)))))

private lemma frame_00 (x y : K) (a b : Fin n → K) (M : Mat n K) : frame x y a b M 0 0 = x := by
  change frame x y a b M (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).castSucc = x
  simp only [frame, of_apply, Fin.lastCases_castSucc, Fin.cases_zero]

/-- The first diagonal entry of the padded matrix is one. -/
lemma pad_00 (M : Mat n K) (t : K) : pad M t 0 0 = 1 := by
  change pad M t (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).castSucc = 1
  simp only [pad, of_apply, Fin.lastCases_castSucc, Fin.cases_zero]

private lemma ind {P : Fin (n + 2) → Prop} (h₀ : P 0) (hh : ∀ i, P (inner i))
    (hl : P (Fin.last (n + 1))) : ∀ i, P i := by
  refine Fin.lastCases hl ?_
  exact Fin.cases h₀ hh

/-- Multiplication of padded matrices respects multiplication and addition on the border. -/
lemma pad_multiply (M N : Mat n K) (t s : K) : pad M t * pad N s = pad (M * N) (t + s) := by
  ext i j
  rw [Matrix.mul_apply,middle]
  induction i using ind <;> induction j using ind <;>
    simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner, pad, of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ,
      mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,mul_one,one_mul,Matrix.mul_apply]
  exact add_comm _ _

/-- Padding the identity with a zero shear gives the identity. -/
lemma pad_one : pad (1 : Mat n K) 0 = 1 := by
  ext i j
  induction i using ind <;> induction j using ind <;>
    simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner, pad, of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero] <;>
      split_ifs <;> first | rfl | omega | simp_all

/-- Raising a padded matrix to a power multiplies its shear parameter. -/
lemma pad_pow (M : Mat n K) (t : K) (m : ℕ) : pad M t ^ m = pad (M ^ m) (m * t) := by
  induction m with
  | zero => simp [pad_one]
  | succ m ih => rw [pow_succ,ih,pad_multiply,pow_succ,Nat.cast_succ,add_mul,one_mul]

/-- Padding is compatible with scalar extension. -/
lemma pad_map (φ : F →+* K) (M : Mat n F) (t : F) :
    φ.mapMatrix (pad M t) = pad (φ.mapMatrix M) (φ t) := by
  ext i j
  change φ (pad M t i j) = _
  induction i using ind <;> induction j using ind <;>
    simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner,pad,of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ,map_zero,map_one]
  rfl

/-- Restriction to the interior recovers the old matrix. -/
lemma pad_restrict (M : Mat n K) (t : K) (i j) : pad M t (inner i) (inner j) = M i j := by
  simp only [inner,pad,of_apply,Fin.lastCases_castSucc,Fin.cases_succ]

/-- The upper right entry records the shear parameter. -/
lemma pad_corner (M : Mat n K) (t : K) : pad M t 0 (Fin.last (n + 1)) = t := by
  change pad M t (0 : Fin (n+1)).castSucc _ = _
  simp only [pad,of_apply,Fin.lastCases_castSucc,Fin.cases_zero,Fin.lastCases_last]

/-- The border shear does not change the determinant of the enclosed block. -/
lemma pad_det (M : Mat n K) (t : K) : (pad M t).det = M.det := by
  let f : Fin 2 ⊕ Fin n → Fin (n+2) := Sum.elim (fun i => if i=0 then 0 else Fin.last (n+1)) inner
  have hi : Function.Injective f := by
    rintro (i|i) (j|j) h
    · fin_cases i <;> fin_cases j <;> simp [f, Ne.symm first_ne] at *
    · exfalso
      change (if i = 0 then 0 else Fin.last (n+1)) = inner j at h
      split at h
      · exact inner_pos _ h.symm
      exact inner_ne _ h.symm
    · exfalso
      change inner i = (if j = 0 then 0 else Fin.last (n+1)) at h
      split at h
      · exact inner_pos _ h
      exact inner_ne _ h
    have h' : inner i = inner j := h
    simp only [inner, Fin.castSucc_inj, Fin.succ_inj] at h'; rw [h']
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simp [add_comm]⟩)
  have he : (pad M t).submatrix e e = fromBlocks (Matrix.transvection 0 1 t : Mat 2 K) 0 0 M := by
    ext i j
    rw [Matrix.submatrix_apply]
    change pad M t (f i) (f j) = _
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp only [f,Sum.elim_inl,Fin.zero_eta,Fin.isValue,fromBlocks_apply₁₁,Matrix.transvection,
          Matrix.add_apply,Matrix.one_apply,Matrix.single_apply] <;> norm_num [pad_corner,pad_00]
      all_goals simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,pad,of_apply,
        Fin.lastCases_castSucc,Fin.lastCases_last]
    · fin_cases i <;> simp only [f, Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₂,
      Matrix.zero_apply] <;>
        norm_num <;> simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,inner,pad,
          of_apply,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ]
    · fin_cases j <;> simp only [f, Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₂₁,
      Matrix.zero_apply] <;>
        norm_num <;> simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,inner,pad,
          of_apply,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ]
    exact pad_restrict _ _ _ _
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks_zero₁₂,
    det_transvection_of_ne _ _ (by decide),one_mul]

private def outer (c : K) (a : Fin n → K) (L : Mat n K) : Mat (n + 2) K :=
  Matrix.of (Fin.lastCases (fun _ => 0) (Fin.cases (Fin.lastCases c (Fin.cases 1 (fun _ => 0)))
    (fun i => Fin.lastCases (-a i) (Fin.cases 0 (fun j => L i j)))))

private lemma outer_frame (c t : K) (a b : Fin n → K) (L R M : Mat n K) :
    outer c a L * pad M t * (frame 0 1 b 0 R.transpose).transpose =
       frame (c + t) 0 (-a) b (L * M * R) := by
  have he : outer c a L * pad M t = outer (c+t) a (L*M) := by
    ext i j; rw [Matrix.mul_apply,middle]
    induction i using ind <;> induction j using ind <;>
      simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner,outer,pad,of_apply,
        Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ,
        mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,mul_one,one_mul,Matrix.mul_apply]
    exact add_comm _ _
  rw [he]
  ext i j; rw [Matrix.mul_apply,middle]
  induction i using ind <;> induction j using ind <;>
    simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner,outer,frame,
      of_apply,transpose_apply,Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.cases_zero,Fin.cases_succ,
      mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,mul_one,one_mul,Matrix.mul_apply,
      Pi.zero_apply,Pi.neg_apply]

private lemma border_front (c t : K) (h : c + t ≠ 0) (a b : Fin n →
    K) (L R M : Mat n K) (k : Fin n) :
    front (inner k) (outer c a L * pad M t * (frame 0 1 b 0 R.transpose).transpose) =
      (c + t) * front k (L * M * R + (c + t)⁻¹ • vecMulVec a b) := by
  rw [outer_frame]
  have h₀ := frame_00 (c+t) 0 (-a) b (L*M*R)
  refine (schur (frame (c+t) 0 (-a) b (L*M*R)) (L*M*R + (c+t)⁻¹ • vecMulVec a b)
    (by rw [h₀];exact h) ?_ k).trans ?_
  · intro i j
    rw [h₀]
    simp only [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl, inner,frame,of_apply,
      Fin.lastCases_castSucc,Fin.cases_zero,Fin.cases_succ,Pi.neg_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    ring
  rw [h₀]

private lemma front_end (A : Mat n K) (v : Fin n) (hv : ∀ i, i ≤ v) :
    front v A = A.det := by
  let e : Set.Iic v ≃ Fin n := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun i => ⟨⟨i,hv i⟩,rfl⟩⟩
  rw [front_eq]
  exact Matrix.det_submatrix_equiv_self e A

private lemma det_ray (A B : Mat n K) :
    ∃ P : Polynomial K, ∀ t, P.eval t = (A + t • B).det := by
  open Polynomial in
    let G := (Polynomial.C (R := K)).mapMatrix A + (Polynomial.X : Polynomial K) •
      (Polynomial.C (R := K)).mapMatrix B
    refine ⟨G.det,?_⟩
    intro t
    change (Polynomial.evalRingHom t) G.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)) =
      A i j + t * B i j
    rw [Polynomial.eval_add, Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]

variable [Infinite K]

private lemma dense_units {f : Mat n K → K} (hf : Ray f) (hz : ∀ A, A.det ≠ 0 → f A = 0) (A) :
    f A = 0 := by
  obtain ⟨P,hP⟩ := hf A (1-A)
  obtain ⟨D,hD⟩ := det_ray A (1-A)
  have hd : D ≠ 0 := by intro h; have he := hD 1; simp [h] at he
  have hv : D*P = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,hD,hP,Polynomial.eval_zero]
    by_cases h : (A + t • (1-A)).det = 0
    · rw [h,zero_mul]
    rw [hz _ h,mul_zero]
  have hp := (mul_eq_zero.mp hv).resolve_left hd
  simpa [hp] using (hP 0).symm

omit [Infinite K] in
private lemma ray_null (s : Finset ℕ) (e : Fin n → ℕ) (c : ℕ → K) (M : ℕ → Mat n K) :
    Ray (fun A => ∑ i ∈ s, c i * weight e (A * M i)) := by
  intro A B
  choose P hP using fun i => ray_weight e (A * M i) (B * M i)
  refine ⟨∑ i ∈ s, Polynomial.C (c i) * P i,?_⟩
  intro t
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,Polynomial.eval_C,hP, add_mul,
    smul_mul_assoc]

/-- Over an infinite field, remove the final determinant factor from a relation vanishing on all
two-sided translates of determinant-one matrices. -/
lemma erase_det (s : Finset ℕ) (e : Fin n → ℕ) (c : ℕ → K) (M : ℕ → Mat n K)
    (hdet : ∀ i ∈ s, (M i).det = 1) (v : Fin n) (hv : ∀ i, i ≤ v)
    (hz : ∀ A B : Mat n K, ∑ i ∈ s, c i * weight e (A * M i * B) = 0) (A B : Mat n K) :
    ∑ i ∈ s, c i * weight (Function.update e v 0) (A * M i * B) = 0 := by
  let t := Function.update e v 0
  have hw (X : Mat n K) : weight e X = X.det ^ e v * weight t X := by
    unfold weight t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),front_end _ _ hv,
      ← Finset.mul_prod_erase _ (fun i => front i X ^ Function.update e v 0 i) (Finset.mem_univ v),
      Function.update_self,pow_zero,one_mul]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have h (L R : Mat n K) (hl : L.det ≠ 0) (hr : R.det ≠ 0) :
      ∑ i ∈ s, c i * weight t (L * M i * R) = 0 := by
    apply (mul_eq_zero.mp (show (L.det * R.det)^e v *
      (∑ i ∈ s, c i * weight t (L*M i*R)) = 0 from ?_)).resolve_left
        (pow_ne_zero _ (mul_ne_zero hl hr))
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl ?_).trans (hz L R)
    intro i hi
    rw [hw,det_mul,det_mul,hdet i hi,mul_one,mul_left_comm]
  have h' (L : Mat n K) (hl : L.det ≠ 0) : ∑ i ∈ s, c i * weight t (L * M i * B) = 0 := by
    have hr (R : Mat n K) (hR : R.det ≠ 0) :
        (∑ i ∈ s, c i * weight t (R * (L*M i).transpose)) = 0 := by
      refine (Finset.sum_congr rfl ?_).trans (h L R.transpose hl (by rwa [det_transpose]))
      intro i _; rw [← Jet.weight_transpose _ (R * _),transpose_mul,transpose_transpose]
    have ht := dense_units (ray_null s t c (fun i => (L*M i).transpose)) hr B.transpose
    simpa only [← transpose_mul,Jet.weight_transpose] using ht
  simpa only [mul_assoc] using dense_units (ray_null s t c (fun i => M i*B))
    (fun L hl => by simpa only [mul_assoc] using h' L hl) A

omit [Infinite K] in
/-- For a null padded family with final exponent zero and `c + j ≠ 0` throughout the sum,
eliminating the border gives a weighted relation on rank-one perturbations. -/
lemma border_relation (T : ℕ → Mat n K) (e : Fin (n + 2) → ℕ) (he : e (Fin.last (n + 1)) = 0)
    (h : Null (fun j => pad (T j) (j : K)) r (weight e)) (u v : Fin n)
    (c : K) (hc : ∀ j ∈ Finset.range r, c + (j : K) ≠ 0)
    (A B : Mat n K) :
    ∑ j ∈ Finset.range r, (c + j) ^ (∑ i, e i) *
      weight (fun i => e (inner i)) (A * (T j + single u v (c + j)⁻¹) * B) = 0 := by
  let a (i : Fin n) := A i u
  let b (i : Fin n) := B v i
  have h₀ (j : ℕ) : A * (T j + single u v (c+j)⁻¹) * B =
      A*T j*B + (c+j)⁻¹ • vecMulVec a b := by
    rw [mul_add,add_mul]
    congr 1
    ext x y
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [mul_single_apply_same,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
      unfold a b; ring
    intro l _ hl; rw [mul_single_apply_of_ne _ _ _ _ _ hl,zero_mul]
  refine (Finset.sum_congr rfl ?_).trans (h (outer c a A) (frame 0 1 b 0 B.transpose).transpose)
  intro j hj
  rw [h₀,weight,weight, whole (f := fun i => front i _ ^ e i),he,pow_zero,mul_one]
  have h00 : front 0 (outer c a A * pad (T j) (j:K) *
    (frame 0 1 b 0 B.transpose).transpose) = c+j := by
    rw [first_minor, outer_frame, frame_00]
  rw [h00,middle (f := e), he,add_zero,pow_add, mul_assoc,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [border_front _ _ (hc j hj),mul_pow]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Border
