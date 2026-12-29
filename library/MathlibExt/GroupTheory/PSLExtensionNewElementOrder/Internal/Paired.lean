/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Continue

/-!
# Diagonal matrices with paired entries

Assume the diagonal entries form successive reciprocal pairs. In odd dimension, with a final
unpaired entry equal to one, two fixed matrices make every leading minor of every power equal to
one (`flat`). For a distinguished pair and prescribed nonzero linear combinations of its entries,
`linear_front` realizes these values at the earlier odd-size cuts and one at the earlier even-size
cuts.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Pairs

open Matrix Flags

variable {n : ℕ} {K : Type} [Field K]

/-- Consecutive pairs of diagonal entries multiply to one. -/
def Paired (d : Fin n → K) : Prop :=
  ∀ i j : Fin n, i.val % 2 = 0 → j.val = i.val + 1 → d i * d j = 1

private noncomputable def pattern (d : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val % 2 = 0 then
      if j.val % 2 = 0 then 1 else if j.val = i.val + 1 then -d i else 0
    else if i.val = j.val + 1 then d i else 0

private noncomputable def strip (d : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val % 2 = 0 ∧ j.val % 2 ≠ 0 ∧ j < i then (d j)⁻¹ else 0

private noncomputable def step (d : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val % 2 ≠ 0 ∧ i.val = j.val + 1 then d i else 0

private lemma strip_upper (d : Fin n → K) : Upper (1 - strip d).transpose := by
  intro i j h
  rw [transpose_apply,Matrix.sub_apply, Matrix.one_apply]
  simp [strip,not_lt.mpr h,eq_comm]

private lemma step_upper (d : Fin n → K) : Upper (1 - step d).transpose := by
  intro i j h
  rw [transpose_apply,Matrix.sub_apply, Matrix.one_apply]
  simp [step, show j.val ≠ i.val + 1 by omega,eq_comm]

private lemma strip_product (d : Fin n → K) (hd : Paired d) (i j : Fin n) :
    (strip d * pattern d) i j = if i.val % 2 = 0 ∧ j.val % 2 = 0 ∧ j < i then 1 else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let k : Fin n := ⟨j.val+1,by omega⟩
    have hk : k.val = j.val+1 := rfl
    have hne := right_ne_zero_of_mul_eq_one (hd j k h.2.1 hk)
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · have h₁ : strip d i k = (d k)⁻¹ := ite_eq_left (by omega)
      have h₂ : pattern d k j = d k := by
        unfold pattern; rw [Matrix.of_apply,ite_eq_right (show k.val % 2 ≠ 0 by omega),
          ite_eq_left hk]
      rw [h₁,h₂,inv_mul_cancel₀ hne]
    intro l _ hl
    have hlj : l.val ≠ j.val + 1 := fun e => hl (Fin.ext e)
    by_cases he : l.val % 2 = 0
    · simp [strip,he]
    simp [pattern,he,hlj]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : i.val % 2 = 0 ∧ k.val % 2 ≠ 0 ∧ k < i
  · have hkj : k.val ≠ j.val+1 := by omega
    simp [pattern,he.2.1,hkj]
  rw [show strip d i k = 0 from ite_eq_right he,zero_mul]

private lemma upper_product (d : Fin n → K) (hd : Paired d) :
    Upper ((1 - step d) * ((1 - strip d) * pattern d)) := by
  let H := (1 - strip d) * pattern d
  have he (i j : Fin n) (hi : i.val % 2 = 0) (hij : j ≤ i) :
      H i j = if i = j then 1 else 0 := by
    unfold H
    rw [sub_mul,one_mul,Matrix.sub_apply,strip_product d hd]
    rcases hij.eq_or_lt with h | h
    · subst j; simp [pattern,hi]
    simp [pattern,hi,h,h.ne',show j.val ≠ i.val+1 by omega]
  have ho (i j : Fin n) (hi : i.val % 2 ≠ 0) :
      H i j = if i.val = j.val + 1 then d i else 0 := by
    unfold H
    rw [sub_mul,one_mul,Matrix.sub_apply,strip_product d hd]
    simp [pattern,hi]
  intro i j hji
  change ((1 - step d) * H) i j = _
  rw [sub_mul,one_mul,Matrix.sub_apply,Matrix.mul_apply]
  by_cases hi : i.val % 2 = 0
  · rw [he i j hi hji]; simp [step,hi]
  let k : Fin n := ⟨i.val-1,by omega⟩
  have hk : i.val = k.val+1 := by change i.val = i.val-1+1; omega
  have hk' : k.val % 2 = 0 := by omega
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [ho i j hi, show step d i k = d i from ite_eq_left ⟨hi,hk⟩]
    rcases hji.eq_or_lt with h | h
    · subst j
      have hki : H k i = -d k := by
        unfold H
        rw [sub_mul,one_mul,Matrix.sub_apply,strip_product d hd]
        simp [pattern,hk',hk,show (k.val+1)%2 ≠ 0 by omega]
      rw [hki, ite_eq_left rfl,ite_eq_right (show i.val ≠ i.val + 1 by omega), mul_neg,
        mul_comm, hd k i hk' hk,zero_sub,neg_neg]
    rw [he k j hk' (by omega),ite_eq_right h.ne']
    by_cases hj : k = j
    · rw [ite_eq_left (show i.val = j.val + 1 by omega), ite_eq_left hj,mul_one,sub_self]
    simp [hj,show i.val ≠ j.val + 1 by omega]
  intro l _ hl
  simp [step,show i.val ≠ l.val + 1 by omega]

private lemma pattern_front (d : Fin n → K) (hd : Paired d) (i : Fin n) :
    front i (pattern d) = 1 := by
  have h := front_upper i 1 (upper_product d hd)
  rw [one_mul,front_lower _ _ (step_upper d),front_lower _ _ (strip_upper d),front_one] at h
  exact h

/-- Column `z` of the first flag has ones in the even-indexed rows and zeroes elsewhere. -/
noncomputable def first (z : Fin n) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = z then if i.val % 2 = 0 then 1 else 0
    else if i = j then 1 else 0

/-- Row `z` selects the even-indexed columns; the other rows use signed pair reversals. -/
noncomputable def second (z : Fin n) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = z then if j.val % 2 = 0 then 1 else 0
    else if i.val % 2 = 0 then if j.val = i.val + 1 then -1 else 0
    else if i.val = j.val + 1 then 1 else 0

private lemma pattern_eq (z : Fin n) (hz : z.val % 2 = 0) (hl : ∀ i, i ≤ z)
    (d : Fin n → K) (hd : d z = 1) :
    first z K * diagonal d * second z K = pattern d := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = z
  · subst i
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · simp [Matrix.mul_diagonal,first,second,pattern,hz,hd,
      show j.val ≠ z.val+1 by have := hl j; omega]
    intro l _ hne
    simp [Matrix.mul_diagonal,first,hne,hne.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
    Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)]
  · simp only [Matrix.mul_diagonal,first,second,pattern,Matrix.of_apply,hd]
    split_ifs <;> try omega
    all_goals simp
  intro l hl' hli
  simp [Matrix.mul_diagonal,first,(Finset.mem_erase.mp hl').1,hli.symm]

/-- In odd dimension, two fixed flags give leading minors one for all powers of a paired diagonal
with final entry one at the even index `z`. -/
theorem flat (z : Fin n) (hz : z.val % 2 = 0) (hl : ∀ i, i ≤ z)
    (d : Fin n → K) (hd : d z = 1) (hp : Paired d) (m : ℕ) (i : Fin n) :
    front i (first z K * diagonal d ^ m * second z K) = 1 := by
  rw [diagonal_pow,pattern_eq z hz hl _ (by simp [hd])]
  apply pattern_front
  intro a b ha hb
  rw [Pi.pow_apply,Pi.pow_apply,← mul_pow,hp a b ha hb,one_pow]

private def keep (h : Fin n → K) (i : Fin n) := if i.val % 2 = 0 then h i else 1

private def prev (h : Fin n → K) (i : Fin n) :=
  if h₁ : 0 < i.val then keep h ⟨i.val-1,by omega⟩ else 1

private lemma prev_succ (h : Fin n → K) (i j : Fin n) (he : j.val = i.val + 1) :
    prev h j = keep h i := by
  unfold prev; rw [dite_eq_left (by omega)]
  exact congrArg (keep h) (Fin.ext (by simp [he]))

private lemma prev_odd (h : Fin n → K) (i : Fin n) (he : i.val % 2 = 0) : prev h i = 1 := by
  unfold prev; split_ifs with hi
  · unfold keep; exact ite_eq_right (by change (i.val-1)%2≠0; omega)
  rfl

private lemma scale_front_diag (h : Fin n → K) (k : Fin n) :
    front k (diagonal h) = ∏ i ∈ Finset.Iic k, h i := by
  let b : Set.Iic k → Fin n := Subtype.val
  have ht : ((diagonal h).submatrix b b).IsUpperTriangular := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt (show j.val < i.val from hij))
  rw [front_eq,Matrix.det_of_isUpperTriangular ht]
  simp only [submatrix_apply,diagonal_apply_eq]
  exact (Finset.prod_subtype (p := (· ∈ Set.Iic k)) (Finset.Iic k) (by simp) h).symm

private lemma telescoping (h : Fin n → K) (k : Fin n) :
    front k (diagonal (keep h)) = keep h k * front k (diagonal (prev h)) := by
  rw [scale_front_diag,scale_front_diag]
  induction he : k.val using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    by_cases hv : k.val = 0
    · have h₀ : Finset.Iic k = {k} := by ext i; simp; omega
      rw [h₀, Finset.prod_singleton, Finset.prod_singleton, prev_odd h k (by omega), mul_one]
    let i : Fin n := ⟨k.val-1,by omega⟩
    have hi : k.val = i.val+1 := by change k.val = k.val-1+1; omega
    have hk : Finset.Iic k = insert k (Finset.Iic i) := by ext l; simp; omega
    have hki : k ∉ Finset.Iic i := by simp; omega
    rw [hk,Finset.prod_insert hki,Finset.prod_insert hki,prev_succ h i k hi,
      ih _ (by omega : i.val < m) i rfl]

/-- Place the coefficients in the even-indexed rows of columns `u` and `v`, giving `u` priority. -/
noncomputable def left (u v : Fin n) (a b : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = u then if i.val % 2 = 0 then a i else 0
    else if j = v then if i.val % 2 = 0 then b i else 0
    else if i = j then 1 else 0

/-- Rows `u` and `v` select the even-indexed columns; other rows use signed pair reversals. -/
noncomputable def right (u v : Fin n) (K : Type) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = u ∨ i = v then if j.val % 2 = 0 then 1 else 0
    else if i.val % 2 = 0 then if j.val = i.val+1 then -1 else 0
    else if i.val = j.val+1 then 1 else 0

private lemma mixed_entry (u v : Fin n) (hu : u.val + 1 = v.val) (hu' : u.val % 2 = 0)
    (a b d : Fin n → K) (i j : Fin n) (hi : i < v) (hj : j < v) :
    (left u v a b * diagonal d * right u v K) i j =
      if i.val % 2 = 0 ∧ j.val % 2 = 0 then a i * d u + b i * d v else pattern d i j := by
  have huv : u ≠ v := by omega
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm,Finset.mem_univ v⟩)]
  have hz (l : Fin n) (hl : l ∈ (Finset.univ.erase u).erase v) (hne : l ≠ i) :
      (left u v a b * diagonal d) i l * right u v K l j = 0 := by
    simp only [Matrix.mul_diagonal, left,Matrix.of_apply,ite_eq_right (Finset.mem_erase.mp hl).1,
      ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,ite_eq_right hne.symm,
      zero_mul]
  by_cases h : i = u
  · rw [Finset.sum_eq_zero (fun l hl => hz l hl (by rw [h]; exact (Finset.mem_erase.mp
      (Finset.mem_erase.mp hl).2).1))]
    subst i
    by_cases hj' : j.val % 2 = 0 <;>
      simp [Matrix.mul_diagonal,left,right,pattern,huv.symm,huv,hu',hj',
        show j.val ≠ u.val+1 by omega]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi.ne,
    Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩⟩) hz]
  have hne : ¬(i = u ∨ i = v) := not_or.mpr ⟨h,hi.ne⟩
  by_cases he : i.val % 2 = 0
  · by_cases hj' : j.val % 2 = 0
    · simp [Matrix.mul_diagonal,left,right,huv.symm,h,hi.ne,he,hj',
        show j.val ≠ i.val+1 by omega]
    simp [Matrix.mul_diagonal,left,right,pattern,huv.symm,h,hi.ne,he,hj',mul_ite]
  simp [Matrix.mul_diagonal,left,right,pattern,huv.symm,h,hi.ne,he,mul_ite]

/-- For a paired diagonal and consecutive indices `u, v` with `u` even, if all prescribed linear
forms have nonzero values, the minors at cuts `k < v` give those values in odd size and one in
even size. -/
lemma linear_front (u v : Fin n) (hu : u.val + 1 = v.val) (hu' : u.val % 2 = 0)
    (a b d : Fin n → K) (hp : Paired d) (h : Fin n → K)
    (hh : ∀ i, h i = a i * d u + b i * d v) (hn : ∀ i, h i ≠ 0)
    (k : Fin n) (hk : k < v) :
    front k (left u v a b * diagonal d * right u v K) = if k.val % 2 = 0 then h k else 1 := by
  let A := left u v a b * diagonal d * right u v K
  have he : front k (A * diagonal (prev h)) = front k (diagonal (keep h) * pattern d) := by
    rw [front_eq, front_eq]
    apply congrArg Matrix.det
    ext i j
    rw [submatrix_apply, submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hi : i.val < v := lt_of_le_of_lt i.property hk
    have hj : j.val < v := lt_of_le_of_lt j.property hk
    unfold A
    rw [mixed_entry u v hu hu' a b d i.val j.val hi hj, ← hh]
    by_cases hij : j.val.val = i.val.val+1
    · rw [prev_succ h i.val j.val hij]
      rw [ite_eq_right (show ¬(i.val.val%2 = 0 ∧ j.val.val%2 = 0) by omega),mul_comm]
    by_cases he : j.val.val % 2 = 0
    · rw [prev_odd h _ he]
      by_cases hpar : i.val.val % 2 = 0 <;> simp [pattern,keep,he,hpar]
    by_cases hpar : i.val.val % 2 = 0
    · simp [pattern, keep, he, hij, hpar]
    have hne : i.val.val ≠ j.val.val + 1 := by omega
    simp [pattern, keep, he, hpar, hne]
  have hd (z : Fin n → K) (i j : Fin n) (hi : k < i) (hj : j ≤ k) : diagonal z i j = 0 :=
    Matrix.diagonal_apply_ne _ (ne_of_gt (hj.trans_lt hi))
  have hl : front k ((diagonal (keep h)) * pattern d) =
      front k (pattern d) * front k (diagonal (keep h)) := by
    rw [← front_transpose,transpose_mul,diagonal_transpose,front_mul (hd _),front_transpose]
  rw [front_mul (hd _),hl,pattern_front d hp,one_mul,telescoping] at he
  have hne : front k (diagonal (prev h)) ≠ 0 := by
    rw [scale_front_diag]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold prev; split
    · unfold keep; split
      · exact hn _
      · exact one_ne_zero
    · exact one_ne_zero
  exact mul_right_cancel₀ hne he

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Pairs
