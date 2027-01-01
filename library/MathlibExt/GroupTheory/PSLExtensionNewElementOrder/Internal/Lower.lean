/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Row

/-!
# Moving a unit of row degree

Over an infinite field of positive characteristic, take a nonzero function with specified row
degrees, polynomial on lines. If one row degree is strictly larger than another but below the
characteristic, a shear gives a linear coefficient that is not identically zero. It transfers one
unit from the larger degree to the smaller (`move`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

open Polynomial Matrix

variable {K : Type} [Field K] [Infinite K] {n p : ℕ} {i j : Fin n}
    {w : Fin n → ℕ} {f : Mat n K → K}

private lemma equal_away (P Q : K[X]) (h : ∀ t : K, t ≠ 0 → P.eval t = Q.eval t) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
  intro t ht; exact h _ ht.2

private lemma root_moves (hf : Graded w f) (h : w j < w i)
    (hinv : ∀ A t, f (transvection i j t * A) = f A) : False := by
  obtain ⟨A,hA⟩ := hf.exists_ne
  have hij : i ≠ j := by rintro rfl; exact h.false
  let Y (t : K) := A.updateRow j (A i + t • (A j - A i))
  obtain ⟨P,hdeg,hP⟩ := row_poly hf A j (A i) (A j - A i)
  have hy : Y 1 = A := by simp [Y,add_comm (A i)]
  have hp : P ≠ 0 := by
    intro hz
    have he : P.eval 1 = f (Y 1) := hP 1
    rw [hy,hz,eval_zero] at he
    exact hA he.symm
  let B := (A.updateRow i (A i - A j)).updateRow j (A i)
  let C' := (0 : Mat n K).updateRow j (A j - A i)
  obtain ⟨Q,hQ⟩ := hf.ray B C'
  have he : P = X ^ w i * Q := by
    apply equal_away
    intro t ht
    rw [eval_mul,eval_pow,eval_X,hQ,hP]
    let d (l : Fin n) := if i = l then t else 1
    have hd (l) : d l ≠ 0 := by unfold d; split <;> simp [ht]
    have hprod : (∏ l, d l ^ w l) = t ^ w i := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [d]
      intro l _ hl; simp [d,hl.symm]
    rw [← hprod, ← hf.scale d hd, ← hinv (Y t) (-1)]
    apply congrArg f
    ext l k
    rw [diagonal_mul]
    by_cases hl : l = i
    · subst l
      rw [transvection_mul_apply_same]
      simp [Y,d,B,C',hij]
      ring
    rw [transvection_mul_apply_of_ne _ _ _ _ hl]
    by_cases hl' : l = j
    · subst l; simp [Y,d,B,C',hij]
    simp [Y,d,B,C',hl,hl',Ne.symm hl]
  have hdiv := natDegree_le_of_dvd (show X ^ w i ∣ P from ⟨Q,he⟩) hp
  rw [natDegree_X_pow] at hdiv
  exact h.not_ge (hdiv.trans hdeg)

/-- Subtract one at `i` with truncation at zero, and add one at `j` only if `j ≠ i`. -/
def transfer (w : Fin n → ℕ) (i j : Fin n) (l : Fin n) :=
  if l = i then w i - 1 else if l = j then w j + 1 else w l

omit [Infinite K] in
private lemma character_transfer (h : w j < w i) (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    (∏ l, d l ^ transfer w i j l) = (∏ l, d l ^ w l) * (d j / d i) := by
  have hij : i ≠ j := by rintro rfl; exact h.false
  have hv (l) : d l ^ transfer w i j l = d l ^ w l * (if i=l then (d i)⁻¹ else 1) *
      (if j=l then d j else 1) := by
    by_cases hi : l=i
    · subst l
      simp only [transfer,ite_true,ite_eq_right hij.symm,mul_one]
      rw [← div_eq_mul_inv,eq_div_iff (hd i),← pow_succ,Nat.sub_add_cancel (by omega)]
    by_cases hj : l=j
    · subst l; simp [transfer,hij,hij.symm,pow_succ]
    simp [transfer,hi,hj,Ne.symm hi,Ne.symm hj]
  simp only [hv,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,ite_true]
  rw [div_eq_mul_inv,mul_assoc,mul_comm (d j)]

omit [Infinite K] in
private lemma coeff_scale (P : K[X]) (b : K) : (P.comp (C b * X)).coeff 1 = b * P.coeff 1 := by
  have h (Q : K[X]) : Q.coeff 1 = (derivative Q).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  rw [h,h P,derivative_comp,derivative_C_mul,derivative_X,mul_one,eval_mul,eval_C,
    eval_comp,eval_mul,eval_X,mul_zero]

private lemma interpolate_coeff (N : ℕ) : ∃ (s : Finset K) (c : K → K),
    ∀ P : K[X], P.natDegree ≤ N → P.coeff 1 = ∑ t ∈ s, c t * P.eval t := by
  classical
  obtain ⟨s,_,hs⟩ := Set.infinite_univ.exists_subset_card_eq (α := K) (N+1)
  refine ⟨s, fun t => (Lagrange.basis s id t).coeff 1,?_⟩
  intro P hp
  have hh : P.degree < ↑s.card := degree_le_natDegree.trans_lt
    (by exact_mod_cast (show P.natDegree < s.card by omega))
  have he := Lagrange.eq_interpolate (s := s) (v := id) (Set.injOn_id _) hh
  calc
    _ = (Lagrange.interpolate s id (fun i => P.eval (id i))).coeff 1 :=
      congrArg (fun p => p.coeff 1) he
    _ = _ := by
      rw [Lagrange.interpolate_apply,finsetSum_coeff]
      exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul,mul_comm]; rfl

omit [Infinite K] in
private lemma trivial_derivative [CharP K p] (P : K[X]) (hp : P.natDegree < p)
    (hz : derivative P = 0) : P = C (P.eval 0) := by
  ext n
  cases n with
  | zero => rw [coeff_C_zero,coeff_zero_eq_eval_zero]
  | succ n =>
    rw [coeff_C,ite_eq_right (Nat.succ_ne_zero _)]
    by_cases h : n+1 ≤ P.natDegree
    · have hh : P.coeff (n+1) * ((n:K)+1) = 0 := by rw [← coeff_derivative,hz,coeff_zero]
      have hn : ((n:K)+1) ≠ 0 := by
        rw [← Nat.cast_succ,ne_eq,CharP.cast_eq_zero_iff _ p]
        exact fun h' => (h.trans_lt hp).not_ge (Nat.le_of_dvd (Nat.succ_pos _) h')
      exact (mul_eq_zero.mp hh).resolve_right hn
    exact coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)

/-- Over an infinite field of positive characteristic, a nonzero graded function polynomial on lines
allows one unit to move from a larger row degree below the characteristic to a smaller one. -/
theorem move [CharP K p] (hf : Graded w f) (h : w j < w i) (hp : w i < p) :
    ∃ g : Mat n K → K, Graded (transfer w i j) g ∧
      ∀ A, ∃ P : K[X], P.natDegree ≤ w i ∧ (∀ t, P.eval t = f (transvection i j t * A)) ∧
        g A = P.coeff 1 := by
  classical
  choose P hD hP using fun A => shear_poly hf A i j
  let g (A : Mat n K) := (P A).coeff 1
  refine ⟨g,⟨?_,?_,?_⟩,fun A => ⟨P A,hD A,hP A,rfl⟩⟩
  · intro A B
    obtain ⟨s,c,hc⟩ := interpolate_coeff (K := K) (w i)
    choose Q hQ using fun t => hf.ray (transvection i j t * A) (transvection i j t * B)
    refine ⟨∑ t ∈ s, C (c t) * Q t,?_⟩
    intro t
    unfold g
    rw [hc _ (hD _),eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul,eval_C,hQ,hP,mul_add,mul_smul_comm]
  · by_contra! hz
    have hij : i ≠ j := by rintro rfl; exact h.false
    apply root_moves hf h
    intro A t
    have hder : derivative (P A) = 0 := by
      apply Polynomial.funext
      intro r
      have ht : taylor r (P A) = P (transvection i j r * A) := by
        apply Polynomial.funext
        intro u
        rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C,hP,hP,← mul_assoc,
          transvection_mul_transvection_same _ _ hij]
      rw [eval_zero,← taylor_coeff_one,ht]; exact hz _
    rw [← hP, trivial_derivative (P A) ((hD A).trans_lt hp) hder,eval_C,
      hP,transvection_zero,one_mul]
  intro d hd A
  let c := ∏ k, d k ^ w k
  let u := d j / d i
  have he : P (diagonal d * A) = C c * (P A).comp (C u * X) := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,hP,hP]
    have hm : transvection i j t * diagonal d = diagonal d * transvection i j (u*t) := by
      ext k l
      rw [mul_diagonal,diagonal_mul,transvection,transvection,Matrix.add_apply,Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply,Matrix.single_apply]
      by_cases hk : k=i ∧ l=j
      · obtain ⟨rfl,rfl⟩ := hk
        have hne : k ≠ l := by rintro rfl; exact h.false
        simp [hne,u,hd k, mul_div_cancel₀,← mul_assoc (d k)]
        field_simp
      simp only [show ¬(i=k ∧ j=l) from fun ⟨h₁,h₂⟩ => hk ⟨h₁.symm,h₂.symm⟩,
        ite_false,add_zero]
      split_ifs with hkl
      · subst k; simp
      simp
    rw [← mul_assoc,hm,mul_assoc,hf.scale d hd]
  unfold g
  rw [he,coeff_C_mul,coeff_scale,character_transfer h d hd,mul_assoc]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row
