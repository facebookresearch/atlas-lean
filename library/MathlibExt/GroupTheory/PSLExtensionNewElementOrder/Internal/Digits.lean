/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Lower

/-!
# Balancing one digit

Over an infinite field of prime characteristic `p`, `balance` treats a vanishing family of
translated sums. The preceding and current factors are graded, and the remaining factor is
polynomial on lines. With preceding degrees below `p ^ m` and current degrees below `p`, the
factor at position `m` can be replaced by one with any prescribed balanced row degrees of the same
total, preserving the vanishing.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

open Polynomial Matrix Flags

variable {K : Type} [Field K] {n p m : ℕ} {w v : Fin n → ℕ} {f g : Mat n K → K}

/-- Translated matrix coefficient sums vanish over a family of matrices. -/
def Null (M : ℕ → Mat n K) (r : ℕ) (h : Mat n K → K) :=
  ∀ A B, ∑ i ∈ Finset.range r, h (A * M i * B) = 0

variable [Fact p.Prime] [CharP K p]

private lemma first (Q : K[X]) : (Q ^ p).coeff 1 = 0 := by
  have h := pow_dvd_pow_of_dvd (X_dvd_sub_C (p := Q)) p
  rw [sub_pow_char] at h
  have hh := X_pow_dvd_iff.mp h 1 (Fact.out : p.Prime).one_lt
  rw [← map_pow,coeff_sub,coeff_C,ite_eq_right (by decide : 1 ≠ 0),sub_zero] at hh
  exact hh

private lemma mixed_coeff (P Q : K[X]) :
    (P * Q ^ p).coeff 1 = P.coeff 1 * Q.eval 0 ^ p := by
  have h (U : K[X]) : U.coeff 1 = eval 0 (derivative U) := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]; simp
  have hz := first (p := p) Q
  rw [h] at hz
  rw [h,h P,derivative_mul,eval_add,eval_mul,eval_mul,hz,mul_zero,add_zero,eval_pow]

private lemma digit_coeff (P Q R : K[X]) (hP : P.natDegree < p ^ m) :
    (P * (Q * R ^ p) ^ p ^ m).coeff (p ^ m) =
      P.eval 0 * (Q.coeff 1 * R.eval 0 ^ p) ^ p ^ m := by
  let U := Q * R ^ p
  have hd : X ^ 2 ∣ U - (C (U.coeff 0) + X * C (U.coeff 1)) := by
    rw [X_pow_dvd_iff]; intro i hi
    interval_cases i <;> simp
  have h := pow_dvd_pow_of_dvd hd (p^m)
  rw [← pow_mul,sub_pow_char_pow,add_pow_char_pow _ _ p,mul_pow X (C (U.coeff 1))] at h
  have hv := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right h P) (p^m)
    (by have := pow_pos (Fact.out : p.Prime).pos m; omega)
  rw [mul_sub,coeff_sub,sub_eq_zero,mul_add,coeff_add,
    ← map_pow,coeff_mul_C,coeff_eq_zero_of_natDegree_lt hP,zero_mul,zero_add,← map_pow,
    ← mul_assoc,coeff_mul_C] at hv
  have heq : (P * X^(p^m)).coeff (p^m) = P.eval 0 := by
    simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_mul_X_pow P (p^m) 0
  rw [heq] at hv
  rw [← mixed_coeff]; exact hv

variable [Infinite K] {M : ℕ → Mat n K} {r : ℕ}

private lemma forward_step {i j : Fin n} {a : Fin n → ℕ} {H : Mat n K → K}
    (hf : Graded w f) (hw : ∀ k, w k < p ^ m) (hg : Graded a g)
    (hij : a j < a i) (ha : ∀ k, a k < p) (hH : Ray H)
    (hN : Null M r (fun B => f B * (g B * H B ^ p) ^ p ^ m)) :
    ∃ g' : Mat n K → K, Graded (transfer a i j) g' ∧
      Null M r (fun B => f B * (g' B * H B ^ p) ^ p ^ m) := by
  obtain ⟨g',hg',h'⟩ := move hg hij (ha i)
  refine ⟨g',hg',?_⟩
  intro A B
  let Z (t : ℕ) := A * M t * B
  choose P hP hP' using fun t => shear_poly hf (Z t) i j
  choose Q hQ hQ' hQ₁ using fun t => h' (Z t)
  have hR (t : ℕ) : ∃ R : K[X], ∀ c, R.eval c = H (transvection i j c * Z t) := by
    obtain ⟨R,hR⟩ := hH (Z t) (single i j 1 * Z t)
    refine ⟨R,fun c => (hR c).trans (congrArg H ?_)⟩
    rw [transvection,add_mul,one_mul,← smul_mul_assoc]
    congr 2
    ext u v; simp [Matrix.single_apply]
  choose R hR' using hR
  let V (l : ℕ) := P l * (Q l * R l ^ p) ^ p^m
  have hzero : ∑ l ∈ Finset.range r, V l = 0 := by
    apply Polynomial.funext
    intro c
    simp only [eval_finsetSum, V, eval_mul, eval_pow, hP',hQ',hR',eval_zero,Z,mul_assoc]
    simpa only [mul_assoc] using hN (transvection i j c * A) B
  have hco := congrArg (fun T : K[X] => T.coeff (p^m)) hzero
  change (∑ l ∈ Finset.range r, V l).coeff (p^m) = (0:K[X]).coeff (p^m) at hco
  rw [finsetSum_coeff,coeff_zero] at hco
  refine (Finset.sum_congr rfl ?_).trans hco
  intro l _
  unfold V
  rw [digit_coeff _ _ _ ((hP l).trans_lt (hw i)), hP', hR', transvection_zero, one_mul, ← hQ₁]

private lemma transfer_sum (a : Fin n → ℕ) {i j : Fin n} (hij : a j < a i) :
    ∑ k, transfer a i j k = ∑ k, a k := by
  have hne : i ≠ j := by rintro rfl; omega
  have he (l) : transfer a i j l + (if i=l then 1 else 0) = a l + (if j=l then 1 else 0) := by
    by_cases hl : l = i
    · subst l; simp [transfer,hne.symm]; omega
    by_cases hl' : l = j
    · subst l; simp [transfer,hne,hne.symm]
    simp [transfer,hl,hl',Ne.symm hl,Ne.symm hl']
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,add_left_inj] using h

private lemma transfer_cost {a b : Fin n → ℕ} {i j : Fin n} (hi : b i < a i) (hj : a j < b j) :
    (∑ k, (transfer a i j k - b k)) < ∑ k, (a k - b k) := by
  have hne : i ≠ j := by rintro rfl; omega
  apply Finset.sum_lt_sum
  · intro k _
    by_cases h : k = i
    · subst k; simp [transfer]; omega
    by_cases h' : k = j
    · subst k; simp [transfer,hne.symm]; omega
    simp [transfer,h,h']
  exact ⟨i,Finset.mem_univ _,by simp [transfer]; omega⟩

private lemma improve {a b : Fin n → ℕ} (h : (∑ k, a k) = (∑ k, b k)) (hne : a ≠ b) :
    ∃ i j, b i < a i ∧ a j < b j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hi with ht | ht
  · by_cases h' : ∃ j, b j < a j
    · obtain ⟨j,hj⟩ := h'; exact ⟨j,i,hj,ht⟩
    push Not at h'
    exact (h.not_lt (Finset.sum_lt_sum (fun j _ => h' j) ⟨i,Finset.mem_univ _,ht⟩)).elim
  by_cases h' : ∃ j, a j < b j
  · obtain ⟨j,hj⟩ := h'; exact ⟨i,j,ht,hj⟩
  push Not at h'
  exact (h.symm.not_lt (Finset.sum_lt_sum (fun j _ => h' j) ⟨i,Finset.mem_univ _,ht⟩)).elim

/-- Over an infinite field of prime characteristic `p`, a graded digit of degrees below `p` can be
balanced at fixed total while preserving vanishing if preceding graded degrees are below `p ^ m` and
the remaining factor is polynomial on lines. -/
theorem balance {a b : Fin n → ℕ} {H : Mat n K → K} (hf : Graded w f)
    (hw : ∀ k, w k < p ^ m) (hg : Graded a g) (ha : ∀ k, a k < p)
    (hsum : (∑ k, a k) = ∑ k, b k) (hb : ∀ i j, b i ≤ b j + 1) (hH : Ray H)
    (hN : Null M r (fun B => f B * (g B * H B ^ p) ^ p ^ m)) :
    ∃ g' : Mat n K → K, Graded b g' ∧ (∀ i, b i < p) ∧
      Null M r (fun B => f B * (g' B * H B ^ p) ^ p ^ m) := by
  induction he : (∑ i, (a i - b i)) using Nat.strong_induction_on generalizing a g with
  | ind l ih =>
    by_cases hx : a = b
    · subst a; exact ⟨g,hg,ha,hN⟩
    obtain ⟨i,j,hi,hj⟩ := improve hsum hx
    have hij : a j < a i := by have := hb j i; omega
    obtain ⟨g',hg',hN'⟩ := forward_step hf hw hg hij ha hH hN
    have hb' (k) : transfer a i j k < p := by
      have hi' := ha i; have hj' := ha j; have hk' := ha k
      unfold transfer; split_ifs <;> omega
    exact ih _ ((transfer_cost hi hj).trans_eq he) hg' hb' ((transfer_sum a hij).trans hsum) hN' rfl

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row
