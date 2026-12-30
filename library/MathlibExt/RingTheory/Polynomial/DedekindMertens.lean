/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.Algebra.Polynomial.EraseLead

/-!
# The Dedekind–Mertens content formula

We remove the leading term of each polynomial in turn. Their leading coefficients need not
have nonzero product: their product still occurs as a coefficient of the product polynomial.
-/

namespace Polynomial

open Ideal

variable {R : Type*} [instR : CommRing R]

private theorem contentIdeal_le_of_coeff_mem {p : R[X]} {I : Ideal R}
    (h : ∀ i, p.coeff i ∈ I) : p.contentIdeal ≤ I := by
  rw [contentIdeal_def, span_le]
  intro r hr
  obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hr
  exact h i

private theorem mul_contentIdeal_C_le (p : R[X]) (r : R) :
    p.contentIdeal * (C r).contentIdeal ≤ (p * C r).contentIdeal := by
  rw [contentIdeal_C, contentIdeal_def p, span_mul_span, span_le, Set.mul_subset_iff]
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp ha
  obtain rfl := Set.mem_singleton_iff.mp hb
  simpa only [SetLike.mem_coe, coeff_mul_C] using (p * C b).coeff_mem_contentIdeal i

private theorem contentIdeal_split (p : R[X]) :
    p.eraseLead.contentIdeal ⊔ span {p.leadingCoeff} = p.contentIdeal := by
  apply le_antisymm
  · refine sup_le (contentIdeal_le_of_coeff_mem fun i ↦ ?_) ?_
    · rw [eraseLead_coeff]
      split
      · exact zero_mem _
      · exact p.coeff_mem_contentIdeal i
    · exact (span_singleton_le_iff_mem _).mpr (p.coeff_mem_contentIdeal p.natDegree)
  · apply contentIdeal_le_of_coeff_mem
    intro i
    by_cases hi : i = p.natDegree
    · subst i
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton p.leadingCoeff))
    · rw [← eraseLead_coeff_of_ne i hi]
      exact Ideal.mem_sup_left (p.eraseLead.coeff_mem_contentIdeal i)

private theorem contentIdeal_eraseLead_mul_le (p q : R[X]) :
    (p.eraseLead * q).contentIdeal ≤
      (p * q).contentIdeal ⊔ span {p.leadingCoeff} * q.contentIdeal := by
  apply contentIdeal_le_of_coeff_mem
  intro i
  rw [← self_sub_monomial_natDegree_leadingCoeff, sub_mul, coeff_sub]
  apply sub_mem (Ideal.mem_sup_left ((p * q).coeff_mem_contentIdeal i))
  apply Ideal.mem_sup_right
  let t := monomial p.natDegree p.leadingCoeff
  have ht : t.contentIdeal = span {p.leadingCoeff} := contentIdeal_monomial _ _
  exact ht ▸ (t.contentIdeal_mul_le_mul_contentIdeal q) ((t * q).coeff_mem_contentIdeal i)

-- Separate the products containing a factor from the leading coefficient ideal.
private theorem pow_split_le (I J : Ideal R) (n : ℕ) :
    (I ⊔ J) ^ (n + 1) ≤ I ^ (n + 1) ⊔ (I ⊔ J) ^ n * J := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (I ⊔ J) ^ (n + 1 + 1) = (I ⊔ J) ^ (n + 1) * I ⊔ (I ⊔ J) ^ (n + 1) * J := by
        rw [pow_succ (I ⊔ J) (n + 1), Ideal.mul_sup]
      _ ≤ (I ^ (n + 1) ⊔ (I ⊔ J) ^ n * J) * I ⊔ (I ⊔ J) ^ (n + 1) * J :=
        sup_le_sup_right (Ideal.mul_mono ih le_rfl) _
      _ ≤ I ^ (n + 1 + 1) ⊔ (I ⊔ J) ^ (n + 1) * J := by
        rw [Ideal.sup_mul, ← pow_succ, sup_le_iff, sup_le_iff]
        refine ⟨⟨le_sup_left, le_trans ?_ le_sup_right⟩, le_sup_right⟩
        rw [mul_right_comm, pow_succ]
        exact Ideal.mul_mono (Ideal.mul_mono le_rfl le_sup_left) le_rfl

-- After removing the leading term of the second factor, its error carries the product
-- of the two leading coefficients, which already belongs to the product content.
private theorem leading_part_le {A B B' a b H : Ideal R} (k : ℕ) (ha : a ≤ A)
    (hB : B' ⊔ b = B) (hab : a * b ≤ H)
    (hshort : A ^ (k + 1) * B' ≤ A ^ k * (H ⊔ A * b)) :
    A ^ (k + 1) * (a * B) ≤ A ^ (k + 1) * H := by
  have htop : A ^ (k + 1) * (a * b) ≤ A ^ (k + 1) * H := Ideal.mul_mono le_rfl hab
  rw [← hB, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le ?_ htop
  calc
    A ^ (k + 1) * (a * B') = (A ^ (k + 1) * B') * a := by ac_rfl
    _ ≤ (A ^ k * (H ⊔ A * b)) * a := Ideal.mul_mono hshort le_rfl
    _ = (A ^ k * a) * H ⊔ A ^ (k + 1) * (a * b) := by
      rw [Ideal.mul_sup, Ideal.sup_mul, pow_succ]
      congr 1 <;> ac_rfl
    _ ≤ A ^ (k + 1) * H := by
      apply sup_le _ htop
      rw [pow_succ]
      exact Ideal.mul_mono (Ideal.mul_mono le_rfl ha) le_rfl

private theorem restore_leading_term {A A' a B H : Ideal R} (n : ℕ) (hA : A' ⊔ a = A)
    (hshort : A' ^ (n + 1) * B ≤ A' ^ n * (H ⊔ a * B))
    (hlead : A ^ n * (a * B) ≤ A ^ n * H) : A ^ (n + 1) * B ≤ A ^ n * H := by
  have hsplit := pow_split_le A' a n
  rw [hA] at hsplit
  calc
    A ^ (n + 1) * B ≤ (A' ^ (n + 1) ⊔ A ^ n * a) * B := Ideal.mul_mono hsplit le_rfl
    _ ≤ A ^ n * H := by
      rw [Ideal.sup_mul, mul_assoc, sup_le_iff]
      refine ⟨hshort.trans ?_, hlead⟩
      calc
        A' ^ n * (H ⊔ a * B) ≤ A ^ n * (H ⊔ a * B) :=
          Ideal.mul_mono (Ideal.pow_right_mono (le_sup_left.trans_eq hA) n) le_rfl
        _ ≤ A ^ n * H := by simpa only [Ideal.mul_sup, sup_le_iff, true_and, le_refl] using hlead

private theorem contentIdeal_pow_mul_le (f g : R[X]) (m : ℕ) (hg : g.natDegree ≤ m) :
    f.contentIdeal ^ (m + 1) * g.contentIdeal ≤ f.contentIdeal ^ m * (f * g).contentIdeal := by
  induction m generalizing f g with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hg]
    simpa using mul_contentIdeal_C_le f (g.coeff 0)
  | succ k ih =>
    have hdeg : g.eraseLead.natDegree ≤ k := g.eraseLead_natDegree_le.trans (by omega)
    induction f using (measure (fun p : R[X] ↦ p.support.card)).wf.induction with
    | h f inner =>
      by_cases hf : f = 0
      · simp [hf]
      apply restore_leading_term (k + 1) (contentIdeal_split f)
      · apply (inner f.eraseLead (eraseLead_support_card_lt hf)).trans
        exact Ideal.mul_mono le_rfl (contentIdeal_eraseLead_mul_le f g)
      · apply leading_part_le k (le_sup_right.trans_eq (contentIdeal_split f))
          (contentIdeal_split g)
        · rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem,
            ← coeff_mul_degree_add_degree]
          exact (f * g).coeff_mem_contentIdeal _
        · apply (ih f g.eraseLead hdeg).trans
          apply Ideal.mul_mono le_rfl
          simpa only [mul_comm] using contentIdeal_eraseLead_mul_le g f

/-- **The Dedekind–Mertens content formula.** Let $c(h)$ be the ideal generated by the
coefficients of a polynomial $h$ over a commutative ring. If $g$ has no terms of degree
above $m$, then $c(f)^m c(fg) = c(f)^{m+1} c(g)$. The bound need not be sharp.

Source: [A. Corso, W. V. Vasconcelos and R. H. Villarreal, *Generic Gaussian ideals*
(§1, equation (3), pp. 1–2, with the factors interchanged)][CorsoVasconcelosVillarreal1998];
[T. Coquand, *A direct proof of the Dedekind–Mertens Lemma*
(Theorem 0.1, p. 1) (not read; unverified)][Coquand2006DedekindMertens]. -/
public theorem contentIdeal_dedekindMertens (f g : R[X]) (m : ℕ) (hg : g.natDegree ≤ m) :
    f.contentIdeal ^ m * (f * g).contentIdeal = f.contentIdeal ^ (m + 1) * g.contentIdeal := by
  apply le_antisymm _ (contentIdeal_pow_mul_le f g m hg)
  rw [pow_succ, mul_assoc]
  exact Ideal.mul_mono le_rfl (f.contentIdeal_mul_le_mul_contentIdeal g)

end Polynomial
