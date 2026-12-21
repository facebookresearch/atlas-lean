/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import MathlibExt.Combinatorics.Words.LyndonWord
public import MathlibExt.Data.List.AdjacentInversion
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Inversions of words of prescribed content

Delete the least letter. For a fixed remaining word, inserting the deleted copies has a
Gaussian-binomial weight, independent of the order of those remaining letters.
-/

@[expose] public section

namespace MathlibExt

open Finset MetaMathlibExt Polynomial

/-- **Gaussian multinomial coefficient.** For multiplicities $a_1,\ldots,a_m$ and a parameter
$q$ in a commutative semiring, the $q$-multinomial is the product of the Gaussian coefficients
$\binom{a_j+\cdots+a_m}{a_j}_q$ over $1\le j\le m$; the empty product is $1$.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[§1.7, equation (1.66), p. 62](https://math.mit.edu/~rstan/ec/ec1.pdf#page=62). -/
def gaussMultinomial {R : Type*} [CommSemiring R] (q : R) : {m : ℕ} → (Fin m → ℕ) → R
  | 0, _ => 1
  | _ + 1, a => gaussBinom q (∑ j, a j) (a 0) * gaussMultinomial q (a ∘ Fin.succ)

variable {r : ℕ}

private def strip (w : List (Fin (r + 1))) : List (Fin r) :=
  w.filterMap (Fin.cases none some)

@[simp] private lemma strip_zero (w : List (Fin (r + 1))) : strip (0 :: w) = strip w := by
  rfl

@[simp] private lemma strip_succ (h : Fin r) (w : List (Fin (r + 1))) :
    strip (h.succ :: w) = h :: strip w := by simp [strip]

private lemma count_strip (i : Fin r) (w : List (Fin (r + 1))) :
    (strip w).count i = w.count i.succ := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h using Fin.cases <;> simp [List.count_cons, ih, Ne.symm (Fin.succ_ne_zero i)]

private lemma less_succ (h : Fin r) (w : List (Fin (r + 1))) :
    w.countP (fun i => decide (i < h.succ)) =
      w.count 0 + (strip w).countP (fun i => decide (i < h)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b using Fin.cases <;> simp [List.countP_cons, ih] <;> omega

-- All ways to insert z zeros into a fixed word, raising its original letters by one.
private def insertZeros : ℕ → List (Fin r) → Finset (List (Fin (r + 1)))
  | 0, [] => {[]}
  | z + 1, [] => (insertZeros z []).image (List.cons 0)
  | 0, h :: t => (insertZeros 0 t).image (List.cons h.succ)
  | z + 1, h :: t => (insertZeros z (h :: t)).image (List.cons 0) ∪
      (insertZeros (z + 1) t).image (List.cons h.succ)

private lemma mem_insertZeros (z : ℕ) (t : List (Fin r)) (w : List (Fin (r + 1))) :
    w ∈ insertZeros z t ↔ w.count 0 = z ∧ strip w = t := by
  induction w generalizing z t with
  | nil => cases z <;> cases t <;> simp [insertZeros, strip, mem_image]
  | cons j w ih =>
    cases j using Fin.cases <;> cases z <;> cases t <;>
      simp [insertZeros, mem_image, ih, and_comm, and_left_comm] <;> grind [Fin.succ_ne_zero]

private lemma inversion_sum_insertZeros {R : Type*} [CommSemiring R] (q : R) (z : ℕ)
    (t : List (Fin r)) :
    ∑ w ∈ insertZeros z t, q ^ w.inversionCount =
      gaussBinom q (z + t.length) z * q ^ t.inversionCount := by
  have zer (w : List (Fin (r + 1))) : (0 :: w).inversionCount = w.inversionCount := by
    simp [List.inversionCount]
  have pos (j : Fin r) (z : ℕ) (t : List (Fin r)) {w : List (Fin (r + 1))}
      (hw : w ∈ insertZeros z t) :
      (j.succ :: w).inversionCount = z + t.countP (fun b => decide (b < j)) + w.inversionCount := by
    obtain ⟨hz, ht⟩ := (mem_insertZeros _ _ _).mp hw
    simp only [List.inversionCount, less_succ, hz, ht]
  have prepend (j : Fin r) (z : ℕ) (t : List (Fin r)) :
      ∑ w ∈ (insertZeros z t).image (List.cons j.succ), q ^ w.inversionCount =
        q ^ (z + t.countP (fun b => decide (b < j))) *
          ∑ w ∈ insertZeros z t, q ^ w.inversionCount := by
    rw [sum_image List.cons_injective.injOn, mul_sum]
    exact sum_congr rfl fun w hw => by rw [pos j z t hw, pow_add]
  induction z generalizing t with
  | zero =>
    induction t with
    | nil => simp [insertZeros, List.inversionCount]
    | cons h t ih => simp [insertZeros, prepend, ih, List.inversionCount, pow_add]
  | succ z ih =>
    induction t with
    | nil =>
      rw [insertZeros, sum_image List.cons_injective.injOn]
      simp only [zer, ih]; simp
    | cons h t jt =>
      have hd : Disjoint ((insertZeros z (h :: t)).image (List.cons 0))
          ((insertZeros (z + 1) t).image (List.cons h.succ)) := by
        rw [disjoint_left]; rintro _ ha hb
        obtain ⟨a, -, rfl⟩ := mem_image.mp ha
        simp [mem_image] at hb
      rw [insertZeros, sum_union hd, sum_image List.cons_injective.injOn, prepend]
      simp_rw [zer]
      rw [ih, jt]
      simp only [List.length_cons, List.inversionCount]
      rw [show z + 1 + (t.length + 1) = (z + (t.length + 1)) + 1 by omega, gaussBinom_succ_succ,
        show z + 1 + t.length = z + (t.length + 1) by omega, pow_add, pow_add]
      ring

private def splitWord (a : Fin (r + 1) → ℕ) : WordsOfContent a ≃
    Σ t : WordsOfContent (a ∘ Fin.succ), ↥(insertZeros (a 0) t.val) where
  toFun w := ⟨⟨strip w.val, funext fun j =>
    (count_strip j w.val).trans (congrFun w.property j.succ)⟩,
    ⟨w.val, (mem_insertZeros _ _ _).mpr ⟨congrFun w.property 0, rfl⟩⟩⟩
  invFun v := ⟨v.2.val, by
    obtain ⟨hz, ht⟩ := (mem_insertZeros _ _ _).mp v.2.property
    funext i
    cases i using Fin.cases with
    | zero => exact hz
    | succ j =>
      change v.2.val.count j.succ = a j.succ
      rw [← count_strip, ht]
      exact congrFun v.1.property j⟩
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨⟨t, ht⟩, ⟨v, hv⟩⟩
    obtain ⟨_, rfl⟩ := (mem_insertZeros _ _ _).mp hv
    rfl

/-- **Inversion enumerator of words of fixed content.** If letter $i$ occurs $a_i$ times, then
$\sum_w q^{\operatorname{inv}(w)}=\binom{\sum_i a_i}{a_1,\ldots,a_m}_q$, summed over distinct
words of this content on an ordered alphabet of $m$ letters. An inversion is a pair of positions
whose earlier letter is strictly larger. The identity holds for $q$ in a commutative semiring.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Proposition 1.7.1, equation (1.68), p. 63](https://math.mit.edu/~rstan/ec/ec1.pdf#page=63),
stated as a polynomial identity. -/
theorem sum_pow_inversionCount_wordsOfContent {R : Type*} [CommSemiring R] (q : R)
    {r : ℕ} (a : Fin r → ℕ) :
    ∑ w : WordsOfContent a, q ^ w.val.inversionCount = gaussMultinomial q a := by
  classical
  induction r with
  | zero =>
    let w : WordsOfContent a := ⟨[], funext (fun i => i.elim0)⟩
    have : Subsingleton (WordsOfContent a) := ⟨fun u v => Subtype.ext <| by
      have h (t : WordsOfContent a) : t.val = [] :=
        List.length_eq_zero_iff.mp (by rw [← sum_wittWordContent]; exact Fin.sum_univ_zero _)
      rw [h u, h v]⟩
    rw [Fintype.sum_subsingleton _ w]
    simp [w, List.inversionCount, gaussMultinomial]
  | succ r ih =>
    rw [← (splitWord a).symm.sum_comp (fun w => q ^ w.val.inversionCount), Fintype.sum_sigma]
    change (∑ t : WordsOfContent (a ∘ Fin.succ), ∑ v : ↥(insertZeros (a 0) t.val),
      q ^ v.val.inversionCount) = _
    have len (t : WordsOfContent (a ∘ Fin.succ)) : t.val.length = ∑ i : Fin r, a i.succ := by
      rw [← sum_wittWordContent, t.property]; rfl
    calc
      _ = ∑ t : WordsOfContent (a ∘ Fin.succ),
          gaussBinom q (∑ j, a j) (a 0) * q ^ t.val.inversionCount := by
        apply sum_congr rfl
        intro t _
        rw [sum_coe_sort _ (fun w : List (Fin (r + 1)) => q ^ w.inversionCount),
          inversion_sum_insertZeros, len, Fin.sum_univ_succ a]
      _ = _ := by rw [← mul_sum, ih]; rfl

private lemma map_gauss {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (gaussBinom q n k) = gaussBinom (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [gaussBinom_succ_succ, ih]

-- Cancel the two finite Pochhammer factors for an indeterminate, not at the given value of q.
private lemma gauss_complement {R : Type*} [CommSemiring R] (q : R) (a b : ℕ) :
    gaussBinom q (a + b) a = gaussBinom q (a + b) b := by
  have hz : gaussBinom (X : ℤ[X]) (a + b) a = gaussBinom X (a + b) b := by
    have hn (m : ℕ) : qPochFin (X : ℤ[X]) m ≠ 0 := by
      intro he
      have := congrArg (eval (0 : ℤ)) he
      simp [qPochFin, eval_prod] at this
    apply mul_right_cancel₀ (mul_ne_zero (hn a) (hn b))
    have ha := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℤ[X]) (a + b) a (by omega)
    have hb := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℤ[X]) (a + b) b (by omega)
    rw [Nat.add_sub_cancel_left] at ha
    rw [Nat.add_sub_cancel] at hb
    simpa only [mul_assoc, mul_comm (qPochFin (X : ℤ[X]) b) (qPochFin X a)] using ha.trans hb.symm
  have hn : gaussBinom (X : ℕ[X]) (a + b) a = gaussBinom X (a + b) b := by
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Int.ofNat_injective
    change mapRingHom _ _ = mapRingHom _ _
    simpa only [map_gauss, coe_mapRingHom, map_X] using hz
  let f := eval₂RingHom (Nat.castRingHom R) q
  have hf : f X = q := eval₂_X ..
  simpa only [map_gauss, hf] using congrArg f hn

/-- **Binary words counted by inversions.** For $a,b\ge 0$ and $q$ in a commutative semiring,
the sum of $q^{\operatorname{inv}(w)}$ over words with $a$ zeros and $b$ ones is the Gaussian
coefficient $\binom{a+b}{b}_q$. Each inversion is a one followed at a later position by a zero.

Source: Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[Proposition 1.7.1, equation (1.68), p. 63](https://math.mit.edu/~rstan/ec/ec1.pdf#page=63),
specialized to two letters. -/
theorem sum_pow_inversionCount_binary {R : Type*} [CommSemiring R] (q : R) (a b : ℕ) :
    ∑ w : WordsOfContent ![a, b], q ^ w.val.inversionCount = gaussBinom q (a + b) b := by
  rw [sum_pow_inversionCount_wordsOfContent, ← gauss_complement q a b]
  simp [gaussMultinomial, Fin.sum_univ_two]

end MathlibExt
