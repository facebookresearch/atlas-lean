/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Residues
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Reciprocal mass of the box of factorizations

Each prime in a squarefree product can be assigned to any one coordinate. We also need
the cost of discarding products divisible by a square, and of discounting each remaining
product by a local factor at every prime. The square cutoff counts two occurrences of a prime;
the local discount counts one. Both estimates peel off a coordinate.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset

noncomputable section

/-- The positive integers at most `X` coprime to `W`. -/
@[expose] public def reduced (W : ℕ) (X : ℝ) := (Icc 1 ⌊X⌋₊).filter (Nat.Coprime W)

/-- The squarefree members of `reduced W X`. -/
@[expose] public def sift (W : ℕ) (X : ℝ) := (reduced W X).filter Squarefree

/-- Sum of reciprocals of positive integers at most `X` coprime to `W`. -/
@[expose] public def mass (W : ℕ) (X : ℝ) := ∑ n ∈ reduced W X, (1 : ℝ) / n

/-- Sum of `f` on products of `k` entries in `reduced W X`, weighted by the reciprocal
of the product. Each ordered tuple is counted separately. -/
@[expose] public def box (W : ℕ) (X : ℝ) (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin k => reduced W X), f (∏ i, x i) / (∏ i, x i : ℕ)

/-- Weight zero off squarefree numbers, and the product of `(1 - 6/p)²` over distinct
prime divisors otherwise. -/
@[expose] public def discount (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, (1 - (6 : ℝ) / p) ^ 2 else 0

variable {W v k n p : ℕ} {X : ℝ}

/-- Each member of `reduced W X` is positive, at most `X` and coprime to `W`, and conversely. -/
public theorem mem_reduced : n ∈ reduced W X ↔ 0 < n ∧ (n : ℝ) ≤ X ∧ W.Coprime n := by
  rw [reduced, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.1.1, (Nat.le_floor_iff' (Nat.ne_of_gt h.1.1)).mp h.1.2, h.2⟩,
    fun h => ⟨⟨h.1, Nat.le_floor h.2.1⟩, h.2.2⟩⟩

/-- A divisor of a member of `reduced W X` belongs to it as well. -/
public theorem reduced_dvd (hn : n ∈ reduced W X) (hd : p ∣ n) : p ∈ reduced W X := by
  obtain ⟨hn, hX, hc⟩ := mem_reduced.mp hn
  exact mem_reduced.mpr ⟨Nat.pos_of_dvd_of_pos hd hn,
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hX, hc.of_dvd_right hd⟩

/-- Inserting a coordinate into the box amounts to an inner reciprocal sum. -/
public theorem box_succ (W : ℕ) (X : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    box W X (k + 1) f = box W X k (fun g => ∑ a ∈ reduced W X, f (g * a) / a) := by
  let s := Fintype.piFinset (fun _ : Fin k => reduced W X)
  symm
  calc
    _ = ∑ y ∈ s ×ˢ reduced W X, f ((∏ i, y.1 i) * y.2) / y.2 / (∏ i, y.1 i : ℕ) := by
      rw [sum_product]
      simp only [box, s, sum_div]
    _ = _ := by
      unfold box
      refine sum_nbij' (fun y => Fin.cons y.2 y.1) (fun x => (Fin.tail x, x 0)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x, a⟩ h
        obtain ⟨hx, ha⟩ := mem_product.mp h
        rw [Fintype.mem_piFinset]
        intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using Fintype.mem_piFinset.mp hx j
      · intro x h
        have h' := Fintype.mem_piFinset.mp h
        exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => h' i.succ, h' 0⟩
      · rintro ⟨x, a⟩ _
        simp
      · intro x _
        exact Fin.cons_self_tail x
      · rintro ⟨x, a⟩ _
        simp only [Fin.prod_cons, mul_comm a, Nat.cast_mul]
        ring

/-- Comparison of box sums from comparison on positive products coprime to `W`. -/
public theorem box_le {f g : ℕ → ℝ} (h : ∀ n, 0 < n → W.Coprime n → f n ≤ g n) :
    box W X k f ≤ box W X k g := by
  apply sum_le_sum
  intro x hx
  have he := Fintype.mem_piFinset.mp hx
  exact div_le_div_of_nonneg_right (h _ (prod_pos fun i _ => (mem_reduced.mp (he i)).1)
    (Nat.coprime_prod_right_iff.mpr fun i _ => (mem_reduced.mp (he i)).2.2)) (Nat.cast_nonneg _)

/-- A constant on the box has weighted sum equal to the constant times `mass W X ^ k`. -/
public theorem box_const (W : ℕ) (X : ℝ) (k : ℕ) (c : ℝ) :
    box W X k (fun _ => c) = c * mass W X ^ k := by
  induction k generalizing c with
  | zero => simp [box]
  | succ k ih =>
    rw [box_succ, ih, pow_succ]
    have h : (∑ a ∈ reduced W X, c / a) = c * mass W X := by
      simp [mass, Finset.mul_sum, div_eq_mul_inv]
    rw [h]
    ring

/-- Grouping squarefree products at most `X` in the box by `Nat.card_finMulAntidiag_of_squarefree`
gives one independent choice of a coordinate for each prime divisor. -/
public theorem box_colors (W : ℕ) (X : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    box W X k (fun n => if n ∈ sift W X then f n else 0) =
      ∑ n ∈ sift W X, (k : ℝ) ^ n.primeFactors.card * f n / n := by
  let s := Fintype.piFinset (fun _ : Fin k => reduced W X)
  have h (m : ℕ) : (if m ∈ sift W X then f m else 0) =
      ∑ n ∈ sift W X, if m = n then f m else 0 := by simp
  unfold box
  simp_rw [h, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hr, hs⟩ := mem_filter.mp hn
  have he : s.filter (fun x => ∏ i, x i = n) = Nat.finMulAntidiag k n := by
    ext x
    rw [mem_filter, Nat.mem_finMulAntidiag]
    refine ⟨fun h => ⟨h.2, hs.ne_zero⟩, fun h => ⟨?_, h.1⟩⟩
    exact Fintype.mem_piFinset.mpr fun i => reduced_dvd hr
      (Nat.dvd_of_mem_finMulAntidiag (Nat.mem_finMulAntidiag.mpr h) i)
  simp only [ite_div, zero_div, ← sum_filter]
  rw [show Fintype.piFinset (fun _ : Fin k => reduced W X) = s from rfl, he]
  calc
    _ = ∑ _x ∈ Nat.finMulAntidiag k n, f n / n := by
      exact sum_congr rfl fun x hx => by rw [Nat.prod_eq_of_mem_finMulAntidiag hx]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_finMulAntidiag_of_squarefree hs,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Nat.cast_pow, mul_div_assoc]

private def mark (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem single (W : ℕ) (X : ℝ) {d : ℕ} (hd : 0 < d) :
    (∑ a ∈ reduced W X, mark d a / a) ≤ mass W X / d := by
  simp only [mark, ite_div, zero_div, ← sum_filter, mass, sum_div]
  refine sum_le_sum_of_injOn (fun a => a / d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hb).2))
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha, hh⟩ := mem_filter.mp ha
    exact reduced_dvd ha (Nat.div_dvd_of_dvd hh)
  · intro a ha
    rw [div_div, ← Nat.cast_mul, Nat.div_mul_cancel (mem_filter.mp ha).2]

private theorem split_square {a b : ℕ} (hp : p.Prime) :
    mark (p ^ 2) (a * b) ≤ mark (p ^ 2) a + mark p a * mark p b + mark (p ^ 2) b := by
  have h : p ^ 2 ∣ a * b → p ^ 2 ∣ a ∨ p ∣ a ∧ p ∣ b ∨ p ^ 2 ∣ b := by
    intro hd
    rw [sq] at hd ⊢
    rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p p) hd) with ha | hb
    · obtain ⟨u, rfl⟩ := ha
      rw [mul_assoc] at hd
      rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd) with hu | hb
      · exact Or.inl (Nat.mul_dvd_mul_left _ hu)
      · exact Or.inr (Or.inl ⟨dvd_mul_right .., hb⟩)
    · obtain ⟨u, rfl⟩ := hb
      rw [mul_left_comm a] at hd
      rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd) with ha | hu
      · exact Or.inr (Or.inl ⟨ha, dvd_mul_right ..⟩)
      · exact Or.inr (Or.inr (Nat.mul_dvd_mul_left _ hu))
  unfold mark
  split_ifs <;> first | norm_num; done | tauto

private theorem marked (W : ℕ) (X : ℝ) (hp : p.Prime) (k : ℕ) :
    box W X k (mark p) ≤ k * mass W X ^ k / p ∧
    box W X k (mark (p ^ 2)) ≤ (k : ℝ) * (k + 1) / 2 * mass W X ^ k / (p : ℝ) ^ 2 := by
  have hm : 0 ≤ mass W X := sum_nonneg fun _ _ => by positivity
  have hm' (d n : ℕ) : 0 ≤ mark d n := by unfold mark; split <;> norm_num
  have h1 := single W X hp.pos
  have h2 := single W X (pow_pos hp.pos 2)
  rw [Nat.cast_pow] at h2
  induction k with
  | zero =>
    have h : ¬p ^ 2 ∣ 1 := fun h => hp.not_dvd_one (dvd_trans (dvd_pow_self _ (by decide)) h)
    simp [box, mark, hp.not_dvd_one, h]
  | succ k ih =>
    constructor
    · rw [box_succ]
      calc
        _ ≤ box W X k (fun g => mass W X * mark p g + mass W X / p) := by
          apply box_le
          intro g _ _
          apply le_trans _ (add_le_add le_rfl h1)
          unfold mass
          rw [sum_mul, ← sum_add_distrib]
          apply sum_le_sum
          intro a _
          have he : mark p (g * a) ≤ mark p g + mark p a := by
            simp only [mark, hp.dvd_mul]
            split_ifs <;> first | norm_num; done | tauto
          apply (div_le_div_of_nonneg_right he (Nat.cast_nonneg a)).trans
          exact le_of_eq (by ring)
        _ = mass W X * box W X k (mark p) + box W X k (fun _ => mass W X / p) := by
          simp only [box, add_div, mul_div_assoc, sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
          rw [box_const]
          apply (add_le_add (mul_le_mul_of_nonneg_left ih.1 hm) le_rfl).trans
          push_cast
          exact le_of_eq (by ring)
    · rw [box_succ]
      calc
        _ ≤ box W X k (fun g => mass W X * mark (p ^ 2) g +
            mass W X / p * mark p g + mass W X / (p : ℝ) ^ 2) := by
          apply box_le
          intro g _ _
          apply le_trans _ (add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right h1 (hm' p g))) h2)
          unfold mass
          rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
          apply sum_le_sum
          intro a _
          apply (div_le_div_of_nonneg_right (split_square (a := g) (b := a) hp)
            (Nat.cast_nonneg a)).trans
          exact le_of_eq (by ring)
        _ = mass W X * box W X k (mark (p ^ 2)) + mass W X / p * box W X k (mark p) +
            box W X k (fun _ => mass W X / (p : ℝ) ^ 2) := by
          simp only [box, add_div, mul_div_assoc, sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
          rw [box_const]
          apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih.2 hm)
            (mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ mass W X / p))) le_rfl).trans
          push_cast
          exact le_of_eq (by ring)

private theorem product_loss (t : Finset ℕ) (ht : ∀ p ∈ t, 6 ≤ p) :
    1 - ∑ p ∈ t, (12 : ℝ) / p ≤ ∏ p ∈ t, (1 - (6 : ℝ) / p) ^ 2 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have hc : (6 : ℝ) ≤ p := by exact_mod_cast ht p (mem_insert_self _ _)
    have hk : 0 ≤ (6 : ℝ) / p := by positivity
    have hl : (6 : ℝ) / p ≤ 1 := (div_le_one (by linarith : 0 < (p : ℝ))).mpr hc
    have hs : 0 ≤ ∑ q ∈ t, (12 : ℝ) / q := sum_nonneg fun _ _ => by positivity
    have hf : (1 - (6 : ℝ) / p) ^ 2 ≤ 1 := by nlinarith
    have he : (12 : ℝ) / p = 2 * (6 / (p : ℝ)) := by ring
    rw [sum_insert hp, prod_insert hp, he]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih fun q hq => ht q (mem_insert_of_mem hq))
      (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right hf hs, sq_nonneg ((6 : ℝ) / p)]

private theorem charge (H : Presieve W v) (hn : 0 < n) (hc : W.Coprime n) (P : Finset ℕ)
    (hP : n.primeFactors ⊆ P) :
    1 - discount n ≤ ∑ p ∈ P, (mark (p ^ 2) n + 12 / (p : ℝ) * mark p n) := by
  have hm (d) : 0 ≤ mark d n := by unfold mark; split <;> norm_num
  rw [sum_add_distrib]
  unfold discount
  split_ifs with hs
  · apply le_add_of_nonneg_of_le (sum_nonneg fun p _ => hm _)
    have ht (p) (h : p ∈ n.primeFactors) : 6 ≤ p := by
      have hb := H.large (Nat.prime_of_mem_primeFactors h)
        (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors h))
      omega
    apply (sub_le_comm.mp (product_loss _ ht)).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hP
      (fun p _ _ => mul_nonneg (by positivity : 0 ≤ (12 : ℝ) / p) (hm p)))
    apply sum_le_sum
    intro p h
    simp [mark, Nat.dvd_of_mem_primeFactors h]
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    have h : p ∈ P := hP (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_mul_right p p) hd, hn.ne'⟩)
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun q _ => mul_nonneg (by positivity) (hm _))
    apply le_trans _ (single_le_sum (f := fun q => mark (q ^ 2) n) (fun _ _ => hm _) h)
    simp [mark, sq, hd]

private theorem tail (P : Finset ℕ) {B : ℕ} (hb : 0 < B) (hP : ∀ p ∈ P, B < p) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  let M := max B (P.sup id)
  have hsub : P ⊆ Ioc B M := fun p hp => mem_Ioc.mpr
    ⟨hP p hp, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
  simp only [one_div]
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((sum_Ioc_inv_sq_le_sub hb.ne' (le_max_left B (P.sup id))).trans
      (sub_le_self _ (by positivity)))

private theorem finite_primes (W : ℕ) (X : ℝ) (k : ℕ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ W.Coprime p) ∧
      ∀ x ∈ Fintype.piFinset (fun _ : Fin k => reduced W X), (∏ i, x i).primeFactors ⊆ P := by
  let s := Fintype.piFinset (fun _ : Fin k => reduced W X)
  refine ⟨s.biUnion (fun x => (∏ i, x i).primeFactors), ?_,
    fun x hx _ h => mem_biUnion.mpr ⟨x, hx, h⟩⟩
  intro p h
  obtain ⟨x, hx, hp⟩ := mem_biUnion.mp h
  have hc : W.Coprime (∏ i, x i) := Nat.coprime_prod_right_iff.mpr fun i _ =>
    (mem_reduced.mp (Fintype.mem_piFinset.mp hx i)).2.2
  exact ⟨Nat.prime_of_mem_primeFactors hp, hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)⟩

/-- With a presieve, the reciprocal mass lost from the seven-coordinate box by discarding
nonsquarefree products and applying the discount is at most `112 / 10^10` of its mass. -/
public theorem box_loss (H : Presieve W v) (X : ℝ) :
    box W X 7 (fun n => 1 - discount n) ≤ 112 / 10 ^ 10 * mass W X ^ 7 := by
  obtain ⟨P, hp, hs⟩ := finite_primes W X 7
  have hm : 0 ≤ mass W X := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ p ∈ P, (box W X 7 (mark (p ^ 2)) + 12 / (p : ℝ) * box W X 7 (mark p)) := by
      unfold box
      simp_rw [Finset.mul_sum, ← sum_add_distrib]
      rw [sum_comm (s := P)]
      apply sum_le_sum
      intro x hx
      have he := Fintype.mem_piFinset.mp hx
      have hpos := prod_pos (s := univ) (f := x) fun i _ => (mem_reduced.mp (he i)).1
      have hc : W.Coprime (∏ i, x i) := Nat.coprime_prod_right_iff.mpr
        fun i _ => (mem_reduced.mp (he i)).2.2
      apply (div_le_div_of_nonneg_right (charge H hpos hc P (hs x hx))
        (Nat.cast_nonneg _)).trans
      rw [sum_div]
      apply sum_le_sum
      intro p _
      exact le_of_eq (by ring)
    _ ≤ ∑ p ∈ P, 112 * mass W X ^ 7 * (1 / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p h
      obtain ⟨h1, h2⟩ := marked W X (hp p h).1 7
      apply (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 12 / (p : ℝ)))).trans
      norm_num
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (tail P (by decide : 0 < 10 ^ 10)
        (fun p h => H.large (hp p h).1 (hp p h).2)) (by positivity : 0 ≤ 112 * mass W X ^ 7)).trans
      push_cast
      exact le_of_eq (by ring)

end

end MetaMathlibExt.SmoothPrimePairsEH
