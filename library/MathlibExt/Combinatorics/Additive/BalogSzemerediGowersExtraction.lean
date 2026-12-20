/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers extraction in commutative groups

A nonempty finite subset `A` of a commutative group whose multiplicative energy is at least
`2 d |A|³` contains a subset of at least `d |A| / 2` elements whose quotient set has at most
`1024 |A| / d⁹` elements. The proof counts popular products, keeps a neighborhood in which few
pairs have an unpopular quotient, and bounds the quotient set of that neighborhood by counting
representations as quotients of popular products. It is written multiplicatively, and
`to_additive` gives the version for additive energy and difference sets.

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §3.5, Theorem 3.13(ii), and
  Appendix A.
-/

open Finset
open scoped Pointwise

namespace MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction

@[to_additive neighbors_add]
private def neighbors (H : Type*) [CommGroup H] [DecidableEq H] (A S : Finset H) (x : H) :=
  A.filter (fun y => x * y ∈ S)

-- Split the energy at multiplicity d|A|. The unpopular products contribute at most d|A|³.
@[to_additive popular_products_add]
private lemma popular_products (H : Type*) [CommGroup H] [DecidableEq H] (A : Finset H)
    (d : ℝ) (hd : 0 < d) (hA : 0 < (A.card : ℝ))
    (hE : 2 * d * (A.card : ℝ) ^ 3 ≤ A.mulEnergy A) :
    ∃ S : Finset H, d * S.card ≤ A.card ∧
      d * (A.card : ℝ) ^ 2 ≤ ∑ x ∈ A, ((neighbors H A S x).card : ℝ) := by
  classical
  let P := A ×ˢ A
  let f : H × H → H := fun p => p.1 * p.2
  let r : H → ℝ := fun s => ((P.filter (fun p => f p = s)).card : ℝ)
  let S := (A * A).filter (fun s => d * A.card ≤ r s)
  have hr (s : H) : r s ≤ A.card := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq (rfl : a = a')
      have hp' : a * b = s := (mem_filter.mp hp).2
      have hq' : a * b' = s := (mem_filter.mp hq).2
      simp [mul_left_cancel (hp'.trans hq'.symm)]
  have htotal : ∑ s ∈ A * A, r s = (A.card : ℝ) ^ 2 := by
    have hsumAA : ∑ s ∈ A * A, r s = ((P.filter (fun p => f p ∈ A * A)).card : ℝ) := by
      dsimp [r]
      exact_mod_cast sum_card_fiberwise_eq_card_filter P (A * A) f
    rw [hsumAA, filter_eq_self.mpr]
    · simp [P, sq]
    · intro p hp
      exact mul_mem_mul (mem_product.mp hp).1 (mem_product.mp hp).2
  have hpop : (d * (A.card : ℝ)) * (S.card : ℝ) ≤ (P.card : ℝ) := by
    calc
      (d * A.card) * S.card = ∑ _ ∈ S, (d * (A.card : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, r v := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ = ((P.filter (fun p => f p ∈ S)).card : ℝ) := by
        dsimp [r]
        exact_mod_cast sum_card_fiberwise_eq_card_filter P S f
      _ ≤ (P.card : ℝ) := by exact_mod_cast card_filter_le P _
  simp only [P, card_product, Nat.cast_mul] at hpop
  refine ⟨S, (le_of_mul_le_mul_right (a := (A.card : ℝ)) ?_ hA), ?_⟩
  · linarith only [hpop]
  have hsq : (A.mulEnergy A : ℝ) = ∑ s ∈ A * A, r s ^ 2 := by
    dsimp [r, P, f]
    exact_mod_cast mulEnergy_eq_sum_sq' A A
  have hpoint (s : H) (hs : s ∈ A * A) :
      r s ^ 2 ≤ d * A.card * r s + (if s ∈ S then r s else 0) * A.card := by
    have hnon : 0 ≤ r s := Nat.cast_nonneg _
    by_cases h : s ∈ S
    · simp only [h, ↓reduceIte]
      nlinarith [mul_nonneg (mul_nonneg hd.le hA.le) hnon, mul_le_mul_of_nonneg_left (hr s) hnon]
    · have hlt : r s < d * A.card := lt_of_not_ge fun H => h (mem_filter.mpr ⟨hs, H⟩)
      simp only [h, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_right hlt.le hnon]
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← sum_filter, htotal] at hsum
  have hfilter : (A * A).filter (fun s => s ∈ S) = S :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  have hsumS : ∑ s ∈ S, r s = ((P.filter (fun p => f p ∈ S)).card : ℝ) := by
    dsimp [r]
    exact_mod_cast sum_card_fiberwise_eq_card_filter P S f
  rw [hfilter, hsumS] at hsum
  have hedges : (P.filter (fun p => f p ∈ S)).card = ∑ x ∈ A, (neighbors H A S x).card := by
    simp only [P, f, neighbors, card_eq_sum_ones, sum_filter, sum_product]
  rw [hedges, Nat.cast_sum] at hsum
  rw [hsq] at hE
  apply le_of_mul_le_mul_right (a := (A.card : ℝ)) _ hA
  linarith only [hE, hsum]

@[to_additive quotReps_add]
private def quotReps (H : Type*) [CommGroup H] [DecidableEq H] (S : Finset H) (w : H) : ℝ :=
  (((S ×ˢ S).filter (fun p => p.1 / p.2 = w)).card : ℝ)

@[to_additive badCount_add]
private def badCount (H : Type*) [CommGroup H] [DecidableEq H] (B D : Finset H) (y : H) : ℝ :=
  ((B.filter (fun z => y / z ∉ D)).card : ℝ)

@[to_additive card_common_le_quotReps_add]
private lemma card_common_le_quotReps (H : Type*) [CommGroup H] [DecidableEq H]
    (S X : Finset H) (g h : H → H) (hg : Function.Injective g)
    (w : H) (hw : ∀ x, g x / h x = w) :
    ((X.filter (fun x => g x ∈ S ∧ h x ∈ S)).card : ℝ) ≤ quotReps H S w := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x => (g x, h x)) ?_ ?_)
  · exact fun x hx => mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hx).2, hw x⟩
  · exact fun x _ x' _ he => hg (congrArg Prod.fst he)

-- A pair with an unpopular quotient has few common neighbors. Sum first over such pairs.
@[to_additive bad_triples_add]
private lemma bad_triples (H : Type*) [CommGroup H] [DecidableEq H]
    (A S D : Finset H) (t : ℝ) (ht : 0 ≤ t)
    (hD : ∀ y ∈ A, ∀ z ∈ A, y / z ∉ D → quotReps H S (y / z) ≤ t) :
    ∑ x ∈ A, ∑ y ∈ neighbors H A S x, badCount H (neighbors H A S x) D y ≤ t * A.card ^ 2 := by
  classical
  let triple (x y z : H) : ℝ := if x * y ∈ S ∧ x * z ∈ S ∧ y / z ∉ D then 1 else 0
  have hpair (y z : H) (hy : y ∈ A) (hz : z ∈ A) : ∑ x ∈ A, triple x y z ≤ t := by
    by_cases hd : y / z ∈ D
    · simpa [triple, hd] using ht
    · apply le_trans _ (hD y hy z hz hd)
      simp only [triple, hd, not_false_eq_true, and_true, ← Finset.natCast_card_filter]
      exact card_common_le_quotReps H S A (· * y) (· * z) (mul_left_injective y) (y / z) (by simp)
  have hcenter (x : H) :
      ∑ y ∈ neighbors H A S x, badCount H (neighbors H A S x) D y =
        ∑ y ∈ A, ∑ z ∈ A, triple x y z := by
    simp only [neighbors, badCount, Finset.natCast_card_filter, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : x * y ∈ S
    · simp only [h, ↓reduceIte, triple, ite_and]
    · simp [triple, h]
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, triple x y z := sum_congr rfl (fun x _ => hcenter x)
    _ = ∑ y ∈ A, ∑ z ∈ A, ∑ x ∈ A, triple x y z := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ y ∈ A, ∑ _z ∈ A, t := sum_le_sum fun y hy => sum_le_sum fun z hz => hpair y z hy hz
    _ = _ := by simp; ring

-- Delete vertices having too many bad partners in their neighborhood, then average over centers.
@[to_additive select_neighborhood_add]
private lemma select_neighborhood (H : Type*) [CommGroup H] [DecidableEq H]
    (A S D : Finset H) (d : ℝ) (hd : 0 < d)
    (hA : A.Nonempty) (he : d * (A.card : ℝ) ^ 2 ≤ ∑ x ∈ A, ((neighbors H A S x).card : ℝ))
    (hbad : ∑ x ∈ A, ∑ y ∈ neighbors H A S x, badCount H (neighbors H A S x) D y ≤
      (d ^ 2 * A.card / 16) * A.card ^ 2) :
    ∃ B ⊆ A, ∃ U ⊆ B, d * A.card / 2 ≤ U.card ∧
      ∀ y ∈ U, badCount H B D y ≤ d * A.card / 8 := by
  classical
  let k := d * A.card / 8
  let B := neighbors H A S
  let U (x : H) := (B x).filter (fun y => badCount H (B x) D y ≤ k)
  have hk : 0 < k := by dsimp [k]; positivity [hA.card_pos]
  have hclean (x : H) :
      k * (B x).card - ∑ y ∈ B x, badCount H (B x) D y ≤ k * (U x).card := by
    calc
      _ = ∑ y ∈ B x, (k - badCount H (B x) D y) := by simp [sum_sub_distrib, mul_comm]
      _ ≤ ∑ y ∈ B x, if badCount H (B x) D y ≤ k then k else 0 := by
        apply sum_le_sum
        intro y _
        split_ifs with h
        · exact sub_le_self _ (Nat.cast_nonneg _)
        · linarith
      _ = _ := by rw [← sum_filter]; simp [U, mul_comm]
  have hsum := sum_le_sum (s := A) fun x _ => hclean x
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have hsize : ∑ _x ∈ A, d * A.card / 2 ≤ ∑ x ∈ A, ((U x).card : ℝ) := by
    apply le_of_mul_le_mul_left (a := k) _ hk
    apply le_trans _ hsum
    have hw := mul_le_mul_of_nonneg_left he hk.le
    dsimp only [B, k] at *
    simp only [sum_const, nsmul_eq_mul]
    linarith only [hw, hbad]
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le hA hsize
  exact ⟨B x, filter_subset _ _, U x, filter_subset _ _, hx, fun _ h => (mem_filter.mp h).2⟩

-- Each quotient in U / U has many representations in D / D, one for each common good partner.
@[to_additive quotients_bound_add]
private lemma quotients_bound (H : Type*) [CommGroup H] [DecidableEq H]
    (B U D : Finset H) (k : ℝ) (hB : 4 * k ≤ B.card)
    (hU : ∀ u ∈ U, badCount H B D u ≤ k) :
    2 * k * (U / U).card ≤ (D.card : ℝ) ^ 2 := by
  classical
  have hrep (w : H) (hw : w ∈ U / U) : 2 * k ≤ quotReps H D w := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_div.mp hw
    let good := B.filter (fun z => u / z ∈ D ∧ v / z ∈ D)
    have hcover : (B.card : ℝ) ≤ badCount H B D u + badCount H B D v + good.card := by
      simp only [badCount, good, Finset.natCast_card_filter, ← sum_add_distrib]
      calc
        _ = ∑ _z ∈ B, (1 : ℝ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro z _
          by_cases hu' : u / z ∈ D <;> by_cases hv' : v / z ∈ D <;> simp [hu', hv']
    have hgood : 2 * k ≤ good.card := by linarith [hU u hu, hU v hv]
    exact hgood.trans (card_common_le_quotReps H D B (u / ·) (v / ·) div_right_injective (u / v)
      (by simp))
  have hpop : (2 * k) * ((U / U).card : ℝ) ≤ (((D ×ˢ D).card : ℕ) : ℝ) := by
    calc
      (2 * k) * (U / U).card = ∑ _ ∈ U / U, (2 * k) := by simp [mul_comm]
      _ ≤ ∑ v ∈ U / U, quotReps H D v := sum_le_sum hrep
      _ = ((((D ×ˢ D).filter (fun p => p.1 / p.2 ∈ U / U)).card : ℕ) : ℝ) := by
        dsimp [quotReps]
        exact_mod_cast sum_card_fiberwise_eq_card_filter (D ×ˢ D) (U / U) _
      _ ≤ (((D ×ˢ D).card : ℕ) : ℝ) := by exact_mod_cast card_filter_le _ _
  simpa [sq] using hpop

end MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction

namespace Finset

open MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction

/-- **Balog–Szemerédi–Gowers extraction.** Let $H$ be a commutative group, let $A$ be a nonempty
finite subset of $H$ and let $d > 0$ be a real number with $2 d |A|^3 \le E(A)$, where $E(A)$ is
the multiplicative energy of $A$ with itself. Then $d \le 1$, and some $U \subseteq A$ has
$|U| \ge d |A| / 2$ and $|U / U| \le 1024 |A| / d^9$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf),
Oxford C3.10 (2025), §3.5, Theorem 3.13(ii), p. 16, proved in Appendix A, pp. 47–49. The explicit
constants $d |A| / 2$ and $1024 |A| / d^9$, the bound for $U / U$ and $d \le 1$ are derived here.
-/
@[to_additive /-- **Balog–Szemerédi–Gowers extraction.** Let $G$ be an additive commutative
group, let $A$ be a nonempty finite subset of $G$ and let $d > 0$ be a real number with
$2 d |A|^3 \le E(A)$, where $E(A)$ is the additive energy of $A$ with itself. Then $d \le 1$, and
some $U \subseteq A$ has $|U| \ge d |A| / 2$ and $|U - U| \le 1024 |A| / d^9$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf),
Oxford C3.10 (2025), §3.5, Theorem 3.13(ii), p. 16, proved in Appendix A, pp. 47–49. The explicit
constants $d |A| / 2$ and $1024 |A| / d^9$, the bound for $U - U$ and $d \le 1$ are derived here.
-/]
public theorem exists_subset_card_div_le_of_le_mulEnergy {H : Type*} [CommGroup H]
    [DecidableEq H] {A : Finset H} {d : ℝ} (hd : 0 < d) (hA : A.Nonempty)
    (hE : 2 * d * (A.card : ℝ) ^ 3 ≤ A.mulEnergy A) :
    d ≤ 1 ∧ ∃ U ⊆ A, d * A.card / 2 ≤ U.card ∧
      ((U / U).card : ℝ) ≤ 1024 * A.card / d ^ 9 := by
  classical
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  obtain ⟨S, hS, he⟩ := popular_products H A d hd hm hE
  have hfull : ∑ x ∈ A, ((neighbors H A S x).card : ℝ) ≤ ∑ _x ∈ A, (A.card : ℝ) :=
    sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le ..)
  have hd1 : d ≤ 1 := by
    apply le_of_mul_le_mul_right (a := (A.card : ℝ) ^ 2) _ (sq_pos_of_pos hm)
    simpa [sq] using he.trans hfull
  let t := d ^ 2 * A.card / 16
  have ht : 0 < t := by dsimp [t]; positivity
  let D := (A / A).filter (fun v => t ≤ quotReps H S v)
  have hD : t * D.card ≤ (S.card : ℝ) ^ 2 := by
    have hpop : t * (D.card : ℝ) ≤ (((S ×ˢ S).card : ℕ) : ℝ) := by
      calc
        t * D.card = ∑ _ ∈ D, t := by simp [mul_comm]
        _ ≤ ∑ v ∈ D, quotReps H S v := sum_le_sum fun _ h => (mem_filter.mp h).2
        _ = ((((S ×ˢ S).filter (fun p => p.1 / p.2 ∈ D)).card : ℕ) : ℝ) := by
          dsimp [quotReps]
          exact_mod_cast sum_card_fiberwise_eq_card_filter (S ×ˢ S) D _
        _ ≤ (((S ×ˢ S).card : ℕ) : ℝ) := by exact_mod_cast card_filter_le _ _
    simpa [sq] using hpop
  have hbad := bad_triples H A S D t ht.le (by
    intro y hy z hz h
    exact le_of_not_ge fun hle => h (mem_filter.mpr ⟨div_mem_div hy hz, hle⟩))
  obtain ⟨B, hBA, U, hUB, hsize, hgood⟩ := select_neighborhood H A S D d hd hA he hbad
  refine ⟨hd1, U, hUB.trans hBA, hsize, ?_⟩
  have hB : 4 * (d * A.card / 8) ≤ B.card := by
    linarith only [hsize, (Nat.cast_le (α := ℝ)).mpr (card_le_card hUB)]
  have hdiff := quotients_bound H B U D (d * A.card / 8) hB hgood
  have hs : (S.card : ℝ) ≤ A.card / d := (le_div_iff₀ hd).mpr (by linarith only [hS])
  have hdc : (D.card : ℝ) ≤ 16 * A.card / d ^ 4 := by
    apply le_of_mul_le_mul_left (a := t) _ ht
    calc
      _ ≤ (S.card : ℝ) ^ 2 := hD
      _ ≤ (A.card / d : ℝ) ^ 2 := by gcongr
      _ = t * (16 * A.card / d ^ 4) := by dsimp [t]; field_simp
  apply le_of_mul_le_mul_left (a := 2 * (d * A.card / 8)) _ (by positivity)
  calc
    _ ≤ (D.card : ℝ) ^ 2 := hdiff
    _ ≤ (16 * A.card / d ^ 4 : ℝ) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

end Finset
