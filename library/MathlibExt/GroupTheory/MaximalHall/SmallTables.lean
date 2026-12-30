/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import MathlibExt.GroupTheory.DicksonPGL2Wild
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Subgroups of prime index in two projective groups

In each special linear group we give two matrices and list the subgroup
they generate, starting at the identity. Each subsequent row is reached
from an earlier one, and both left products stay in the list. The prime index
is preserved in the projective quotient because the list has fewer elements
than the quotient.
-/

namespace MaximalHall
open Matrix

private theorem table_subgroup {G : Type*} [Group G] {n : ℕ} [NeZero n]
    (x : Fin n → G) (a b : G) (zero : x 0 = 1) (inj : Function.Injective x)
    (prev : ∀ i, i ≠ 0 → ∃ j, j < i ∧ (a * x j = x i ∨ b * x j = x i))
    (next : ∀ i, (∃ l, a * x i = x l) ∧ ∃ r, b * x i = x r) :
    ∃ H : Subgroup G, Nat.card H = n := by
  have closed (i k) : ∃ l, x i * x k = x l := by
    induction i using WellFoundedLT.induction generalizing k with
    | ind i ih =>
      by_cases e : i = 0
      · exact ⟨k, by rw [e, zero, one_mul]⟩
      obtain ⟨j, hj, h⟩ := prev i e
      obtain ⟨l, hl⟩ := ih j hj k
      rcases h with h | h
      · rw [← h, mul_assoc, hl]; exact (next l).1
      · rw [← h, mul_assoc, hl]; exact (next l).2
  have inv (i) : ∃ k, x k = (x i)⁻¹ := by
    choose f hf using closed i
    have hi : Function.Injective f := by
      intro u v e
      apply inj
      exact mul_left_cancel ((hf u).trans ((congrArg x e).trans (hf v).symm))
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective hi 0
    exact ⟨k, by rw [← mul_right_inj (x i), hf, hk, zero, mul_inv_cancel]⟩
  let H : Subgroup G :=
    { carrier := Set.range x
      one_mem' := ⟨0, zero⟩
      mul_mem' := by
        rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := closed i j
        exact ⟨k, hk.symm⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact inv i }
  let e : Fin n ≃ H := Equiv.ofInjective x inj
  exact ⟨H, (Nat.card_congr e.symm).trans (Nat.card_fin n)⟩

private abbrev Entry := ℕ × ℕ × ℕ × ℕ

-- The four entries are followed by the predecessor, generator (0 or 1),
-- and the two target row numbers. Row numbers start at zero.
private abbrev Row := Entry × ℕ × ℕ × ℕ × ℕ

private def product (p : ℕ) (r s : Entry) : Entry :=
  let (a, b, c, d) := r
  let (e, f, g, h) := s
  ((a * e + b * g) % p, (a * f + b * h) % p, (c * e + d * g) % p, (c * f + d * h) % p)

private abbrev valid (p : ℕ) (r : Entry) :=
  r.1 < p ∧ r.2.1 < p ∧ r.2.2.1 < p ∧ r.2.2.2 < p ∧
    (r.1 * r.2.2.2) % p = (r.2.1 * r.2.2.1 + 1) % p

private def entryAt (t : List Row) (i : ℕ) : Entry :=
  (t.map Prod.fst)[i]?.getD (0, 0, 0, 0)

private def checkRows (p n : ℕ) (a b : Entry) (t : List Row) : Bool :=
  decide (valid p a ∧ valid p b ∧ (t.map Prod.fst).length = n ∧
    (t.map Prod.fst).Nodup ∧ entryAt t 0 = (1, 0, 0, 1)) &&
  (List.range n).all fun i =>
    let r := entryAt t i
    let (j, c, l, k) := (t[i]?.getD default).2
    decide (valid p r ∧
      (i = 0 ∨ (j < i ∧ product p (if c = 0 then a else b) (entryAt t j) = r)) ∧
      l < n ∧ k < n ∧ product p a r = entryAt t l ∧ product p b r = entryAt t k)

private def matrix (p : ℕ) (r : Entry) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(r.1 : ZMod p), (r.2.1 : ZMod p); (r.2.2.1 : ZMod p), (r.2.2.2 : ZMod p)]

private theorem matrix_mul (p : ℕ) (r s : Entry) :
    matrix p (product p r s) = matrix p r * matrix p s := by
  rcases r with ⟨a, b, c, d⟩
  rcases s with ⟨e, f, g, h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, product, ZMod.natCast_mod]

private def liftEntry (p : ℕ) (r : Entry) (h : valid p r) : SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨matrix p r, by
    have hh := congrArg (fun k : ℕ => (k : ZMod p)) h.2.2.2.2
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh
    simp [det_fin_two, matrix, hh]⟩

private theorem read_entry (p : ℕ) (r : Entry) (hr : valid p r) :
    let A := matrix p r
    ((A 0 0).val, (A 0 1).val, (A 1 0).val, (A 1 1).val) = r := by
  simp [matrix, ZMod.val_natCast_of_lt hr.1, ZMod.val_natCast_of_lt hr.2.1,
    ZMod.val_natCast_of_lt hr.2.2.1, ZMod.val_natCast_of_lt hr.2.2.2.1]

private theorem lift_table (p n : ℕ) [NeZero n] (a b : Entry) (t : List Row)
    (h : checkRows p n a b t = true) :
    ∃ H : Subgroup (SpecialLinearGroup (Fin 2) (ZMod p)), Nat.card H = n := by
  unfold checkRows at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨ha, hb, len, nodup, zero⟩, rows⟩ := h
  have atRow (i : Fin n) := of_decide_eq_true (rows i (List.mem_range.mpr i.isLt))
  let x (i : Fin n) := liftEntry p (entryAt t i) (atRow i).1
  apply table_subgroup x (liftEntry p a ha) (liftEntry p b hb)
  · apply Subtype.ext
    change matrix p (entryAt t 0) = 1
    rw [zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix]
  · intro i j e
    have eq : matrix p (entryAt t i) = matrix p (entryAt t j) := congrArg Subtype.val e
    have same : entryAt t i = entryAt t j := by
      have r := read_entry p _ (atRow i).1
      rw [eq] at r
      exact r.symm.trans (read_entry p _ (atRow j).1)
    have get (i : Fin n) : entryAt t i = (t.map Prod.fst)[i.val]'(by rw [len]; exact i.isLt) := by
      unfold entryAt
      rw [List.getElem?_eq_getElem]; rfl
    rw [get, get] at same
    exact Fin.ext (nodup.getElem_inj_iff.mp same)
  · intro i hi
    have prev := (atRow i).2.1.resolve_left (fun e => hi (Fin.ext e))
    obtain ⟨hj, he⟩ := prev
    refine ⟨⟨_, hj.trans i.isLt⟩, hj, ?_⟩
    split at he
    · left
      exact Subtype.ext ((matrix_mul p a _).symm.trans (congrArg (matrix p) he))
    · right
      exact Subtype.ext ((matrix_mul p b _).symm.trans (congrArg (matrix p) he))
  · intro i
    obtain ⟨hl, hk, el, ek⟩ := (atRow i).2.2
    exact ⟨⟨⟨_, hl⟩, Subtype.ext ((matrix_mul p a _).symm.trans (congrArg (matrix p) el))⟩,
      ⟨⟨_, hk⟩, Subtype.ext ((matrix_mul p b _).symm.trans (congrArg (matrix p) ek))⟩⟩

private def rows7 : List Row := [
  ((1, 0, 0, 1), 0, 0, 1, 2),
  ((0, 6, 1, 0), 0, 0, 3, 4),
  ((2, 1, 4, 6), 0, 1, 5, 6),
  ((6, 0, 0, 6), 1, 0, 7, 8),
  ((1, 5, 6, 3), 1, 1, 9, 10),
  ((3, 1, 2, 1), 2, 0, 8, 11),
  ((1, 1, 4, 5), 2, 1, 12, 3),
  ((0, 1, 6, 0), 3, 0, 0, 13),
  ((5, 6, 3, 1), 3, 1, 14, 15),
  ((1, 4, 1, 5), 4, 0, 13, 16),
  ((1, 6, 5, 3), 4, 1, 17, 7),
  ((1, 3, 3, 3), 5, 1, 18, 19),
  ((3, 2, 1, 1), 6, 0, 15, 20),
  ((6, 2, 1, 4), 7, 1, 21, 22),
  ((4, 6, 5, 6), 8, 0, 2, 23),
  ((6, 6, 3, 2), 8, 1, 24, 0),
  ((3, 6, 3, 4), 9, 1, 25, 26),
  ((2, 4, 1, 6), 10, 0, 22, 27),
  ((4, 4, 1, 3), 11, 0, 23, 17),
  ((5, 2, 1, 2), 11, 1, 28, 14),
  ((0, 5, 4, 0), 12, 1, 29, 25),
  ((6, 3, 6, 2), 13, 0, 4, 30),
  ((6, 1, 2, 4), 13, 1, 31, 1),
  ((6, 4, 4, 4), 14, 1, 32, 33),
  ((4, 5, 6, 6), 15, 0, 6, 34),
  ((4, 3, 3, 6), 16, 0, 30, 24),
  ((2, 2, 2, 6), 16, 1, 35, 21),
  ((5, 0, 0, 3), 17, 1, 36, 32),
  ((6, 5, 5, 2), 19, 0, 33, 37),
  ((3, 0, 0, 5), 20, 0, 34, 28),
  ((4, 1, 4, 3), 21, 1, 38, 39),
  ((5, 3, 6, 1), 22, 0, 10, 40),
  ((3, 3, 6, 4), 23, 0, 11, 31),
  ((2, 5, 6, 5), 23, 1, 41, 5),
  ((0, 2, 3, 0), 24, 1, 42, 38),
  ((5, 1, 2, 2), 26, 0, 39, 43),
  ((0, 4, 5, 0), 27, 0, 40, 35),
  ((3, 5, 5, 4), 28, 1, 44, 42),
  ((3, 4, 4, 1), 30, 0, 16, 12),
  ((5, 5, 5, 1), 30, 1, 45, 9),
  ((2, 0, 0, 4), 31, 1, 46, 18),
  ((1, 2, 2, 5), 33, 0, 19, 47),
  ((4, 0, 0, 2), 34, 0, 20, 41),
  ((5, 4, 4, 2), 35, 1, 37, 46),
  ((2, 3, 3, 5), 37, 0, 47, 36),
  ((2, 6, 5, 5), 39, 0, 26, 44),
  ((0, 3, 2, 0), 40, 0, 27, 45),
  ((4, 2, 2, 3), 41, 1, 43, 29)]

private theorem checked7 : checkRows 7 48 (0, 6, 1, 0) (2, 1, 4, 6) rows7 = true := by
  decide +kernel

private def rows11 : List Row := [
  ((1, 0, 0, 1), 0, 0, 1, 2),
  ((0, 10, 1, 0), 0, 0, 3, 4),
  ((0, 2, 5, 1), 0, 1, 5, 6),
  ((10, 0, 0, 10), 1, 0, 7, 8),
  ((2, 0, 1, 6), 1, 1, 9, 10),
  ((6, 10, 0, 2), 2, 0, 8, 11),
  ((10, 2, 5, 0), 2, 1, 12, 3),
  ((0, 1, 10, 0), 3, 0, 0, 13),
  ((0, 9, 6, 10), 3, 1, 14, 15),
  ((10, 5, 2, 0), 4, 0, 13, 16),
  ((2, 1, 0, 6), 4, 1, 17, 7),
  ((0, 4, 8, 8), 5, 1, 18, 19),
  ((6, 0, 10, 2), 6, 0, 15, 20),
  ((9, 0, 10, 5), 7, 1, 21, 22),
  ((5, 1, 0, 9), 8, 0, 2, 23),
  ((1, 9, 6, 0), 8, 1, 24, 0),
  ((4, 0, 8, 3), 9, 1, 25, 26),
  ((0, 5, 2, 1), 10, 0, 22, 27),
  ((3, 3, 0, 4), 11, 0, 23, 28),
  ((5, 5, 8, 6), 11, 1, 29, 14),
  ((9, 4, 7, 2), 12, 1, 30, 31),
  ((1, 6, 9, 0), 13, 0, 4, 32),
  ((9, 10, 0, 5), 13, 1, 33, 1),
  ((0, 7, 3, 3), 14, 1, 34, 35),
  ((5, 0, 1, 9), 15, 0, 6, 36),
  ((3, 8, 4, 0), 16, 0, 32, 37),
  ((5, 6, 6, 3), 16, 1, 38, 21),
  ((4, 2, 2, 4), 17, 1, 39, 40),
  ((0, 8, 4, 8), 18, 1, 41, 42),
  ((3, 5, 5, 5), 19, 0, 35, 43),
  ((4, 9, 9, 4), 20, 0, 36, 44),
  ((3, 4, 8, 0), 20, 1, 45, 24),
  ((7, 0, 3, 8), 21, 1, 46, 47),
  ((0, 6, 9, 10), 22, 0, 10, 48),
  ((8, 8, 0, 7), 23, 0, 11, 49),
  ((6, 6, 3, 5), 23, 1, 50, 5),
  ((2, 7, 4, 9), 24, 1, 51, 52),
  ((8, 0, 8, 7), 25, 1, 31, 53),
  ((5, 8, 5, 6), 26, 0, 47, 54),
  ((9, 7, 4, 2), 27, 0, 48, 55),
  ((4, 8, 0, 3), 27, 1, 28, 33),
  ((7, 3, 0, 8), 28, 0, 49, 17),
  ((8, 5, 4, 4), 28, 1, 56, 34),
  ((10, 10, 9, 8), 29, 1, 57, 58),
  ((7, 8, 7, 5), 30, 1, 59, 60),
  ((3, 0, 3, 4), 31, 0, 52, 61),
  ((8, 3, 7, 0), 32, 0, 16, 45),
  ((6, 5, 5, 8), 32, 1, 62, 9),
  ((7, 9, 9, 7), 33, 1, 63, 41),
  ((0, 3, 7, 3), 34, 1, 40, 64),
  ((8, 6, 6, 6), 35, 0, 19, 65),
  ((7, 2, 2, 7), 36, 0, 20, 66),
  ((8, 7, 3, 0), 36, 1, 37, 12),
  ((5, 3, 4, 7), 37, 1, 67, 46),
  ((10, 1, 8, 2), 38, 1, 68, 69),
  ((8, 4, 5, 4), 39, 1, 70, 71),
  ((7, 7, 8, 5), 42, 0, 64, 72),
  ((2, 3, 10, 10), 43, 0, 65, 73),
  ((7, 5, 4, 3), 43, 1, 44, 50),
  ((4, 6, 7, 8), 44, 0, 66, 29),
  ((3, 10, 9, 1), 44, 1, 74, 51),
  ((6, 8, 7, 4), 45, 1, 75, 25),
  ((6, 3, 6, 5), 47, 0, 26, 76),
  ((2, 4, 7, 9), 48, 0, 27, 77),
  ((3, 6, 7, 7), 49, 1, 78, 18),
  ((1, 1, 2, 3), 50, 1, 79, 59),
  ((4, 3, 4, 6), 51, 1, 58, 80),
  ((7, 4, 5, 3), 53, 0, 61, 81),
  ((3, 9, 10, 1), 54, 0, 76, 82),
  ((5, 4, 3, 7), 54, 1, 55, 62),
  ((6, 7, 8, 4), 55, 0, 77, 38),
  ((10, 8, 1, 2), 55, 1, 83, 63),
  ((5, 10, 10, 7), 56, 1, 84, 85),
  ((9, 9, 9, 3), 57, 1, 86, 87),
  ((2, 10, 3, 10), 60, 0, 80, 88),
  ((4, 7, 6, 8), 61, 0, 53, 89),
  ((1, 10, 3, 9), 62, 1, 90, 70),
  ((3, 7, 6, 7), 63, 1, 69, 91),
  ((4, 4, 3, 6), 64, 0, 42, 92),
  ((9, 8, 1, 1), 65, 0, 43, 93),
  ((8, 1, 2, 10), 66, 1, 94, 30),
  ((10, 6, 7, 1), 67, 1, 95, 96),
  ((9, 2, 3, 2), 68, 1, 97, 98),
  ((10, 9, 10, 8), 71, 0, 91, 99),
  ((1, 4, 5, 10), 72, 0, 92, 83),
  ((9, 3, 2, 2), 72, 1, 73, 78),
  ((2, 8, 9, 9), 73, 0, 93, 56),
  ((7, 6, 10, 4), 73, 1, 100, 79),
  ((6, 9, 2, 5), 74, 1, 101, 95),
  ((1, 5, 4, 10), 75, 1, 102, 97),
  ((8, 2, 1, 10), 76, 0, 54, 103),
  ((1, 3, 10, 9), 77, 1, 104, 39),
  ((6, 1, 1, 4), 78, 1, 105, 86),
  ((2, 2, 2, 8), 79, 1, 85, 106),
  ((9, 1, 8, 1), 80, 0, 60, 107),
  ((4, 10, 10, 6), 81, 0, 89, 94),
  ((3, 2, 2, 9), 81, 1, 82, 75),
  ((8, 9, 9, 2), 82, 0, 103, 67),
  ((6, 4, 4, 1), 82, 1, 108, 90),
  ((9, 5, 5, 9), 83, 1, 109, 105),
  ((1, 7, 7, 6), 87, 0, 106, 110),
  ((9, 6, 6, 9), 88, 0, 107, 100),
  ((7, 1, 1, 5), 89, 0, 81, 74),
  ((2, 9, 8, 9), 90, 1, 96, 111),
  ((1, 2, 1, 3), 91, 0, 71, 112),
  ((10, 7, 6, 1), 92, 0, 72, 104),
  ((4, 5, 1, 7), 93, 1, 113, 57),
  ((5, 2, 9, 6), 94, 1, 114, 102),
  ((7, 10, 6, 4), 98, 0, 111, 115),
  ((6, 2, 9, 5), 99, 0, 112, 108),
  ((3, 1, 1, 8), 100, 1, 116, 114),
  ((5, 7, 7, 10), 103, 1, 117, 68),
  ((2, 6, 6, 2), 104, 1, 118, 84),
  ((10, 4, 4, 5), 106, 0, 87, 119),
  ((2, 5, 5, 2), 107, 0, 88, 113),
  ((1, 8, 8, 10), 108, 1, 110, 118),
  ((10, 3, 3, 1), 110, 0, 119, 109),
  ((4, 1, 5, 7), 111, 0, 98, 116),
  ((5, 9, 2, 6), 112, 0, 99, 117),
  ((8, 10, 10, 3), 113, 1, 115, 101)]

private theorem checked11 : checkRows 11 120 (0, 10, 1, 0) (0, 2, 5, 1) rows11 = true := by
  decide +kernel

private theorem quotient_index {G K : Type*} [Group G] [Group K] [Finite G]
    (φ : G →* K) (onto : Function.Surjective φ) {p : ℕ} (hp : p.Prime)
    (H : Subgroup G) (hi : H.index = p) (lt : Nat.card H < Nat.card K) :
    (H.map φ).index = p := by
  have d := H.index_map_dvd onto
  rw [hi] at d
  rcases (Nat.dvd_prime hp).mp d with e | e
  · have hc := H.card_map_dvd φ
    rw [Subgroup.index_eq_one.mp e, Subgroup.card_top] at hc
    exact (lt.not_ge (Nat.le_of_dvd Nat.card_pos hc)).elim
  · exact e

private theorem project (p n d m : ℕ) [Fact p.Prime] [NeZero n] (hp : p ≠ 2)
    (a b : Entry) (t : List Row) (check : checkRows p n a b t = true)
    (order : p * (p ^ 2 - 1) / 2 = m) (idx : (p ^ 2 - 1) * (p ^ 2 - p) / (p - 1) / n = p)
    (lt : n < m) (mul : d * p = m) :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) = m ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)), Nat.card H = d := by
  have hc := MetaMathlibExt.Dickson.card_projectiveSpecialLinearGroup_fin_two p (ZMod p) hp
  rw [ZMod.card, order] at hc
  obtain ⟨H, h⟩ := lift_table p n a b t check
  let N := Subgroup.center (SpecialLinearGroup (Fin 2) (ZMod p))
  have hi : H.index = p := by
    rw [Subgroup.index_eq_card_div, h, card_SL_field, ZMod.card, Fin.prod_univ_two]
    simpa using idx
  let K := H.map (QuotientGroup.mk' N)
  have he : K.index = p := quotient_index _ (QuotientGroup.mk'_surjective N)
    Fact.out H hi (h.trans_lt (lt.trans_eq hc.symm))
  have eq : Nat.card K * K.index = m := K.card_mul_index.trans hc
  rw [he] at eq
  exact ⟨hc, K, Nat.eq_of_mul_eq_mul_right (Fact.out : Nat.Prime p).pos (eq.trans mul.symm)⟩

/-- The projective special linear group of degree two over the field of order
seven has order 168 and a subgroup of order 24. -/
public theorem seven_table :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)), Nat.card H = 24 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact project 7 48 24 168 (by decide) _ _ _ checked7 rfl rfl (by decide) rfl

/-- The projective special linear group of degree two over the field of order
eleven has order 660 and a subgroup of order 60. -/
public theorem eleven_table :
    Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)) = 660 ∧
    ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)), Nat.card H = 60 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact project 11 120 60 660 (by decide) _ _ _ checked11 rfl rfl (by decide) rfl

end MaximalHall
