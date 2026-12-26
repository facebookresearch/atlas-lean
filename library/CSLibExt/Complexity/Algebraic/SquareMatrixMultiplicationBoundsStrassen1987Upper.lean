/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBounds
public import CSLibExt.Complexity.Algebraic.StrassenCircuit
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CSLibExt.Complexity.Algebraic.BilinearRecursionSize
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Strassen's 1987 bound on the matrix multiplication exponent

This module proves `strassen1987Upper`: over every field the square matrix multiplication
exponent of the arithmetic-circuit model is at most `2.4785`.

The proof gives an exact-rank laser-method construction. A local trilinear form of rank `8`
in each of `6n` coordinates gives `42 ^ n` independent copies of the `36 ^ n` matrix
multiplication tensor. The copies are found by hashing ordered partitions into a group and
keeping a fiber over a Behrend set without three-term progressions. Batched recursion then
gives an explicit rank bound for a power of the tensor.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic

universe u v

section Helpers

open MatrixMultiplicationExponent

variable {F : Type u} [Field F] {n q t s : ℕ}

private abbrev Coord (n : ℕ) := MatrixCoordinate n n

private abbrev Term (F : Type u) [Field F] (A : Type) :=
  RankOneTrilinearTerm F A A A

-- A batch of t independent products has ts scalar products available.
private def Batch (F : Type u) [Field F] (q t s : ℕ) : Prop :=
  ∃ p : Fin s × Fin t → Term F (Fin t × Coord q),
    ∀ i j k a b c,
      (if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c else 0) =
        ∑ r, (p r).eval (i, a) (j, b) (k, c)

private theorem contract (p : Fin s × Fin t → Term F (Fin t × Coord q))
    (hp : ∀ i j k a b c,
      (if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c else 0) =
        ∑ r, (p r).eval (i, a) (j, b) (k, c))
    (x y z : Fin t → F) (a b c : Coord q) :
    (∑ i, x i * y i * z i) * squareMatrixMultiplicationTensor F q a b c =
      ∑ r, (∑ i, x i * (p r).left (i, a)) * (∑ j, y j * (p r).middle (j, b)) *
        (∑ k, z k * (p r).right (k, c)) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, x i * y j * z k *
        (if i = j ∧ j = k then squareMatrixMultiplicationTensor F q a b c else 0) := by
      simp [ite_and, mul_ite, Finset.sum_mul]
    _ = _ := by
      conv_lhs => simp only [hp, Finset.mul_sum]
      conv_lhs =>
        enter [2, i, 2, j]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul, RankOneTrilinearTerm.eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

private def outer (a : Coord (n * q)) : Coord n :=
  ((finProdFinEquiv.symm a.1).1, (finProdFinEquiv.symm a.2).1)

private def inner (a : Coord (n * q)) : Coord q :=
  ((finProdFinEquiv.symm a.1).2, (finProdFinEquiv.symm a.2).2)

private theorem split_tensor (F : Type u) [Field F] (a b c : Coord (n * q)) :
    squareMatrixMultiplicationTensor F (n * q) a b c =
      squareMatrixMultiplicationTensor F n (outer a) (outer b) (outer c) *
      squareMatrixMultiplicationTensor F q (inner a) (inner b) (inner c) := by
  have h (i j : Fin (n * q)) : i = j ↔
      (finProdFinEquiv.symm i : Fin n × Fin q).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i : Fin n × Fin q).2 = (finProdFinEquiv.symm j).2 :=
    finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor, outer, inner, h]
  split_ifs <;> simp_all

-- Group the outer rank terms into batches. Each step keeps just one factor of t.
private theorem iterate_batch (ht : 0 < t) (h : Batch F q t s) (d : ℕ) :
    ∃ p : Fin (s ^ d) × Fin t → Term F (Coord (q ^ d)),
      ∀ a b c, squareMatrixMultiplicationTensor F (q ^ d) a b c =
        ∑ r, (p r).eval a b c := by
  obtain ⟨p, hp⟩ := h
  induction d with
  | zero =>
    rw [pow_zero, pow_zero]
    let j : Fin t := ⟨0, ht⟩
    refine ⟨fun r => ⟨fun _ => if r.2 = j then 1 else 0, fun _ => 1, fun _ => 1⟩, ?_⟩
    intro a b c
    rw [Fintype.sum_prod_type]
    simp [squareMatrixMultiplicationTensor, matrixMultiplicationTensor,
      RankOneTrilinearTerm.eval, Subsingleton.elim a.2 b.1,
      Subsingleton.elim b.2 c.1, Subsingleton.elim c.2 a.1]
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    rw [pow_succ, pow_succ]
    let e : (Fin (s ^ d) × (Fin s × Fin t)) ≃ Fin (s ^ d * s) × Fin t :=
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))
    let v (r : Fin (s ^ d) × (Fin s × Fin t)) : Term F (Coord (q ^ d * q)) :=
      ⟨fun a => ∑ i, (w (r.1, i)).left (outer a) * (p r.2).left (i, inner a),
       fun b => ∑ i, (w (r.1, i)).middle (outer b) * (p r.2).middle (i, inner b),
       fun c => ∑ i, (w (r.1, i)).right (outer c) * (p r.2).right (i, inner c)⟩
    refine ⟨fun r => v (e.symm r), ?_⟩
    intro a b c
    rw [split_tensor, hw, Fintype.sum_prod_type, Finset.sum_mul, ← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    exact contract p hp (fun i => (w (r, i)).left (outer a))
      (fun i => (w (r, i)).middle (outer b)) (fun i => (w (r, i)).right (outer c))
      (inner a) (inner b) (inner c)

private theorem rank_of_batch (ht : 0 < t) (h : Batch F q t s) (d : ℕ) :
    HasTrilinearRankAtMost (squareMatrixMultiplicationTensor F (q ^ d)) (s ^ d * t) := by
  obtain ⟨p, hp⟩ := iterate_batch ht h d
  refine ⟨Finset.univ.toList.map p, by simp, ?_⟩
  intro a b c
  simpa only [List.map_map, Finset.sum_map_toList, Function.comp_apply] using hp a b c

private theorem exponent_of_batch (hq : 2 ≤ q) (ht : 0 < t) (hs : q ^ 2 < s)
    (h : Batch F q t s) (d : ℕ) (hd : 0 < d) :
    squareMatrixMultiplicationCircuitExponent F ≤
      ENNReal.ofReal (Real.logb (q ^ d) (s ^ d * t)) := by
  have hbase : 2 ≤ q ^ d := hq.trans (Nat.le_self_pow hd.ne' q)
  have hrank : (q ^ d) ^ 2 < s ^ d * t := by
    rw [← pow_mul, mul_comm d, pow_mul]
    exact (Nat.pow_lt_pow_left hs hd.ne').trans_le (Nat.le_mul_of_pos_right _ ht)
  simpa only [Nat.cast_pow, Nat.cast_mul] using
    squareMatrixMultiplicationCircuitExponent_le_logb hbase hrank (rank_of_batch ht h d)

private theorem numeric_bound (n : ℕ) (hn : 0 < n) :
    Real.logb (((36 : ℝ) ^ n) ^ 80) (((6600 : ℝ) ^ n) ^ 80 * 42 ^ n) ≤
      (24785 : ℝ) / 10000 := by
  have h : (6600 : ℝ) ^ 80 * 42 ≤ 36 ^ 198 := by
    exact_mod_cast (show (6600 : ℕ) ^ 80 * 42 ≤ 36 ^ 198 by decide)
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have h36 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n),
    mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n) h36]

private theorem of_laser_batch (n : ℕ) (hn : 0 < n)
    (h : Batch F (36 ^ n) (42 ^ n) (6600 ^ n)) :
    squareMatrixMultiplicationCircuitExponent F ≤ ENNReal.ofReal ((24785 : ℝ) / 10000) := by
  have hq : 2 ≤ 36 ^ n := (show 2 ≤ 36 by decide).trans (Nat.le_self_pow hn.ne' _)
  have hs : (36 ^ n) ^ 2 < 6600 ^ n := by
    rw [← pow_mul, mul_comm n, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  refine (exponent_of_batch hq (by positivity) hs h 80 (by decide)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  exact numeric_bound n hn

-- The signs occur in opposite pairs, so the construction works in every characteristic.
private abbrev Slot := Fin 6 ⊕ Bool

private def sign (F : Type u) [Field F] (i : Fin 6) : F :=
  if i.val < 3 then 1 else -1

private def weight (F : Type u) [Field F] : Slot → F
  | .inl i => sign F i
  | .inr false => 1
  | .inr true => -1

private def first (F : Type u) [Field F] (i : Fin 6) : Slot → F
  | .inl j => if j = i then 1 else 0
  | .inr false => -sign F i
  | .inr true => 0

private def second (F : Type u) [Field F] (i : Fin 6) : Slot → F
  | .inl j => if j = i then sign F i else 0
  | .inr false => 0
  | .inr true => 1

private theorem orthogonal (F : Type u) [Field F] (i j : Fin 6) :
    (∑ r, weight F r * first F i r * second F j r) = if i = j then 1 else 0 := by
  simp [Fintype.sum_sum_type, weight, first, second, mul_ite, ite_mul]
  split <;> simp_all [sign, eq_comm]

private abbrev Digit (F : Type u) := Slot → F

private def leftDigit (F : Type u) [Field F] (a : Fin 6 × Fin 6) : Fin 3 → Digit F :=
  ![1, second F a.1, first F a.2]

private def middleDigit (F : Type u) [Field F] (b : Fin 6 × Fin 6) : Fin 3 → Digit F :=
  ![first F b.2, 1, second F b.1]

private def rightDigit (F : Type u) [Field F] (c : Fin 6 × Fin 6) : Fin 3 → Digit F :=
  ![second F c.1, first F c.2, 1]

private def localValue (F : Type u) [Field F] (a b c : Fin 6 × Fin 6) (i j k : Fin 3) : F :=
  ∑ r, weight F r * leftDigit F a i r * middleDigit F b j r * rightDigit F c k r

private theorem collision (F : Type u) [Field F] (a b c : Fin 6 × Fin 6) (i j k : Fin 3)
    (h : (i = 0 ∧ j = 1) ∨ (j = 1 ∧ k = 2) ∨ (k = 2 ∧ i = 0)) :
    localValue F a b c i j k = 0 := by
  have hw : ∑ r, weight F r = 0 := by
    simp [Fintype.sum_sum_type, weight, Fin.sum_univ_succ, sign]
  have hu (x : Fin 6) : ∑ r, weight F r * first F x r = 0 := by
    simp [Fintype.sum_sum_type, weight, first, mul_ite]
  have hv (x : Fin 6) : ∑ r, weight F r * second F x r = 0 := by
    simp [Fintype.sum_sum_type, weight, second, mul_ite, sign]
    split <;> ring
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · fin_cases k <;> simp [-Fintype.sum_sum_type, localValue, leftDigit, middleDigit,
      rightDigit,
      hw, hu, hv]
  · fin_cases i <;> simp [-Fintype.sum_sum_type, localValue, leftDigit, middleDigit,
      rightDigit,
      hw, hu, hv]
  · fin_cases j <;> simp [-Fintype.sum_sum_type, localValue, leftDigit, middleDigit,
      rightDigit,
      hw, hu, hv]

private theorem diagonal (F : Type u) [Field F] (a b c : Fin 6 × Fin 6) :
    ∏ i, localValue F a b c i i i =
      if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0 := by
  have h (r : Slot) : weight F r * second F a.1 r * first F c.2 r =
      weight F r * first F c.2 r * second F a.1 r := by ring
  simp [-Fintype.sum_sum_type, Fin.prod_univ_succ, localValue, leftDigit, middleDigit,
      rightDigit,
    h, orthogonal]
  split_ifs <;> simp_all

private abbrev Axes (n : ℕ) := Fin (2 * n) × Fin 3

-- Each permutation specifies three equal parts. Taking one part from each of
-- three partitions must create an overlap unless all three labels agree.
private def Separated (e : Fin t → Equiv.Perm (Axes n)) : Prop :=
  ∀ i j k, ¬ (i = j ∧ j = k) → ∃ x,
    ((e i x).2 = 0 ∧ (e j x).2 = 1) ∨ ((e j x).2 = 1 ∧ (e k x).2 = 2) ∨
    ((e k x).2 = 2 ∧ (e i x).2 = 0)

private noncomputable def digits (n : ℕ) : Fin (36 ^ n) ≃ (Fin (2 * n) → Fin 6) :=
  Fintype.equivOfCardEq (by simp [pow_mul])

private noncomputable def pair (a : Coord (36 ^ n)) (x : Axes n) : Fin 6 × Fin 6 :=
  (digits n a.1 x.1, digits n a.2 x.1)

private theorem tensor_digits (F : Type u) [Field F] (a b c : Coord (36 ^ n)) :
    (∏ x : Axes n, localValue F (pair a x) (pair b x) (pair c x) x.2 x.2 x.2) =
      squareMatrixMultiplicationTensor F (36 ^ n) a b c := by
  rw [Fintype.prod_prod_type]
  have h (i : Fin (2 * n)) :
      (∏ j : Fin 3, localValue F (pair a (i, j)) (pair b (i, j)) (pair c (i, j)) j j j) =
        if digits n a.2 i = digits n b.1 i ∧ digits n b.2 i = digits n c.1 i ∧
          digits n c.2 i = digits n a.1 i then 1 else 0 :=
    diagonal F (pair a (i, 0)) (pair b (i, 0)) (pair c (i, 0))
  simp_rw [h]
  unfold squareMatrixMultiplicationTensor matrixMultiplicationTensor
  split
  next he =>
    obtain ⟨h₁, h₂, h₃⟩ := he
    simp [h₁, h₂, h₃]
  next he =>
    have bad : ¬ ∀ i, digits n a.2 i = digits n b.1 i ∧ digits n b.2 i = digits n c.1 i ∧
        digits n c.2 i = digits n a.1 i := by
      intro hall
      exact he ⟨(digits n).injective (funext fun i => (hall i).1),
        (digits n).injective (funext fun i => (hall i).2.1),
        (digits n).injective (funext fun i => (hall i).2.2)⟩
    obtain ⟨i, hi⟩ := not_forall.mp bad
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private noncomputable def laserTerm (F : Type u) [Field F] (e : Fin t → Equiv.Perm (Axes n))
    (r : Axes n → Slot) : Term F (Fin t × Coord (36 ^ n)) :=
  ⟨fun a => ∏ x, weight F (r x) * leftDigit F (pair a.2 (e a.1 x)) (e a.1 x).2 (r x),
   fun b => ∏ x, middleDigit F (pair b.2 (e b.1 x)) (e b.1 x).2 (r x),
   fun c => ∏ x, rightDigit F (pair c.2 (e c.1 x)) (e c.1 x).2 (r x)⟩

private theorem laser_sum (F : Type u) [Field F] (e : Fin t → Equiv.Perm (Axes n))
    (he : Separated e) (i j k : Fin t) (a b c : Coord (36 ^ n)) :
    (∑ r, (laserTerm F e r).eval (i, a) (j, b) (k, c)) =
      if i = j ∧ j = k then squareMatrixMultiplicationTensor F (36 ^ n) a b c else 0 := by
  have h : (∑ r, (laserTerm F e r).eval (i, a) (j, b) (k, c)) =
      ∏ x, localValue F (pair a (e i x)) (pair b (e j x)) (pair c (e k x))
        (e i x).2 (e j x).2 (e k x).2 := by
    unfold localValue
    rw [Fintype.prod_sum]
    simp only [laserTerm, RankOneTrilinearTerm.eval, Finset.prod_mul_distrib]
  rw [h]
  split
  next hijk =>
    obtain ⟨rfl, rfl⟩ := hijk
    rw [← tensor_digits]
    exact Equiv.prod_comp (e i)
      (fun x => localValue F (pair a x) (pair b x) (pair c x) x.2 x.2 x.2)
  next hijk =>
    obtain ⟨x, hx⟩ := he i j k hijk
    exact Finset.prod_eq_zero (Finset.mem_univ x) (collision F _ _ _ _ _ _ hx)

private theorem batch_of_separated (F : Type u) [Field F]
    (e : Fin (42 ^ n) → Equiv.Perm (Axes n)) (he : Separated e) :
    Batch F (36 ^ n) (42 ^ n) (6600 ^ n) := by
  classical
  have hcard : Fintype.card (Axes n → Slot) ≤ Fintype.card (Fin (6600 ^ n) × Fin (42 ^ n)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin, ← mul_pow]
    rw [show 2 * n * 3 = 6 * n by omega, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let z : Term F (Fin (42 ^ n) × Coord (36 ^ n)) := ⟨0, 0, 0⟩
  refine ⟨Function.extend f (laserTerm F e) (fun _ => z), ?_⟩
  intro i j k a b c
  rw [← laser_sum F e he]
  apply Fintype.sum_of_injective f f.injective
  · intro r hr
    rw [Function.extend_apply' _ _ _ hr]
    simp [z, RankOneTrilinearTerm.eval]
  · intro r
    rw [f.injective.extend_apply]

open Finset

section Hash

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

private def total (w : X → G) (s : Finset X) := ∑ x ∈ s, w x

-- The weight at a point of the symmetric difference is determined by the other weights.
private theorem tie_count (a b : Finset X) (hab : ¬ a ⊆ b) :
    #{w : X → G | total w a = total w b} * Fintype.card G ≤ Fintype.card (X → G) := by
  obtain ⟨x, hx, hxb⟩ := not_subset.mp hab
  let s : Finset (X → G) := {w | total w a = total w b}
  let f (p : (X → G) × G) := Function.update p.1 x p.2
  suffices Set.InjOn f (↑(s ×ˢ (univ : Finset G)) : Set ((X → G) × G)) by
    simpa [s] using (card_le_card_of_injOn f (fun _ _ => mem_univ _) this)
  rintro ⟨w, i⟩ hw ⟨v, j⟩ hv he
  have hi : i = j := by simpa [f] using congrFun he x
  have hne (y : X) (hy : y ≠ x) : w y = v y := by
    simpa [f, hy] using congrFun he y
  have hw' := (mem_filter.mp (mem_product.mp hw).1).2
  have hv' := (mem_filter.mp (mem_product.mp hv).1).2
  have hb : total w b = total v b :=
    sum_congr rfl fun y hy => hne y (by rintro rfl; contradiction)
  have ha : total w (a.erase x) = total v (a.erase x) :=
    sum_congr rfl fun y hy => hne y (mem_erase.mp hy).1
  refine Prod.ext (funext fun y => ?_) hi
  by_cases hy : y = x
  · subst y
    have hh : total w a = total v a := hw'.trans (hb.trans hv'.symm)
    unfold total at hh ha
    rw [← add_sum_erase a w hx, ← add_sum_erase a v hx, ha] at hh
    exact add_right_cancel hh
  · exact hne y hy

private def bad (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b : Finset X) : Finset (X → G) :=
  ((aᶜ.powerset).filter fun z => ¬ b ⊆ z).biUnion fun z =>
    {w | total w b = total w z}

private theorem bad_count (a b : Finset X) :
    (bad G a b).card * Fintype.card G ≤ 2 ^ aᶜ.card * Fintype.card (X → G) := by
  unfold bad
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun z hz => tie_count b z (G := G) (mem_filter.mp hz).2)).trans ?_
  rw [sum_const, smul_eq_mul, ← card_powerset]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

private theorem unique_part {a b z : Finset X} {w : X → G} (hw : w ∉ bad G a b)
    (hz : Disjoint a z) (hc : b.card = z.card) (he : total w b = total w z) : b = z := by
  apply eq_of_subset_of_card_le _ hc.ge
  by_contra h
  exact hw (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_powerset.mpr
    (fun x hx => mem_compl.mpr (fun ha => disjoint_left.mp hz ha hx)), h⟩,
    mem_filter.mpr ⟨mem_univ _, he⟩⟩)

private abbrev Edge (X : Type) := Finset X × Finset X

private def third (p : Edge X) := (p.1 ∪ p.2)ᶜ

private def edges (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) : Finset (Edge X) :=
  ((univ : Finset X).powersetCard (2 * n)).biUnion fun a =>
    (aᶜ.powersetCard (2 * n)).image fun b => (a, b)

private theorem edge_spec {p : Edge X} (hX : Fintype.card X = 6 * n) (hp : p ∈ edges X n) :
    p.1.card = 2 * n ∧ p.2.card = 2 * n ∧ (third p).card = 2 * n ∧ Disjoint p.1 p.2 := by
  obtain ⟨a, ha, hmem⟩ := mem_biUnion.mp hp
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hmem
  obtain ⟨-, ha⟩ := mem_powersetCard.mp ha
  obtain ⟨hs, hb⟩ := mem_powersetCard.mp hb
  have hd : Disjoint a b := disjoint_left.mpr fun _ hx hy => mem_compl.mp (hs hy) hx
  refine ⟨ha, hb, ?_, hd⟩
  change (a ∪ b)ᶜ.card = 2 * n
  rw [card_compl, card_union_of_disjoint hd, hX, ha, hb]
  omega

private theorem edges_card (hX : Fintype.card X = 6 * n) :
    (edges X n).card = (6 * n).choose (2 * n) * (4 * n).choose (2 * n) := by
  unfold edges
  rw [card_biUnion]
  · refine (sum_congr rfl (g := fun _ => (4 * n).choose (2 * n)) ?_).trans ?_
    · intro a ha
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_powersetCard,
        card_compl, hX, (mem_powersetCard.mp ha).2, show 6 * n - 2 * n = 4 * n by omega]
    · simp [card_powersetCard, hX]
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, h⟩ := mem_image.mp hq
    exact hab (Prod.mk.inj h).1.symm

private def good (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (p : Edge X) :=
  (bad G p.1 p.2 ∪ bad G p.2 p.1 ∪ bad G (third p) p.1)ᶜ

private theorem good_count (hX : Fintype.card X = 6 * n)
    (hG : 6 * 2 ^ (4 * n) ≤ Fintype.card G) {p : Edge X} (hp : p ∈ edges X n) :
    Fintype.card (X → G) ≤ 2 * (good G p).card := by
  obtain ⟨ha, hb, hc, -⟩ := edge_spec hX hp
  let B := bad G p.1 p.2 ∪ bad G p.2 p.1 ∪ bad G (third p) p.1
  have hu : B.card ≤ (bad G p.1 p.2).card + (bad G p.2 p.1).card +
      (bad G (third p) p.1).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hh := (Nat.mul_le_mul_right (Fintype.card G) hu)
  rw [add_mul, add_mul] at hh
  have h := hh.trans (Nat.add_le_add (Nat.add_le_add (bad_count _ _) (bad_count _ _))
    (bad_count _ _))
  rw [card_compl, card_compl, card_compl, hX, ha, hb, hc,
    show 6 * n - 2 * n = 4 * n by omega] at h
  have hle : 2 * B.card ≤ Fintype.card (X → G) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
    calc
      _ ≤ Fintype.card (X → G) * (6 * 2 ^ (4 * n)) := by linarith
      _ ≤ _ := Nat.mul_le_mul_left _ hG
  change Fintype.card (X → G) ≤ 2 * Bᶜ.card
  rw [card_compl]
  omega

private abbrev Draw (X G : Type) := Edge X × (X → G) × G

private def draws (X : Type) [DecidableEq X] [Fintype X] (n : ℕ) (D : Finset G) :=
  (edges X n).biUnion fun p => ((good G p) ×ˢ D).image fun wd => (p, wd)

private def key (r : Draw X G) :=
  (r.2.1, r.2.2 - total r.2.1 r.1.1, r.2.2 - total r.2.1 r.1.2)

private theorem large_fiber (hX : Fintype.card X = 6 * n)
    (hG : 6 * 2 ^ (4 * n) ≤ Fintype.card G) (D : Finset G)
    (hD : 2 * Fintype.card G ^ 2 * t ≤ (edges X n).card * D.card) :
    ∃ r : (X → G) × G × G, t ≤ #{x ∈ draws X n D | key x = r} := by
  have h : (edges X n).card * (Fintype.card (X → G) * D.card) ≤
      2 * (draws X n D).card := by
    unfold draws
    rw [card_biUnion]
    · rw [← smul_eq_mul, ← sum_const, mul_sum]
      apply sum_le_sum
      intro p hp
      rw [card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2), card_product,
        ← mul_assoc]
      exact Nat.mul_le_mul_right _ (good_count hX hG hp)
    · intro p _ q _ hpq
      apply disjoint_left.mpr
      intro r hr hs
      obtain ⟨_, _, rfl⟩ := mem_image.mp hr
      obtain ⟨_, _, he⟩ := mem_image.mp hs
      exact hpq (Prod.mk.inj he).1.symm
  have hb : (univ : Finset ((X → G) × G × G)).card * t ≤ (draws X n D).card := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    exact le_trans (by simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_le_mul_left (Fintype.card (X → G)) hD) h
  obtain ⟨r, -, hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := key) (fun _ _ => mem_univ _) univ_nonempty hb
  exact ⟨r, hr⟩

omit [DecidableEq G] in
private theorem extract (hX : Fintype.card X = 6 * n)
    (hG : 6 * 2 ^ (4 * n) ≤ Fintype.card G) (D : Finset G)
    (hD : 2 * Fintype.card G ^ 2 * t ≤ (edges X n).card * D.card)
    (hap : ThreeAPFree (D : Set G)) :
    ∃ p : Fin t → Edge X, (∀ i, p i ∈ edges X n) ∧
      ∀ i j k, Disjoint (p i).1 (p j).2 → Disjoint (p j).2 (third (p k)) →
        Disjoint (third (p k)) (p i).1 → i = j ∧ j = k := by
  classical
  obtain ⟨⟨w, u, v⟩, hr⟩ := large_fiber hX hG D hD
  let S := {x ∈ draws X n D | key x = (w, u, v)}
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card S by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hr)
  let p (i : Fin t) := (f i).val.1
  let d (i : Fin t) := (f i).val.2.2
  have spec (i : Fin t) : p i ∈ edges X n ∧ w ∈ good G (p i) ∧ d i ∈ D ∧
      d i - total w (p i).1 = u ∧ d i - total w (p i).2 = v ∧ (f i).val.2.1 = w := by
    have hh := (f i).property
    change (f i).val ∈ S at hh
    obtain ⟨hm, hk⟩ := mem_filter.mp hh
    simp only [key, Prod.mk.injEq] at hk
    obtain ⟨a, ha, him⟩ := mem_biUnion.mp hm
    obtain ⟨⟨z, y⟩, hzy, he⟩ := mem_image.mp him
    obtain ⟨hz, hy⟩ := mem_product.mp hzy
    dsimp [p, d]
    rw [← he] at hk ⊢
    dsimp at hk ⊢
    have hzw := hk.1
    subst z
    exact ⟨ha, hz, hy, hk.2.1, hk.2.2, rfl⟩
  have ep (i) := (spec i).1
  have ec (i) := edge_spec hX (ep i)
  have ua (i) : total w (p i).1 = d i - u := by rw [← (spec i).2.2.2.1]; abel
  have ub (i) : total w (p i).2 = d i - v := by rw [← (spec i).2.2.2.2.1]; abel
  have inj (i j) (hd : d i = d j) (he : p i = p j) : i = j := by
    apply f.injective
    exact Subtype.ext (Prod.ext he (Prod.ext
      ((spec i).2.2.2.2.2.trans (spec j).2.2.2.2.2.symm) hd))
  refine ⟨p, ep, ?_⟩
  intro i j k hij hjk hki
  have eqc : (p i).1 ∪ (p j).2 = (p k).1 ∪ (p k).2 := by
    apply eq_of_subset_of_card_le
    · intro x hx
      by_contra h
      have hxk : x ∈ third (p k) := mem_compl.mpr h
      rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp hki hxk hx
      · exact disjoint_left.mp hjk hx hxk
    · rw [card_union_of_disjoint (ec k).2.2.2, card_union_of_disjoint hij,
        (ec k).1, (ec k).2.1, (ec i).1, (ec j).2.1]
  have eqsum : total w (p i).1 + total w (p j).2 =
      total w (p k).1 + total w (p k).2 := by
    unfold total
    rw [← sum_union hij, ← sum_union (ec k).2.2.2, eqc]
  rw [ua, ub, ua, ub] at eqsum
  have har : d i + d j = d k + d k := by
    calc
      _ = (d i - u + (d j - v)) + (u + v) := by abel
      _ = _ := by rw [eqsum]; abel
  have dik := hap (spec i).2.2.1 (spec k).2.2.1 (spec j).2.2.1 har
  have djk : d j = d k := add_left_cancel (dik ▸ har : d k + d j = d k + d k)
  have dij := dik.trans djk.symm
  have safe (l) := mem_compl.mp (spec l).2.1
  have eb : (p i).2 = (p j).2 :=
    unique_part (fun h => safe i (mem_union.mpr (.inl (mem_union.mpr (.inl h))))) hij
      ((ec i).2.1.trans (ec j).2.1.symm) (by rw [ub, ub, dij])
  have ea : (p j).1 = (p i).1 :=
    unique_part (fun h => safe j (mem_union.mpr (.inl (mem_union.mpr (.inr h))))) hij.symm
      ((ec j).1.trans (ec i).1.symm) (by rw [ua, ua, dij])
  have ak : (p k).1 = (p i).1 :=
    unique_part (fun h => safe k (mem_union.mpr (.inr h))) hki
      ((ec k).1.trans (ec i).1.symm) (by rw [ua, ua, dik])
  have bk : (p k).2 = (p j).2 :=
    unique_part (fun h => safe k (mem_union.mpr (.inl (mem_union.mpr (.inl h)))))
      (ak.symm ▸ hij) ((ec k).2.1.trans (ec j).2.1.symm) (by rw [ub, ub, djk])
  exact ⟨inj i j dij (Prod.ext ea.symm eb), inj j k djk (Prod.ext (ea.trans ak.symm) bk.symm)⟩

end Hash

private theorem axes_card (n : ℕ) : Fintype.card (Axes n) = 6 * n := by
  simp [Axes]
  omega

private theorem arrange (p : Edge (Axes n)) (hp : p ∈ edges (Axes n) n) :
    ∃ e : Equiv.Perm (Axes n), ∀ x,
      (x ∈ p.1 → (e x).2 = 0) ∧ (x ∈ p.2 → (e x).2 = 1) ∧
        (x ∈ third p → (e x).2 = 2) := by
  obtain ⟨ha, hb, hc, hd⟩ := edge_spec (axes_card n) hp
  let col (x : Axes n) : Fin 3 := if x ∈ p.1 then 0 else if x ∈ p.2 then 1 else 2
  have hcol (x : Axes n) : (col x = 0 ↔ x ∈ p.1) ∧ (col x = 1 ↔ x ∈ p.2) ∧
      (col x = 2 ↔ x ∈ third p) := by
    by_cases hx : x ∈ p.1
    · have hy := disjoint_left.mp hd hx
      simp [col, hx, hy, third]
    · by_cases hy : x ∈ p.2 <;> simp [col, hx, hy, third]
  have h0 : Fintype.card {x // col x = 0} = 2 * n := by
    rw [Fintype.card_subtype]
    refine (congrArg Finset.card ?_).trans ha
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact (hcol x).1
  have h1 : Fintype.card {x // col x = 1} = 2 * n := by
    rw [Fintype.card_subtype]
    refine (congrArg Finset.card ?_).trans hb
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact (hcol x).2.1
  have h2 : Fintype.card {x // col x = 2} = 2 * n := by
    rw [Fintype.card_subtype]
    refine (congrArg Finset.card ?_).trans hc
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact (hcol x).2.2
  have hcard (i : Fin 3) : Fintype.card {x // col x = i} = Fintype.card (Fin (2 * n)) := by
    rw [Fintype.card_fin]
    fin_cases i
    exacts [h0, h1, h2]
  let g (i) := Fintype.equivOfCardEq (hcard i)
  let e : Equiv.Perm (Axes n) := (Equiv.sigmaFiberEquiv col).symm.trans
    ((Equiv.sigmaCongrRight g).trans
      ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)))
  exact ⟨e, fun x => ⟨(hcol x).1.mpr, (hcol x).2.1.mpr, (hcol x).2.2.mpr⟩⟩

private theorem separated_family {G : Type} [AddCommGroup G] [Fintype G]
    (hG : 6 * 2 ^ (4 * n) ≤ Fintype.card G) (D : Finset G)
    (hD : 2 * Fintype.card G ^ 2 * t ≤
      ((6 * n).choose (2 * n) * (4 * n).choose (2 * n)) * D.card)
    (hap : ThreeAPFree (D : Set G)) :
    ∃ e : Fin t → Equiv.Perm (Axes n), Separated e := by
  rw [← edges_card (axes_card n)] at hD
  obtain ⟨p, hp, he⟩ := extract (axes_card n) hG D hD hap
  choose e hh using fun i => arrange (p i) (hp i)
  refine ⟨e, fun i j k h => ?_⟩
  by_contra! hbad
  apply h
  apply he
  · exact disjoint_left.mpr fun x hx hy => (hbad x).1 ((hh i x).1 hx) ((hh j x).2.1 hy)
  · exact disjoint_left.mpr fun x hx hy => (hbad x).2.1 ((hh j x).2.1 hx) ((hh k x).2.2 hy)
  · exact disjoint_left.mpr fun x hx hy => (hbad x).2.2 ((hh k x).2.2 hx) ((hh i x).1 hy)

private def partitions (n : ℕ) := (6 * n).choose (2 * n) * (4 * n).choose (2 * n)

private theorem partitions_factorial (n : ℕ) :
    partitions n * (Nat.factorial (2 * n)) ^ 3 = Nat.factorial (6 * n) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 6 * n by omega)
  have g := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 4 * n by omega)
  rw [show 6 * n - 2 * n = 4 * n by omega, ← g, show 4 * n - 2 * n = 2 * n by omega] at h
  unfold partitions
  rw [← h]
  ring

private theorem partitions_growth (n : ℕ) (hn : 300 ≤ n) :
    partitions n * 700 ≤ partitions (n + 1) := by
  have ratio : 700 * (2 * n + 2) ^ 6 ≤ (6 * n + 1) ^ 6 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100 ^ 6)
    calc
      _ = (100 ^ 6 * 700) * (2 * n + 2) ^ 6 := by ring
      _ ≤ 299 ^ 6 * (2 * n + 2) ^ 6 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.factorial_pos (2 * (n + 1))) 3)
  rw [partitions_factorial]
  have hfac : Nat.factorial (2 * (n + 1)) ^ 3 ≤
      (2 * n + 2) ^ 6 * Nat.factorial (2 * n) ^ 3 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
    calc
      _ ≤ ((2 * n + 2) * ((2 * n + 2) * Nat.factorial (2 * n))) ^ 3 := by gcongr; omega
      _ = _ := by ring
  calc
    _ ≤ partitions n * 700 * ((2 * n + 2) ^ 6 * Nat.factorial (2 * n) ^ 3) :=
      Nat.mul_le_mul_left _ hfac
    _ = (700 * (2 * n + 2) ^ 6) * (partitions n * Nat.factorial (2 * n) ^ 3) := by ring
    _ ≤ (6 * n + 1) ^ 6 * Nat.factorial (6 * n) := by
      rw [partitions_factorial]
      exact Nat.mul_le_mul_right _ ratio
    _ ≤ _ := by
      rw [show 6 * (n + 1) = 6 * n + 6 by omega]
      have aux (k : ℕ) : (6 * n + 1) ^ k * Nat.factorial (6 * n) ≤ Nat.factorial (6 * n + k) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ]
          exact Nat.mul_le_mul (by omega) ih
      exact aux 6

private theorem many_partitions (m k : ℕ) (hm : 300 ≤ m) : 700 ^ k ≤ partitions (m + k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    unfold partitions
    change 0 < _ * _
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  | succ k ih =>
    rw [pow_succ, ← Nat.add_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (partitions_growth _ (by omega))

private theorem log_le_sq (n B : ℕ) (h : 4 * ((n : ℝ) + 1) * 0.6931471808 ≤ (B : ℝ) ^ 2) :
    Real.log ((3 * 16 ^ n : ℕ) : ℝ) ≤ (B : ℝ) ^ 2 := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hle : ((3 * 16 ^ n : ℕ) : ℝ) ≤ (16 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 16 by norm_num) n]
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  calc Real.log ((3 * 16 ^ n : ℕ) : ℝ) ≤ Real.log ((16 : ℝ) ^ (n + 1)) :=
        Real.log_le_log (by positivity) hle
    _ = ((n : ℝ) + 1) * (4 * Real.log 2) := by
        rw [Real.log_pow, h16]
        push_cast
        ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn]

private theorem roth_bound (K B : ℕ) (hK : Real.log K ≤ (B : ℝ) ^ 2) :
    K ≤ 3 ^ (4 * B) * rothNumberNat K := by
  have h1 := Behrend.roth_lower_bound (N := K)
  have hs : √(Real.log K) ≤ B := Real.sqrt_le_iff.mpr ⟨by positivity, hK⟩
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have he : Real.exp (4 * √(Real.log K)) ≤ 3 ^ (4 * B) := by
    calc Real.exp (4 * √(Real.log K)) ≤ Real.exp (((4 * B : ℕ) : ℝ) * 1) := by
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
      _ = Real.exp 1 ^ (4 * B) := Real.exp_natCast_mul _ 1
      _ ≤ 3 ^ (4 * B) := pow_le_pow_left₀ (Real.exp_pos 1).le h3 _
  have key : (K : ℝ) ≤ 3 ^ (4 * B) * rothNumberNat K := by
    have hpos := Real.exp_pos (4 * √(Real.log K))
    have hK' : (K : ℝ) =
        K * Real.exp (-4 * √(Real.log K)) * Real.exp (4 * √(Real.log K)) := by
      rw [mul_assoc, ← Real.exp_add, show -4 * √(Real.log K) + 4 * √(Real.log K) = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hK']
    calc _ ≤ (rothNumberNat K : ℝ) * Real.exp (4 * √(Real.log K)) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ ≤ (rothNumberNat K : ℝ) * 3 ^ (4 * B) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := mul_comm _ _
  exact_mod_cast key

private theorem separated_of (n K : ℕ) (hG : 6 * 2 ^ (4 * n) ≤ 2 * K + 1)
    (hD : 2 * (2 * K + 1) ^ 2 * 42 ^ n ≤ partitions n * rothNumberNat K) :
    ∃ e : Fin (42 ^ n) → Equiv.Perm (Axes n), Separated e := by
  let k : Fin (2 * K + 1) := ⟨K, by omega⟩
  have hk : addRothNumber (Finset.Iio k : Finset (Fin (2 * K).succ)) = rothNumberNat K :=
    Fin.addRothNumber_eq_rothNumberNat (n := 2 * K) (k := k) (by simp [k])
  obtain ⟨D, -, hcard, hap⟩ := addRothNumber_spec (Finset.Iio k : Finset (Fin (2 * K).succ))
  refine separated_family (G := Fin (2 * K + 1)) (by simpa using hG) D ?_ hap
  rw [Fintype.card_fin, hcard, hk]
  exact hD

private theorem group_size (n : ℕ) : 6 * 2 ^ (4 * n) ≤ 2 * (3 * 16 ^ n) + 1 := by
  have h : (2 : ℕ) ^ (4 * n) = 16 ^ n := by
    rw [pow_mul]
    norm_num
  omega

private theorem fiber_size (n k K B R P : ℕ) (hP : 700 ^ k ≤ P) (hR : K ≤ 3 ^ B * R)
    (hN : 2 * (2 * K + 1) ^ 2 * 42 ^ n * 3 ^ B ≤ 700 ^ k * K) :
    2 * (2 * K + 1) ^ 2 * 42 ^ n ≤ P * R := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by norm_num : 0 < 3) B)
  calc _ ≤ 700 ^ k * K := hN
    _ ≤ 700 ^ k * (3 ^ B * R) := Nat.mul_le_mul_left _ hR
    _ ≤ P * (3 ^ B * R) := Nat.mul_le_mul_right _ hP
    _ = P * R * 3 ^ B := by ring

private theorem numeric_main :
    2 * (2 * (3 * 16 ^ (300 + 200000)) + 1) ^ 2 * 42 ^ (300 + 200000) * 3 ^ (4 * 750) ≤
      700 ^ 200000 * (3 * 16 ^ (300 + 200000)) := by
  decide +kernel

private theorem exists_separated :
    ∃ e : Fin (42 ^ (300 + 200000)) → Equiv.Perm (Axes (300 + 200000)), Separated e :=
  separated_of _ _ (group_size _)
    (fiber_size _ _ _ _ _ _ (many_partitions 300 200000 le_rfl)
      (roth_bound _ 750 (log_le_sq (300 + 200000) 750 (by norm_num))) numeric_main)

end Helpers

/-- **Strassen's 1987 bound on the matrix multiplication exponent.** For every field $F$, the
square matrix multiplication exponent $\omega(F)$ of the arithmetic-circuit model satisfies
$\omega(F) \le 2.4785$.

Source: C15a [S1987], Strassen's laser-method bound `2.4785`. -/
public theorem strassen1987Upper :
    ∀ (F : Type u) [Field F],
      squareMatrixMultiplicationCircuitExponent F ≤
        ENNReal.ofReal ((24785 : ℝ) / 10000) := by
  intro F _
  obtain ⟨e, he⟩ := exists_separated
  exact of_laser_batch _ (by norm_num) (batch_of_separated F e he)

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
