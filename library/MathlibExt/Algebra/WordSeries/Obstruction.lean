/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.WordSeries.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# An obstruction to a skew field embedding

The cycle matrix factors through three coordinates. Realize its columns and rows by
one-letter series. Their matrix product vanishes off the diagonal, but the switch of two
edges on each diagonal block leaves a nonzero coefficient there. Over a division ring we
could invert these four diagonal entries, violating the rank condition.
-/

namespace WordSeries.Series

open Block Finset

private def letterCoeff (i : Block) (f : Idx → Bit) : Word → Bit
  | [(j, t)] => if j = i then f t else 0
  | _ => 0

private def letter (i : Block) (f : Idx → Bit) (hf : ∑ t, f t = 0) : Series where
  coeff := letterCoeff i f
  support := by
    rintro (_ | ⟨⟨j, t⟩, _ | ⟨z, s⟩⟩) h
    · rfl
    · exact (h (.singleton _)).elim
    · rfl
  parity := by
    rintro (_ | ⟨x, p⟩) j (_ | ⟨y, s⟩) _
    · simp only [List.nil_append, letterCoeff, sum_ite_irrel, hf, sum_const_zero, ite_self]
    all_goals simp [letterCoeff]

private theorem letter_length (i f hf w) (h : (letter i f hf).coeff w ≠ 0) :
    w.length = 1 := by
  rcases w with _ | ⟨⟨j, t⟩, _ | ⟨z, s⟩⟩
  · exact (h rfl).elim
  · rfl
  · exact (h rfl).elim

private theorem pair_zero (i f hf j g hg w) (hw : w.length ≠ 2) :
    (letter i f hf * letter j g hg).coeff w = 0 := by
  by_cases ok : Valid w
  swap
  · exact support _ _ ok
  rw [mul_coeff _ _ ok, conv]
  apply sum_eq_zero
  intro k _
  by_cases h : (letter i f hf).coeff (w.take k) = 0
  · rw [h, zero_mul]
  have ha := letter_length _ _ _ _ h
  have hb : (letter j g hg).coeff (w.drop k) = 0 := by
    by_contra he
    have e := letter_length _ _ _ _ he
    rw [List.length_drop] at e
    rw [List.length_take] at ha
    omega
  rw [hb, mul_zero]

private theorem pair (i f hf j g hg) (x y : Letter) (ok : Valid [x, y]) :
    (letter i f hf * letter j g hg).coeff [x, y] =
      (if x.1 = i then f x.2 else 0) * (if y.1 = j then g y.2 else 0) := by
  rw [mul_coeff _ _ ok, conv]
  obtain ⟨k, r⟩ := x
  obtain ⟨l, t⟩ := y
  simp [sum_range_succ, letter, letterCoeff]

private def column (k : Fin 3) (r : Idx) : Bit := if r = k.castSucc ∨ r = 3 then 1 else 0

private theorem column_sum : ∀ k, ∑ r, column k r = 0 := by decide

private theorem row_sum : ∀ r, ∑ t, cycle r t = 0 := by decide

private def X : Matrix Idx (Fin 3) Series :=
  fun i k => letter (left i) (column k) (column_sum k)

private def Y : Matrix (Fin 3) Idx Series :=
  fun k j => letter (right j) (cycle k.castSucc) (row_sum _)

private theorem product_entry (i j : Idx) (x y : Letter) (ok : Valid [x, y]) :
    ((X * Y) i j).coeff [x, y] =
      if x.1 = left i ∧ y.1 = right j then cycle x.2 y.2 else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [X, Y, add_coeff, pair _ _ _ _ _ _ x y ok]
  have factor : ∀ r t, column 0 r * cycle 0 t + column 1 r * cycle 1 t +
      column 2 r * cycle 2 t = cycle r t := by decide
  by_cases h : x.1 = left i <;> by_cases k : y.1 = right j <;> simp [h, k, factor]

private theorem off_diagonal {i j : Idx} (hne : i ≠ j) : (X * Y) i j = 0 := by
  apply ext_valid
  intro w hw
  rw [zero_coeff]
  by_cases h : w.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp h
    rw [product_entry i j x y hw]
    split
    · rename_i he
      obtain ⟨u, r⟩ := x
      obtain ⟨v, t⟩ := y
      obtain ⟨rfl, rfl⟩ := he
      have ha := (List.isChain_cons_cons.mp hw).1
      simpa [adjacent, allows, hne] using ha
    · rfl
  · rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [X, Y, add_coeff, pair_zero _ _ _ _ _ _ _ h, add_zero]

private theorem diagonal_ne (i : Idx) : (X * Y) i i ≠ 0 := by
  let w : Word := [(left i, 0), (right i, 0)]
  have hw : Valid w := by
    apply List.isChain_cons_cons.mpr
    refine ⟨?_, .singleton _⟩
    simp only [adjacent, decide_true]
    decide
  intro h
  have e := product_entry i i _ _ hw
  rw [h, zero_coeff] at e
  simp [cycle] at e

/-- No unital homomorphism from this series ring to a division ring is injective. -/
public theorem not_injective {D : Type*} [DivisionRing D] (f : Series →+* D) :
    ¬ Function.Injective f := by
  intro hf
  let z (i : Idx) := f ((X * Y) i i)
  have hn (i) : z i ≠ 0 := (map_ne_zero_iff f hf).mpr (diagonal_ne i)
  have eq : Matrix.diagonal (fun i => (z i)⁻¹) * X.map f * Y.map f = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      exact (inv_mul_cancel₀ (hn i)).trans (ite_eq_left rfl).symm
    · rw [off_diagonal h, map_zero, mul_zero, ite_eq_right h]
  exact (by decide : ¬ 4 ≤ 3) (rankCondition_iff_matrix.mp (inferInstance : RankCondition D)
    3 4 _ _ eq)

end WordSeries.Series
