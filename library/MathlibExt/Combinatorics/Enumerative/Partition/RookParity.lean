/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Transpose pairing and Durfee arms for max-rook parity

The pairing counts fixed diagrams modulo two for every rook number. The arm construction
parametrizes those self-conjugate diagrams by the parts outside their Durfee square.
-/

namespace MetaMathlibExt

open Finset YoungDiagram

namespace RookParity

private theorem rook_transpose (μ : YoungDiagram) :
    boardMaxRookNumber μ.transpose.cells = boardMaxRookNumber μ.cells := by
  apply eq_of_forall_le_iff
  intro k
  rw [le_boardMaxRookNumber_iff_hasStaircase, le_boardMaxRookNumber_iff_hasStaircase]
  simp only [HasStaircase, mem_transpose, Prod.swap_prod_mk]
  exact ⟨fun h i j hij ↦ h j i (by omega), fun h i j hij ↦ h j i (by omega)⟩

/-- Young diagrams with fixed size `n` and max-rook number `k`. -/
public abbrev Diagram (k n : ℕ) :=
  {μ : YoungDiagram // μ.card = n ∧ boardMaxRookNumber μ.cells = k}

private def diagramEquiv (k n : ℕ) :
    Diagram k n ≃ {p : Nat.Partition n // partitionMaxRookNumber p = k} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (YoungDiagram.equivPartition.subtypeEquiv (fun μ ↦ by
      change boardMaxRookNumber μ.1.cells = k ↔
        partitionMaxRookNumber (μ.1.toPartition μ.2) = k
      rw [partitionMaxRookNumber, partitionFerrersBoard_eq_cells, ofPartition_toPartition]))

/-- Transpose a diagram without changing its size or max-rook number. -/
public def transposeDiagram (k n : ℕ) (μ : Diagram k n) : Diagram k n :=
  ⟨μ.1.transpose, by simpa [rook_transpose] using μ.2⟩

/-- Diagrams of fixed size and max-rook number left unchanged by transposition. -/
public abbrev FixedDiagram (k n : ℕ) := (transposeDiagram k n).fixedPoints

/-- A diagram is fixed by the transpose operation exactly when its Young diagram is self-
conjugate. -/
public theorem mem_fixedDiagram_iff {k n : ℕ} (μ : Diagram k n) :
    μ ∈ FixedDiagram k n ↔ μ.1.transpose = μ.1 :=
  ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- The number of partitions of `n` with max-rook number `k` is congruent modulo two to the
number of self-conjugate diagrams of size `n` and max-rook number `k`. -/
public theorem maxRookPartitionCount_modEq_card_fixedDiagram (k n : ℕ) :
    maxRookPartitionCount k n ≡ Nat.card (FixedDiagram k n) [MOD 2] := by
  classical
  let _ : Fintype (Diagram k n) := Fintype.ofEquiv _ (diagramEquiv k n).symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := transposeDiagram k n) (by
    funext μ
    change transposeDiagram k n (transposeDiagram k n μ) = μ
    exact Subtype.ext (transpose_transpose _))
  rw [Nat.card_eq_fintype_card]
  convert h using 1
  unfold maxRookPartitionCount
  rw [← Fintype.card_coe, Fintype.card_congr (diagramEquiv k n)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ by simp))


-- The entries of the list are the excesses of the first rows over the Durfee square.
private def topRows (l : List ℕ) (hl : l.SortedGE) : YoungDiagram :=
  ofRowLens (l.map (l.length + ·)) (by
    rw [List.sortedGE_iff_getElem_ge_getElem_of_le]
    intro i j hi hj hij
    simpa using Nat.add_le_add_left (hl.getElem_ge_getElem_of_le
      (hi := by simpa using hi) (hj := by simpa using hj) hij) l.length)

/-- Build a self-conjugate diagram from the decreasing arm lengths to the right of its
Durfee square. -/
public def shape (l : List ℕ) (hl : l.SortedGE) : YoungDiagram :=
  topRows l hl ⊔ (topRows l hl).transpose

private theorem mem_topRows {l : List ℕ} {hl : l.SortedGE} {i j : ℕ} :
    (i, j) ∈ topRows l hl ↔ i < l.length ∧ j < l.length + l.getD i 0 := by
  by_cases hi : i < l.length
  · simp [topRows, mem_ofRowLens, hi]
  · simp [topRows, mem_ofRowLens, hi]

/-- A cell is in the arm diagram exactly when it lies in a top row or its transpose. -/
public theorem mem_shape {l : List ℕ} {hl : l.SortedGE} {i j : ℕ} :
    (i, j) ∈ shape l hl ↔
      (i < l.length ∧ j < l.length + l.getD i 0) ∨
        (j < l.length ∧ i < l.length + l.getD j 0) := by
  simp only [shape, mem_sup, mem_transpose, Prod.swap_prod_mk, mem_topRows]

/-- The diagram reconstructed from its Durfee square and arms is self-conjugate. -/
public theorem shape_transpose (l : List ℕ) (hl : l.SortedGE) :
    (shape l hl).transpose = shape l hl := by
  ext ⟨i, j⟩
  simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_shape, or_comm]

/-- A row through the Durfee square has length equal to the square side plus its arm length. -/
public theorem rowLen_shape {l : List ℕ} {hl : l.SortedGE} {i : ℕ} (hi : i < l.length) :
    (shape l hl).rowLen i = l.length + l.getD i 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_shape]
  omega

/-- A self-conjugate diagram with Durfee side `d` is reconstructed from `d` decreasing arms. -/
public theorem exists_shape {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (d : ℕ) (hcore : ∀ i < d, d ≤ μ.rowLen i) (hmiss : (d, d) ∉ μ) :
    ∃ (l : List ℕ) (hl : l.SortedGE), l.length = d ∧ shape l hl = μ := by
  let l := List.ofFn fun i : Fin d ↦ μ.rowLen i - d
  have hlen : l.length = d := List.length_ofFn
  have hl : l.SortedGE := by
    rw [List.sortedGE_iff_getElem_ge_getElem_of_le]
    intro i j hi hj hij
    simpa only [l, List.getElem_ofFn] using
      Nat.sub_le_sub_right (μ.rowLen_anti j i hij) d
  have hrow {i : ℕ} (hi : i < d) : l.length + l.getD i 0 = μ.rowLen i := by
    have he : l.getD i 0 = μ.rowLen i - d := by
      rw [List.getD_eq_getElem _ _ (by rwa [hlen])]
      simp only [l, List.getElem_ofFn]
    rw [he, hlen]
    have := hcore i hi
    omega
  have hswap (i j : ℕ) : (j, i) ∈ μ ↔ (i, j) ∈ μ := by
    conv_rhs => rw [← hsymm, mem_transpose, Prod.swap_prod_mk]
  refine ⟨l, hl, hlen, ?_⟩
  ext ⟨i, j⟩
  simp only [mem_cells, mem_shape, hlen]
  constructor
  · rintro (⟨hi, hj⟩ | ⟨hj, hi⟩)
    · apply mem_iff_lt_rowLen.mpr
      rwa [← hrow hi, hlen]
    · apply (hswap i j).mp
      apply mem_iff_lt_rowLen.mpr
      rwa [← hrow hj, hlen]
  · intro h
    by_cases hi : i < d
    · exact Or.inl ⟨hi, by rw [← hlen, hrow hi]; exact mem_iff_lt_rowLen.mp h⟩
    · have hj : j < d := by
        by_contra! hj
        exact hmiss (μ.up_left_mem (by omega) hj h)
      exact Or.inr ⟨hj, by
        rw [← hlen, hrow hj]
        exact mem_iff_lt_rowLen.mp ((hswap i j).mpr h)⟩

private theorem card_topRows (l : List ℕ) (hl : l.SortedGE) :
    (topRows l hl).card = l.length * l.length + l.sum := by
  rw [← sum_rowLens_eq_card, topRows, rowLens_ofRowLens_eq_self]
  · have hsum (xs : List ℕ) (d : ℕ) : (xs.map (d + ·)).sum = xs.length * d + xs.sum := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
        omega
    exact hsum l l.length
  · simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    have := List.length_pos_of_mem hx
    omega

/-- The cell count is the size of the Durfee square plus twice the total arm length. -/
public theorem card_shape (l : List ℕ) (hl : l.SortedGE) :
    (shape l hl).card = l.length * l.length + 2 * l.sum := by
  have hi : (topRows l hl ⊓ (topRows l hl).transpose).cells =
      range l.length ×ˢ range l.length := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_inf, mem_transpose, Prod.swap_prod_mk, mem_topRows, mem_product,
      mem_range]
    omega
  have h := card_union_add_card_inter (topRows l hl).cells ((topRows l hl).transpose.cells)
  rw [← cells_sup, ← cells_inf, hi, card_product, card_range] at h
  change (shape l hl).card + l.length * l.length =
    (topRows l hl).card + (topRows l hl).transpose.card at h
  rw [card_transpose, card_topRows] at h
  omega

/-- Equal arm lists reconstruct equal diagrams independently of their sortedness proofs. -/
public theorem shape_congr {l l' : List ℕ} {hl : l.SortedGE} {hl' : l'.SortedGE}
    (h : l = l') : shape l hl = shape l' hl' := by
  subst l'
  rfl

/-- The diagram determines the arm list. -/
public theorem shape_injective {l l' : List ℕ} {hl : l.SortedGE} {hl' : l'.SortedGE}
    (hshape : shape l hl = shape l' hl') : l = l' := by
  have hdiag {m m' : List ℕ} {hm : m.SortedGE} {hm' : m'.SortedGE}
      (h : shape m hm = shape m' hm') : ¬ m.length < m'.length := by
    intro hlt
    have hmem : (m.length, m.length) ∈ shape m' hm' := mem_shape.2 (Or.inl ⟨hlt, by omega⟩)
    rw [← h, mem_shape] at hmem
    omega
  have hlen : l.length = l'.length :=
    le_antisymm (not_lt.1 (hdiag hshape.symm)) (not_lt.1 (hdiag hshape))
  apply List.ext_getElem hlen
  intro i hi hi'
  have h := congrArg (fun μ : YoungDiagram ↦ μ.rowLen i) hshape
  simp only [rowLen_shape hi, rowLen_shape hi', hlen,
    List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  omega

end RookParity
end MetaMathlibExt
