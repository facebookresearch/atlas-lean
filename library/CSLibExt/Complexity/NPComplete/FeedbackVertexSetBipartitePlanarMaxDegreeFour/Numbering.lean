/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Transfer
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Enumeration
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Assignment

/-!
# Numbering a rectangular board

The order inside a cell is fixed once and for all. The cell index is the column plus the
width times the row. Within a disk, use the local number of each fan site.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Sum List FeedbackVertexSet

/-- The fixed set of offsets for the 24 positions per variable and three per clause. -/
public abbrev Offset := ((Var × Fin 12) × Bool) ⊕ (Row × Fin 3)

/-- The board vertex type for dimensions `m` and `n`. -/
public abbrev Disk (m n : ℕ) := Board.Node (Index m n × Var) (Index m n × Row)

variable {m n : ℕ}

/-- Collect the cell index of each board vertex into the first component. -/
@[expose] public def unpack : Disk m n ≃ Index m n × Offset where
  toFun
    | inl (((z, x), i), b) => (z, inl ((x, i), b))
    | inr ((z, c), j) => (z, inr (c, j))
  invFun
    | (z, inl ((x, i), b)) => inl (((z, x), i), b)
    | (z, inr (c, j)) => inr ((z, c), j)
  left_inv := by rintro (u | v) <;> rfl
  right_inv := by rintro ⟨z, u | v⟩ <;> rfl

/-- The order used for the offsets in every cell. -/
@[expose] public noncomputable def offsets : List Offset := Finset.univ.toList

/-- Row-major enumeration of all cells in the board. -/
@[expose] public def cells (m n : ℕ) : List (Index m n) := finRange m ×ˢ finRange n

/-- The full list of board vertices by cell and offset. -/
@[expose] public noncomputable def nodes (m n : ℕ) : List (Disk m n) :=
  (cells m n ×ˢ offsets).map unpack.symm

/-- Number of sites before subdividing the links. -/
@[expose] public def sites (m n : ℕ) := m * n * Fintype.card Offset * 11

/-- Number a site by the index of its disk followed by its local index. -/
@[expose] public noncomputable def number : Fan.Site (Disk m n) ≃ Fin (sites m n) :=
  ((unpack.trans ((finProdFinEquiv.prodCongr (Fintype.equivFin Offset)).trans
    finProdFinEquiv)).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The arithmetic form of the site number for a row, column, disk offset and local index. -/
@[expose] public noncomputable def label (n i j : ℕ) (o : Offset) (k : Fin 11) :=
  k.val + 11 * ((Fintype.equivFin Offset o).val + Fintype.card Offset * (j + n * i))

/-- The explicit arithmetic label is the value of the numbering equivalence. -/
public theorem numbered (z : Index m n) (o : Offset) (k : Fin 11) :
    (number (unpack.symm (z, o), k)).val = label n z.1.val z.2.val o k := by
  change (finProdFinEquiv (finProdFinEquiv
    (finProdFinEquiv (unpack (unpack.symm (z, o))).1,
      Fintype.equivFin Offset (unpack (unpack.symm (z, o))).2), k)).val = _
  rw [Equiv.apply_symm_apply, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val,
    finProdFinEquiv_apply_val]
  rfl

/-- The integer links of a matrix, in the order used to number the middle vertices. -/
@[expose] public noncomputable def pairs (M : Matrix m n) : List (ℕ × ℕ) :=
  (board M).links (nodes m n) (fun t => (number t).val)

private theorem lists (M : Matrix m n) : Fan.Lists (board M).wiring (sites m n) (pairs M) := by
  apply Board.lists_links _ _ _ _ number
  · exact ((nodup_finRange _).product (nodup_finRange _)).product
      (Finset.nodup_toList _) |>.map unpack.symm.injective
  · intro u
    refine List.mem_map.mpr ⟨unpack u, ?_, unpack.symm_apply_apply _⟩
    have ho {A : Type} [Fintype A] (o : A) : o ∈ Finset.univ.toList := by simp
    obtain ⟨⟨i, j⟩, o⟩ := unpack u
    rw [mem_product, cells, mem_product]
    exact ⟨⟨mem_finRange i, mem_finRange j⟩, ho o⟩

/-- The numbered feedback instance for raw flags arranged in a grid of `m` rows and
`n` columns. The row and column counts will be read from unary headers. -/
@[expose] public noncomputable def instanceOf (m n : ℕ) (bits : List Bool) :
    FeedbackVertexSetInstance :=
  Fan.pack (sites m n) (limit (matrix m n bits)) (pairs (matrix m n bits))

open Classical in
/-- On a nonempty grid of positive width containing the padded bits of a dense formula,
the numbered instance satisfies all the graph and bound restrictions. It is feasible exactly
when the formula is satisfiable, provided no clause exceeds the width. -/
public theorem correct {φ : Cslib.Complexity.DenseSAT.CNF} (hφ : ∀ c ∈ φ, c.length ≤ n)
    (hm : 0 < φ.length) (hn : 0 < n) :
    let i := instanceOf φ.length n (DominatingSetPartialGrid.Construction.paddedBits n φ)
    ((FeedbackVertexSet.WellFormed i ∧ (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 4) ∧
      (Graph i).IsBipartite ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
      (FeedbackVertexSetFeasible i ↔ ∃ a, Cslib.Complexity.DenseSAT.cnfSat φ a) := by
  let M := matrix φ.length n (DominatingSetPartialGrid.Construction.paddedBits n φ)
  have h := valid_pack M hm hn (lists M)
  exact ⟨h.1, h.2.trans (padded_iff hφ hm hn)⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
