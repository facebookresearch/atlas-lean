/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Rule
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit

/-!
# The grid matrix on structured vertices

The vertices of the grid matrix of `valiantRule` are triples `(r, s, o)` of a row `r ≤ m`, a
column `s ≤ V` and an offset `o`, which is a fixed vertex `Sum.inl i` (`i < 9`) or vertex `j` of
ladder `ℓ`, `Sum.inr (ℓ, j)`. The equivalence `vtxEquiv` with `Fin (size)` is the row-major
numbering used by `GridRule.entry`, and `entry_vtxEquiv` computes the entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

-- Offsets of a cell: a fixed vertex `Sum.inl i` with $i < 9$, or `Sum.inr (ℓ, j)`, vertex
-- $j < k$ of ladder $\ell < 4$.
abbrev Off (k : ℕ) := Fin 9 ⊕ Fin 4 × Fin k

-- Vertices of the grid: triples $(r, s, o)$ of a row $r \le m$, a column $s \le V$ and an
-- offset $o$ (`Off k`).
abbrev Vtx (m V k : ℕ) := Fin (m + 1) × Fin (V + 1) × Off k

-- The kind of an offset: $i$ for the fixed vertex $i$, and $9 + \ell$ for a vertex of
-- ladder $\ell$.
def offKind {k : ℕ} : Off k → Fin 14
  | .inl i => ⟨i, by omega⟩
  | .inr (ℓ, _) => ⟨9 + ℓ, by omega⟩

-- The ladder index of an offset: $j$ for vertex $j$ of a ladder, $0$ for a fixed vertex.
def offIdx {k : ℕ} : Off k → ℕ
  | .inl _ => 0
  | .inr (_, j) => j

-- The numbering of the offsets of a cell by $\{0, \dots, 8 + 4k\}$: the fixed vertex $i$ gets
-- $i$, and vertex $j$ of ladder $\ell$ gets $9 + j + k \ell$.
def offEquiv (k : ℕ) : Off k ≃ Fin (9 + 4 * k) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem offEquiv_inl (k : ℕ) (i : Fin 9) : (offEquiv k (.inl i) : ℕ) = i := by
  simp [offEquiv]

theorem offEquiv_inr (k : ℕ) (ℓ : Fin 4) (j : Fin k) :
    (offEquiv k (.inr (ℓ, j)) : ℕ) = 9 + (j + k * ℓ) := by
  simp [offEquiv, finProdFinEquiv]

theorem valiantRule_blockSize (k : ℕ) : valiantRule.blockSize k = 9 + 4 * k := rfl

theorem kind_offEquiv (k : ℕ) (o : Off k) :
    valiantRule.kind k (offEquiv k o) = offKind o := by
  rcases o with i | ⟨ℓ, j⟩
  · have hi := i.2
    apply Fin.ext
    simp only [GridRule.kind, valiantRule, offEquiv_inl, offKind]
    split_ifs
    simp_all
  · have hj := j.2
    have hl := ℓ.2
    have : (9 + (↑j + k * ↑ℓ) - 9) / k = ℓ := by
      rw [show 9 + (↑j + k * ↑ℓ) - 9 = ↑j + k * ↑ℓ by omega, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hj, zero_add]
    apply Fin.ext
    simp only [GridRule.kind, valiantRule, offEquiv_inr, offKind]
    split_ifs <;> simp_all
    omega

theorem ladderIdx_offEquiv (k : ℕ) (o : Off k) :
    valiantRule.ladderIdx k (offEquiv k o) = offIdx o := by
  rcases o with i | ⟨ℓ, j⟩
  · have hi := i.2
    simp only [GridRule.ladderIdx, valiantRule, offEquiv_inl, offIdx]
    split_ifs
    simp_all
  · have hj := j.2
    simp only [GridRule.ladderIdx, valiantRule, offEquiv_inr, offIdx]
    rw [ite_eq_right (by omega),
      show 9 + (↑j + k * ↑ℓ) - 9 = ↑j + k * ↑ℓ by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]

-- The row-major numbering of the grid vertices: $(r, s, o)$ gets
-- $n + (9 + 4k)(s + (V + 1) r)$, where $n$ is the number of the offset $o$ under `offEquiv`.
def vtxEquiv (m V k : ℕ) : Vtx m V k ≃ Fin (valiantRule.size m V k) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (offEquiv k)).trans finProdFinEquiv)

theorem vtxEquiv_val (m V k : ℕ) (x : Vtx m V k) :
    (vtxEquiv m V k x : ℕ) =
      offEquiv k x.2.2 + (9 + 4 * k) * (x.2.1 + (V + 1) * x.1) := by
  simp [vtxEquiv]
  rfl

/-- **The grid matrix on structured vertices.** For a dense CNF formula $\varphi$ and
$m, V, k \in \mathbb{N}$, the vertices are the triples $(r, s, o)$ of a row $r \le m$, a column
$s \le V$ and an offset $o$, which is one of the fixed vertices $0, \dots, 8$ (of kinds
$0, \dots, 8$, ladder index $0$) or vertex $j < k$ of ladder $\ell < 4$ (of kind $9 + \ell$,
ladder index $j$). The Boolean entry from $(r, s, o)$ to $(r', s', o')$ is the entry rule of the
reduction applied to the slots of cells $(r, s)$ and $(r', s')$ of $\varphi$ (cell $(r, s)$ with
$r, s \ge 1$ carries slot $s - 1$ of clause $r - 1$, other cells are empty), the comparison
features of $(r, r')$ among $0, \dots, m$, of $(s, s')$ among $0, \dots, V$ and of the ladder
indices of $o$ and $o'$ among $0, \dots, k - 1$, and the kinds of $o$ and $o'$. -/
def vadj (φ : CNF) (m V k : ℕ) (x y : Vtx m V k) : Bool :=
  valRule (cellSlot φ x.1 x.2.1) (cellSlot φ y.1 y.2.1) (feat (m + 1) x.1 y.1)
    (feat (V + 1) x.2.1 y.2.1) (offKind x.2.2) (offKind y.2.2)
    (feat k (offIdx x.2.2) (offIdx y.2.2))

theorem entry_vtxEquiv (φ : CNF) (m V k : ℕ) (x y : Vtx m V k) :
    valiantRule.entry φ m V k (vtxEquiv m V k x) (vtxEquiv m V k y) = vadj φ m V k x y := by
  have key : ∀ z : Vtx m V k,
      (vtxEquiv m V k z : ℕ) % valiantRule.blockSize k = offEquiv k z.2.2 ∧
      (vtxEquiv m V k z : ℕ) / valiantRule.blockSize k / (V + 1) = z.1 ∧
      (vtxEquiv m V k z : ℕ) / valiantRule.blockSize k % (V + 1) = z.2.1 := by
    intro z
    have h1 := (offEquiv k z.2.2).2
    have h2 := z.2.1.2
    have hd : (vtxEquiv m V k z : ℕ) / valiantRule.blockSize k = z.2.1 + (V + 1) * z.1 := by
      rw [vtxEquiv_val, valiantRule_blockSize, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h1, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [vtxEquiv_val, valiantRule_blockSize, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · rw [hd, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
    · rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  obtain ⟨hx1, hx2, hx3⟩ := key x
  obtain ⟨hy1, hy2, hy3⟩ := key y
  simp only [GridRule.entry, hx1, hx2, hx3, hy1, hy2, hy3, kind_offEquiv, ladderIdx_offEquiv]
  rfl

section FeatLemmas

variable (n a b : ℕ)

@[simp] theorem feat_lt_true : (feat n a b).lt = true ↔ b < a := by simp [feat]
@[simp] theorem feat_lt_false : (feat n a b).lt = false ↔ ¬ b < a := by simp [feat]
@[simp] theorem feat_eq_true : (feat n a b).eq = true ↔ b = a := by simp [feat]
@[simp] theorem feat_eq_false : (feat n a b).eq = false ↔ b ≠ a := by simp [feat]
@[simp] theorem feat_succ_true : (feat n a b).succ = true ↔ b = a + 1 := by simp [feat]
@[simp] theorem feat_succ_false : (feat n a b).succ = false ↔ b ≠ a + 1 := by simp [feat]
@[simp] theorem feat_first_true : (feat n a b).first = true ↔ a = 0 := by simp [feat]
@[simp] theorem feat_first_false : (feat n a b).first = false ↔ a ≠ 0 := by simp [feat]
@[simp] theorem feat_last_true : (feat n a b).last = true ↔ a + 1 = n := by simp [feat]
@[simp] theorem feat_last_false : (feat n a b).last = false ↔ a + 1 ≠ n := by simp [feat]
@[simp] theorem feat_first'_true : (feat n a b).first' = true ↔ b = 0 := by simp [feat]
@[simp] theorem feat_first'_false : (feat n a b).first' = false ↔ b ≠ 0 := by simp [feat]
@[simp] theorem feat_last'_true : (feat n a b).last' = true ↔ b + 1 = n := by simp [feat]
@[simp] theorem feat_last'_false : (feat n a b).last' = false ↔ b + 1 ≠ n := by simp [feat]

end FeatLemmas

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
