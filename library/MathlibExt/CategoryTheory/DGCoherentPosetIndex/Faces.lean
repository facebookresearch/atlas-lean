/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Words

/-!
# The two faces at an internal vertex

On strings, the category face erases the vertex. The product of the prefix and suffix
marks the same vertex as a cut without erasing it.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open DGCoherentIndexModels

variable {J k : Type*} [Field k] [PartialOrder J] {a b : J} {m : ℕ}

/-- Deleting a vertex erases its entry in the internal list. -/
theorem interior_face (g : Generator J a b (m + 1)) (i : Fin (m + 1)) :
    interior (g.face i) = (interior g).eraseIdx i := by
  apply List.ext_getElem
  · simp [interior, List.length_eraseIdx, i.isLt]
  · intro j hj hj'
    simp only [interior, List.getElem_ofFn, List.getElem_eraseIdx, Generator.face,
      Function.comp_apply, Fin.succAboveOrderEmb_apply]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Nat.succ_lt_succ h
    · rw [Fin.succAbove_of_le_castSucc]
      · rfl
      · exact Nat.succ_le_succ (Nat.le_of_not_gt h)

private theorem interior_prefix (g : Generator J a b (m + 1)) (i : Fin (m + 1)) :
    interior (g.prefix i) = (interior g).take i := by
  apply List.ext_getElem
  · simp [interior]
  · intro j hj hj'
    simp only [List.getElem_take, interior, List.getElem_ofFn, Generator.prefix]
    rfl

private theorem interior_suffix (g : Generator J a b (m + 1)) (i : Fin (m + 1)) :
    interior (g.suffix i) = (interior g).drop (i + 1 : ℕ) := by
  apply List.ext_getElem
  · simp [interior]
  · intro j hj hj'
    simp only [interior, List.getElem_ofFn, List.getElem_drop, Generator.suffix]
    apply congrArg g.vertices
    apply Fin.ext
    simp
    omega

/-- A list of free vertices followed by the cut at its endpoint. -/
def block (l : List J) (b : J) : Strings k J := atom (l.map Sum.inl ++ [.inr b])

omit [PartialOrder J] in
private theorem block_cons (v : J) (l : List J) :
    block (k := k) (v :: l) b = atom [.inl v] * block l b :=
  map_mul (MonoidAlgebra.of k (FreeMonoid (J ⊕ J))) (.of (.inl v))
    (.ofList (l.map Sum.inl ++ [.inr b]))

omit [PartialOrder J] in
private theorem boundary_block (l : List J) (b : J) :
    boundary (block (k := k) l b) = ∑ i : Fin l.length, (-1 : ℤ) ^ i.val •
      (block (l.eraseIdx i) b - block (l.take i) l[i] * block (l.drop (i + 1)) b) := by
  induction l with
  | nil =>
    change boundary (atom [.inr b]) = _
    simpa using boundary_cut (k := k) b
  | cons v l ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, block_cons, boundary_free_mul, ih, Finset.mul_sum]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul, List.eraseIdx_zero,
      List.take_zero, zero_add, List.drop_succ_cons, List.drop_zero]
    change _ - _ - _ = _ - _ + _
    rw [sub_eq_add_neg (_ - _), ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [List.eraseIdx_cons_succ, List.take_succ_cons, block_cons,
      pow_succ, mul_neg_one, neg_smul, mul_smul_comm, mul_sub, mul_assoc]
    rfl

/-- Edges have zero boundary. -/
theorem boundary_edge (g : Generator J a b 0) : boundary (atom (k := k) (segment g)) = 0 := by
  simpa only [segment, interior, List.ofFn_zero, List.map_nil, List.nil_append] using
    boundary_cut (k := k) b

/-- The string boundary of a generator is the signed sum of its native faces minus its cuts. -/
theorem boundary_segment (g : Generator J a b (m + 1)) :
    boundary (atom (k := k) (segment g)) = ∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val •
      (atom (segment (g.face i)) - atom (segment (g.prefix i)) * atom (segment (g.suffix i))) := by
  have h := boundary_block (k := k) (interior g) b
  have hl : (interior g).length = m + 1 := List.length_ofFn
  refine h.trans (Fintype.sum_equiv (finCongr hl) _ _ fun i ↦ ?_)
  simp only [segment, interior_face, interior_prefix, interior_suffix, block]
  change _ = (-1 : ℤ) ^ i.val • _
  have hcut : (interior g)[i] = g.cutVertex ((finCongr hl) i) := by
    change (interior g)[i.val] = _
    simp only [interior, List.getElem_ofFn]
    rfl
  rw [hcut]
  rfl

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
