/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Routing

/-!
# Adjacent operations in a fixed-width strip

Up to five live wires have centers 12, 36, 60, 84 and 108 in a strip of width 128.
To operate at index `j`, carry the earlier wires straight past the operation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- Contacts in the 128-column strip, with one initial column and enough final
padding to fit the standard lanes for a list of at most five bits. -/
def bundle (v : List Bool) := padContacts 1 (127 - 24 * v.length) (tracks v)

/-- A 128-column strip implements the list function `f` on inputs of length `n`,
producing outputs of length `m` with the same lane convention. -/
structure Computes (p : Block) (n m : ℕ) (f : List Bool → List Bool) : Prop where
  width : p.width = 128
  length : ∀ v : List Bool, v.length = n → (f v).length = m
  drive : p.Drives (fun v : List Bool => v.length = n) bundle (fun v => bundle (f v))

/-- Two fixed-width strips compose when their live wire counts agree. -/
theorem Computes.stack {p q : Block} {n m k : ℕ} {f g : List Bool → List Bool}
    (hp : p.Computes n m f) (hq : q.Computes m k g) :
    (p.stack q).Computes n k (g ∘ f) :=
  ⟨hp.width, fun v hv => hq.length _ (hp.length v hv),
    hp.drive.stack hq.drive (hp.width.trans hq.width.symm) f hp.length (fun _ _ => rfl)⟩

/-- Extend a block on the left by `j` straight lanes and pad for a total of `n` lanes.
For a positive-height block of width `24 * (n - j)` with `j ≤ n ≤ 5`, this gives width 128. -/
def extendLanes (p : Block) (j n : ℕ) :=
  (((lanes 24 11 11 j).copies (p.height - 1)).beside p).border 1 (127 - 24 * n)

private theorem extend_size {p : Block} {j n : ℕ} (hh : 0 < p.height)
    (hw : 24 * j + p.width = 24 * n) (hn : n ≤ 5) :
    (p.extendLanes j n).height = p.height ∧ (p.extendLanes j n).width = 128 := by
  simp only [extendLanes, border, beside, copies_height, copies_width, lanes_height, lanes_width,
    blanks, one_mul]
  omega

private theorem extend_drive {α : Type} {P : α → Prop} {p : Block} {u v : α → Contacts}
    (h : p.Drives P u v) (j n : ℕ) :
    (p.extendLanes j n).Drives (fun a : List Bool × α => a.1.length = j ∧ P a.2)
      (fun a => padContacts 1 (127 - 24 * n) (tracks a.1 ++ u a.2))
      (fun a => padContacts 1 (127 - 24 * n) (tracks a.1 ++ v a.2)) := by
  have h₀ := (lanes_drive (w := 24) (x := 11) (by decide) 11 j).copies (p.height - 1)
  exact (h₀.beside h (by
    rw [copies_height, lanes_height, one_mul]
    have := h.realizes.positive
    omega)).border _ _

private theorem long {n : ℕ} (a b : List Bool) (h : a.length + b.length = n) :
    padContacts 1 (127 - 24 * n) (tracks a ++ tracks b) = bundle (a ++ b) := by
  simp [bundle, tracks, wires, h]

private theorem short {n : ℕ} (a b : List Bool) (h : a.length + b.length + 1 = n)
    (hn : n ≤ 5) : padContacts 1 (127 - 24 * n) (tracks a ++ (tracks b ++ List.replicate 24 none)) =
      bundle (a ++ b) := by
  have he : 127 - 24 * (a.length + b.length) = 24 + (127 - 24 * n) := by omega
  simp only [bundle, List.length_append, he, padContacts, List.replicate_add, tracks, wires,
    List.flatMap_append, List.append_assoc]

/-- Duplicate the bit at index `j`, placing the extra copy before the original.
An out-of-range index appends false. -/
def dupAt (j : ℕ) (v : List Bool) : List Bool :=
  v.take j ++ (v.drop j).headD false :: v.drop j

/-- Replace bits at `j` and `j+1` by their NAND, leaving the other bits in order.
Missing operands default to false. -/
def nandAt (j : ℕ) (v : List Bool) : List Bool :=
  let u := v.drop j
  v.take j ++ (!(u.headD false && u.tail.headD false)) :: u.tail.tail

/-- Specialize `List.cons_head_tail` to the nonempty suffix at a valid wire index. -/
private theorem split_at {v : List Bool} {j : ℕ} (hj : j < v.length) :
    (v.drop j).headD false :: (v.drop j).tail = v.drop j := by
  have h : v.drop j ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head h]
  exact List.cons_head_tail h

/-- Duplicate the bit after `j` untouched wires, with `k` further wires to its right.
The resulting `j + k + 2` wires must fit in five lanes. -/
theorem dup_computes (j k : ℕ) (hn : j + k + 2 ≤ 5) :
    ((splitFirst k).extendLanes j (j + k + 2)).Computes (j + k + 1) (j + k + 2) (dupAt j) := by
  obtain ⟨hw, hh, _⟩ := operation_size k
  refine ⟨(extend_size (by omega) (by omega) hn).2, ?_, ?_⟩
  · intro v hv
    simp only [dupAt, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  apply (extend_drive (split_drive k) j (j + k + 2)).reindex
    (fun v => (v.take j, (v.drop j).headD false, (v.drop j).tail))
  · intro v hv
    simp only [List.length_take, List.length_tail, List.length_drop, true_and]
    omega
  · rintro ⟨u, a, v⟩ ⟨hu, _, hv⟩
    refine ⟨u ++ a :: v, by simp [hu, hv]; omega, ?_⟩
    rw [← hu, List.take_left, List.drop_left]
    rfl
  · intro a b ha hb he
    simp only [Prod.mk.injEq] at he
    have e : a.drop j = b.drop j := by
      calc
        _ = _ := (split_at (v := a) (j := j) (by omega)).symm
        _ = _ := congrArg₂ List.cons he.2.1 he.2.2
        _ = _ := split_at (by omega)
    simpa using congrArg₂ (· ++ ·) he.1 e
  · intro v hv
    have e := split_at (v := v) (j := j) (by omega)
    dsimp only
    rw [e, short _ _ (by simp; omega) hn, List.take_append_drop]
  · intro v hv
    have e := split_at (v := v) (j := j) (by omega)
    dsimp only
    rw [e, long _ _ (by simp; omega)]
    rfl

/-- Apply `List.cons_head_tail` via `split_at` twice when two operands remain. -/
private theorem take_two {v : List Bool} {j : ℕ} (hj : j + 1 < v.length) :
    (v.drop j).headD false :: (v.drop j).tail.headD false :: (v.drop j).tail.tail =
      v.drop j := by
  rw [List.tail_drop, split_at hj, ← List.tail_drop, split_at (by omega)]

/-- Apply NAND after `j` untouched wires and before `k` further wires, when all
`j + k + 2` original wires fit in the strip. -/
theorem nand_computes (j k : ℕ) (hn : j + k + 2 ≤ 5) :
    ((mergeFirst k).extendLanes j (j + k + 2)).Computes (j + k + 2) (j + k + 1) (nandAt j) := by
  obtain ⟨_, _, hw, hh⟩ := operation_size k
  refine ⟨(extend_size (by omega) (by omega) hn).2, ?_, ?_⟩
  · intro v hv
    simp only [nandAt, List.length_append, List.length_cons, List.length_take, List.length_drop,
      List.length_tail]
    omega
  apply (extend_drive (merge_drive k) j (j + k + 2)).reindex
    (fun v => (v.take j, ((v.drop j).headD false, (v.drop j).tail.headD false),
      (v.drop j).tail.tail))
  · intro v hv
    simp only [List.length_take, List.length_tail, List.length_drop]
    omega
  · rintro ⟨u, ⟨a, b⟩, v⟩ ⟨hu, hv⟩
    refine ⟨u ++ a :: b :: v, by simp [hu, hv]; omega, ?_⟩
    rw [← hu, List.take_left, List.drop_left]
    rfl
  · intro a b ha hb he
    simp only [Prod.mk.injEq] at he
    have e : a.drop j = b.drop j := by
      calc
        _ = _ := (take_two (v := a) (j := j) (by omega)).symm
        _ = _ := congrArg₂ List.cons he.2.1.1 (congrArg₂ List.cons he.2.1.2 he.2.2)
        _ = _ := take_two (by omega)
    simpa using congrArg₂ (· ++ ·) he.1 e
  · intro v hv
    have e := take_two (v := v) (j := j) (by omega)
    dsimp only
    rw [e, long _ _ (by simp; omega), List.take_append_drop]
  · intro v hv
    dsimp only
    rw [short _ _ (by simp; omega) hn]
    rfl

/-- A straight row for any number of live wires up to five. -/
def idle (n : ℕ) := (lanes 24 11 11 n).padRow 1 (127 - 24 * n)

/-- A straight row preserves the list of `n ≤ 5` wires. -/
theorem idle_computes {n : ℕ} (hn : n ≤ 5) : (idle n).Computes n n id where
  width := by simp only [idle, padRow, beside, blanks, lanes_width]; omega
  length := fun _ h => h
  drive := by
    apply ((lanes_drive (w := 24) (x := 11) (by decide) 11 n).padRow
      (lanes_height ..) 1 (127 - 24 * n)).congr <;> intro v hv <;> simp [bundle, tracks, hv]

/-- The extended duplication, NAND and identity blocks have heights two, five and
one. These heights are independent of the input bits. -/
theorem heights (j k : ℕ) :
    ((splitFirst k).extendLanes j (j + k + 2)).height = 2 ∧
    ((mergeFirst k).extendLanes j (j + k + 2)).height = 5 ∧ (idle j).height = 1 := by
  obtain ⟨_, h₁, _, h₂⟩ := operation_size k
  simp only [extendLanes, border, beside, copies_height, blanks, lanes_height, h₁, h₂, idle,
    padRow]
  decide

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
