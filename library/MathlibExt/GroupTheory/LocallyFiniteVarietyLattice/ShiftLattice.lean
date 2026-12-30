/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ShiftReadout
public import Mathlib.Order.SupClosed

/-!
# Four generators of an infinite sublattice

Use the even and odd entries of a binary sequence as the two axes.
Join and meet with the axes, the diagonal, and the graph of the right
shift. After `r` steps the first `r` even entries vanish in every
readout. Conversely, in sufficiently many blocks a word realizing
the next even entry belongs to the subgroup at step `r`.
The assignment of weight one separates this subgroup from every later one.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

private def left : AddSubgroup Signals where
  carrier := {x | ∀ i, x (2 * i + 1) = 0}
  zero_mem' _ := rfl
  add_mem' := fun {x y} hx hy i => by rw [Pi.add_apply, hx, hy, add_zero]
  neg_mem' := fun {x} hx i => by rw [Pi.neg_apply, hx, neg_zero]

private def right : AddSubgroup Signals where
  carrier := {x | ∀ i, x (2 * i) = 0}
  zero_mem' _ := rfl
  add_mem' := fun {x y} hx hy i => by rw [Pi.add_apply, hx, hy, add_zero]
  neg_mem' := fun {x} hx i => by rw [Pi.neg_apply, hx, neg_zero]

private def diagonal : AddSubgroup Signals where
  carrier := {x | ∀ i, x (2 * i + 1) = x (2 * i)}
  zero_mem' _ := rfl
  add_mem' := fun {_ _} hx hy i => congrArg₂ (· + ·) (hx i) (hy i)
  neg_mem' := fun {_} hx i => congrArg Neg.neg (hx i)

private def shifted : AddSubgroup Signals where
  carrier := {x | x 1 = 0 ∧ ∀ i, x (2 * (i + 1) + 1) = x (2 * i)}
  zero_mem' := ⟨rfl, fun _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Pi.add_apply, hx.1, hy.1, add_zero],
    fun i => congrArg₂ (· + ·) (hx.2 i) (hy.2 i)⟩
  neg_mem' := fun {x} hx => ⟨by rw [Pi.neg_apply, hx.1, neg_zero],
    fun i => congrArg Neg.neg (hx.2 i)⟩

private def tail (r : ℕ) : AddSubgroup Signals where
  carrier := {x | ∀ i < r, x (2 * i) = 0}
  zero_mem' _ _ := rfl
  add_mem' := fun {x y} hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  neg_mem' := fun {x} hx i hi => by rw [Pi.neg_apply, hx i hi, neg_zero]

private def step {α : Type} [Lattice α] (A B D S X : α) : α :=
  A ⊓ (D ⊔ (B ⊓ (A ⊔ (S ⊓ (X ⊔ B)))))

private theorem advance_tail (r : ℕ) :
    step left right diagonal shifted (tail r) ≤ tail (r + 1) := by
  rintro x ⟨hx, h⟩
  obtain ⟨d, hd, y, ⟨hy, he⟩, rfl⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨a, ha, z, ⟨hz, hz'⟩, rfl⟩ := AddSubgroup.mem_sup.mp he
  obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hz'
  intro i hi
  have hs : (u + v) (2 * i + 1) = 0 := by
    cases i with
    | zero => exact hz.1
    | succ j =>
        rw [hz.2 j, Pi.add_apply, hu j (by omega), hv j, add_zero]
  have hh := hx i
  rw [Pi.add_apply d, Pi.add_apply a, ha i, hs, add_zero, add_zero, hd i] at hh
  rw [Pi.add_apply, hy i, hh, add_zero]

private def stage : ℕ → Subgroup Word
  | 0 => laws left
  | r + 1 => step (laws left) (laws right) (laws diagonal) (laws shifted) (stage r)

private theorem stage_bound (r : ℕ) : stage r ≤ laws (tail r) := by
  induction r with
  | zero => exact laws_mono (fun _ _ i hi => (Nat.not_lt_zero i hi).elim)
  | succ r ih =>
      have join {A B : Subgroup Word} {E F : AddSubgroup Signals}
          (ha : A ≤ laws E) (hb : B ≤ laws F) : A ⊔ B ≤ laws (E ⊔ F) :=
        (sup_le_sup ha hb).trans (laws_mono.le_map_sup _ _)
      have meet {A B : Subgroup Word} {E F : AddSubgroup Signals}
          (ha : A ≤ laws E) (hb : B ≤ laws F) : A ⊓ B ≤ laws (E ⊓ F) :=
        (inf_le_inf ha hb).trans_eq (laws_inf E F)
      rw [stage]
      refine le_trans ?_ (laws_mono (advance_tail r))
      exact meet le_rfl (join le_rfl (meet le_rfl (join le_rfl
        (meet le_rfl (join ih le_rfl)))))

private theorem next_mem {X : Subgroup Word} {x y z : Word} (hk : x ∈ X)
    (ha : x ∈ laws left) (hb : y ∈ laws right) (ha' : z ∈ laws left)
    (hs : x * y ∈ laws shifted) (hd : z * y ∈ laws diagonal) :
    z ∈ step (laws left) (laws right) (laws diagonal) (laws shifted) X := by
  let U := laws shifted ⊓ (X ⊔ laws right)
  have hxy : x * y ∈ U := ⟨hs, Subgroup.mul_mem_sup hk hb⟩
  have hy : y ∈ laws left ⊔ U := by
    simpa using Subgroup.mul_mem_sup ((laws left).inv_mem ha) hxy
  have hy' : y ∈ laws right ⊓ (laws left ⊔ U) := ⟨hb, hy⟩
  refine ⟨ha', ?_⟩
  simpa using Subgroup.mul_mem_sup hd ((laws right ⊓ (laws left ⊔ U)).inv_mem hy')

private theorem left_entry (r : ℕ) (c : K) : entry (2 * r) c ∈ left := by
  intro i
  exact ite_eq_right (by omega)

private theorem right_entry (r : ℕ) (c : K) : entry (2 * r + 1) c ∈ right := by
  intro i
  exact ite_eq_right (by omega)

private theorem diagonal_entry (r : ℕ) (c : K) :
    entry (2 * r) c + entry (2 * r + 1) c ∈ diagonal := by
  intro i
  simp only [Pi.add_apply, entry]
  split_ifs <;> first | omega | simp

private theorem shifted_entry (r : ℕ) (c : K) :
    entry (2 * r) c + entry (2 * (r + 1) + 1) c ∈ shifted := by
  constructor
  · simp only [Pi.add_apply, entry]
    split_ifs <;> first | omega | simp
  · intro i
    simp only [Pi.add_apply, entry]
    split_ifs <;> first | omega | simp

private theorem stage_witness (n r : ℕ) (hr : 2 * r + 1 < n) :
    ∃ w ∈ stage r, Realizes w (fun _ ρ => entry (2 * r) (weight n ρ)) := by
  induction r with
  | zero =>
      obtain ⟨x, hx⟩ := realizes_entry (n := n) (2 * 0) (by omega)
      exact ⟨x, (hx.mem_iff left).mpr (fun _ _ => left_entry 0 _), hx⟩
  | succ r ih =>
      obtain ⟨x, hk, hx⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := realizes_entry _ hr
      obtain ⟨z, hz⟩ := realizes_entry (n := n) (2 * (r + 1)) (by omega)
      refine ⟨z, ?_, hz⟩
      rw [stage]
      exact next_mem hk ((hx.mem_iff left).mpr fun _ _ => left_entry r _)
        ((hy.mem_iff right).mpr fun _ _ => right_entry (r + 1) _)
        ((hz.mem_iff left).mpr fun _ _ => left_entry (r + 1) _)
        (((hx.mul hy).mem_iff shifted).mpr fun _ _ => shifted_entry r _)
        (((hz.mul hy).mem_iff diagonal).mpr fun _ _ => diagonal_entry (r + 1) _)

private theorem distinct {r s : ℕ} (h : r < s) : stage r ≠ stage s := by
  let n := 2 * r + 2
  obtain ⟨x, hx, he⟩ := stage_witness n r (by omega)
  obtain ⟨ρ, hρ⟩ := weight_one n
  intro e
  have ht := (he.mem_iff (tail s)).mp (stage_bound s (e ▸ hx)) n ρ
  have hz := ht r h
  simp [entry, hρ] at hz

private def generators : Set (Subgroup Word) :=
  {laws left, laws right, laws diagonal, laws shifted}

private theorem in_closure (r : ℕ) : stage r ∈ latticeClosure generators := by
  have a : laws left ∈ latticeClosure generators := subset_latticeClosure (by simp [generators])
  have b : laws right ∈ latticeClosure generators := subset_latticeClosure (by simp [generators])
  have d : laws diagonal ∈ latticeClosure generators := subset_latticeClosure (by simp [generators])
  have s : laws shifted ∈ latticeClosure generators := subset_latticeClosure (by simp [generators])
  have p : IsSublattice (latticeClosure generators) := isSublattice_latticeClosure
  induction r with
  | zero => exact a
  | succ r ih =>
      rw [stage]
      exact p.infClosed a (p.supClosed d (p.infClosed b (p.supClosed a
        (p.infClosed s (p.supClosed ih b)))))

/-- Four additive restrictions give an injective sequence in the
lattice closure of their law subgroups. The construction uses the two
axes, the diagonal, and the graph of the shift. -/
theorem shift_sequence :
    ∃ A B D S : AddSubgroup Signals, ∃ f : ℕ → Subgroup Word, Function.Injective f ∧
      ∀ i, f i ∈ latticeClosure ({laws A, laws B, laws D, laws S} : Set (Subgroup Word)) := by
  refine ⟨left, right, diagonal, shifted, stage, ?_, in_closure⟩
  intro r s he
  exact le_antisymm (le_of_not_gt fun h => distinct h he.symm)
    (le_of_not_gt fun h => distinct h he)

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
