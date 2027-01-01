/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.PRAMRouting

/-!
# Serving sorted reads in two banks

Seed the first request for each address. At each doubling distance, copy everything to
the other bank, then selectively overwrite from a permutation of the old bank. Each old
slot is read at most once per round even if both a copy and a shifted copy are needed.
-/

@[expose] public section

namespace Cslib.Parallel.PRAM.Routing

variable {α : Type*} {p : ℕ}

/-- Position `i` in the lower or upper half of the first `2 * p` cells. -/
def bank (b : Bool) (i : Fin p) : ℕ := if b then p + i.val else i.val

/-- The bank holding replies after the given number of doublings. -/
def side : ℕ → Bool
  | 0 => false
  | j + 1 => !side j

/-- Both banks lie below the first shifted data address. -/
theorem bank_lt (b : Bool) (i : Fin p) : bank b i < 2 * p := by
  unfold bank
  split <;> omega

/-- Within one bank different positions address different cells. -/
theorem bank_injective (b : Bool) : Function.Injective (bank (p := p) b) := by
  intro i j h
  apply Fin.ext
  cases b <;> simpa [bank] using h

private theorem other_bank (b : Bool) (i j : Fin p) : bank (!b) i ≠ bank b j := by
  cases b <;> simp only [bank, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] <;> omega

/-- Read from `src` and, where enabled, copy to the processor's position in bank `b`. -/
def transfer (src : Fin p → ℕ) (b : Bool) (enable : Fin p → Bool) : PramProg α p where
  readAddr := src
  compute _ := id
  writeAddr i := if enable i then some (bank b i) else none

private theorem transfer_crew (src : Fin p → ℕ) (b : Bool) (e : Fin p → Bool) :
    CREW (transfer (α := α) src b e) := by
  intro i j h
  simp only [transfer] at *
  split at h <;> split at h <;> simp_all [bank_injective b |>.eq_iff]

private theorem transfer_slot (m : ℕ → α) (src : Fin p → ℕ) (b : Bool)
    (e : Fin p → Bool) (i : Fin p) :
    stepCRCW m (transfer src b e) (bank b i) = if e i then m (src i) else m (bank b i) := by
  split
  · rename_i hi
    exact stepCRCW_of_crew m (transfer_crew src b e) (i := i) (by simp [transfer, hi])
  · rename_i hi
    apply stepCRCW_of_no_writer
    intro j
    simp [transfer, (bank_injective b).eq_iff]
    grind

private theorem transfer_preserves (m : ℕ → α) (src : Fin p → ℕ) (b : Bool)
    (e : Fin p → Bool) (a : ℕ) (h : ∀ i : Fin p, bank b i ≠ a) :
    stepCRCW m (transfer src b e) a = m a := by
  apply stepCRCW_of_no_writer
  intro i
  simp [transfer, h i]

/-- Read one data cell per marked position. Unmarked positions read unused upper slots. -/
def seed (x : Fin p → ℕ) : PramProg α p :=
  transfer (fun i => if first x i then 2 * p + x i else bank true i) false (first x)

/-- At distance `d`, accept the cyclic read only if it is in bounds and has the same tag. -/
def accepts (x : Fin p → ℕ) (d : ℕ) (i : Fin p) : Bool :=
  decide (d ≤ i.val ∧ x (back p d i) = x i)

/-- Processor `i` reads position `π i` in bank `b`. If `e i` is true, it copies that
value to position `i` in the opposite bank. -/
def shift (b : Bool) (π : Equiv.Perm (Fin p)) (e : Fin p → Bool) : PramProg α p :=
  transfer (fun i => bank b (π i)) (!b) e

/-- Seed the replies and perform `j` doublings, each in two rounds. -/
def broadcast (x : Fin p → ℕ) : ℕ → List (PramProg α p)
  | 0 => [seed x]
  | j + 1 => broadcast x j ++
    [shift (side j) (Equiv.refl _) (fun _ => true),
     shift (side j) (back p (2 ^ j)) (accepts x (2 ^ j))]

/-- The seed costs one round and each doubling costs two. -/
theorem broadcast_length (x : Fin p → ℕ) (j : ℕ) :
    (broadcast (α := α) x j).length = 2 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [broadcast, ih, Nat.mul_succ, Nat.add_assoc]

/-- An exclusive round that writes only below `2 * p` and reads either there or at
a shifted request from `x`. -/
def ReadRound (x : Fin p → ℕ) (r : PramProg α p) : Prop :=
  EREW r ∧ SeparateBanks r ∧
  (∀ i a, r.writeAddr i = some a → a < 2 * p) ∧
  (∀ i, r.readAddr i < 2 * p ∨ ∃ j, r.readAddr i = 2 * p + x j)

private theorem shift_round (x : Fin p → ℕ) (b : Bool) (π : Equiv.Perm (Fin p))
    (e : Fin p → Bool) : ReadRound x (shift (α := α) b π e) := by
  refine ⟨⟨(bank_injective b).comp π.injective, transfer_crew _ _ _⟩, ?_, ?_, ?_⟩
  · intro i j
    simp [shift, transfer, other_bank]
  · intro i a ha
    simp only [shift, transfer, Option.ite_none_right_eq_some, Option.some.injEq] at ha
    obtain ⟨_, rfl⟩ := ha
    exact bank_lt _ _
  · exact fun i => Or.inl (bank_lt b (π i))

/-- With monotone tags, every round of the broadcast is exclusive, and only the two
banks and shifted requested cells are accessed. -/
theorem broadcast_round {x : Fin p → ℕ} (hx : Monotone x) (j : ℕ)
    (r : PramProg α p) (hr : r ∈ broadcast x j) : ReadRound x r := by
  induction j with
  | zero =>
    simp only [broadcast, List.mem_singleton] at hr
    subst r
    refine ⟨⟨?_, transfer_crew _ _ _⟩, ?_, ?_, ?_⟩
    · intro i k h
      simp only [seed, transfer, bank, ↓reduceIte] at h
      split at h <;> split at h
      · rename_i hi hk
        have he : x i = x k := by omega
        exact le_antisymm (first_le hx hi he) (first_le hx hk he.symm)
      all_goals omega
    · intro i k
      simp [seed, transfer, bank]
      split <;> omega
    · intro i a ha
      simp only [seed, transfer, Option.ite_none_right_eq_some, Option.some.injEq] at ha
      obtain ⟨_, rfl⟩ := ha
      exact bank_lt _ _
    · intro i
      simp only [seed, transfer]
      split
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl (bank_lt _ _)
  | succ j ih =>
    simp only [broadcast, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | rfl | rfl
    · exact ih h
    · exact shift_round ..
    · exact shift_round ..

private theorem double_slot (m : ℕ → α) (x : Fin p → ℕ) (b : Bool) (d : ℕ) (i : Fin p) :
    let c : PramProg α p := shift b (Equiv.refl _) (fun _ => true)
    let s : PramProg α p := shift b (back p d) (accepts x d)
    stepCRCW (stepCRCW m c) s (bank (!b) i) =
      if accepts x d i then m (bank b (back p d i)) else m (bank b i) := by
  dsimp only [shift]
  rw [transfer_slot, transfer_slot, transfer_preserves _ _ _ _ _ (fun k => other_bank b k _)]
  simp

/-- After `j` doublings, positions less than `2 ^ j` from a marked position in the
same run have the correct initial value. Tags must be monotone. -/
theorem broadcast_slot {x : Fin p → ℕ} (hx : Monotone x) (m : ℕ → α) (j : ℕ)
    {b i : Fin p} (hb : first x b) (hi : b ≤ i) (he : x b = x i)
    (hd : i.val < b.val + 2 ^ j) :
    run (broadcast x j) m (bank (side j) i) = m (2 * p + x i) := by
  induction j generalizing i with
  | zero =>
    have eq : i = b := by simp only [pow_zero] at hd; omega
    subst i
    simp [run, broadcast, side, seed, transfer_slot, hb]
  | succ j ih =>
    rw [broadcast, run, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      side, double_slot]
    rw [Nat.pow_succ] at hd
    split
    · rename_i h
      obtain ⟨hl, hx'⟩ := of_decide_eq_true h
      have hv := back_val (i := i) hl
      have he' := he.trans hx'.symm
      have hle := first_le hx hb he'
      rw [← hx']
      exact ih hle he' (by omega)
    · rename_i h
      apply ih hi he
      by_contra! hge
      have hv := back_val (i := i) (d := 2 ^ j) (by omega)
      apply h
      exact decide_eq_true ⟨by omega, (hx.eq_of_ge_of_le he (by omega) (by omega)).trans he⟩

/-- For monotone requests, after `clog 2 p` doublings every sorted position has its
initial data value and all original data cells are unchanged. -/
theorem broadcast_correct {x : Fin p → ℕ} (hx : Monotone x) (m : ℕ → α) :
    let j := Nat.clog 2 p
    let out := run (broadcast x j) m
    (∀ i, out (bank (side j) i) = m (2 * p + x i)) ∧
      ∀ a, out (2 * p + a) = m (2 * p + a) := by
  intro j out
  constructor
  · intro i
    obtain ⟨b, hb, hi, he⟩ := representative x i
    have hp : p ≤ 2 ^ j := Nat.le_pow_clog (by decide) _
    exact broadcast_slot hx m j hb hi he (by omega)
  · intro a
    suffices h : ∀ (l : List (PramProg α p)), (∀ r ∈ l, ReadRound x r) →
        ∀ v, run l v (2 * p + a) = v (2 * p + a) from h _ (broadcast_round hx j) m
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons r l ih =>
      intro hl v
      rw [run, List.foldl_cons, ← run, ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))]
      apply stepCRCW_of_no_writer
      intro i hw
      have := (hl r List.mem_cons_self).2.2.1 i _ hw
      omega

end Cslib.Parallel.PRAM.Routing
