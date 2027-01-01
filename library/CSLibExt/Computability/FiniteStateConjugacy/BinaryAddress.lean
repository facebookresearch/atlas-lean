/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.ProbeBlocks
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Group.Prod

/-!
# Two binary coordinates and a finite set of lamps

The bits arrive least significant first. Each flag records parity at the resolution of the
preceding address prefix. As the word grows, different sites eventually separate, so the full
family of transformations distinguishes both the translation and the lamp configuration.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

/-- A location on the integer grid. -/
abbrev Point := ℤ × ℤ

/-- The next bit of each coordinate. -/
abbrev Bits := Fin 2 × Fin 2

/-- A tagged site of the grid. -/
abbrev Site (C : Type) := Point × C

/-- An index consists of the lit sites and the cursor. -/
abbrev Index (C : Type) := Finset (Site C) × Point

/-- One address digit with a parity flag for each tag. -/
abbrev Digit (C : Type) := Bits × (C → ZMod 2)

/-- The low bit after adding a signed carry. -/
def bit (z : ℤ) (a : Fin 2) : Fin 2 := ⟨((z + a.val) % 2).toNat, by omega⟩

/-- Low bits of the translated digit. -/
def emit (z : Point) (b : Bits) : Bits := (bit z.1 b.1, bit z.2 b.2)

/-- The carries passed to the next digit by Euclidean division. -/
def nextCarry (z : Point) (b : Bits) : Point := ((z.1 + b.1.val) / 2, (z.2 + b.2.val) / 2)

/-- Translate a binary word, discarding the final carry. -/
def move (z : Point) : List Bits → List Bits
  | [] => []
  | b :: w => emit z b :: move (nextCarry z b) w

/-- The pair of carries after a prefix. -/
def carry (z : Point) (w : List Bits) := w.foldl nextCarry z

/-- Translation does not change the number of digits. -/
@[simp] theorem length_move (z : Point) (w : List Bits) : (move z w).length = w.length := by
  induction w generalizing z <;> simp_all [move]

/-- The last output depends on the carry after the earlier digits. -/
theorem move_snoc (z : Point) (w : List Bits) (b : Bits) :
    move z (w ++ [b]) = move z w ++ [emit (carry z w) b] := by
  induction w generalizing z with
  | nil => simp [move, carry]
  | cons a w ih => simp [move, ih, carry]

/-- Adding zero copies the digit. -/
@[simp] theorem emit_zero (b : Bits) : emit 0 b = b := by
  apply Prod.ext <;> apply Fin.ext <;> simp [emit, bit] <;> omega

/-- A zero carry stays zero. -/
@[simp] theorem nextCarry_zero (b : Bits) : nextCarry 0 b = 0 := by
  apply Prod.ext <;> simp [nextCarry] <;> omega

/-- Translation by zero copies the whole word. -/
@[simp] theorem move_zero (w : List Bits) : move 0 w = w := by
  induction w <;> simp_all [move]

/-- A zero initial carry remains zero for every prefix. -/
@[simp] theorem carry_zero (w : List Bits) : carry 0 w = 0 := by
  induction w <;> simp_all [carry]

/-- Two successive additions give the digit of their sum. -/
theorem emit_add (p z : Point) (b : Bits) : emit p (emit z b) = emit (p + z) b := by
  apply Prod.ext <;> apply Fin.ext <;> simp [emit, bit] <;> omega

private theorem next_add (p z : Point) (b : Bits) :
    nextCarry p (emit z b) + nextCarry z b = nextCarry (p + z) b := by
  apply Prod.ext <;> simp [nextCarry, emit, bit] <;> omega

/-- The carries for consecutive translations add. -/
theorem carry_add (p z : Point) (w : List Bits) :
    carry p (move z w) + carry z w = carry (p + z) w := by
  induction w generalizing p z with
  | nil => rfl
  | cons b w ih =>
    change carry (nextCarry p (emit z b)) (move (nextCarry z b) w) +
      carry (nextCarry z b) w = carry (nextCarry (p + z) b) w
    rw [ih, next_add]

/-- Word translations compose by addition, including negative coordinates. -/
theorem move_add (p z : Point) (w : List Bits) : move p (move z w) = move (p + z) w := by
  induction w generalizing p z with
  | nil => rfl
  | cons b w ih => simp only [move, emit_add, ih, next_add]

/-- The first `k` bits of the two coordinates. -/
def address (k : ℕ) (p : Point) := move p (List.replicate k 0)

/-- A truncated address has the requested length. -/
@[simp] theorem length_address (k : ℕ) (p : Point) : (address k p).length = k := by
  simp [address]

/-- Translating a truncated address gives the address of the translated point. -/
theorem move_address (z : Point) (k : ℕ) (p : Point) :
    move z (address k p) = address k (z + p) := move_add ..

private theorem small_zero (k : ℕ) (z : Point) (hx : z.1.natAbs < k) (hy : z.2.natAbs < k)
    (h : address k z = address k 0) : z = 0 := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    simp only [address, List.replicate_succ, move, emit_zero, nextCarry_zero, List.cons.injEq] at h
    have h₁ := congrArg (fun b : Bits => b.1.val) h.1
    have h₂ := congrArg (fun b : Bits => b.2.val) h.1
    simp [emit, bit] at h₁ h₂
    by_cases hk : k = 0
    · apply Prod.ext <;> simp <;> omega
    have ih' := ih (nextCarry z 0) (by simp [nextCarry]; omega) (by simp [nextCarry]; omega) h.2
    simp [nextCarry, Prod.ext_iff] at ih'
    apply Prod.ext <;> simp <;> omega

/-- An address length strictly larger than both absolute coordinate differences suffices
to distinguish two points. -/
theorem address_inj {k : ℕ} {p z : Point} (hx : (p.1 - z.1).natAbs < k)
    (hy : (p.2 - z.2).natAbs < k) (h : address k p = address k z) : p = z := by
  have he := congrArg (move (-z)) h
  rw [move_address, move_address, neg_add_cancel, neg_add_eq_sub] at he
  exact sub_eq_zero.mp (small_zero k (p - z) hx hy he)

variable {C : Type} [DecidableEq C]

/-- Parity of the lamps for each tag at a given truncated address. -/
def mask (A : Finset (Site C)) (u : List Bits) (c : C) : ZMod 2 :=
  ∑ a ∈ A, if u = address u.length a.1 ∧ c = a.2 then 1 else 0

private theorem mask_at (A : Finset (Site C)) (p : Point) (c : C) (k : ℕ)
    (hk : ∀ a ∈ A, address k p = address k a.1 → p = a.1) :
    mask A (address k p) c = if (p, c) ∈ A then 1 else 0 := by
  unfold mask
  simp only [length_address]
  have hz (a : Site C) (ha : a ∈ A) (hne : a ≠ (p, c)) :
      (if address k p = address k a.1 ∧ c = a.2 then (1 : ZMod 2) else 0) = 0 := by
    apply ite_eq_right
    exact fun h => hne (Prod.ext (hk a ha h.1).symm h.2.symm)
  by_cases h : (p, c) ∈ A
  · rw [Finset.sum_eq_single_of_mem (p, c) h hz]
    simp [h]
  · rw [Finset.sum_eq_zero fun a ha => hz a ha (by rintro rfl; contradiction), ite_eq_right h]

/-- The address track of a word. -/
def bits (x : List (Digit C)) := x.map Prod.fst

/-- For each digit translate the address and add the lamp mask of the strictly preceding
output address to its flags. -/
def probe (i : Index C) : List (Digit C) → List (Digit C) :=
  List.reverseRec (motive := fun _ => List (Digit C)) [] fun w a out =>
    out ++ [(emit (carry i.2 (bits w)) a.1, a.2 + mask i.1 (move i.2 (bits w)))]

/-- The empty input has no output. -/
@[simp] theorem probe_nil (i : Index C) : probe i [] = [] := by simp [probe]

/-- The next flag update uses the address before reading the new digit. -/
theorem probe_snoc (i : Index C) (w : List (Digit C)) (a : Digit C) :
    probe i (w ++ [a]) = probe i w ++
      [(emit (carry i.2 (bits w)) a.1, a.2 + mask i.1 (move i.2 (bits w)))] := by
  simp only [probe, List.reverseRec_concat]

/-- The address part is independent of the flags. -/
@[simp] theorem bits_probe (i : Index C) (w : List (Digit C)) :
    bits (probe i w) = move i.2 (bits w) := by
  induction w using List.reverseRecOn with
  | nil => simp [bits, move]
  | append_singleton w a ih =>
    rw [probe_snoc]
    simp only [bits, List.map_append, List.map_singleton, move_snoc] at ih ⊢
    rw [ih]

/-- A probe preserves length. -/
@[simp] theorem length_probe (i : Index C) (w : List (Digit C)) :
    (probe i w).length = w.length := by
  simpa [bits] using congrArg List.length (bits_probe i w)

/-- A probe preserves every prefix. -/
theorem prefix_probe (i : Index C) (w v : List (Digit C)) : probe i w <+: probe i (w ++ v) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v a ih =>
    rw [← List.append_assoc, probe_snoc]
    exact ih.trans (List.prefix_append ..)

private theorem read_mask (A B : Finset (Site C)) (z : Point)
    (h : probe (A, z) = probe (B, z)) (u : List Bits) : mask A u = mask B u := by
  let w : List (Digit C) := (move (-z) u).map fun b => (b, 0)
  have hw : move z (bits w) = u := by simp [w, bits, Function.comp_def, move_add]
  have he := congrFun h (w ++ [(0, 0)])
  rw [probe_snoc, probe_snoc, congrFun h w] at he
  simpa [hw] using List.append_cancel_left he

/-- Distinct cursors or distinct finite lamp sets give different maps of words. -/
theorem probe_injective : Function.Injective (probe (C := C)) := by
  rintro ⟨A, z⟩ ⟨B, q⟩ h
  have hz : z = q := by
    let k := (z.1 - q.1).natAbs + (z.2 - q.2).natAbs + 1
    let w : List (Digit C) := List.replicate k (0, 0)
    have he := congrArg bits (congrFun h w)
    rw [bits_probe, bits_probe] at he
    apply address_inj (k := k) (by unfold k; omega) (by unfold k; omega)
    simpa [bits, w, address] using he
  subst q
  suffices A = B by rw [this]
  ext ⟨p, c⟩
  let size (a : Site C) := (p.1 - a.1.1).natAbs + (p.2 - a.1.2).natAbs
  let k := (A ∪ B).sup size + 1
  have hk (a : Site C) (ha : a ∈ A ∪ B) (he : address k p = address k a.1) : p = a.1 := by
    have hs : size a < k := Nat.lt_succ_of_le (Finset.le_sup ha)
    unfold size at hs
    exact address_inj (by omega) (by omega) he
  have he := congrFun (read_mask A B z h (address k p)) c
  rw [mask_at A p c k (fun a ha => hk a (Finset.mem_union_left _ ha)),
    mask_at B p c k (fun a ha => hk a (Finset.mem_union_right _ ha))] at he
  by_cases ha : (p, c) ∈ A <;> by_cases hb : (p, c) ∈ B <;>
    simp_all only [↓reduceIte, iff_self, one_ne_zero, zero_ne_one]

end Cslib.FiniteStateConjugacy
