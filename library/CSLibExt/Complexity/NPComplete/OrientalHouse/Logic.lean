/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Computability.Complexity.CookLevin.Hardness
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

/-!
# Dense clauses as an array of two-input programs

Run a variable down each column and a clause accumulator across each row.
At a crossing the inputs, in order, are west and north. The outputs, in
order, are south and east. The program uses only duplication and NAND on
adjacent lanes. Its final swap lets the variable continue south unchanged,
without return wiring. The west boundary is false and the east boundary is
true, so even a row without literals imposes the correct constraint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Logic

open Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

/-- Exactly one of the three incident signals is active. -/
def One (a b c : Bool) := a.toNat + b.toNat + c.toNat = 1

/-- Three ternary constraints suffice for an ordered NAND with a free middle input. -/
theorem nand : ∀ x y z : Bool, (∃ a b c t : Bool,
    One (!x) a b ∧ One t b c ∧ One (!y) c a ∧ z = !a) ↔ z = !(x && y) := by
  unfold One
  decide

/-- The operation at a zero-based lane index. -/
inductive Op
  | dup (j : ℕ)
  | nand (j : ℕ)
  deriving DecidableEq

open Op

/-- Execute a single instruction. Reject nonexistent lanes and more than five live wires. -/
def act (v : List Bool) : Op → Option (List Bool)
  | .dup j => if j < v.length ∧ v.length < 5 then
      some (v.take j ++ v.getD j false :: v.drop j) else none
  | .nand j => if j + 1 < v.length ∧ v.length ≤ 5 then
      some (v.take j ++ (!(v.getD j false && v.getD (j + 1) false)) :: v.drop (j + 2)) else none

/-- Duplicate both operands and their middle NAND to implement XOR. -/
def xorOps (j : ℕ) : List Op :=
  [.dup j, .dup (j + 2), .nand (j + 1), .dup (j + 1), .nand j, .nand (j + 1), .nand j]

/-- Three in-place XORs swap the two signals. -/
def swapOps : List Op :=
  [.dup 1] ++ xorOps 0 ++ [.dup 0] ++ xorOps 1 ++ [.dup 1] ++ xorOps 0

/-- Incorporate the literal, if present, before swapping. -/
def program (mask : Option Bool) : List Op :=
  match mask with
  | none => swapOps
  | some sign => [.dup 1, .dup 0, .nand 0] ++
      (if sign then [.dup 1, .nand 1] else []) ++ [.nand 0] ++ swapOps

/-- Ordered execution at the intersection of one variable and one clause. -/
def run (mask : Option Bool) (west north : Bool) := (program mask).foldlM act [west, north]

/-- All three programs respect the five-wire bound and preserve the variable. -/
theorem run_eq (mask : Option Bool) (a x : Bool) :
    run mask a x = some [x, a || (mask == some x)] := by
  rcases mask with _ | (_ | _) <;> cases a <;> cases x <;> decide +kernel

/-- Read the positive and negative flag for one position of the padded table. -/
def maskAt (n : ℕ) (bits : List Bool) (i j : ℕ) : Option Bool :=
  let k := i * (2 * n) + 2 * j
  if bits.getD k false then some true else if bits.getD (k + 1) false then some false else none

/-- Only the sign flags, not the length of the unpadded clause, are used at a crossing. -/
theorem mask_eq {φ : CNF} {n : ℕ} (hw : ∀ c ∈ φ, c.length ≤ n)
    {i j : ℕ} (hi : i < φ.length) (hj : j < n) (b : Bool) :
    maskAt n (paddedBits n φ) i j = some b ↔ (φ[i])[j]? = some (some b) := by
  have pos := getD_paddedBits hw hi (k := 2 * j) (by omega)
  have neg := getD_paddedBits hw hi (k := 2 * j + 1) (by omega)
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at pos
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
    ← Nat.add_assoc] at neg
  simp only [maskAt, pos, neg, decide_true, show decide (1 = (0 : ℕ)) = false by decide]
  cases b <;> split_ifs <;> grind

/-- Existence of consistent assignments to all the horizontal and vertical wires.
The outer north and south boundaries are unrestricted. -/
def ArraySat (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ (h v : ℕ → ℕ → Bool), ∀ i, i < m → h i 0 = false ∧ h i n = true ∧
    ∀ j, j < n → run (maskAt n bits i j) (h i j) (v i j) = some [v (i + 1) j, h i (j + 1)]

private def scan (n : ℕ) (bits : List Bool) (a : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => scan n bits a i j || (maskAt n bits i j == some (a j))

private theorem scan_iff (n : ℕ) (bits : List Bool) (a : ℕ → Bool) (i k : ℕ) :
    scan n bits a i k = true ↔ ∃ j < k, maskAt n bits i j = some (a j) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, Bool.or_eq_true, ih, beq_iff_eq]
    constructor
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by omega, hm⟩
      · exact ⟨k, by omega, hm⟩
    · rintro ⟨j, hj, hm⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact .inl ⟨j, lt, hm⟩
      · exact .inr hm

/-- Each horizontal row independently tests its clause on the shared column values. -/
theorem array_iff (m n : ℕ) (bits : List Bool) : ArraySat m n bits ↔
    ∃ a : ℕ → Bool, ∀ i < m, ∃ j < n, maskAt n bits i j = some (a j) := by
  constructor
  · rintro ⟨h, v, wires⟩
    have eq (i) (hi : i < m) (j) (hj : j < n) :
        v i j = v (i + 1) j ∧
        (h i j || (maskAt n bits i j == some (v i j))) = h i (j + 1) := by
      simpa only [run_eq, Option.some.injEq, List.cons.injEq, and_true] using
        (wires i hi).2.2 j hj
    have col (i) (hi : i ≤ m) (j) (hj : j < n) : v i j = v 0 j := by
      induction i with
      | zero => rfl
      | succ i ih => exact (eq i hi j hj).1.symm.trans (ih (by omega))
    refine ⟨v 0, fun i hi => (scan_iff _ _ _ _ _).mp ?_⟩
    have row (k) (hk : k ≤ n) : scan n bits (v 0) i k = h i k := by
      induction k with
      | zero => exact (wires i hi).1.symm
      | succ k ih =>
        rw [scan, ih (by omega), ← col i hi.le k hk]
        exact (eq i hi k hk).2
    exact (row n le_rfl).trans (wires i hi).2.1
  rintro ⟨a, ha⟩
  refine ⟨scan n bits a, fun _ => a, fun i hi =>
    ⟨rfl, (scan_iff ..).mpr (ha _ hi), fun j _ => ?_⟩⟩
  rw [run_eq, scan]

/-- The answer on an arbitrary dense input, including a ragged last clause or
an empty conjunction, is exactly satisfiability of the padded array. -/
theorem dense_iff (w : List Bool) : denseSatDec w = true ↔
    ArraySat (decodeCNF w).length (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w)) := by
  classical
  rw [denseSatDec, decide_eq_true_eq, array_iff]
  have hw := decodeCNF_clause_length_le w
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, b, h, e⟩ := ha _ (List.getElem_mem hi)
    have hj := (List.getElem?_eq_some_iff.mp h).choose.trans_le (hw _ (List.getElem_mem hi))
    refine ⟨j, hj, (mask_eq hw hi hj _).mpr ?_⟩
    simpa only [List.getD_eq_getElem?_getD, e, Option.getD_some] using h
  rintro ⟨a, ha⟩
  refine ⟨List.ofFn (fun j : Fin (w.length / 2) => a j), fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j, hj, h⟩ := ha i hi
  exact ⟨j, a j, (mask_eq hw hi hj _).mp h, by
    rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn]⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Logic
