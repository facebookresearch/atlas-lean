/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.CoreCertificate

/-!
# Six-bit parent sets

Each of the three numbered reticulations has two ordered parents, giving six parent marks.
A natural number below 64 represents a subset of these marks, with one bit per mark.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalFast

open NormalForestCensus NormalCoreCensus

/-- One bit for each of the six marks. -/
abbrev Word := Fin 64

/-- The index of the bit recording a parent. -/
def index (a : Mark 3) : ℕ := 2 * a.1.val + a.2.val

/-- Test membership in a packed mark set. -/
def bit (s : Word) (a : Mark 3) : Bool := s.val.testBit (index a)

/-- Collect the six bits of a Boolean predicate in index order. -/
def pack (p : Mark 3 → Bool) : Word :=
  ⟨(p (0, 0)).toNat + 2 * ((p (0, 1)).toNat + 2 * ((p (1, 0)).toNat + 2 *
    ((p (1, 1)).toNat + 2 * ((p (2, 0)).toNat + 2 * (p (2, 1)).toNat)))), by
    have bd (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have h₀ := bd (p (0, 0))
    have h₁ := bd (p (0, 1))
    have h₂ := bd (p (1, 0))
    have h₃ := bd (p (1, 1))
    have h₄ := bd (p (2, 0))
    have h₅ := bd (p (2, 1))
    omega⟩

/-- The six mark positions in increasing bit order. -/
def allMarks : List (Mark 3) := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]

/-- The list of occupied positions in a packed set. -/
def members (s : Word) := allMarks.filter (bit s)

/-- The finite set represented by a word. -/
def decode (s : Word) := (members s).toFinset

private theorem all_nodup : allMarks.Nodup := by decide

private theorem all_mem : ∀ a : Mark 3, a ∈ allMarks := by decide +kernel

/-- Packing computes the characteristic function exactly. -/
theorem bit_pack : ∀ (p : Mark 3 → Bool) (a : Mark 3), bit (pack p) a = p a := by decide +kernel

private theorem pack_bit : ∀ s : Word, pack (bit s) = s := by decide +kernel

/-- Membership in the represented set is a single bit test. -/
theorem mem_decode {a : Mark 3} {s : Word} : a ∈ decode s ↔ bit s a = true := by
  simp [decode, members, all_mem]

/-- Two distinct words cannot encode the same finite set. -/
theorem decode_inj : Function.Injective decode := by
  intro s t he
  have eq : bit s = bit t := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [← mem_decode, ← mem_decode, he]
  rw [← pack_bit s, eq, pack_bit]

/-- Pack an arbitrary subset of the marks. -/
def encode (s : Finset (Mark 3)) : Word := pack (fun a => decide (a ∈ s))

/-- Decoding a packed finite set is inverse to encoding. -/
theorem decode_encode (s : Finset (Mark 3)) : decode (encode s) = s := by
  ext a
  simp [mem_decode, encode, bit_pack]

/-- Replace a word by the set difference from a subword. -/
def minus (a b : Word) : Word := Fin.ofNat 64 (a.val &&& (63 ^^^ b.val))

/-- Singleton word at the given mark. -/
def oneBit (a : Mark 3) : Word := Fin.ofNat 64 (2 ^ index a)

private theorem index_lt (m : Mark 3) : index m < 6 := by
  have h := m.1.isLt
  have g := m.2.isLt
  unfold index
  omega

private theorem bit_join_aux (a b : Word) (m : Mark 3) : bit (a ||| b) m =
    (bit a m || bit b m) := by
  change ((a.val ||| b.val) % 2^6).testBit _ = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or]
  simp only [index_lt, decide_true, Bool.true_and, bit]

private theorem bit_minus_aux (a b : Word) (m : Mark 3) : bit (minus a b) m =
    (bit a m && !(bit b m)) := by
  change ((a.val &&& ((2^6 - 1) ^^^ b.val)) % 2^6).testBit _ = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp only [index_lt, decide_true, Bool.true_and, Bool.true_xor, bit]

/-- Word union agrees with finite-set union. -/
theorem decode_join (a b : Word) : decode (a ||| b) = decode a ∪ decode b := by
  ext m
  simp only [Finset.mem_union, mem_decode, bit_join_aux, Bool.or_eq_true]

/-- Word difference agrees with finite-set difference. -/
theorem decode_minus (a b : Word) : decode (minus a b) = decode a \ decode b := by
  ext m
  simp [Finset.mem_sdiff, mem_decode, bit_minus_aux]

/-- A single bit represents just its mark. -/
theorem decode_single : ∀ a : Mark 3, decode (oneBit a) = {a} := by decide +kernel

/-- The zero word is the empty set. -/
theorem decode_zero : decode 0 = ∅ := by decide

/-- The list of positions de-duplicates without changing its length or sum. -/
theorem members_nodup (s : Word) : (members s).Nodup := all_nodup.filter _

end Domains.Biology.Phylogenetics.FewReticulation.NormalFast
