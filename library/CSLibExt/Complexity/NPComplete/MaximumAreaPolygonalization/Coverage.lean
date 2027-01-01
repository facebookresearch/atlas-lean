/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cable
import Mathlib.Data.Nat.Bitwise

/-!
# Checking a collection of placed shares

Use seventeen bits at each address. Five distinguish shares of one
template. The other twelve record a six-bit glyph number and its
complement. To compare two groups, interchange the number and its
complement in the second group. An empty intersection implies that
every shared address agrees on the glyph but uses disjoint shares.
Only this implication is needed, so that the test is sound even if
the chosen address numbering has collisions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Tiles

/-- Index of a share within its shape. -/
def ordinal : Share → ℕ
  | .first a => a.num
  | .last a => a.num
  | .pass (.across b) | .pass (.elbow b) => b.toNat
  | .pass _ => 0

/-- Number the eleven shapes before rotation. -/
def shapeNumber : Shape → ℕ
  | .s4 => 0
  | .s5 => 1
  | .twin => 2
  | .parallel => 3
  | .elbow => 4
  | .bar => 5
  | .turn => 6
  | .d1 => 7
  | .d2 => 8
  | .d3 => 9
  | .blank => 10

/-- Quarter-turns in cyclic order. -/
def spinNumber : Spin → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

/-- A number in the range from zero to forty-three. -/
def number (g : Glyph) := 4 * shapeNumber g.1 + spinNumber g.2

private theorem same_glyph {g k : Glyph} (h : number g = number k) : g = k := by
  have decode : ∀ (a : Shape) (b : Spin),
      number (a, b) / 4 = shapeNumber a ∧ number (a, b) % 4 = spinNumber b := by
    intro a b; cases a <;> cases b <;> decide
  have ha : Function.Injective shapeNumber := by
    intro a b; cases a <;> cases b <;> decide
  have hb : Function.Injective spinNumber := by
    intro a b; cases a <;> cases b <;> decide
  exact Prod.ext (ha (by rw [← (decode g.1 g.2).1, ← (decode k.1 k.2).1, Prod.mk.eta,
    Prod.mk.eta, h])) (hb (by rw [← (decode g.1 g.2).2, ← (decode k.1 k.2).2,
      Prod.mk.eta, Prod.mk.eta, h]))

private theorem limited (g : Glyph) : number g < 44 := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-- Interchange the two groups of six bits in the second mask. -/
def signature (flip : Bool) (n : ℕ) :=
  if flip then 64 * (63 - n) + n else 64 * n + (63 - n)

private theorem clash : ∀ i j : Fin 44,
    signature false i &&& signature true j = 0 → i = j := by
  decide +kernel

/-- Bit position of the start of the seventeen-bit field. -/
def baseBit (p : Z) := 17 * (125 * p.1.toNat + p.2.toNat)

/-- A share contributes a slot bit and the glyph encoding at its address. -/
def mask (flip : Bool) (a : Stamp) :=
  ((1 <<< ordinal a.part) ||| (signature flip (number a.glyph) <<< 5)) <<< baseBit a.pose.addr

private theorem no_clash {a b : Stamp} (h : mask false a &&& mask true b = 0)
    (he : a.pose.addr = b.pose.addr) : a.glyph = b.glyph ∧ a ≠ b := by
  simp only [mask, he, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq_zero_iff,
    Nat.and_or_distrib_left, Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at h
  have hg := clash ⟨_, limited a.glyph⟩ ⟨_, limited b.glyph⟩ h.2.2
  refine ⟨same_glyph (congrArg Fin.val hg), ?_⟩
  rintro rfl
  have hh := h.1.1
  rw [Nat.and_self, Nat.shiftLeft_eq_zero_iff] at hh
  contradiction

/-- Masks for a collection of stamps. The first records occupied
slots and glyph numbers. The second records conflicts. -/
structure Masks where
  occupied : ℕ
  conflicts : ℕ

/-- Superpose the two masks. -/
def Masks.mix (a b : Masks) : Masks :=
  ⟨a.occupied ||| b.occupied, a.conflicts ||| b.conflicts⟩

/-- The two collections have passed the comparison. -/
def Masks.apart (a b : Masks) := a.occupied &&& b.conflicts = 0

/-- Decide whether the bitwise intersection of the occupied mask of `a` and the conflict mask of
`b` is zero. -/
instance instDecidableApart (a b : Masks) : Decidable (a.apart b) := by
  unfold Masks.apart
  infer_instance

/-- Every share of the collection is accounted for in the two masks.
A larger mask can also cover several alternative collections. -/
def Covers (m : Masks) (s : Multiset Stamp) :=
  ∀ a ∈ s, ∀ k : ℕ, (m.occupied &&& k = 0 → mask false a &&& k = 0) ∧
    (k &&& m.conflicts = 0 → k &&& mask true a = 0)

variable {s t : Multiset Stamp} {m n : Masks}

/-- Mixing masks preserves coverage under multiset addition. -/
theorem Covers.add (h : Covers m s) (h' : Covers n t) : Covers (m.mix n) (s + t) := by
  intro a ha k
  simp only [Masks.mix, Nat.and_or_distrib_right, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
  rcases Multiset.mem_add.mp ha with hs | ht
  · exact ⟨fun e => (h _ hs _).1 e.1, fun e => (h _ hs _).2 e.1⟩
  · exact ⟨fun e => (h' _ ht _).1 e.2, fun e => (h' _ ht _).2 e.2⟩

/-- If `s` and `t` are compatible collections, `Covers m s` and `Covers n t` hold, and
`m.apart n`, then the multiset sum `s + t` is compatible. -/
theorem combine (hs : Compatible s) (ht : Compatible t)
    (h : Covers m s) (h' : Covers n t) (he : m.apart n) : Compatible (s + t) := by
  have hd (a : Stamp) (ha : a ∈ s) (b : Stamp) (hb : b ∈ t)
      (hab : a.pose.addr = b.pose.addr) : a.glyph = b.glyph ∧ a ≠ b :=
    no_clash ((h' _ hb _).2 ((h _ ha _).1 he)) hab
  constructor
  · exact Multiset.nodup_add.mpr ⟨hs.distinct, ht.distinct,
      Multiset.disjoint_left.mpr fun {_} ha hb => (hd _ ha _ hb rfl).2 rfl⟩
  · intro a ha b hb e
    rcases Multiset.mem_add.mp ha with ha | ha <;> rcases Multiset.mem_add.mp hb with hb | hb
    · exact hs.agree _ ha _ hb e
    · exact (hd _ ha _ hb e).1
    · exact (hd _ hb _ ha e.symm).1.symm
    · exact ht.agree _ ha _ hb e

/-- The combined masks and the result of all internal comparisons. -/
structure Scan where
  data : Masks
  good : Bool

/-- The masks contributed by a single share. -/
def single (a : Stamp) : Masks := ⟨mask false a, mask true a⟩

/-- Insert a share and check it against the existing collection. -/
def insertStamp (a : Stamp) (r : Scan) : Scan :=
  ⟨(single a).mix r.data, r.good && decide ((single a).apart r.data)⟩

/-- Process a list of stamps. -/
def scan (l : List Stamp) : Scan := l.foldr insertStamp ⟨⟨0, 0⟩, true⟩

/-- The scan always covers the input and success certifies compatibility. -/
theorem scan_ok (l : List Stamp) :
    Covers (scan l).data ↑l ∧ ((scan l).good → Compatible ↑l) := by
  induction l with
  | nil => exact ⟨by simp [Covers], fun _ => ⟨by simp, by simp⟩⟩
  | cons a l ih =>
    have hs : Compatible {a} := ⟨by simp, by simp⟩
    have h : Covers (single a) {a} := by simp [Covers, single]
    refine ⟨h.add ih.1, ?_⟩
    intro h₁
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp h₁
    exact combine hs (ih.2 h₁) h ih.1 (of_decide_eq_true h₂)

/-- If two collections are possible alternatives, the mixed masks cover
either choice, without imposing compatibility between the alternatives. -/
theorem Covers.choice (h : Covers m s) (h' : Covers n t) (b : Bool) :
    Covers (m.mix n) (if b then s else t) := by
  intro a ha
  apply h.add h' a
  cases b <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
