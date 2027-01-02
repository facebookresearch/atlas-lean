/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Encoding
public import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdown
public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.BinaryBits
public import Mathlib.Data.Num.Lemmas
public import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Ring

/-!
# Values of little-endian bit strings

`bitsVal` reads a possibly noncanonical little-endian bit string as a natural number, and `canonF`
strips the high zero bits, giving Mathlib's `encodeNat` of the value.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

export MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
export Cslib.Complexity.Karp.EmitSS (bitsVal_nil bitsVal_cons)

/-- A canonical numeral: empty or ending in a set bit.

Source: derived here. -/
abbrev IsCanon (l : List Bool) : Prop :=
  Cslib.Algorithms.Lean.CoalitionalGames.BinaryCounter.Canonical l

open Cslib.Algorithms.Lean.CoalitionalGames.BinaryCounter (canonical_tail)
open MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal

theorem bitsVal_encodePosNum (p : PosNum) : bitsVal (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih => simp [Computability.encodePosNum, ih, PosNum.cast_bit0]; ring
  | bit1 p ih => simp [Computability.encodePosNum, ih, PosNum.cast_bit1]; ring

theorem isCanon_encodePosNum (p : PosNum) : IsCanon (Computability.encodePosNum p) := by
  induction p with
  | one => rfl
  | bit0 p ih | bit1 p ih =>
    cases hp : Computability.encodePosNum p with
    | nil => exact absurd hp (Computability.encodePosNum_nonempty p)
    | cons c t =>
      rw [hp] at ih
      rw [Computability.encodePosNum, hp]
      exact ih

theorem isCanon_encodeNat (n : ℕ) : IsCanon (Computability.encodeNat n) := by
  unfold Computability.encodeNat
  rcases (n : Num) with _ | p
  · exact True.intro
  · simpa [Computability.encodeNum] using isCanon_encodePosNum p

theorem bitsVal_pos_of_canon {l : List Bool} (h : IsCanon l) (hl : l ≠ []) : 0 < bitsVal l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b t ih =>
    cases t with
    | nil =>
      change b = true at h
      subst b
      simp
    | cons c u =>
      have ht : IsCanon (c :: u) := canonical_tail h
      have := ih ht (by simp)
      simp only [bitsVal_cons] at this ⊢
      omega

theorem canon_unique : ∀ {l l' : List Bool}, IsCanon l → IsCanon l' → bitsVal l = bitsVal l' →
    l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ h' hv
    cases l' with
    | nil => rfl
    | cons b t =>
      have := bitsVal_pos_of_canon h' (by simp)
      simp only [bitsVal_cons, bitsVal_nil] at hv this; omega
  | cons b t ih =>
    intro l' h h' hv
    cases l' with
    | nil =>
      have := bitsVal_pos_of_canon h (by simp)
      simp only [bitsVal_cons, bitsVal_nil] at hv this; omega
    | cons b' t' =>
      have htc : IsCanon t := canonical_tail h
      have htc' : IsCanon t' := canonical_tail h'
      simp only [bitsVal_cons] at hv
      have e1 : b = b' := by cases b <;> cases b' <;> simp at hv ⊢ <;> omega
      subst e1
      have e2 : bitsVal t = bitsVal t' := by omega
      rw [ih htc htc' e2]

/-- Strip the high zero bits.

Source: derived here. -/
abbrev canonF : List Bool → List Bool :=
  BinaryBits.canonBits

theorem canonF_cons (b : Bool) (l : List Bool) :
    canonF (b :: l) = if canonF l = [] then (if b then [true] else []) else b :: canonF l := by
  unfold canonF
  unfold BinaryBits.canonBits
  rw [List.reverse_cons]
  generalize l.reverse = r
  induction r with
  | nil => cases b <;> rfl
  | cons a r ih =>
    cases a
    · exact ih
    · simp [BinaryBits.stripLeadingFalse]

theorem isCanon_canonF : ∀ l, IsCanon (canonF l) := by
  intro l
  induction l with
  | nil => exact True.intro
  | cons b l ih =>
    rw [canonF_cons]
    cases hc : canonF l with
    | nil => cases b; · exact True.intro
             · rfl
    | cons c t =>
      rw [hc] at ih
      simp only [List.cons_ne_nil, ↓reduceIte]
      exact ih

theorem bitsVal_canonF : ∀ l, bitsVal (canonF l) = bitsVal l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [canonF_cons]
    by_cases h : canonF l = []
    · simp only [h, ↓reduceIte]
      have : bitsVal l = 0 := by rw [← ih, h]; rfl
      cases b <;> simp [this]
    · simp only [h, ↓reduceIte]
      simp [ih]

theorem canonF_eq (l : List Bool) : canonF l = Computability.encodeNat (bitsVal l) :=
  canon_unique (isCanon_canonF l) (isCanon_encodeNat _) (by rw [bitsVal_canonF, bitsVal_encodeNat])

end Cslib.Complexity.PolynomialEncoding.Fueled
