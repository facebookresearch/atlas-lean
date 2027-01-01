/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Polynomial-time reads and tests on decoded data

`Reads` and `Tests` compose verifiers on products and lists without assuming that a
successful decode came from a canonical encoding. The underlying machines run in
polynomial time on all raw inputs; a caller checks decodability separately.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.DecodedReads

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open FrameLoop

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

/-- There is a polynomial-time function on bit strings that, for every `a`, sends each
input decoding to `a` to an output decoding to `f a`. Its output is unrestricted on
inputs that fail to decode. -/
def Reads (f : A → B) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

/-- There is a polynomial-time Boolean test that agrees with `P` on every successful
decode. Failed decodes impose no condition on its output. -/
def Tests (P : A → Prop) : Prop :=
  ∃ t : List Bool → Bool, IsPolyTime t ∧
    ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

theorem Reads.input : Reads fun a : A => a :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

theorem Reads.const (b : B) : Reads fun _ : A => b :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

theorem Reads.fst {f : A → B × D} (hf : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

theorem Reads.snd {f : A → B × D} (hf : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

theorem Reads.pair {f : A → B} {g : A → D} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyPack hr hs, fun x a hx => by
    simp [bitDecode_prod_eq, undelimit_delimit, h x a hx, k x a hx]⟩

/-- Lookup at a readable binary index in a readable list is readable, returning
the fixed default `d` outside the list. -/
theorem Reads.get {l : A → List B} {j : A → ℕ} (hl : Reads l) (hj : Reads j) (d : B) :
    Reads fun a => (l a).getD (j a) d := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)),
    fun x a hx => ?_⟩
  have e : decodeNat (s x) = j a := Option.some.inj (k x a hx)
  dsimp only
  rw [frameLt_decode (h x a hx), ← e]
  by_cases ht : decodeNat (s x) < (l a).length
  · simpa [ht, List.getD_eq_getElem _ _ ht] using frameAt_decode (j := s x) (h x a hx) ht
  · simp [ht]

theorem Tests.and {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∧ Q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.and hr hs, fun x a hx => by simp [h x a hx, k x a hx]⟩

theorem Tests.or {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∨ Q a := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  exact ⟨_, combine Bool.or hr hs, fun x a hx => by simp [h x a hx, k x a hx]⟩

theorem Tests.neg {P : A → Prop} (hp : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨r, hr, h⟩ := hp
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← h x a hx]⟩

theorem Tests.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a = g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyNatEq hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (k x a hx)]⟩

theorem Tests.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests fun a => f a < g a := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  exact ⟨_, polyNatLt hr hs, fun x a hx => by
    simp only [decide_eq_true_eq, Option.some.inj (h x a hx), Option.some.inj (k x a hx)]⟩

/-- A test on a context paired with a list element gives a test that every element
of a readable list satisfies the predicate in that context. -/
theorem Tests.all {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∀ b ∈ l a, P a b := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hp
  let p := fun x y => s (delimit x ++ y)
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := p) ((polyPack polyFirstFrame polyAfterFrame).comp hs) hi hr,
    fun x a hx => ?_⟩
  have he : ∀ y b, bitDecode y = some b → p x y = decide (P a b) := by
    intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, hx, hy])
  change allF p x (r x) = true ↔ _
  rw [allF_decode (h x a hx) he]
  simp

/-- A test on a context paired with a list element gives a test that some element
of a readable list satisfies the predicate in that context. -/
theorem Tests.any {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∃ b ∈ l a, P a b := by
  simpa using (Tests.all (P := fun a b => ¬ P a b) hl hp.neg).neg

end Cslib.Complexity.PolynomialEncoding.DecodedReads
