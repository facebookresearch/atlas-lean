/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Polynomial-time operations relative to a decoding relation

A verifier can use its own relation between raw bit strings and the data in scope. In
particular, the relation can include loop indices or a well-formedness check. The running
time is polynomial on all inputs, while correctness is required only on related pairs.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.DecodedRelation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {X A B : Type} {R : List Bool → X → Prop}

/-- `Reads R f` means a polynomial-time bit-string map produces an encoding decoding to
`f x` on every input related by `R` to `x`. The output encoding need not be canonical. -/
def Reads [BitstringEncoding A] (R : List Bool → X → Prop) (f : X → A) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧ ∀ s x, R s x → bitDecode (g s) = some (f x)

/-- `Tests R P` means a polynomial-time Boolean map returns true exactly when `P x` holds
on each input related by `R` to `x`. -/
def Tests (R : List Bool → X → Prop) (P : X → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ s x, R s x → (g s = true ↔ P x)

/-- The first component of a readable pair is readable under the same relation. -/
theorem Reads.fst [BitstringEncoding A] [BitstringEncoding B] {f : X → A × B}
    (h : Reads R f) : Reads R (fun x => (f x).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hs => (decode_pair_fields (he s x hs)).1⟩

/-- The second component of a readable pair is readable under the same relation. -/
theorem Reads.snd [BitstringEncoding A] [BitstringEncoding B] {f : X → A × B}
    (h : Reads R f) : Reads R (fun x => (f x).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hs => (decode_pair_fields (he s x hs)).2⟩

/-- A constant with a bit-string encoding is readable under every relation. -/
theorem Reads.const [BitstringEncoding A] (a : A) : Reads R (fun _ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

/-- A readable list and a readable natural index give a readable entry, with the fixed
value `d` returned if the index is out of bounds. -/
theorem Reads.getD [BitstringEncoding A] {l : X → List A} (h : Reads R l)
    {j : X → ℕ} (hj : Reads R j) (d : A) : Reads R (fun x => (l x).getD (j x) d) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨u, hu, e⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hu hg) (polyFrameAt hu hg) (polyConst (bitEncode d)),
    fun s x hs => ?_⟩
  have eu : decodeNat (u s) = j x := Option.some.inj (e s x hs)
  dsimp only
  rw [frameLt_decode (he s x hs), ← eu]
  by_cases ht : decodeNat (u s) < (l x).length
  · rw [ite_eq_left (decide_eq_true ht), List.getD_eq_getElem _ _ ht]
    exact frameAt_decode (he s x hs) ht
  · simp [ht, bitDecode_bitEncode]

/-- Strict comparison of two readable natural numbers is testable. -/
theorem Reads.lt {a b : X → ℕ} (ha : Reads R a) (hb : Reads R b) :
    Tests R (fun x => a x < b x) := by
  obtain ⟨_, hu, eu⟩ := ha
  obtain ⟨_, hv, ev⟩ := hb
  exact ⟨_, polyNatLt hu hv, fun s x hs => by
    simp [Option.some.inj (eu s x hs), Option.some.inj (ev s x hs)]⟩

/-- Equality of two readable natural numbers is testable, even for noncanonical encodings. -/
theorem Reads.eq {a b : X → ℕ} (ha : Reads R a) (hb : Reads R b) :
    Tests R (fun x => a x = b x) := by
  obtain ⟨_, hu, eu⟩ := ha
  obtain ⟨_, hv, ev⟩ := hb
  exact ⟨_, polyNatEq hu hv, fun s x hs => by
    simp [Option.some.inj (eu s x hs), Option.some.inj (ev s x hs)]⟩

/-- Two predicates testable under the same relation have a testable conjunction. -/
theorem Tests.and {P Q : X → Prop} (hp : Tests R P) (hq : Tests R Q) :
    Tests R (fun x => P x ∧ Q x) := by
  obtain ⟨_, hu, eu⟩ := hp
  obtain ⟨_, hv, ev⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun s x hs => by
    simp only [Bool.and_eq_true, eu s x hs, ev s x hs]⟩

end Cslib.Complexity.PolynomialEncoding.DecodedRelation
