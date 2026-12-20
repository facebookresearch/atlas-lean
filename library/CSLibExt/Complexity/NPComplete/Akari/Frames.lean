/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Polynomial-time operations on decoded frames

The Akari and expected retrieval cost verifiers work with raw bit strings. A reader must
produce a code for the requested value on every successful decoding, including noncanonical
inputs. A test must give the specified answer on those same inputs. The outer verifier checks
decodability separately. `reads_iff` and `checks_iff` give access to the underlying algorithms
for extending the operations or assembling the final verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Akari

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- A polynomial-time map on raw strings taking every code of `a` to a code of `f a`.
public def Reads (f : A → B) : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a)

-- A test on raw strings required to agree with `P` on every successful decode.
public def Checks (P : A → Prop) : Prop :=
  ∃ g : List Bool → Bool, IsPolyTime g ∧ ∀ {s a}, bitDecode s = some a → (g s = true ↔ P a)

public theorem reads_iff {f : A → B} : Reads f ↔
    ∃ g : List Bool → List Bool, IsPolyTime g ∧
      ∀ {s a}, bitDecode s = some a → bitDecode (g s) = some (f a) := Iff.rfl

public theorem checks_iff {P : A → Prop} : Checks P ↔
    ∃ g : List Bool → Bool, IsPolyTime g ∧
      ∀ {s a}, bitDecode s = some a → (g s = true ↔ P a) := Iff.rfl

/-- If bit strings `s` and `t` decode to `a` and `b`, respectively, then the delimited
first string followed by the second decodes to `(a, b)`. This is the successful-decoding
case of `KAnonymity.bitDecode_pair`. -/
public theorem decodePair {s t : List Bool} {a : A} {b : B}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  simp [KAnonymity.bitDecode_pair, hs, ht]

public theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun h => h⟩

public theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode _⟩

public theorem Reads.fst {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun ha => (decode_pair_fields (h ha)).1⟩

public theorem Reads.snd {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun ha => (decode_pair_fields (h ha)).2⟩

-- Preserve a reference to the outer input when entering a frame loop.
public theorem Reads.up {f : A → B} (h : Reads f) : Reads (fun p : A × D => f p.1) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun ha => h (decode_pair_fields ha).1⟩

public theorem Reads.item : Reads (fun p : A × B => p.2) := Reads.input.snd

public theorem Reads.getD {f : A → List B} {j : A → ℕ} (hf : Reads f) (hj : Reads j) (d : B) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, hf⟩ := hf
  obtain ⟨k, hk, hj⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)), ?_⟩
  intro s a ha
  have he : decodeNat (k s) = j a := Option.some.inj (hj ha)
  dsimp only
  rw [frameLt_decode (hf ha), ← he]
  by_cases h : decodeNat (k s) < (f a).length
  · simpa only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h] using
      frameAt_decode (hf ha) h
  · simp [h]

variable {P Q : A → Prop}

public theorem Checks.and (h : Checks P) (k : Checks Q) : Checks (fun a => P a ∧ Q a) := by
  obtain ⟨_, hg, h⟩ := h
  obtain ⟨_, hk, k⟩ := k
  exact ⟨_, combine Bool.and hg hk, fun ha => by simp only [Bool.and_eq_true, h ha, k ha]⟩

public theorem Checks.not (h : Checks P) : Checks (fun a => ¬P a) := by
  obtain ⟨_, hg, h⟩ := h
  exact ⟨_, polyNotB hg, fun ha => by simp [← h ha]⟩

variable {f g : A → ℕ}

public theorem Reads.eq (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun ha => by
    rw [decide_eq_true_eq, Option.some.inj (hf ha), Option.some.inj (hg ha)]⟩

public theorem Reads.lt (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) := by
  obtain ⟨_, hu, hf⟩ := hf
  obtain ⟨_, hv, hg⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun ha => by
    rw [decide_eq_true_eq, Option.some.inj (hf ha), Option.some.inj (hg ha)]⟩

end MetaMathlibExt.Complexity.NPComplete.Akari
