/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Generic polynomial-time combinators
-/
module

public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.EncodingConverters
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Generic polynomial-time combinators

Closure properties of polynomial-time computability for arbitrary types with canonical bitstring
encodings: running a map on the first component of a pair, pairing two maps, the two
projections, constants, a choice by a polynomial-time test, and the Boolean connectives. A few
facts on the lengths of encodings, used throughout the polynomial-time modules, are recorded
here too.

Running a map on the first component of a pair reuses the machine of
`Cslib.Complexity.Preimage.MapFirst.nonempty_computable`, which runs on the first component of
an `x # w` pair for any encodings of the two components. Converters between the canonical pair
encoding and that separator form turn it into a map on encoded pairs; pairing follows by
duplicating the input, mapping each copy, and swapping.
-/

public section

namespace MetaMathlibExt.ComplexityTheory.PolyTime

open Turing Function MetaMathlibExt TM2Program TM2Composition
open BitstringEncoding
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.Preimage

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- A machine for `f` is a machine for any `f'` whose encoded inputs and outputs it matches.
private theorem reindex {α β α' β' Γa Γb : Type} {ea : α → List Γa} {eb : β → List Γb}
    {f : α → β} (m : TM2ComputableInPolyTime ea eb f) {ea' : α' → List Γa}
    {eb' : β' → List Γb} {f' : α' → β'} (i : α' → α) (hi : ∀ a, ea' a = ea (i a))
    (ho : ∀ a, eb' (f' a) = eb (f (i a))) : Nonempty (TM2ComputableInPolyTime ea' eb' f') :=
  ⟨{ toTM2ComputableAux := m.toTM2ComputableAux
     time := m.time
     outputsFun := fun a => by rw [hi, ho]; exact m.outputsFun (i a) }⟩

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-! ### Encodings and their lengths -/

-- An encoded pair is the frame of its first component followed by its second component.
theorem bitEncode_pair (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

-- A Boolean is encoded as one bit.
theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

-- The length of an encoded pair.
theorem len_pair (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

-- The length of an encoded Boolean.
theorem len_bool (b : Bool) : (bitEncode b).length = 1 := rfl

-- The length of an encoded bit string: three bits per bit.
theorem len_bits (x : List Bool) : (bitEncode x).length = 3 * x.length :=
  length_bitEncode_bits x

-- Polynomial-time computability transfers along pointwise equality.
theorem of_eq {f g : α → β} (hf : IsPolyTime f) (e : ∀ a, f a = g a) : IsPolyTime g := by
  have : f = g := funext e
  exact this ▸ hf

/-! ### Identity, constants and the first component -/

-- The identity is polynomial-time. This restates `Cslib.Complexity.isPolyTime_id`, which is not
-- imported because it lives in a propositional-logic module above this one.
theorem polyId : IsPolyTime (fun a : α => a) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- Constant maps are polynomial-time. This restates `Cslib.Complexity.isPolyTime_const`, which is
-- not imported because it lives in a propositional-logic module above this one.
theorem const (y : β) : IsPolyTime (fun _ : α => y) :=
  polyFromRaw (polyDecode (f := fun _ : List Bool => y) (polyConst (bitEncode y))) fun _ => rfl

/-- **Mapping the first component is polynomial-time.** If $f : \alpha \to \beta$ is
polynomial-time computable, then so is the map $(a, c) \mapsto (f(a), c)$ on pairs, for every
type of second components with a canonical bitstring encoding.

Source: derived here. -/
theorem mapFst {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun p : α × γ => (f p.1, p.2)) := by
  obtain ⟨hm⟩ := hf
  -- Split an encoded pair into the canonical pair of its two raw encodings.
  have hsplit : IsPolyTime (fun p : α × γ => (bitEncode p.1, bitEncode p.2)) :=
    polyFromRaw (polyPair (polyField true false) (polyField false true)) fun p => by
      rw [← Prod.mk.eta (p := p), bitEncode_pair, field_delimit, field_delimit]
      simp
  obtain ⟨hs⟩ := hsplit
  obtain ⟨A⟩ := tm2ComputableInPolyTime_comp hs Converter.computable
  obtain ⟨A'⟩ := reindex A (ea' := fun p : α × γ => bitEncode p)
    (eb' := fun p : α × γ => Verifier.pairEncode (bitEncode p.1, bitEncode p.2))
    (f' := id) id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨B⟩ := MapFirst.nonempty_computable (bitEncode (α := γ)) hm
  obtain ⟨C⟩ := reindex ToCanonical.computable
    (ea' := fun p : β × γ => Verifier.pairEncode (bitEncode p.1, bitEncode p.2))
    (eb' := fun p : β × γ => bitEncode ((bitEncode p.1, bitEncode p.2) : List Bool × List Bool))
    (f' := id) (fun p => (bitEncode p.1, bitEncode p.2)) (fun _ => rfl) (fun _ => rfl)
  -- Back from the canonical pair of raw encodings to the encoded pair.
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hj : IsPolyTime (fun s => delimit (unframeBits (field true false s)) ++
      unframeBits (field false true s)) :=
    polyAppend (((polyField true false).comp hU).comp polyDelimit) ((polyField false true).comp hU)
  obtain ⟨J⟩ := raw_computable hj
  obtain ⟨D⟩ := reindex J
    (ea' := fun p : β × γ => bitEncode ((bitEncode p.1, bitEncode p.2) : List Bool × List Bool))
    (eb' := fun p : β × γ => bitEncode p) (f' := id)
    (fun p => bitEncode ((bitEncode p.1, bitEncode p.2) : List Bool × List Bool))
    (fun _ => rfl) fun p => by
      change delimit (bitEncode p.1) ++ bitEncode p.2 = _
      rw [bitEncode_pair (α := List Bool), field_delimit, field_delimit]
      simp [unframeBits_encode]
  obtain ⟨AB⟩ := tm2ComputableInPolyTime_comp A' B
  obtain ⟨ABC⟩ := tm2ComputableInPolyTime_comp AB C
  obtain ⟨ABCD⟩ := tm2ComputableInPolyTime_comp ABC D
  exact ⟨ABCD⟩

-- Duplicating an encoded value is polynomial-time.
private theorem dup : IsPolyTime (fun a : α => (a, a)) :=
  polyEncoded (polyAppend polyDelimit (polyId (α := List Bool))) fun _ => rfl

-- Swapping the components of an encoded pair is polynomial-time.
private theorem swap : IsPolyTime (Prod.swap : α × β → β × α) :=
  polyEncoded (polyAppend ((polyField false true).comp polyDelimit) (polyField true false))
    fun p => by
      rw [← Prod.mk.eta (p := p), bitEncode_pair, Prod.swap_prod_mk, bitEncode_pair]
      simp [field_delimit]

/-! ### Pairs and choices -/

/-- **Pairing polynomial-time maps.** If $f$ and $g$ are polynomial-time computable on a common
domain, then so is $a \mapsto (f(a), g(a))$.

Source: derived here. -/
theorem pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => (f a, g a)) :=
  (((dup.comp (mapFst hf)).comp swap).comp (mapFst hg)).comp swap

-- Composing a polynomial-time map of two arguments with two polynomial-time maps.
@[elab_without_expected_type]
theorem comp2 {f : α → β} {g : α → γ} {δ : Type} [BitstringEncoding δ] {h : β × γ → δ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun a => h (f a, g a)) :=
  (pair hf hg).comp hh

/-- **First projection.** The projection of a pair onto its first component is polynomial-time
computable.

Source: derived here. -/
theorem fst : IsPolyTime (Prod.fst : α × β → α) :=
  polyEncoded (polyField true false) fun p => by
    rw [← Prod.mk.eta (p := p), bitEncode_pair]
    simp [field_delimit]

/-- **Second projection.** The projection of a pair onto its second component is
polynomial-time computable.

Source: derived here. -/
theorem snd : IsPolyTime (Prod.snd : α × β → β) :=
  polyEncoded (polyField false true) fun p => by
    rw [← Prod.mk.eta (p := p), bitEncode_pair]
    simp [field_delimit]

-- Selecting one of two encoded values by an encoded Boolean is polynomial-time.
private theorem select : IsPolyTime (fun q : Bool × β × β => if q.1 then q.2.1 else q.2.2) :=
  polyEncoded (polyIte (polyHead polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) fun q => by
      obtain ⟨b, x, y⟩ := q
      rw [bitEncode_pair, bitEncode_pair, bitEncode_bool]
      cases b <;> simp [firstFrame_delimit, afterFrame_delimit]

/-- **Choice by a polynomial-time test.** If $p$ is a polynomial-time Boolean test and $f$ and
$g$ are polynomial-time maps, then the map sending $a$ to $f(a)$ when $p(a)$ holds and to $g(a)$
otherwise is polynomial-time computable.

Source: derived here. -/
theorem ite {p : α → Bool} {f g : α → β} (hp : IsPolyTime p) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun a => if p a then f a else g a) :=
  (pair hp (pair hf hg)).comp select

/-! ### Boolean connectives -/

/-- **Conjunction is polynomial-time.** The conjunction of the two components of a pair of
Booleans is polynomial-time computable.

Source: derived here. -/
theorem band : IsPolyTime (fun z : Bool × Bool => z.1 && z.2) :=
  polyFromRaw (IsPolyTime.combine Bool.and (polyHead polyFirstFrame) (polyHead polyAfterFrame))
    fun z => by
      obtain ⟨a, b⟩ := z
      rw [bitEncode_pair]
      simp [firstFrame_delimit, afterFrame_delimit]
      rfl

/-- **Negation is polynomial-time.** Boolean negation is polynomial-time computable.

Source: derived here. -/
theorem bnot : IsPolyTime (fun b : Bool => !b) :=
  polyFromRaw (polyNotB (polyHead (polyId (α := List Bool)))) fun _ => rfl

/-- **Disjunction is polynomial-time.** The disjunction of the two components of a pair of
Booleans is polynomial-time computable.

Source: derived here. -/
theorem bor : IsPolyTime (fun z : Bool × Bool => z.1 || z.2) :=
  of_eq (((pair (fst.comp bnot) (snd.comp bnot)).comp band).comp bnot) fun z => by
    obtain ⟨a, b⟩ := z
    cases a <;> cases b <;> rfl

/-- **Exclusive or is polynomial-time.** The exclusive or of the two components of a pair of
Booleans is polynomial-time computable.

Source: derived here. -/
theorem bxor : IsPolyTime (fun z : Bool × Bool => z.1 ^^ z.2) :=
  of_eq ((pair bor band).comp ((pair fst (snd.comp bnot)).comp band)) fun z => by
    obtain ⟨a, b⟩ := z
    cases a <;> cases b <;> rfl

end MetaMathlibExt.ComplexityTheory.PolyTime
