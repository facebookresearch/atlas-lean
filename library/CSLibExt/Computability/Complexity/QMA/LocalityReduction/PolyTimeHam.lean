/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalityReduction.Pipeline
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RatNormalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatSqrt
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Encoded Pauli Hamiltonians and polynomial-time maps on them

An encoded Pauli string is a list of pairs of a qubit and the bit pair $(x, z)$ of a letter
($X = (1, 0)$, $Y = (1, 1)$, $Z = (0, 1)$), and an encoded Pauli Hamiltonian is a list of pairs of
an encoded rational coefficient and an encoded string, the same shape as the encoded Pauli
expansion of the Feynman–Kitaev Hamiltonian. Decoding (`decodeHam`) reads every coefficient as
its rational value; encoding (`encHam`) writes every coefficient in lowest terms, so that
`decodeHam (encHam H) = H` (`decodeHam_encHam`).

A map $H : \alpha \to$ Pauli Hamiltonians is called raw polynomial-time on canonical encodings
(`PolyHam`) when $a \mapsto$ `encHam (H a)` is raw polynomial-time; similarly for strings
(`PolyStr`), string entries (`PolyEntry`) and terms (`PolyTerm`). This module proves the closure
properties used by the stages of the locality reduction: lists built from terms, appends, flat
maps over lists and Hamiltonians (with positions), maps, filters, sums of coefficients and the
coefficient norm, scalings, tensor products with shifted qubits, and the operations on strings
(length, prefixes, suffixes, shifts and entries).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime

set_option autoImplicit false

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.RatNormalize
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Classes.QuantumGates (ratEncOfRat toRat_ratEncOfRat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (pcomp raw_natAdd raw_natSub raw_natMul
  raw_natDiv raw_natLe raw_natEqZero add2 sub2 mul2 div2 le2 eq2 ite_dec raw_headD raw_getD)

/-! ### Encodings -/

/-- **Encoded Pauli string.** A list of pairs of a qubit and the bit pair $(x, z)$ of a
letter. -/
abbrev StringEnc := List (ℕ × Bool × Bool)

/-- **Encoded Pauli Hamiltonian.** A list of pairs of an encoded rational coefficient and an
encoded Pauli string. -/
abbrev PauliHamEnc := List (RatEnc × StringEnc)

/-- **Letter of a bit pair.** $X$ for $(1, 0)$, $Y$ for $(1, 1)$ and $Z$ for $(0, 1)$ (and for
$(0, 0)$). -/
def letterDecode (c : Bool × Bool) : PauliLetter :=
  if c.1 then (if c.2 then .Y else .X) else .Z

/-- **Bit pair of a letter.** $(1, 0)$ for $X$, $(1, 1)$ for $Y$ and $(0, 1)$ for $Z$. -/
def letterBits : PauliLetter → Bool × Bool
  | .X => (true, false)
  | .Y => (true, true)
  | .Z => (false, true)

theorem letterDecode_letterBits (l : PauliLetter) : letterDecode (letterBits l) = l := by
  cases l <;> rfl

/-- **Decoding an entry** of an encoded string. -/
def decodeEntry (e : ℕ × Bool × Bool) : ℕ × PauliLetter := (e.1, letterDecode e.2)

/-- **Encoding an entry** of a string. -/
def encEntry (e : ℕ × PauliLetter) : ℕ × Bool × Bool := (e.1, letterBits e.2)

/-- **Decoding an encoded Pauli string**, letter by letter. -/
def decodeString (s : StringEnc) : PauliString := s.map decodeEntry

/-- **Encoding a Pauli string**, letter by letter. -/
def encString (s : PauliString) : StringEnc := s.map encEntry

/-- **Decoding an encoded term.** The coefficient becomes its rational value. -/
def decodeTerm (t : RatEnc × StringEnc) : ℚ × PauliString := (toRat t.1, decodeString t.2)

/-- **Encoding a term.** The coefficient is written in lowest terms. -/
def encTerm (t : ℚ × PauliString) : RatEnc × StringEnc := (ratEncOfRat t.1, encString t.2)

/-- **Decoding an encoded Pauli Hamiltonian.** Each coefficient becomes its rational value and
each string is decoded. -/
def decodeHam (H : PauliHamEnc) : PauliHam := H.map decodeTerm

/-- **Encoding a Pauli Hamiltonian.** Each coefficient is written in lowest terms and each string
is encoded. -/
def encHam (H : PauliHam) : PauliHamEnc := H.map encTerm

theorem decodeEntry_encEntry (e : ℕ × PauliLetter) : decodeEntry (encEntry e) = e := by
  simp [decodeEntry, encEntry, letterDecode_letterBits]

theorem decodeString_encString (s : PauliString) : decodeString (encString s) = s := by
  simp [decodeString, encString, Function.comp_def, decodeEntry_encEntry]

theorem decodeTerm_encTerm (t : ℚ × PauliString) : decodeTerm (encTerm t) = t := by
  simp [decodeTerm, encTerm, toRat_ratEncOfRat, decodeString_encString]

/-- **Decoding inverts encoding.** -/
theorem decodeHam_encHam (H : PauliHam) : decodeHam (encHam H) = H := by
  simp [decodeHam, encHam, Function.comp_def, decodeTerm_encTerm]

theorem encString_append (s t : PauliString) :
    encString (s ++ t) = encString s ++ encString t := List.map_append

theorem encHam_append (H H' : PauliHam) : encHam (H ++ H') = encHam H ++ encHam H' :=
  List.map_append

/-! ### Closure properties -/

section Closure

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Strings raw polynomial-time on canonical encodings.** -/
def PolyStr (s : α → PauliString) : Prop := PolyRaw (fun a => encString (s a))

/-- **Entries raw polynomial-time on canonical encodings.** -/
def PolyEntry (e : α → ℕ × PauliLetter) : Prop := PolyRaw (fun a => encEntry (e a))

/-- **Terms raw polynomial-time on canonical encodings.** -/
def PolyTerm (t : α → ℚ × PauliString) : Prop := PolyRaw (fun a => encTerm (t a))

/-- **Pauli Hamiltonians raw polynomial-time on canonical encodings.** A map $H$ from $\alpha$ to
Pauli Hamiltonians such that $a \mapsto$ the encoding of $H(a)$, with coefficients in lowest
terms, is raw polynomial-time. -/
def PolyHam (H : α → PauliHam) : Prop := PolyRaw (fun a => encHam (H a))

omit [BitstringEncoding β] in
private theorem take_eq_flatMap (l : List β) (k : ℕ) : ∀ m : ℕ,
    (l.zipIdx m).flatMap (fun xi => if xi.2 < k then [xi.1] else []) = l.take (k - m) := by
  induction l with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    rw [List.zipIdx_cons, List.flatMap_cons, ih]
    by_cases h : m < k
    · simp only [h, ↓reduceIte]
      rw [show k - m = k - (m + 1) + 1 by omega, List.take_succ_cons]; rfl
    · simp only [h, ↓reduceIte]
      rw [show k - (m + 1) = 0 by omega, show k - m = 0 by omega]; rfl

omit [BitstringEncoding β] in
private theorem drop_eq_flatMap (l : List β) (k : ℕ) : ∀ m : ℕ,
    (l.zipIdx m).flatMap (fun xi => if k ≤ xi.2 then [xi.1] else []) = l.drop (k - m) := by
  induction l with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    rw [List.zipIdx_cons, List.flatMap_cons, ih]
    by_cases h : k ≤ m
    · simp only [h, ↓reduceIte]
      rw [show k - (m + 1) = 0 by omega, show k - m = 0 by omega]; rfl
    · simp only [h, ↓reduceIte]
      rw [show k - m = k - (m + 1) + 1 by omega, List.drop_succ_cons]; rfl

theorem raw_take : PolyRaw (fun p : List β × ℕ => p.1.take p.2) := by
  have hf : PolyRaw (fun q : (List β × ℕ) × (β × ℕ) => if q.2.2 < q.1.2 then [q.2.1] else []) :=
    (PolyRaw.ite (pcomp (PolyRaw.pair (pcomp PolyRaw.snd PolyRaw.snd)
      (pcomp PolyRaw.fst PolyRaw.snd)) PolyRaw.natLt)
      (PolyRaw.singleton (pcomp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil).congr fun q => by
        by_cases h : q.2.2 < q.1.2 <;> simp [h]
  refine (PolyRaw.listFlatMapIdx (h := fun p : List β × ℕ => p.1)
    (f := fun p xi => if xi.2 < p.2 then [xi.1] else []) PolyRaw.fst hf).congr fun p => ?_
  rw [take_eq_flatMap, Nat.sub_zero]

theorem raw_drop : PolyRaw (fun p : List β × ℕ => p.1.drop p.2) := by
  have hf : PolyRaw (fun q : (List β × ℕ) × (β × ℕ) => if q.1.2 ≤ q.2.2 then [q.2.1] else []) :=
    ite_dec (le2 (pcomp PolyRaw.fst PolyRaw.snd) (pcomp PolyRaw.snd PolyRaw.snd))
      (PolyRaw.singleton (pcomp PolyRaw.snd PolyRaw.fst)) PolyRaw.nil
  refine (PolyRaw.listFlatMapIdx (h := fun p : List β × ℕ => p.1)
    (f := fun p xi => if p.2 ≤ xi.2 then [xi.1] else []) PolyRaw.fst hf).congr fun p => ?_
  rw [drop_eq_flatMap, Nat.sub_zero]

/-! #### Entries and strings -/

theorem PolyEntry.mk {q : α → ℕ} (hq : PolyRaw q) (l : PauliLetter) :
    PolyEntry (fun a => (q a, l)) :=
  (PolyRaw.pair hq (PolyRaw.const (letterBits l))).congr fun _ => rfl

theorem PolyStr.congr {s t : α → PauliString} (hs : PolyStr s) (h : ∀ a, s a = t a) :
    PolyStr t := PolyRaw.congr hs fun a => by rw [h]

@[elab_without_expected_type]
theorem PolyStr.comp {f : α → β} {s : β → PauliString} (hf : PolyRaw f) (hs : PolyStr s) :
    PolyStr (fun a => s (f a)) := pcomp hf hs

theorem PolyStr.nil : PolyStr (fun _ : α => ([] : PauliString)) := PolyRaw.const []

theorem PolyStr.append {s t : α → PauliString} (hs : PolyStr s) (ht : PolyStr t) :
    PolyStr (fun a => s a ++ t a) :=
  (PolyRaw.append hs ht).congr fun _ => (encString_append _ _).symm

theorem PolyStr.cons {e : α → ℕ × PauliLetter} {s : α → PauliString} (he : PolyEntry e)
    (hs : PolyStr s) : PolyStr (fun a => e a :: s a) :=
  (PolyRaw.cons he hs).congr fun _ => rfl

theorem PolyStr.singleton {e : α → ℕ × PauliLetter} (he : PolyEntry e) :
    PolyStr (fun a => [e a]) := PolyStr.cons he PolyStr.nil

-- The canonical bit pair of a decoded letter.
private theorem raw_canonLetter : PolyRaw (fun c : Bool × Bool => letterBits (letterDecode c)) :=
  (PolyRaw.ite PolyRaw.fst (PolyRaw.pair (PolyRaw.const true) PolyRaw.snd)
    (PolyRaw.const (false, true))).congr fun c => by
      obtain ⟨x, z⟩ := c
      cases x <;> cases z <;> rfl

/-- **Decoded strings.** If $s$ is a raw polynomial-time map to encoded strings, then the decoded
strings are raw polynomial-time on canonical encodings. -/
theorem PolyStr.ofEnc {s : α → StringEnc} (hs : PolyRaw s) :
    PolyStr (fun a => decodeString (s a)) := by
  have hE : PolyRaw (fun e : ℕ × Bool × Bool => encEntry (decodeEntry e)) :=
    (PolyRaw.pair PolyRaw.fst (pcomp PolyRaw.snd raw_canonLetter)).congr fun _ => rfl
  exact (PolyRaw.listMap (h := s) (f := fun _ e => encEntry (decodeEntry e)) hs
    (pcomp PolyRaw.snd hE)).congr fun a => by
      simp [decodeString, encString, List.map_map, Function.comp_def]

theorem PolyStr.length {s : α → PauliString} (hs : PolyStr s) :
    PolyRaw (fun a => (s a).length) :=
  (pcomp hs PolyRaw.length).congr fun a => by simp [encString]

theorem PolyStr.take {s : α → PauliString} {k : α → ℕ} (hs : PolyStr s) (hk : PolyRaw k) :
    PolyStr (fun a => (s a).take (k a)) :=
  (pcomp (PolyRaw.pair hs hk) raw_take).congr fun a => by simp [encString, List.map_take]

theorem PolyStr.drop {s : α → PauliString} {k : α → ℕ} (hs : PolyStr s) (hk : PolyRaw k) :
    PolyStr (fun a => (s a).drop (k a)) :=
  (pcomp (PolyRaw.pair hs hk) raw_drop).congr fun a => by simp [encString, List.map_drop]

theorem PolyStr.shift {s : α → PauliString} {N : α → ℕ} (hN : PolyRaw N) (hs : PolyStr s) :
    PolyStr (fun a => shiftString (N a) (s a)) := by
  have hf : PolyRaw (fun p : α × (ℕ × Bool × Bool) => (N p.1 + p.2.1, p.2.2)) :=
    PolyRaw.pair (add2 (pcomp PolyRaw.fst hN) (pcomp PolyRaw.snd PolyRaw.fst))
      (pcomp PolyRaw.snd PolyRaw.snd)
  exact (PolyRaw.listMap (h := fun a => encString (s a))
    (f := fun a e => (N a + e.1, e.2)) hs hf).congr fun a => by
      simp [encString, shiftString, encEntry, List.map_map, Function.comp_def]

theorem PolyStr.getD {s : α → PauliString} {i : α → ℕ} (hs : PolyStr s) (hi : PolyRaw i) :
    PolyEntry (fun a => (s a).getD (i a) (0, PauliLetter.X)) :=
  (pcomp (PolyRaw.pair hs hi) (raw_getD (encEntry (0, PauliLetter.X)))).congr fun a => by
    simp only [encString]
    rw [List.getD_map]

/-! #### Terms and Hamiltonians -/

theorem PolyTerm.mk {c : α → ℚ} {s : α → PauliString} (hc : PolyRat c) (hs : PolyStr s) :
    PolyTerm (fun a => (c a, s a)) := (PolyRaw.pair hc hs).congr fun _ => rfl

theorem polyRat_coef : PolyRat (fun e : RatEnc × StringEnc => (decodeTerm e).1) :=
  PolyRat.of_enc PolyRaw.fst

theorem polyStr_str : PolyStr (fun e : RatEnc × StringEnc => (decodeTerm e).2) :=
  PolyStr.ofEnc PolyRaw.snd

theorem PolyHam.congr {H G : α → PauliHam} (hH : PolyHam H) (h : ∀ a, H a = G a) :
    PolyHam G := PolyRaw.congr hH fun a => by rw [h]

@[elab_without_expected_type]
theorem PolyHam.comp {f : α → β} {H : β → PauliHam} (hf : PolyRaw f) (hH : PolyHam H) :
    PolyHam (fun a => H (f a)) := pcomp hf hH

theorem PolyHam.nil : PolyHam (fun _ : α => ([] : PauliHam)) := PolyRaw.const []

theorem PolyHam.append {H G : α → PauliHam} (hH : PolyHam H) (hG : PolyHam G) :
    PolyHam (fun a => H a ++ G a) :=
  (PolyRaw.append hH hG).congr fun _ => (encHam_append _ _).symm

theorem PolyHam.cons {t : α → ℚ × PauliString} {H : α → PauliHam} (ht : PolyTerm t)
    (hH : PolyHam H) : PolyHam (fun a => t a :: H a) :=
  (PolyRaw.cons ht hH).congr fun _ => rfl

theorem PolyHam.singleton {t : α → ℚ × PauliString} (ht : PolyTerm t) :
    PolyHam (fun a => [t a]) := PolyHam.cons ht PolyHam.nil

/-- **Decoded Hamiltonians.** If $H$ is a raw polynomial-time map to encoded Pauli Hamiltonians,
then the decoded Hamiltonians are raw polynomial-time on canonical encodings. -/
theorem PolyHam.ofEnc {H : α → PauliHamEnc} (hH : PolyRaw H) :
    PolyHam (fun a => decodeHam (H a)) := by
  have hT : PolyTerm (fun e : RatEnc × StringEnc => decodeTerm e) :=
    PolyTerm.mk polyRat_coef polyStr_str
  exact (PolyRaw.listMap (h := H) (f := fun _ e => encTerm (decodeTerm e)) hH
    (pcomp PolyRaw.snd hT)).congr fun a => by
      simp [decodeHam, encHam, List.map_map, Function.comp_def]

theorem PolyHam.length {H : α → PauliHam} (hH : PolyHam H) :
    PolyRaw (fun a => (H a).length) :=
  (pcomp hH PolyRaw.length).congr fun a => by simp [encHam]

/-- **Flat maps over lists.** -/
theorem PolyHam.flatMapList {δ : Type} [BitstringEncoding δ] {L : α → List δ}
    {f : α → δ → PauliHam} (hL : PolyRaw L) (hf : PolyHam (fun p : α × δ => f p.1 p.2)) :
    PolyHam (fun a => (L a).flatMap (f a)) :=
  (PolyRaw.listFlatMap (h := L) (f := fun a d => encHam (f a d)) hL hf).congr fun a => by
    simp [encHam, List.map_flatMap]

/-- **Flat maps over Hamiltonians.** -/
theorem PolyHam.flatMapHam {H : α → PauliHam} {f : α → ℚ × PauliString → PauliHam}
    (hH : PolyHam H) (hf : PolyHam (fun p : α × (RatEnc × StringEnc) => f p.1 (decodeTerm p.2))) :
    PolyHam (fun a => (H a).flatMap (f a)) :=
  (PolyHam.flatMapList (L := fun a => encHam (H a)) (f := fun a e => f a (decodeTerm e)) hH
    hf).congr fun a => by
      simp [encHam, List.flatMap_map, decodeTerm_encTerm]

omit [BitstringEncoding α] in
theorem finRange_flatMap_getElem {X Y : Type} (L : List X) (g : ℕ → X → List Y) :
    (List.finRange L.length).flatMap (fun j => g j.val L[j.1]) =
      L.zipIdx.flatMap (fun xi => g xi.2 xi.1) := by
  have h : (List.finRange L.length).map (fun j => (L[j.1], j.val)) = L.zipIdx := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [List.getElem_zipIdx]
  rw [← h, List.flatMap_map]

/-- **Flat maps over Hamiltonians with positions.** -/
theorem PolyHam.flatMapIdx {H : α → PauliHam} {f : α → ℕ → ℚ × PauliString → PauliHam}
    (hH : PolyHam H)
    (hf : PolyHam (fun p : α × ((RatEnc × StringEnc) × ℕ) => f p.1 p.2.2 (decodeTerm p.2.1))) :
    PolyHam (fun a => (List.finRange (H a).length).flatMap (fun j => f a j.val (H a)[j.1])) :=
  (PolyRaw.listFlatMapIdx (h := fun a => encHam (H a))
    (f := fun a xi => encHam (f a xi.2 (decodeTerm xi.1))) hH hf).congr fun a => by
      change _ = encHam ((List.finRange (H a).length).flatMap (fun j => f a j.val (H a)[j.1]))
      rw [finRange_flatMap_getElem]
      simp only [encHam, List.map_flatMap, List.zipIdx_map, List.flatMap_map]
      simp [decodeTerm_encTerm]

omit [BitstringEncoding α] in
private theorem map_eq_flatMap {X Y : Type} (g : X → Y) (l : List X) :
    l.map g = l.flatMap (fun x => [g x]) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

omit [BitstringEncoding α] in
private theorem filter_eq_flatMap {X : Type} (p : X → Bool) (l : List X) :
    l.filter p = l.flatMap (fun x => if p x then [x] else []) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

/-- **Maps over Hamiltonians.** -/
theorem PolyHam.map {H : α → PauliHam} {g : α → ℚ × PauliString → ℚ × PauliString}
    (hH : PolyHam H) (hg : PolyTerm (fun p : α × (RatEnc × StringEnc) => g p.1 (decodeTerm p.2))) :
    PolyHam (fun a => (H a).map (g a)) :=
  (PolyHam.flatMapHam (f := fun a t => [g a t]) hH (PolyHam.singleton hg)).congr fun _ =>
    (map_eq_flatMap _ _).symm

/-- **Filters of Hamiltonians.** -/
theorem PolyHam.filter {H : α → PauliHam} {p : ℚ × PauliString → Bool} (hH : PolyHam H)
    (hp : PolyRaw (fun e : RatEnc × StringEnc => p (decodeTerm e))) :
    PolyHam (fun a => (H a).filter p) := by
  have hT : PolyTerm (fun q : α × (RatEnc × StringEnc) => decodeTerm q.2) :=
    PolyTerm.mk (PolyRat.comp PolyRaw.snd polyRat_coef) (PolyStr.comp PolyRaw.snd polyStr_str)
  have hf : PolyHam (fun q : α × (RatEnc × StringEnc) =>
      if p (decodeTerm q.2) then [decodeTerm q.2] else []) :=
    (PolyRaw.ite (pcomp PolyRaw.snd hp) (PolyHam.singleton hT) PolyHam.nil).congr fun q => by
      by_cases h : p (decodeTerm q.2) <;> simp [h]
  exact (PolyHam.flatMapHam (f := fun _ t => if p t then [t] else []) hH hf).congr fun a =>
    (filter_eq_flatMap _ _).symm

/-- **Sums over Hamiltonians.** -/
theorem PolyHam.sum {H : α → PauliHam} {g : α → ℚ × PauliString → ℚ} (hH : PolyHam H)
    (hg : PolyRat (fun p : α × (RatEnc × StringEnc) => g p.1 (decodeTerm p.2))) :
    PolyRat (fun a => ((H a).map (g a)).sum) :=
  (PolyRat.sum (h := fun a => encHam (H a)) (g := fun a e => g a (decodeTerm e)) hH hg).congr
    fun a => by simp [encHam, List.map_map, Function.comp_def, decodeTerm_encTerm]

/-- **The coefficient norm is raw polynomial-time.** -/
theorem PolyHam.normBound {H : α → PauliHam} (hH : PolyHam H) :
    PolyRat (fun a => LocalityReduction.normBound (H a)) :=
  PolyHam.sum (g := fun _ t => |t.1|) hH
    (PolyRat.abs (PolyRat.comp PolyRaw.snd polyRat_coef))

/-- **Scalings are raw polynomial-time.** -/
theorem PolyHam.scale {c : α → ℚ} {H : α → PauliHam} (hc : PolyRat c) (hH : PolyHam H) :
    PolyHam (fun a => scaleHam (c a) (H a)) :=
  PolyHam.map (g := fun a t => (c a * t.1, t.2)) hH
    (PolyTerm.mk (PolyRat.mul (PolyRat.comp PolyRaw.fst hc)
      (PolyRat.comp PolyRaw.snd polyRat_coef)) (PolyStr.comp PolyRaw.snd polyStr_str))

/-- **Tensor products are raw polynomial-time.** -/
theorem PolyHam.tensor {N : α → ℕ} {H₁ H₂ : α → PauliHam} (hN : PolyRaw N) (h₁ : PolyHam H₁)
    (h₂ : PolyHam H₂) : PolyHam (fun a => tensorHam (N a) (H₁ a) (H₂ a)) := by
  have hT : PolyTerm (fun q : (α × (RatEnc × StringEnc)) × (RatEnc × StringEnc) =>
      ((decodeTerm q.1.2).1 * (decodeTerm q.2).1,
        (decodeTerm q.1.2).2 ++ shiftString (N q.1.1) (decodeTerm q.2).2)) :=
    PolyTerm.mk (PolyRat.mul (PolyRat.comp (pcomp PolyRaw.fst PolyRaw.snd) polyRat_coef)
        (PolyRat.comp PolyRaw.snd polyRat_coef))
      (PolyStr.append (PolyStr.comp (pcomp PolyRaw.fst PolyRaw.snd) polyStr_str)
        (PolyStr.shift (pcomp (pcomp PolyRaw.fst PolyRaw.fst) hN)
          (PolyStr.comp PolyRaw.snd polyStr_str)))
  have hin : PolyHam (fun p : α × (RatEnc × StringEnc) => (H₂ p.1).map fun t₂ =>
      ((decodeTerm p.2).1 * t₂.1, (decodeTerm p.2).2 ++ shiftString (N p.1) t₂.2)) :=
    PolyHam.map (H := fun p : α × (RatEnc × StringEnc) => H₂ p.1)
      (g := fun p t₂ => ((decodeTerm p.2).1 * t₂.1, (decodeTerm p.2).2 ++
        shiftString (N p.1) t₂.2)) (PolyHam.comp PolyRaw.fst h₂) hT
  exact (PolyHam.flatMapHam (f := fun a t₁ => (H₂ a).map fun t₂ =>
    (t₁.1 * t₂.1, t₁.2 ++ shiftString (N a) t₂.2)) h₁ hin).congr fun _ => rfl

end Closure

end Cslib.Complexity.Classes.QMA.LocalityReduction.PolyTime
