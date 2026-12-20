/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum

/-!
# Raw frame loops for the polynomial-time kit

A raw bit string `delimit p₀ ++ ⋯ ++ delimit pₖ₋₁` lists the payloads `p₀, …, pₖ₋₁`, as the
canonical encoding of lists does. This module counts the complete frames of a raw bit string
(`frameCount`) and proves that emitting a polynomial-time function of a context and of each frame,
in order, is polynomial-time (`polyFlatMapFrames`). On a bit string that decodes as a list, the
emitted bits are read on the decoded elements (`flatMapFrames_eq`).

These raw lemmas let the typed lemmas of `Cslib.Complexity.PolyTimeKit` map over lists. They are
built from `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyFlatMapRange`, which concatenates
polynomially many polynomial-time outputs, and `frameAt`, which reads a frame at a binary index.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **Number of complete frames of a bit string.** Write $\delta(p) = (\mathrm{true}, p_1, \dots,
\mathrm{true}, p_n, \mathrm{false})$ for the self-delimiting form of a bit string $p = (p_1, \dots,
p_n)$. The frame count of a bit string $x$ is the number of complete frames read by scanning $x$
from the left: at the start of a frame, a bit $\mathrm{true}$ is followed by one payload bit and the
frame continues, while a bit $\mathrm{false}$ ends the frame; the frame count is the number of bits
$\mathrm{false}$ that end a frame, so an unfinished last frame is not counted. On $x = \delta(p_1)
\cdots \delta(p_k)$ it is $k$. -/
def frameCount (x : List Bool) : ℕ := (marks [false] x).length

/-- **Frame count of a list of frames.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For bit strings $p_1, \dots, p_k$,
the frame count of $\delta(p_1) \cdots \delta(p_k)$ is $k$. -/
@[simp] theorem frameCount_frames (ps : List (List Bool)) :
    frameCount (ps.map delimit).flatten = ps.length := by
  simp [frameCount, marks_frames, List.flatten_replicate_singleton]

private theorem scan_false (y : List Bool) :
    scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) () y =
      List.replicate y.length false := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [scan, ih, List.replicate_succ]

/-- **The frame count in unary is polynomial-time.** The map that sends a bit string $x$ to the
bit string of $\mathrm{false}$ bits whose length is the frame count of $x$ is polynomial-time
computable, with respect to the canonical bitstring encodings of bit strings. -/
theorem polyUnaryFrameCount : IsPolyTime fun x => List.replicate (frameCount x) false := by
  have h := (polyBlocks [] (fun _ => []) (fun _ => [false])).comp
    (polyScan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ())
  convert h using 2 with x
  simp only [Function.comp_apply, scan_false]
  rfl

/-- **The length of a bit string in binary is polynomial-time.** The map that sends a bit string $x$
to the binary representation of the length of $x$, its binary digits with the least significant
first and no trailing zeros, is polynomial-time computable, with respect to the canonical bitstring
encodings of bit strings. -/
theorem polyLengthBinary : IsPolyTime fun x : List Bool => encodeNat x.length := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  have he (p : List Bool) : firstFrame (delimit p) = p := by
    simpa using firstFrame_delimit p []
  simpa [Function.comp_def, he] using h

/-- **Emitting a function of every frame is polynomial-time.** Write $\delta(p) = (\mathrm{true},
p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the self-delimiting form of a bit string $p =
(p_1, \dots, p_n)$. For a bit string $s$ let $\mathrm{first}(s)$ and $\mathrm{after}(s)$ be the
payload of its first frame and the bits after that frame. Let $C$ and $X$ be polynomial-time maps on
bit strings, and let $F$ be a map from pairs of bit strings to bit strings such that $s \mapsto
F(\mathrm{first}(s), \mathrm{after}(s))$ is polynomial-time. Then the map sending $s$ to the
concatenation, over $i$ below the frame count $k$ of $X(s)$, of $F(C(s), q_i)$ is polynomial-time,
where $q_i$ is the payload of the frame of $X(s)$ at index $i$, counted from $0$, when $X(s)$ is a
concatenation of complete frames, and the empty bit string otherwise. All maps use the canonical
bitstring encodings of bit strings. -/
theorem polyFlatMapFrames {c xs : List Bool → List Bool} {F : List Bool → List Bool → List Bool}
    (hc : IsPolyTime c) (hxs : IsPolyTime xs)
    (hF : IsPolyTime fun s => F (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => (List.range (frameCount (xs s))).flatMap fun i =>
      F (c s) (frameAt (encodeNat i) (xs s)) := by
  have hn : IsPolyTime fun s => List.replicate (frameCount (xs s)) false :=
    hxs.comp polyUnaryFrameCount
  have hidx : IsPolyTime fun t => encodeNat (firstFrame t).length :=
    polyFirstFrame.comp polyLengthBinary
  have hat : IsPolyTime fun t => frameAt (encodeNat (firstFrame t).length) (xs (afterFrame t)) :=
    polyFrameAt hidx (polyAfterFrame.comp hxs)
  have hf := (polyPack (polyAfterFrame.comp hc) hat).comp hF
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at hf
  exact polyFlatMapRange (n := fun s => frameCount (xs s))
    (f := fun s i => F (c s) (frameAt (encodeNat i) (xs s))) hn hf

-- If a bit string $x$ decodes as a list $(a_1, \dots, a_k)$, then $x$ is the concatenation of the
-- self-delimiting forms of bit strings $b_1, \dots, b_k$ such that each $b_i$ decodes as $a_i$.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem flatMap_range_getD {α : Type} {bs : List (List Bool)} {as : List α}
    {R : List Bool → α → Prop} (hf : List.Forall₂ R bs as) {F : List Bool → List Bool}
    {G : α → List Bool} (hFG : ∀ p a, R p a → F p = G a) :
    (List.range bs.length).flatMap (fun i => F (bs.getD i [])) = as.flatMap G := by
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ,
      Nat.succ_eq_add_one, hFG _ _ hba, ih]

/-- **Emitting a function of every frame of a decoded list.** Let $\alpha$ be a type with a
canonical bitstring encoding, let $x$ be a bit string that decodes as a list $(a_1, \dots, a_k)$
over $\alpha$, and let $c$ be a bit string. If $F(c, p) = G(a)$ whenever a bit string $p$ decodes as
$a \in \alpha$, then the concatenation, over $i$ below the frame count of $x$, of $F(c, q_i)$, where
$q_i$ is the payload of the frame of $x$ at index $i$, equals the concatenation of $G(a_1), \dots,
G(a_k)$. -/
theorem flatMapFrames_eq {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {c : List Bool}
    {F : List Bool → List Bool → List Bool} {G : α → List Bool}
    (hFG : ∀ p a, bitDecode (α := α) p = some a → F c p = G a) :
    (List.range (frameCount x)).flatMap (fun i => F c (frameAt (encodeNat i) x)) =
      as.flatMap G := by
  obtain ⟨bs, hb, hx, hf⟩ := frames_of_decode h
  have hat (i : ℕ) : frameAt (encodeNat i) x = bs.getD i [] := by
    simp [frameAt, hb]
  have hcount : frameCount x = bs.length := by rw [hx, frameCount_frames]
  simp only [hat, hcount]
  exact flatMap_range_getD hf hFG

end Cslib.Complexity.PolyTimeKit
