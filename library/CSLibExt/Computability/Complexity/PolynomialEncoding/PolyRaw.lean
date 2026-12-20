/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Polynomial-time maps through their encodings

A map $g : \alpha \to \beta$ between types with canonical bitstring encodings is *raw
polynomial-time* (`Cslib.Complexity.PolynomialEncoding.PolyRaw`) when some polynomial-time map on
bit strings sends the encoding of every $a$ to the encoding of $g(a)$. Raw polynomial-time maps are
polynomial-time, and they compose without decoding intermediate values, since every intermediate
value is carried as its encoding. This module proves closure of raw polynomial-time maps under the
operations that programs over encoded data use, so that a polynomial-time reduction can be proved
by writing it as such a program.

## Main declarations

* `PolyRaw.isPolyTime`, `PolyRaw.of_bits`, `PolyRaw.of_nat`, `PolyRaw.of_bool`: the passage
  between raw polynomial-time and polynomial-time maps.
* `PolyRaw.id`, `PolyRaw.const`, `PolyRaw.comp`, `PolyRaw.pair`, `PolyRaw.fst`, `PolyRaw.snd`,
  `PolyRaw.ite`, `PolyRaw.boolOp`, `PolyRaw.nil`, `PolyRaw.cons`, `PolyRaw.singleton`,
  `PolyRaw.append`, `PolyRaw.flatten`, `PolyRaw.succ`, `PolyRaw.natLt`, `PolyRaw.natEq`: the
  structural closure properties.
* `polyFrameLoop` and `frameLoop_frames`: a loop over the frames of a raw list with a binary
  counter, the engine behind the list combinators.
* `PolyRaw.listFlatMapIdx`, `PolyRaw.listFlatMap`, `PolyRaw.listMap`, `PolyRaw.listMapIdx`,
  `PolyRaw.zipIdx`, `PolyRaw.zip`: maps over lists with a shared context, with no size hypothesis.
* `polyReplicate`, `PolyRaw.replicateLength`: unary padding to a polynomial in the input length.
* `PolyRaw.foldl`: left folds whose accumulator stays polynomially bounded.
* `PolyRaw.length`, `PolyRaw.range`, `PolyRaw.rangeLength`, `PolyRaw.dropTakeOne`.
* `PolyCanonical`, `PolyRaw.decodeElim`: running a raw polynomial-time map on the decoding of an
  arbitrary bit string, with closure of canonicalizability under `ℕ`, `Bool`, products and lists.

The frame loop is an instance of the bounded iteration
`MetaMathlibExt.ComplexityTheory.IsPolyTime.iterate_of_length_bound` of
`MathlibExt/Computability/TuringMachine/Iteration.lean`.

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Composition (eval_mono)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-! ### Canonical encodings of pairs and lists -/

namespace PolyRaw

/-- **Encoding of a pair.** The canonical encoding of a pair $(a, b)$ is $\delta(e(a))\,e(b)$, where
$e$ is the canonical encoding and $\delta$ the self-delimiting form of bit strings. -/
theorem encode_pair (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b :=
  rfl

/-- **Encoding of a pair through its components.** The canonical encoding of a pair $p$ is
$\delta(e(p_1))\,e(p_2)$, where $p_1$ and $p_2$ are its components. -/
theorem encode_prod (p : α × β) : bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 := rfl

/-- **Encoding of a Boolean.** The canonical encoding of a Boolean $b$ is the bit string of length
one whose bit is $b$. -/
theorem encode_bool (b : Bool) : bitEncode b = [b] := rfl

/-- **Encoding of a natural number.** The canonical encoding of $n \in \mathbb{N}$ is its binary
encoding. -/
theorem encode_nat (n : ℕ) : bitEncode n = encodeNat n := rfl

/-- **Encoding of the empty list.** The canonical encoding of the empty list is the empty bit
string. -/
theorem encode_nil : bitEncode ([] : List α) = [] := rfl

/-- **Encoding of a list with a head.** The canonical encoding of the list with head $a$ and tail
$l$ is $\delta(e(a))\,e(l)$. -/
theorem encode_cons (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

/-- **Encoding of a list.** The canonical encoding of a list $(a_1, \dots, a_n)$ is $\delta(e(a_1))
\cdots \delta(e(a_n))$. -/
theorem encode_list (l : List α) : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl

/-- **Encoding of a concatenation.** The canonical encoding of the concatenation of two lists is the
concatenation of their encodings. -/
theorem encode_append (l m : List α) : bitEncode (l ++ m) = bitEncode l ++ bitEncode m := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, encode_cons, encode_cons, ih, List.append_assoc]

omit [BitstringEncoding α] in
/-- **Encoding of a flat map.** For a list $(a_1, \dots, a_n)$ and a map $f$ to lists, the canonical
encoding of the concatenation of the lists $f(a_1), \dots, f(a_n)$ is $e(f(a_1)) \cdots e(f(a_n))$.
-/
theorem encode_flatMap (l : List α) (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, encode_append, ih]

/-- **A list of frames is at least as long as its number of frames.** For bit strings $p_1, \dots,
p_n$, the length of $\delta(p_1) \cdots \delta(p_n)$ is at least $n$. -/
theorem length_le_frames (ps : List (List Bool)) :
    ps.length ≤ ((ps.map delimit).flatten).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons]
    omega

/-- **A list is no longer than its encoding.** For every list $l$, $|l| \le |e(l)|$. -/
theorem length_le_encode_list (l : List α) : l.length ≤ (bitEncode l).length := by
  have := length_le_frames (l.map bitEncode)
  simpa [encode_list] using this

/-- **Truncating the list of a pair shortens its encoding.** For $c$, a list $l$ and $j \in
\mathbb{N}$, the encoding of the pair of $c$ and the first $j$ elements of $l$ is no longer than the
encoding of $(c, l)$. -/
theorem length_encode_take_le (c : γ) (l : List α) (j : ℕ) :
    (bitEncode (c, l.take j)).length ≤ (bitEncode (c, l)).length := by
  have h : bitEncode l = bitEncode (l.take j) ++ bitEncode (l.drop j) := by
    rw [← encode_append, List.take_append_drop]
  simp only [encode_pair, List.length_append, h]
  omega

end PolyRaw

/-! ### Raw helpers -/

/-- **The identity on bit strings is polynomial-time.** The identity map of bit strings is
polynomial-time computable for the canonical bitstring encoding. -/
theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyUnframe : IsPolyTime unframeBits :=
  polyBlocks [] (fun b => [b]) (fun _ => [])

/-- **Removing one level of framing.** Writing $\delta(p)$ for the self-delimiting form of a bit
string $p$, unframing $\delta(p_1) \cdots \delta(p_n)$ gives the concatenation
$p_1 \cdots p_n$ of the payloads. -/
theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih, List.flatMap_singleton']
    simp

/-- **Binary successor of a raw bit string.** Least significant bit first, with carry. -/
def succBits : List Bool → List Bool :=
  scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) true

private theorem scan_succ (c : Bool) (u : List Bool) :
    scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) c u =
      Cslib.Complexity.Karp.SSVerify.incB c u := by
  induction u generalizing c with
  | nil => rfl
  | cons b u ih => simp [scan, Cslib.Complexity.Karp.SSVerify.incB, ih]

/-- **The binary successor is correct.** On the binary encoding of $n \in \mathbb{N}$, the binary
successor returns the binary encoding of $n + 1$. -/
theorem succBits_encodeNat (n : ℕ) : succBits (encodeNat n) = encodeNat (n + 1) := by
  rw [succBits, scan_succ, Cslib.Complexity.Karp.SSVerify.incB_encodeNat]
  simp

/-- **The binary successor adds at most one bit.** For every raw bit string $u$, the binary
successor of $u$ has length at most $|u| + 1$. -/
theorem length_succBits (u : List Bool) : (succBits u).length ≤ u.length + 1 := by
  rw [succBits, scan_succ]
  exact Cslib.Complexity.Karp.SSVerify.length_incB true u

/-- **The binary successor is polynomial-time.** The binary successor of raw bit strings, a
finite-state scan, is polynomial-time computable. -/
theorem polySuccBits : IsPolyTime succBits := polyScan _ _ _

private theorem polyDecodeNat : IsPolyTime (fun x : List Bool => decodeNat x) :=
  polyEncoded (polyUnframe.comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) (fun x => by
      change Cslib.Complexity.FramedCNF.normalizeNat (unframeBits (bitEncode x)) =
        encodeNat (decodeNat x)
      rw [unframeBits_encode, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode])

/-! ### Raw polynomial-time maps -/

/-- **Raw polynomial-time maps.** Let $\alpha$ and $\beta$ be types with canonical bitstring
encodings, both written $e$. A map $g : \alpha \to \beta$ is *raw polynomial-time* when there is a
polynomial-time computable map $F$ from bit strings to bit strings with $F(e(a)) = e(g(a))$ for
every $a \in \alpha$. Nothing is required of $F$ on bit strings that are not encodings.

Source: derived here. -/
def PolyRaw (g : α → β) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ a, F (bitEncode a) = bitEncode (g a)

namespace PolyRaw

/-- **Raw polynomial-time maps are polynomial-time.** If a map $g : \alpha \to \beta$ is computed
on encodings by a polynomial-time map of bit strings, then $g$ is polynomial-time computable with
respect to the canonical bitstring encodings of $\alpha$ and $\beta$.

Source: derived here. -/
theorem isPolyTime {g : α → β} (h : PolyRaw g) : IsPolyTime g := by
  obtain ⟨F, hF, he⟩ := h
  exact polyEncoded hF he

/-- **Raw polynomial-time maps are closed under pointwise equality.** If $f$ is raw polynomial-time
and $f(a) = g(a)$ for every $a$, then $g$ is raw polynomial-time. -/
theorem congr {f g : α → β} (hf : PolyRaw f) (h : ∀ a, f a = g a) : PolyRaw g := by
  rwa [show g = f from funext fun a => (h a).symm]

/-- **Polynomial-time maps on a decodable type are raw polynomial-time.** Let $\alpha$ and $\beta$
be types with canonical bitstring encodings $e$, and let $D$ be a polynomial-time computable map
from bit strings to $\alpha$ with $D(e(a)) = a$ for every $a \in \alpha$. Then every
polynomial-time computable map $g : \alpha \to \beta$ is raw polynomial-time.

Source: derived here. -/
theorem of_decoder {D : List Bool → α} (hD : IsPolyTime D) (hDe : ∀ a, D (bitEncode a) = a)
    {g : α → β} (hg : IsPolyTime g) : PolyRaw g :=
  ⟨fun x => bitEncode (g (D x)), (hD.comp hg).comp polyEncode, fun a => by
    simp only [hDe]⟩

/-- **Polynomial-time maps on bit strings are raw polynomial-time.** Every polynomial-time
computable map from bit strings to a type with a canonical bitstring encoding is raw
polynomial-time.

Source: derived here. -/
theorem of_bits {g : List Bool → β} (hg : IsPolyTime g) : PolyRaw g :=
  of_decoder polyUnframe unframeBits_encode hg

/-- **On bit strings, raw polynomial-time is polynomial-time.** A map from bit strings to $\beta$ is
raw polynomial-time if and only if it is polynomial-time computable. -/
theorem iff_isPolyTime {g : List Bool → β} : PolyRaw g ↔ IsPolyTime g :=
  ⟨isPolyTime, of_bits⟩

/-- **Polynomial-time maps on natural numbers are raw polynomial-time.** Every polynomial-time
computable map from $\mathbb{N}$ to $\beta$ is raw polynomial-time. -/
theorem of_nat {g : ℕ → β} (hg : IsPolyTime g) : PolyRaw g :=
  of_decoder polyDecodeNat (fun n => decode_encodeNat n) hg

/-- **Polynomial-time maps on Booleans are raw polynomial-time.** Every polynomial-time computable
map from the Booleans to $\beta$ is raw polynomial-time. -/
theorem of_bool {g : Bool → β} (hg : IsPolyTime g) : PolyRaw g :=
  of_decoder (polyHead polyId) (fun _ => rfl) hg

/-- **The identity is raw polynomial-time.** The identity map of $\alpha$ is raw polynomial-time. -/
protected theorem id : PolyRaw (fun a : α => a) :=
  ⟨fun x => x, polyId, fun _ => rfl⟩

/-- **Constant maps are raw polynomial-time.** For every $b \in \beta$, the constant map $a \mapsto
b$ is raw polynomial-time. -/
theorem const (b : β) : PolyRaw (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => rfl⟩

/-- **Composition of raw polynomial-time maps.** If $f : \alpha \to \beta$ and
$g : \beta \to \gamma$ are raw polynomial-time, then so is $a \mapsto g(f(a))$.

Source: derived here. -/
theorem comp {f : α → β} {g : β → γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => g (f a)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨fun x => G (F x), hF.comp hG, fun a => by simp only [hFe, hGe]⟩

/-- **Pairing of raw polynomial-time maps.** If $f : \alpha \to \beta$ and $g : \alpha \to \gamma$
are raw polynomial-time, then so is $a \mapsto (f(a), g(a))$.

Source: derived here. -/
theorem pair {f : α → β} {g : α → γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a, g a)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨fun x => delimit (F x) ++ G x, polyPack hF hG, fun a => by
    simp only [hFe, hGe, encode_pair]⟩

/-- **The first projection is raw polynomial-time.** The map $(a, b) \mapsto a$ is raw
polynomial-time. -/
theorem fst : PolyRaw (fun p : α × β => p.1) :=
  ⟨firstFrame, polyFirstFrame, fun p => by simp only [encode_prod, firstFrame_delimit]⟩

/-- **The second projection is raw polynomial-time.** The map $(a, b) \mapsto b$ is raw
polynomial-time. -/
theorem snd : PolyRaw (fun p : α × β => p.2) :=
  ⟨afterFrame, polyAfterFrame, fun p => by simp only [encode_prod, afterFrame_delimit]⟩

/-- **Case distinction by a raw polynomial-time test.** If $p : \alpha \to \mathrm{Bool}$ and
$f, g : \alpha \to \beta$ are raw polynomial-time, then so is the map sending $a$ to $f(a)$ when
$p(a)$ is true and to $g(a)$ otherwise.

Source: derived here. -/
theorem ite {p : α → Bool} {f g : α → β} (hp : PolyRaw p) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) := by
  obtain ⟨P, hP, hPe⟩ := hp
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  refine ⟨fun x => if (P x).headD false then F x else G x, polyIte (polyHead hP) hF hG,
    fun a => ?_⟩
  cases h : p a <;> simp [hPe, hFe, hGe, encode_bool, h]

/-- **Boolean combinations of raw polynomial-time tests.** For a binary Boolean operation $\circ$
and raw polynomial-time tests $p, q : \alpha \to \mathrm{Bool}$, the test $a \mapsto p(a) \circ
q(a)$ is raw polynomial-time. -/
theorem boolOp (op : Bool → Bool → Bool) {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => op (p a) (q a)) := by
  obtain ⟨P, hP, hPe⟩ := hp
  obtain ⟨Q, hQ, hQe⟩ := hq
  exact ⟨fun x => [op ((P x).headD false) ((Q x).headD false)],
    polyBit (combine op (polyHead hP) (polyHead hQ)), fun a => by
      simp [hPe, hQe, encode_bool]⟩

/-- **The empty list is raw polynomial-time.** The constant map to the empty list is raw
polynomial-time. -/
theorem nil : PolyRaw (fun _ : α => ([] : List β)) := const []

/-- **Prepending is raw polynomial-time.** If $f$ and a map $l$ to lists are raw polynomial-time,
then so is the map sending $a$ to the list with head $f(a)$ and tail $l(a)$. -/
theorem cons {f : α → β} {l : α → List β} (hf : PolyRaw f) (hl : PolyRaw l) :
    PolyRaw (fun a => f a :: l a) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨L, hL, hLe⟩ := hl
  exact ⟨fun x => delimit (F x) ++ L x, polyPack hF hL, fun a => by
    simp only [hFe, hLe, encode_cons]⟩

/-- **One-element lists are raw polynomial-time.** If $f$ is raw polynomial-time, then so is the map
sending $a$ to the list whose only element is $f(a)$. -/
theorem singleton {f : α → β} (hf : PolyRaw f) : PolyRaw (fun a => [f a]) := cons hf nil

/-- **Concatenation is raw polynomial-time.** If $l$ and $m$ are raw polynomial-time maps to lists,
then so is the map sending $a$ to the concatenation of $l(a)$ and $m(a)$. -/
theorem append {l m : α → List β} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw (fun a => l a ++ m a) := by
  obtain ⟨L, hL, hLe⟩ := hl
  obtain ⟨M, hM, hMe⟩ := hm
  exact ⟨fun x => L x ++ M x, polyAppend hL hM, fun a => by
    simp only [hLe, hMe, encode_append]⟩

/-- **Concatenating a list of lists is raw polynomial-time.** On encodings it removes one level
of framing.

Source: derived here. -/
theorem flatten : PolyRaw (fun L : List (List β) => L.flatten) := by
  refine ⟨unframeBits, polyUnframe, fun L => ?_⟩
  rw [encode_list L, unframeBits_frames]
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.flatten_cons, encode_append, ih]

/-- **The successor is raw polynomial-time.** The map $n \mapsto n + 1$ on $\mathbb{N}$ is raw
polynomial-time. -/
theorem succ : PolyRaw (fun n : ℕ => n + 1) :=
  ⟨succBits, polySuccBits, fun n => succBits_encodeNat n⟩

/-- **Strict comparison of natural numbers is raw polynomial-time.** The test sending $(m, n) \in
\mathbb{N} \times \mathbb{N}$ to whether $m < n$ is raw polynomial-time. -/
theorem natLt : PolyRaw (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  ⟨fun x => [decide (decodeNat (firstFrame x) < decodeNat (afterFrame x))],
    polyBit (polyNatLt polyFirstFrame polyAfterFrame), fun p => by
      simp [encode_prod, encode_bool]⟩

/-- **Equality of natural numbers is raw polynomial-time.** The test sending $(m, n) \in \mathbb{N}
\times \mathbb{N}$ to whether $m = n$ is raw polynomial-time. -/
theorem natEq : PolyRaw (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  ⟨fun x => [decide (decodeNat (firstFrame x) = decodeNat (afterFrame x))],
    polyBit (polyNatEq polyFirstFrame polyAfterFrame), fun p => by
      simp [encode_prod, encode_bool]⟩

end PolyRaw

/-! ### A loop over the frames of a raw list -/

/-- **State of the frame loop.** The raw tuple $\delta(c)\,\delta(r)\,\delta(k)\,a$ of a context
$c$, the frames $r$ still to visit, a binary counter $k$ and an accumulator $a$, where $\delta$ is
the self-delimiting form of bit strings. -/
def loopState (c r k a : List Bool) : List Bool := delimit c ++ (delimit r ++ (delimit k ++ a))

/-- **One step of the frame loop.** On a state with a nonempty list $r$ of frames, the first frame
$p$ is removed from $r$, the counter is incremented, and the accumulator becomes
$U(\delta(c)\,\delta(p)\,\delta(k)\,a)$. On a state with empty $r$ the state is rebuilt
unchanged. The fields are read as first frames, so every bit string is read as some state. -/
def loopStep (U : List Bool → List Bool) (s : List Bool) : List Bool :=
  if (firstFrame (afterFrame s)).isEmpty then
    loopState (firstFrame s) (firstFrame (afterFrame s)) (firstFrame (afterFrame (afterFrame s)))
      (afterFrame (afterFrame (afterFrame s)))
  else
    loopState (firstFrame s) (afterFrame (firstFrame (afterFrame s)))
      (succBits (firstFrame (afterFrame (afterFrame s))))
      (U (loopState (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
        (firstFrame (afterFrame (afterFrame s))) (afterFrame (afterFrame (afterFrame s)))))

/-- **The frame loop.** Starting from a bit string $s$, apply one step of the frame loop
$3|s| + 1$ times, once more than the length of the canonical encoding of $s$, then return the
accumulator. -/
def frameLoop (U : List Bool → List Bool) (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame ((loopStep U)^[(bitEncode s).length + 1] s)))

/-- **What the frame loop computes.** Visiting payloads $p_0, \dots, p_{n-1}$ in order with
context $c$, counter value $k$ and accumulator $a$, the accumulator becomes
$U(\delta(c)\,\delta(p_0)\,\delta(e(k))\,a)$, then the same with $p_1$ and $k + 1$, and so on,
where $e(k)$ is the binary encoding of $k$. -/
def foldFrames (U : List Bool → List Bool) (c : List Bool) :
    List (List Bool) → ℕ → List Bool → List Bool
  | [], _, a => a
  | p :: ps, k, a => foldFrames U c ps (k + 1) (U (loopState c p (encodeNat k) a))

private def fc (s : List Bool) : List Bool := firstFrame s

private def fr (s : List Bool) : List Bool := firstFrame (afterFrame s)

private def fk (s : List Bool) : List Bool := firstFrame (afterFrame (afterFrame s))

private def fa (s : List Bool) : List Bool := afterFrame (afterFrame (afterFrame s))

@[simp] private theorem fc_state (c r k a : List Bool) : fc (loopState c r k a) = c := by
  simp [fc, loopState]

@[simp] private theorem fr_state (c r k a : List Bool) : fr (loopState c r k a) = r := by
  simp [fr, loopState]

@[simp] private theorem fk_state (c r k a : List Bool) : fk (loopState c r k a) = k := by
  simp [fk, loopState]

@[simp] private theorem fa_state (c r k a : List Bool) : fa (loopState c r k a) = a := by
  simp [fa, loopState]

private theorem loopStep_eq (U : List Bool → List Bool) (s : List Bool) :
    loopStep U s = if (fr s).isEmpty then loopState (fc s) (fr s) (fk s) (fa s) else
      loopState (fc s) (afterFrame (fr s)) (succBits (fk s))
        (U (loopState (fc s) (firstFrame (fr s)) (fk s) (fa s))) := rfl

private theorem length_state (c r k a : List Bool) :
    (loopState c r k a).length = 2 * c.length + 2 * r.length + 2 * k.length + 3 + a.length := by
  simp only [loopState, List.length_append, length_delimit]
  omega

private theorem fields_sum (s : List Bool) :
    (fc s).length + (fr s).length + (fk s).length + (fa s).length ≤ s.length := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [fc, fr, fk, fa]
  omega

/-- **Iterating the frame loop.** Let $c$ be a context, $p_1, \dots, p_n$ payloads, $k$ a counter
value, $a$ an accumulator and $j \ge n$. Running $j$ steps of the frame loop from the state with
context $c$, frames $\delta(p_1) \cdots \delta(p_n)$, counter the binary encoding of $k$ and
accumulator $a$ visits each frame once and then stays put: it ends at the state with context $c$, no
frames left, counter the binary encoding of $k + n$, and the accumulator of the fold of the update
over $p_1, \dots, p_n$. -/
theorem loopStep_iterate (U : List Bool → List Bool) (c : List Bool) :
    ∀ (j : ℕ) (ps : List (List Bool)) (k : ℕ) (a : List Bool), ps.length ≤ j →
      (loopStep U)^[j] (loopState c (ps.map delimit).flatten (encodeNat k) a) =
        loopState c [] (encodeNat (k + ps.length)) (foldFrames U c ps k a) := by
  intro j
  induction j with
  | zero =>
    intro ps k a h
    rw [List.eq_nil_of_length_eq_zero (by omega : ps.length = 0)]
    simp [foldFrames]
  | succ j ih =>
    intro ps k a h
    rw [Function.iterate_succ_apply]
    cases ps with
    | nil =>
      have hfix : loopStep U (loopState c [] (encodeNat k) a) = loopState c [] (encodeNat k) a := by
        rw [loopStep_eq]
        simp
      have e := ih [] k a (by simp)
      simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero,
        foldFrames] at e ⊢
      rw [hfix, e]
    | cons p ps =>
      have hs : loopStep U (loopState c ((p :: ps).map delimit).flatten (encodeNat k) a) =
          loopState c (ps.map delimit).flatten (encodeNat (k + 1))
            (U (loopState c p (encodeNat k) a)) := by
        rw [loopStep_eq]
        simp only [fc_state, fr_state, fk_state, fa_state, List.map_cons, List.flatten_cons,
          frames_cons_isEmpty, Bool.false_eq_true, ↓reduceIte, afterFrame_delimit,
          firstFrame_delimit, succBits_encodeNat]
      rw [hs, ih ps (k + 1) _ (by simp at h; omega)]
      simp only [foldFrames, List.length_cons]
      rw [show k + 1 + ps.length = k + (ps.length + 1) by omega]

section bound

variable (U : List Bool → List Bool) (R : Polynomial ℕ)
  (hR : ∀ c p k a, (U (loopState c p k a)).length ≤
    a.length + R.eval (c.length + p.length + k.length))

include hR in
private theorem step_fields (s : List Bool) :
    fc (loopStep U s) = fc s ∧ (fr (loopStep U s)).length ≤ (fr s).length ∧
      (fk (loopStep U s)).length ≤ (fk s).length + 1 ∧
      (fa (loopStep U s)).length ≤
        (fa s).length + R.eval ((fc s).length + (fr s).length + (fk s).length) := by
  rw [loopStep_eq]
  split
  · rw [fc_state, fr_state, fk_state, fa_state]
    exact ⟨rfl, le_rfl, by omega, by omega⟩
  · rw [fc_state, fr_state, fk_state, fa_state]
    refine ⟨rfl, length_afterFrame_le _, length_succBits _, ?_⟩
    have h₁ := hR (fc s) (firstFrame (fr s)) (fk s) (fa s)
    have h₂ := length_frames (fr s)
    have h₃ := eval_mono R (show (fc s).length + (firstFrame (fr s)).length + (fk s).length ≤
      (fc s).length + (fr s).length + (fk s).length by omega)
    omega

include hR in
private theorem iter_fields (s : List Bool) : ∀ i : ℕ,
    fc ((loopStep U)^[i] s) = fc s ∧ (fr ((loopStep U)^[i] s)).length ≤ (fr s).length ∧
      (fk ((loopStep U)^[i] s)).length ≤ (fk s).length + i ∧
      (fa ((loopStep U)^[i] s)).length ≤ (fa s).length +
        i * R.eval ((fc s).length + (fr s).length + (fk s).length + i) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨g₁, g₂, g₃, g₄⟩ := step_fields U R hR ((loopStep U)^[i] s)
    rw [Function.iterate_succ_apply']
    refine ⟨g₁.trans h₁, g₂.trans h₂, by omega, ?_⟩
    have m₁ := eval_mono R (show (fc ((loopStep U)^[i] s)).length +
        (fr ((loopStep U)^[i] s)).length + (fk ((loopStep U)^[i] s)).length ≤
        (fc s).length + (fr s).length + (fk s).length + (i + 1) by
      rw [h₁]; omega)
    have m₂ := eval_mono R (show (fc s).length + (fr s).length + (fk s).length + i ≤
      (fc s).length + (fr s).length + (fk s).length + (i + 1) by omega)
    have m₃ := Nat.mul_le_mul_left i m₂
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem loopStep_shape (s : List Bool) :
    loopStep U s = loopState (fc (loopStep U s)) (fr (loopStep U s)) (fk (loopStep U s))
      (fa (loopStep U s)) := by
  by_cases h : (fr s).isEmpty <;> simp [loopStep_eq, h]

include hR in
private theorem length_iterate_le (s : List Bool) (i : ℕ) :
    ((loopStep U)^[i] s).length ≤ 3 * s.length + 2 * i + 3 +
      i * R.eval (s.length + i) := by
  have hs := fields_sum s
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    omega
  | succ i =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := iter_fields U R hR s (i + 1)
    have heq : (loopStep U)^[i + 1] s = loopState (fc ((loopStep U)^[i + 1] s))
        (fr ((loopStep U)^[i + 1] s)) (fk ((loopStep U)^[i + 1] s))
        (fa ((loopStep U)^[i + 1] s)) := by
      rw [Function.iterate_succ_apply']
      exact loopStep_shape U _
    have m₁ := eval_mono R (show (fc s).length + (fr s).length + (fk s).length + (i + 1) ≤
      s.length + (i + 1) by omega)
    have m₂ := Nat.mul_le_mul_left (i + 1) m₁
    rw [heq, length_state, h₁]
    omega

end bound

/-- **One step of the frame loop is polynomial-time.** If the update $U$ is polynomial-time
computable, then so is one step of the frame loop with update $U$. -/
theorem polyLoopStep {U : List Bool → List Bool} (hU : IsPolyTime U) :
    IsPolyTime (loopStep U) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hr : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hk : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have ha : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have hst {c r k a : List Bool → List Bool} (h₁ : IsPolyTime c) (h₂ : IsPolyTime r)
      (h₃ : IsPolyTime k) (h₄ : IsPolyTime a) :
      IsPolyTime fun s => loopState (c s) (r s) (k s) (a s) :=
    polyPack h₁ (polyPack h₂ (polyPack h₃ h₄))
  exact polyIte (hr.comp polyIsEmpty) (hst hF hr hk ha)
    (hst hF (hr.comp hA) (hk.comp polySuccBits) ((hst hF (hr.comp hF) hk ha).comp hU))

/-- **The frame loop is polynomial-time.** Let $U$ be a polynomial-time computable map from bit
strings to bit strings, and suppose that there is a polynomial $R$ with natural-number coefficients
such that $|U(\delta(c)\,\delta(p)\,\delta(k)\,a)| \le |a| + R(|c| + |p| + |k|)$ for all bit
strings $c$, $p$, $k$ and $a$, where $\delta$ is the self-delimiting form of bit strings. Then the
frame loop of $U$, which visits the frames of a raw list one at a time and updates an accumulator
with $U$, is polynomial-time computable. The bound on $U$ keeps every intermediate state of
polynomial length on all inputs, encodings or not.

Source: derived here. -/
theorem polyFrameLoop {U : List Bool → List Bool} (hU : IsPolyTime U) (R : Polynomial ℕ)
    (hR : ∀ c p k a, (U (loopState c p k a)).length ≤
      a.length + R.eval (c.length + p.length + k.length)) :
    IsPolyTime (frameLoop U) := by
  have hA := polyAfterFrame
  have hiter := IsPolyTime.iterate_of_length_bound (polyLoopStep hU)
    (Polynomial.C 9 * Polynomial.X + Polynomial.C 15 + Polynomial.C 3 *
      ((Polynomial.X + 1) * R.comp (Polynomial.C 2 * Polynomial.X + 1)))
    (fun s i hi => by
      simp only [length_bitEncode_bits] at hi ⊢
      have h := length_iterate_le U R hR s i
      have m₁ := eval_mono R (show s.length + i ≤ 2 * (3 * s.length) + 1 by omega)
      have m₂ := Nat.mul_le_mul_left i m₁
      have m₃ := Nat.mul_le_mul_right (R.eval (2 * (3 * s.length) + 1)) hi
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_comp]
      omega)
  exact hiter.comp ((hA.comp hA).comp hA)

/-- **The frame loop on a list of frames.** Started on the state
$\delta(c)\,\delta(r)\,\delta(\varepsilon)\,a$, where $r = \delta(p_0) \cdots \delta(p_{n-1})$
and $\varepsilon$ is the empty bit string, the frame loop visits every payload $p_i$ with counter
value $i$ and returns the resulting accumulator. -/
theorem frameLoop_frames (U : List Bool → List Bool) (c : List Bool) (ps : List (List Bool))
    (a : List Bool) :
    frameLoop U (loopState c (ps.map delimit).flatten [] a) = foldFrames U c ps 0 a := by
  have h := loopStep_iterate U c
    ((bitEncode (loopState c (ps.map delimit).flatten [] a)).length + 1) ps 0 a (by
      have := PolyRaw.length_le_frames ps
      rw [length_bitEncode_bits, length_state]
      omega)
  have h0 : encodeNat 0 = [] := rfl
  rw [h0] at h
  unfold frameLoop
  rw [h]
  exact fa_state _ _ _ _

/-! ### Maps over lists -/

namespace PolyRaw

private theorem flatMap_singleton_map {X Y : Type} (g : X → Y) (l : List X) :
    (l.flatMap fun x => [g x]) = l.map g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- **Indexed flat map over a list with a shared context.** Let $h : \alpha \to
\mathrm{List}\,\delta$ be raw polynomial-time, and let $f : \alpha \to \delta \times \mathbb{N}
\to \mathrm{List}\,\beta$ be such that $(a, (d, i)) \mapsto f(a, (d, i))$ is raw polynomial-time.
Then the map sending $a$ to the concatenation of $f(a, (d_i, i))$ over the elements $d_i$ of $h(a)$
with their positions $i$ is raw polynomial-time. No bound on the sizes of the values is needed:
each output piece depends only on the input and one element.

Source: derived here. -/
theorem listFlatMapIdx {h : α → List δ} {f : α → δ × ℕ → List β} (hh : PolyRaw h)
    (hf : PolyRaw (fun p : α × (δ × ℕ) => f p.1 p.2)) :
    PolyRaw (fun a => ((h a).zipIdx).flatMap (f a)) := by
  obtain ⟨H, hH, hHe⟩ := hh
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨pF, hpF⟩ := IsPolyTime.length_bound hF
  let U := fun s => afterFrame (afterFrame (afterFrame s)) ++ F (delimit (firstFrame s) ++
      (delimit (firstFrame (afterFrame s)) ++ firstFrame (afterFrame (afterFrame s))))
  have hFF := polyFirstFrame
  have hAA := polyAfterFrame
  have hU : IsPolyTime U := polyAppend ((hAA.comp hAA).comp hAA)
    ((polyPack hFF (polyPack (hAA.comp hFF) ((hAA.comp hAA).comp hFF))).comp hF)
  have hUe (c p k a : List Bool) :
      U (loopState c p k a) = a ++ F (delimit c ++ (delimit p ++ k)) := by
    simp [U, loopState]
  have hR : ∀ c p k a, (U (loopState c p k a)).length ≤
      a.length + (pF.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)).eval
        (c.length + p.length + k.length) := by
    intro c p k a
    rw [hUe]
    have h₁ := hpF (delimit c ++ (delimit p ++ k))
    have h₂ := eval_mono pF (show (delimit c ++ (delimit p ++ k)).length ≤
      2 * (c.length + p.length + k.length) + 2 by simp; omega)
    simp only [List.length_append, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h₁ h₂ ⊢
    omega
  refine ⟨fun x => frameLoop U (loopState x (H x) [] []),
    (polyPack polyId (polyPack hH (polyPack (polyConst []) (polyConst [])))).comp
      (polyFrameLoop hU _ hR), fun a => ?_⟩
  have key : ∀ (l : List δ) (k : ℕ) (acc : List Bool),
      foldFrames U (bitEncode a) (l.map bitEncode) k acc =
        acc ++ bitEncode ((l.zipIdx k).flatMap (f a)) := by
    intro l
    induction l with
    | nil => intro k acc; simp [foldFrames, encode_nil]
    | cons d l ih =>
      intro k acc
      simp only [List.map_cons, foldFrames, List.zipIdx_cons, List.flatMap_cons, encode_append]
      rw [ih, hUe]
      have he := hFe (a, (d, k))
      simp only [encode_pair, encode_nat] at he
      rw [he, List.append_assoc]
  change frameLoop U (loopState (bitEncode a) (H (bitEncode a)) [] []) = _
  rw [hHe, encode_list (h a), frameLoop_frames, key]
  rfl

/-- **Flat maps over a list with a shared context.** If a map $h$ from $\alpha$ to lists and the map
$(a, d) \mapsto f(a, d)$ to lists are raw polynomial-time, then so is the map sending $a$ to the
concatenation of the lists $f(a, d)$ over the elements $d$ of $h(a)$, in order. -/
theorem listFlatMap {h : α → List δ} {f : α → δ → List β} (hh : PolyRaw h)
    (hf : PolyRaw (fun p : α × δ => f p.1 p.2)) : PolyRaw (fun a => (h a).flatMap (f a)) := by
  have hp : PolyRaw (fun p : α × (δ × ℕ) => (p.1, p.2.1)) :=
    pair (fst (β := δ × ℕ)) (comp (snd (α := α)) (fst (β := ℕ)))
  have hf' : PolyRaw (fun p : α × (δ × ℕ) => f p.1 p.2.1) := comp hp hf
  refine (listFlatMapIdx (f := fun a di => f a di.1) hh hf').congr fun a => ?_
  conv_rhs => rw [← List.zipIdx_map_fst 0 (h a)]
  rw [List.flatMap_map]

/-- **Map over a list with a shared context.** If $h : \alpha \to \mathrm{List}\,\delta$ is raw
polynomial-time and $(a, d) \mapsto f(a, d)$ is raw polynomial-time, then so is
$a \mapsto (f(a, d))_{d \in h(a)}$.

Source: derived here. -/
theorem listMap {h : α → List δ} {f : α → δ → β} (hh : PolyRaw h)
    (hf : PolyRaw (fun p : α × δ => f p.1 p.2)) : PolyRaw (fun a => (h a).map (f a)) :=
  (listFlatMap (f := fun a d => [f a d]) hh (singleton hf)).congr fun a =>
    flatMap_singleton_map (f a) (h a)

/-- **Pairing the elements of a list with their positions.** The map sending a list $(d_0, \dots,
d_{n-1})$ to $((d_0, 0), \dots, (d_{n-1}, n - 1))$ is raw polynomial-time. -/
theorem zipIdx : PolyRaw (fun l : List δ => l.zipIdx) :=
  (listFlatMapIdx (h := fun l : List δ => l) (f := fun _ di => [di]) PolyRaw.id
    (singleton (snd (α := List δ) (β := δ × ℕ)))).congr fun l =>
      flatMap_singleton_map (fun di => di) l.zipIdx |>.trans (List.map_id' _)

/-- **Indexed maps over a list with a shared context.** If a map $h$ from $\alpha$ to lists and the
map $(a, (d, i)) \mapsto f(a, (d, i))$ are raw polynomial-time, then so is the map sending $a$ to
the list of the values $f(a, (d_i, i))$, where $d_i$ is the element of $h(a)$ at position $i$. -/
theorem listMapIdx {h : α → List δ} {f : α → δ × ℕ → β} (hh : PolyRaw h)
    (hf : PolyRaw (fun p : α × (δ × ℕ) => f p.1 p.2)) :
    PolyRaw (fun a => ((h a).zipIdx).map (f a)) :=
  listMap (h := fun a => (h a).zipIdx) (f := f) (comp hh zipIdx) hf

/-- **Sublist of length at most one at a binary index.** The map sending a list $m$ and an index
$i$ to the list of the elements of $m$ at position $i$ (one element when $i < |m|$, none
otherwise) is raw polynomial-time.

Source: derived here. -/
theorem dropTakeOne : PolyRaw (fun p : List β × ℕ => (p.1.drop p.2).take 1) := by
  refine ⟨fun x => if frameLt (afterFrame x) (firstFrame x) then
      delimit (frameAt (afterFrame x) (firstFrame x)) ++ [] else [],
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyPack (polyFrameAt polyAfterFrame polyFirstFrame) (polyConst [])) (polyConst []),
    fun p => ?_⟩
  obtain ⟨m, i⟩ := p
  have hb : undelimitBlocks (bitEncode m) = some (m.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [encode_pair, firstFrame_delimit, afterFrame_delimit, encode_nat, frameLt, frameAt,
    hb, decode_encodeNat, List.length_map]
  by_cases hi : i < m.length
  · have ht : (m.drop i).take 1 = [m[i]] := by rw [List.drop_eq_getElem_cons hi]; rfl
    split
    · rw [ht, encode_cons, encode_nil,
        List.getD_eq_getElem (m.map bitEncode) [] (by simpa using hi), List.getElem_map]
    · simp_all
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp [hi, encode_nil]

omit [BitstringEncoding β] [BitstringEncoding δ] in
private theorem zip_eq (m : List β) : ∀ (l : List δ) (n : ℕ),
    (l.zipIdx n).flatMap (fun di => ((m.drop di.2).take 1).map (fun b => (di.1, b))) =
      l.zip (m.drop n) := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons d l ih =>
    intro n
    rw [List.zipIdx_cons, List.flatMap_cons, ih]
    cases hm : m.drop n with
    | nil =>
      have h' : m.drop (n + 1) = [] := by rw [← List.tail_drop, hm]; rfl
      simp [h']
    | cons b t =>
      have h' : m.drop (n + 1) = t := by rw [← List.tail_drop, hm]; rfl
      simp [h']

/-- **Zipping two lists is raw polynomial-time.**

Source: derived here. -/
theorem zip : PolyRaw (fun p : List δ × List β => p.1.zip p.2) := by
  have h₁ : PolyRaw (fun q : (List δ × List β) × (δ × ℕ) => (q.1.2, q.2.2)) :=
    pair (comp (fst (β := δ × ℕ)) (snd (α := List δ)))
      (comp (snd (α := List δ × List β)) (snd (α := δ)))
  have p₁ : PolyRaw (fun r : ((List δ × List β) × (δ × ℕ)) × β => r.1) := fst
  have p₂ : PolyRaw (fun x : (List δ × List β) × (δ × ℕ) => x.2) := snd
  have p₃ : PolyRaw (fun y : δ × ℕ => y.1) := fst
  have p₄ : PolyRaw (fun r : ((List δ × List β) × (δ × ℕ)) × β => r.2) := snd
  have h₂ : PolyRaw (fun r : ((List δ × List β) × (δ × ℕ)) × β => (r.1.2.1, r.2)) :=
    pair (comp (comp p₁ p₂) p₃) p₄
  have h₃ := comp h₁ (dropTakeOne (β := β))
  have hf : PolyRaw (fun q : (List δ × List β) × (δ × ℕ) =>
      ((q.1.2.drop q.2.2).take 1).map (fun b => (q.2.1, b))) :=
    listMap (h := fun q : (List δ × List β) × (δ × ℕ) => (q.1.2.drop q.2.2).take 1)
      (f := fun q b => (q.2.1, b)) h₃ h₂
  refine (listFlatMapIdx (h := fun p : List δ × List β => p.1)
    (f := fun p di => ((p.2.drop di.2).take 1).map (fun b => (di.1, b))) fst hf).congr
    fun p => ?_
  have := zip_eq p.2 p.1 0
  rwa [List.drop_zero] at this

end PolyRaw

/-! ### Unary padding -/

private theorem flatMap_const_replicate {X : Type} (m : ℕ) (b : Bool) (l : List X) :
    (l.flatMap fun _ => List.replicate m b) = List.replicate (m * l.length) b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, ih, ← List.replicate_add, List.length_cons]
    congr 1
    rw [Nat.mul_add_one]
    omega

private theorem polyMulLength {m : List Bool → ℕ}
    (hm : IsPolyTime fun x => List.replicate (m x) true) :
    IsPolyTime fun x => List.replicate (m x * x.length) true := by
  have h := (PolyRaw.listFlatMapIdx (h := fun x : List Bool => x)
    (f := fun x _ => List.replicate (m x) true) PolyRaw.id
    (PolyRaw.comp PolyRaw.fst (PolyRaw.of_bits hm))).isPolyTime
  convert h using 2 with x
  simp only [flatMap_const_replicate, List.length_zipIdx]

/-- **Unary padding to a polynomial in the input length is polynomial-time.** For every polynomial
$q$ with natural-number coefficients, the map sending a bit string $x$ to the bit string of
$q(|x|)$ ones is polynomial-time computable.

Source: derived here. -/
theorem polyReplicate (q : Polynomial ℕ) :
    IsPolyTime fun x : List Bool => List.replicate (q.eval x.length) true := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    convert polyAppend hp hq using 2 with x
    rw [Polynomial.eval_add, List.replicate_add]
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    induction n with
    | zero => simpa using polyConst (List.replicate c true)
    | succ n ih =>
      have h := polyMulLength ih
      convert h using 3 with x
      ring

namespace PolyRaw

/-- **Unary padding to a polynomial in the encoding length.** For a polynomial $q$ with
natural-number coefficients, the map sending $a$ to the list of $q(|e(a)|)$ copies of true is raw
polynomial-time. -/
theorem replicateLength (q : Polynomial ℕ) :
    PolyRaw (fun a : α => List.replicate (q.eval (bitEncode a).length) true) :=
  ⟨fun x => bitEncode (List.replicate (q.eval x.length) true),
    (polyReplicate q).comp polyEncode, fun _ => rfl⟩

end PolyRaw

/-! ### Truncation to a unary length -/

-- One step of truncation on `delimit u ++ delimit w ++ o`: move the first bit of `w` to the end
-- of `o`, consuming one bit of the budget `u`.
private def takeStep (s : List Bool) : List Bool :=
  if (firstFrame s).isEmpty || (firstFrame (afterFrame s)).isEmpty then
    delimit (firstFrame s) ++ (delimit (firstFrame (afterFrame s)) ++ afterFrame (afterFrame s))
  else
    delimit (firstFrame s).tail ++ (delimit (firstFrame (afterFrame s)).tail ++
      (afterFrame (afterFrame s) ++ [(firstFrame (afterFrame s)).headD false]))

private theorem length_takeStep (s : List Bool) : (takeStep s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  unfold takeStep
  split <;> simp only [List.length_append, length_delimit, List.length_tail,
    List.length_cons, List.length_nil] <;> omega

private theorem polyTakeStep : IsPolyTime takeStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyIte (combine Bool.or (hF.comp polyIsEmpty) ((hA.comp hF).comp polyIsEmpty))
    (polyPack hF (polyPack (hA.comp hF) (hA.comp hA)))
    (polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
      (polyAppend (hA.comp hA) (polyBit (polyHead (hA.comp hF))))))

private theorem takeStep_iterate : ∀ (j : ℕ) (u w o : List Bool), (u.length ≤ j ∨ w.length ≤ j) →
    ∃ u' w', takeStep^[j] (delimit u ++ (delimit w ++ o)) =
      delimit u' ++ (delimit w' ++ (o ++ w.take u.length)) := by
  intro j
  induction j with
  | zero =>
    intro u w o h
    rcases h with h | h
    · rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0)]
      exact ⟨[], w, by simp⟩
    · rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
      exact ⟨u, [], by simp⟩
  | succ j ih =>
    intro u w o h
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      have hs : takeStep (delimit [] ++ (delimit w ++ o)) = delimit [] ++ (delimit w ++ o) := by
        simp [takeStep]
      rw [hs]
      exact ih [] w o (by simp)
    | cons b u =>
      cases w with
      | nil =>
        have hs : takeStep (delimit (b :: u) ++ (delimit [] ++ o)) =
            delimit (b :: u) ++ (delimit [] ++ o) := by
          simp [takeStep]
        rw [hs]
        exact ih (b :: u) [] o (by simp)
      | cons c w =>
        have hs : takeStep (delimit (b :: u) ++ (delimit (c :: w) ++ o)) =
            delimit u ++ (delimit w ++ (o ++ [c])) := by
          simp [takeStep]
        rw [hs]
        obtain ⟨u', w', e⟩ := ih u w (o ++ [c]) (by simp at h; omega)
        exact ⟨u', w', by rw [e]; simp⟩

-- Truncate the bits after the first frame to the length of that frame's payload.
private def takeRaw (s : List Bool) : List Bool :=
  afterFrame (afterFrame (takeStep^[(bitEncode (delimit (firstFrame s) ++
    (delimit (afterFrame s) ++ []))).length + 1] (delimit (firstFrame s) ++
      (delimit (afterFrame s) ++ []))))

private theorem takeRaw_eq (s : List Bool) :
    takeRaw s = (afterFrame s).take (firstFrame s).length := by
  unfold takeRaw
  obtain ⟨u', w', e⟩ := takeStep_iterate
    ((bitEncode (delimit (firstFrame s) ++ (delimit (afterFrame s) ++ []))).length + 1)
    (firstFrame s) (afterFrame s) [] (by
      left
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit]
      omega)
  rw [e]
  simp

private theorem polyTakeRaw : IsPolyTime takeRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hiter := IsPolyTime.iterate polyTakeStep 9 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_takeStep t
    omega)
  exact ((polyPack hF (polyPack hA (polyConst []))).comp hiter).comp (hA.comp hA)

/-! ### Folds -/

namespace PolyRaw

/-- **Left fold with a polynomially bounded accumulator.** Let $f : \gamma \times \alpha \to
\gamma$ be raw polynomial-time, and let $q$ be a polynomial with natural-number coefficients such
that for every $c \in \gamma$ and every list $l$ over $\alpha$ the left fold
$\mathrm{foldl}_f(c, l) = f(\dots f(f(c, l_1), l_2) \dots, l_n)$ satisfies
$|e(\mathrm{foldl}_f(c, l))| \le q(|e((c, l))|)$, where $e$ is the canonical bitstring encoding.
Then $(c, l) \mapsto \mathrm{foldl}_f(c, l)$ is raw polynomial-time. Some such bound is needed:
the fold that doubles a list at every step is not polynomial-time.

Source: derived here. -/
theorem foldl {f : γ × α → γ} (hf : PolyRaw f) (q : Polynomial ℕ)
    (hq : ∀ (c : γ) (l : List α),
      (bitEncode (l.foldl (fun c a => f (c, a)) c)).length ≤ q.eval (bitEncode (c, l)).length) :
    PolyRaw (fun p : γ × List α => p.2.foldl (fun c a => f (c, a)) p.1) := by
  obtain ⟨F, hF, hFe⟩ := hf
  let U := fun s => takeRaw (delimit (firstFrame s) ++
    F (delimit (afterFrame (afterFrame (afterFrame s))) ++ firstFrame (afterFrame s)))
  have hFF := polyFirstFrame
  have hAA := polyAfterFrame
  have hU : IsPolyTime U := (polyPack hFF
    ((polyPack ((hAA.comp hAA).comp hAA) (hAA.comp hFF)).comp hF)).comp polyTakeRaw
  have hUe (c p k a : List Bool) :
      U (loopState c p k a) = (F (delimit a ++ p)).take c.length := by
    change takeRaw _ = _
    rw [takeRaw_eq]
    simp [loopState]
  have hR : ∀ c p k a, (U (loopState c p k a)).length ≤
      a.length + (Polynomial.X : Polynomial ℕ).eval (c.length + p.length + k.length) := by
    intro c p k a
    rw [hUe, Polynomial.eval_X]
    have := List.length_take_le c.length (F (delimit a ++ p))
    omega
  refine ⟨fun x => frameLoop U (loopState (List.replicate (q.eval x.length) true) (afterFrame x)
      [] (firstFrame x)),
    (polyPack (polyReplicate q) (polyPack polyAfterFrame (polyPack (polyConst [])
      polyFirstFrame))).comp (polyFrameLoop hU _ hR), fun p => ?_⟩
  obtain ⟨c₀, l⟩ := p
  change frameLoop U (loopState (List.replicate (q.eval (bitEncode (c₀, l)).length) true)
    (afterFrame (bitEncode (c₀, l))) [] (firstFrame (bitEncode (c₀, l)))) =
      bitEncode (l.foldl (fun c a => f (c, a)) c₀)
  rw [show afterFrame (bitEncode (c₀, l)) = bitEncode l from afterFrame_delimit _ _,
    show firstFrame (bitEncode (c₀, l)) = bitEncode c₀ from firstFrame_delimit _ _]
  set B := List.replicate (q.eval (bitEncode (c₀, l)).length) true with hB
  have key : ∀ (l : List α) (acc : γ) (k : ℕ),
      (∀ j ≤ l.length, (bitEncode ((l.take j).foldl (fun c a => f (c, a)) acc)).length ≤
        B.length) →
      foldFrames U B (l.map bitEncode) k (bitEncode acc) =
        bitEncode (l.foldl (fun c a => f (c, a)) acc) := by
    intro l
    induction l with
    | nil => intro acc k _; rfl
    | cons a l ih =>
      intro acc k hb
      simp only [List.map_cons, foldFrames, List.foldl_cons]
      have h₁ : (bitEncode (f (acc, a))).length ≤ B.length := hb 1 (by simp)
      rw [hUe, ← encode_pair, hFe, List.take_of_length_le h₁]
      exact ih (f (acc, a)) (k + 1) fun j hj => by
        have := hb (j + 1) (by simp; omega)
        simpa using this
  rw [encode_list l, frameLoop_frames, key]
  intro j hj
  have h₁ := hq c₀ (l.take j)
  have h₂ := eval_mono q (length_encode_take_le c₀ l j)
  rw [hB, List.length_replicate]
  omega

private theorem length_encodeNat_add (c m : ℕ) :
    (encodeNat (c + m)).length ≤ (encodeNat c).length + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := length_succBits (encodeNat (c + m))
    rw [succBits_encodeNat] at h
    rw [← Nat.add_assoc]
    omega

omit [BitstringEncoding α] in
private theorem foldl_succ (l : List α) (c : ℕ) :
    l.foldl (fun c _ => c + 1) c = c + l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons]; omega

/-- **The length of a list is raw polynomial-time**, with values in binary.

Source: derived here. -/
theorem length : PolyRaw (fun l : List α => l.length) := by
  have hf : PolyRaw (fun p : ℕ × α => p.1 + 1) := comp fst succ
  have h := foldl hf Polynomial.X (fun c l => by
    have h₁ := length_encodeNat_add c l.length
    have h₂ := length_le_encode_list l
    simp only [Polynomial.eval_X, foldl_succ, encode_nat, encode_pair, List.length_append,
      length_delimit]
    omega)
  refine (comp (pair (const 0) PolyRaw.id) h).congr fun l => ?_
  simp

private theorem range_eq (m : ℕ) : ∀ R : ℕ,
    ((List.replicate R true).zipIdx).flatMap (fun bi => if bi.2 < m then [bi.2] else []) =
      List.range (min m R) := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.replicate_succ', List.zipIdx_append, List.flatMap_append, ih]
    simp only [List.length_replicate, Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : R < m
    · simp only [h, ↓reduceIte]
      rw [show min m (R + 1) = R + 1 by omega, show min m R = R by omega]
      exact List.range_succ.symm
    · simp only [h, ↓reduceIte]
      rw [show min m (R + 1) = m by omega, show min m R = m by omega,
        List.append_nil]

/-- **Bounded ranges are raw polynomial-time.** Let $g : \alpha \to \mathbb{N}$ be raw
polynomial-time, and let $r$ be a polynomial with natural-number coefficients with
$g(a) \le r(|e(a)|)$ for every $a \in \alpha$. Then $a \mapsto (0, 1, \dots, g(a) - 1)$ is raw
polynomial-time. Some such bound is needed, since $g(a)$ is written in binary.

Source: derived here. -/
theorem range {g : α → ℕ} (hg : PolyRaw g) (r : Polynomial ℕ)
    (hr : ∀ a, g a ≤ r.eval (bitEncode a).length) : PolyRaw (fun a => List.range (g a)) := by
  have hsnd : PolyRaw (fun p : α × (Bool × ℕ) => p.2.2) := comp snd snd
  have hf : PolyRaw (fun p : α × (Bool × ℕ) => if p.2.2 < g p.1 then [p.2.2] else []) := by
    have h := ite (comp (pair hsnd (comp fst hg)) natLt) (singleton hsnd)
      (nil (α := α × (Bool × ℕ)) (β := ℕ))
    exact h.congr fun p => by simp
  refine (listFlatMapIdx (h := fun a => List.replicate (r.eval (bitEncode a).length) true)
    (f := fun a bi => if bi.2 < g a then [bi.2] else []) (replicateLength r) hf).congr
    fun a => ?_
  rw [range_eq, Nat.min_eq_left (hr a)]

/-- **The positions of a list.** The map sending a list $l$ to $(0, 1, \dots, |l| - 1)$ is raw
polynomial-time. -/
theorem rangeLength : PolyRaw (fun l : List α => List.range l.length) :=
  range length Polynomial.X (fun l => by simpa using length_le_encode_list l)

end PolyRaw

/-! ### Running a raw map on a decoded input -/

/-- **Polynomial-time canonicalization.** A type $\alpha$ with a canonical bitstring encoding $e$
is *polynomial-time canonicalizable* when there is a polynomial-time computable map $C$ from bit
strings to bit strings with $C(x) = e(a)$ whenever the bit string $x$ decodes as $a \in \alpha$.
Decoding may accept bit strings other than encodings, such as binary numbers with high zeros.

Source: derived here. -/
def PolyCanonical (α : Type) [BitstringEncoding α] : Prop :=
  ∃ C : List Bool → List Bool, IsPolyTime C ∧ ∀ x (a : α), bitDecode x = some a → C x = bitEncode a

/-- **Natural numbers are polynomial-time canonicalizable.** Removing high zero bits turns every bit
string that decodes as $n \in \mathbb{N}$ into the binary encoding of $n$, in polynomial time. -/
theorem polyCanonical_nat : PolyCanonical ℕ := by
  refine ⟨Cslib.Complexity.FramedCNF.normalizeNat,
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, fun x n h => ?_⟩
  change some (decodeNat x) = some n at h
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj h]
  rfl

/-- **Booleans are polynomial-time canonicalizable.** A bit string that decodes as a Boolean is
already the encoding of that Boolean. -/
theorem polyCanonical_bool : PolyCanonical Bool :=
  ⟨fun x => x, polyId, fun _ _ h => bool_eq_of_decode h⟩

/-- **Products of canonicalizable types are canonicalizable.** If $\alpha$ and $\beta$ are
polynomial-time canonicalizable, then so is $\alpha \times \beta$. -/
theorem polyCanonical_prod (hα : PolyCanonical α) (hβ : PolyCanonical β) :
    PolyCanonical (α × β) := by
  obtain ⟨C, hC, hCe⟩ := hα
  obtain ⟨D, hD, hDe⟩ := hβ
  refine ⟨fun x => delimit (C (firstFrame x)) ++ D (afterFrame x),
    polyPack (polyFirstFrame.comp hC) (polyAfterFrame.comp hD), fun x p h => ?_⟩
  obtain ⟨a, b⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  simp only [hCe _ _ h₁, hDe _ _ h₂, PolyRaw.encode_pair]

/-- **Lists over a canonicalizable type are canonicalizable.** If $\alpha$ is polynomial-time
canonicalizable, then so is the type of lists over $\alpha$. -/
theorem polyCanonical_list (hα : PolyCanonical α) : PolyCanonical (List α) := by
  obtain ⟨C, hC, hCe⟩ := hα
  obtain ⟨pC, hpC⟩ := IsPolyTime.length_bound hC
  let U := fun s => afterFrame (afterFrame (afterFrame s)) ++
    delimit (C (firstFrame (afterFrame s)))
  have hU : IsPolyTime U := polyAppend ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    ((polyAfterFrame.comp polyFirstFrame).comp (hC.comp polyDelimit))
  have hUe (c p k a : List Bool) : U (loopState c p k a) = a ++ delimit (C p) := by
    simp [U, loopState]
  have hR : ∀ c p k a, (U (loopState c p k a)).length ≤
      a.length + (Polynomial.C 2 * pC + 1).eval (c.length + p.length + k.length) := by
    intro c p k a
    rw [hUe]
    have h₁ := hpC p
    have h₂ := eval_mono pC (show p.length ≤ c.length + p.length + k.length by omega)
    simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    omega
  refine ⟨fun x => frameLoop U (loopState [] x [] []),
    (polyPack (polyConst []) (polyPack polyId (polyPack (polyConst []) (polyConst [])))).comp
      (polyFrameLoop hU _ hR), fun x as h => ?_⟩
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have ex := blocks_decode_sound hb
  have key : ∀ (bs : List (List Bool)) (k : ℕ) (acc : List Bool),
      foldFrames U [] bs k acc = acc ++ (bs.map fun b => delimit (C b)).flatten := by
    intro bs
    induction bs with
    | nil => intro k acc; simp [foldFrames]
    | cons b bs ih =>
      intro k acc
      simp only [foldFrames, hUe, ih, List.map_cons, List.flatten_cons, List.append_assoc]
  change frameLoop U (loopState [] x [] []) = bitEncode as
  rw [ex, frameLoop_frames, key, List.nil_append, PolyRaw.encode_list as]
  clear h hm hb ex key
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hCe _ _ hba, ih]

namespace PolyRaw

/-- **Running a raw polynomial-time map on a decoded input.** Let $\alpha$ be polynomial-time
canonicalizable and polynomial-time decodable, let $g : \alpha \to \beta$ be raw polynomial-time
and let $d \in \beta$. Then the map sending a bit string $x$ to $g(a)$ when $x$ decodes as
$a \in \alpha$, and to $d$ when decoding fails, is polynomial-time computable.

Source: derived here. -/
theorem decodeElim {g : α → β} (hc : PolyCanonical α) (hd : PolyDecodable α) (hg : PolyRaw g)
    (d : β) : IsPolyTime (fun x : List Bool => (bitDecode (α := α) x).elim d g) := by
  obtain ⟨C, hC, hCe⟩ := hc
  obtain ⟨G, hG, hGe⟩ := hg
  apply polyDecode
  have h := polyIte (hd _ polyId) (hC.comp hG) (polyConst (bitEncode d))
  convert h using 2 with x
  cases hx : bitDecode (α := α) x with
  | none => simp
  | some a => simp [hCe x a hx, hGe]

end PolyRaw

end Cslib.Complexity.PolynomialEncoding
