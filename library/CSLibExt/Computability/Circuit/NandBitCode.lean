/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Data.BitEncoding
import Mathlib.Tactic.Ring

/-!
# A fixed-shape bit format for NAND circuits

The three counts (inputs, gates, outputs) are external to the payload. Each gate reads two
addresses; its destination is implicit in its position. The final addresses select outputs
and may repeat. The inverse parser rebuilds the native CSLib syntax, not just an equivalent
Boolean function.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The fixed-shape format is defined here;
syntactic recovery and the bit bounds are proved here.
-/

public section

namespace Cslib.Circuits.NandCode

/-- **NAND-only circuit syntax.** The gate set has a single operation symbol, with two ordered
operands and no constant gates. Its intended Boolean operation is negated conjunction.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The constant-free syntax with a single
binary NAND operation is defined here. -/
abbrev signature : Signature := ⟨Unit, fun _ ↦ 2⟩

/-- **Boolean meaning of the NAND symbol.** For the single two-input gate in the binary NAND
basis, the result is false precisely when both argument bits are true.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The Boolean interpretation of that operation
is specified here. -/
@[expose] def interpretation : Interpretation signature Bool := fun _ x ↦ !(x 0 && x 1)

private def address (n k : ℕ) : Wire n k ≃ Fin (n + k) := (Wire.equiv n k).trans finSumFinEquiv

private def put {n k : ℕ} (w : ℕ) (a : Wire n k) : List Bool :=
  Nat.toBitsBE w (address n k a).val

private def get (n k w : ℕ) (bits : List Bool) : Option (Wire n k × List Bool) :=
  if w ≤ bits.length then
    let j := Nat.ofBitsBE (bits.take w)
    if h : j < n + k then some ((address n k).symm ⟨j, h⟩, bits.drop w) else none
  else none

private theorem get_put {n k w : ℕ} (hw : n + k ≤ 2 ^ w) (a : Wire n k) (rest : List Bool) :
    get n k w (put w a ++ rest) = some (a, rest) := by
  have hl : (put w a).length = w := Nat.length_toBitsBE _ _
  have hv : Nat.ofBitsBE (put w a) = (address n k a).val :=
    Nat.ofBitsBE_toBitsBE_of_lt ((address n k a).isLt.trans_le hw)
  simp only [get, List.length_append, hl, Nat.le_add_right, ite_true, List.take_left' hl,
    List.drop_left' hl, hv, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]

-- A tuple of fields serves for a gate's two operands and for the final output list.
private def putFields {n k : ℕ} (w : ℕ) : {m : ℕ} → (Fin m → Wire n k) → List Bool
  | 0, _ => []
  | _ + 1, f => put w (f 0) ++ putFields w (Fin.tail f)

private def getFields (n k w : ℕ) : (m : ℕ) → List Bool → Option ((Fin m → Wire n k) × List Bool)
  | 0, bits => some (Fin.elim0, bits)
  | m + 1, bits => do
    let (a, rest) ← get n k w bits
    let (f, tailBits) ← getFields n k w m rest
    return (Fin.cons a f, tailBits)

private theorem fields_roundTrip {n k w m : ℕ} (hw : n + k ≤ 2 ^ w) (f : Fin m → Wire n k)
    (rest : List Bool) : getFields n k w m (putFields w f ++ rest) = some (f, rest) := by
  induction m with
  | zero =>
    have hf : Fin.elim0 = f := funext fun i ↦ i.elim0
    simp [putFields, getFields, hf]
  | succ m ih => simp [putFields, getFields, List.append_assoc, get_put hw, ih, Fin.cons_self_tail]

private theorem fields_length {n k m : ℕ} (w : ℕ) (f : Fin m → Wire n k) :
    (putFields w f).length = m * w := by
  induction m with
  | zero => simp [putFields]
  | succ m ih => simp [putFields, put, ih, Nat.succ_mul, Nat.add_comm]

private def putProgram {n : ℕ} (w : ℕ) : {k : ℕ} → Program signature n k → List Bool
  | _, .empty => []
  | _, .gate p l => putProgram w p ++ putFields w l.wires

private def getProgram (n w : ℕ) : (k : ℕ) → List Bool → Option (Program signature n k × List Bool)
  | 0, bits => some (.empty, bits)
  | k + 1, bits => do
    let (p, rest) ← getProgram n w k bits
    let (args, tailBits) ← getFields n k w 2 rest
    return (.gate p ⟨(), args⟩, tailBits)

private theorem program_roundTrip {n k w : ℕ} (p : Program signature n k) (hw : n + k ≤ 2 ^ w)
    (rest : List Bool) : getProgram n w k (putProgram w p ++ rest) = some (p, rest) := by
  induction p generalizing rest with
  | empty => rfl
  | @gate k p l ih =>
    have hk : n + k ≤ 2 ^ w := by omega
    obtain ⟨⟨⟩, args⟩ := l
    simp [getProgram, putProgram, List.append_assoc, ih hk, fields_roundTrip hk]

private theorem program_length {n k : ℕ} (w : ℕ) (p : Program signature n k) :
    (putProgram w p).length = 2 * k * w := by
  induction p with
  | empty => simp [putProgram]
  | gate p l ih =>
    simp only [putProgram, List.length_append, fields_length, ih]
    ring

/-- **Fixed-shape binary payload.** For a NAND circuit with $n$ inputs, $s$ topologically ordered
gates and $m$ ordered outputs, serialize the two reads of each gate in order, then the $m$
output selections. Each address uses $\lceil\log_2(n+s)\rceil$ bits, most significant first.
The width is zero for at most one wire. Inputs are numbered first, followed by gates. The
counts are supplied separately and cost no payload bits.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The payload layout with externally supplied
dimensions is defined here. -/
def encode {n m : ℕ} (c : Circuit signature n m) : List Bool :=
  let w := Nat.clog 2 (n + c.size)
  putProgram w c.program ++ putFields w c.outputs

/-- **Checked decoding of NAND syntax.** Given external counts $n$ (inputs), $s$ (gates) and $m$
(outputs), parse two big-endian addresses per gate, then $m$ output addresses, each of width
$\lceil\log_2(n+s)\rceil$ (zero for at most one wire). Inputs come before gates in the
numbering. Truncation, surplus bits, and references outside the wires available at a read
cause decoding to fail.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The shape-indexed checked decoder is defined
here. -/
def decode (n s m : ℕ) (bits : List Bool) : Option (Circuit signature n m) := do
  let w := Nat.clog 2 (n + s)
  let (p, rest) ← getProgram n w s bits
  let (f, tailBits) ← getFields n s w m rest
  if tailBits.isEmpty then return ⟨p, f⟩ else none

/-- **Syntactic round trip.** Serializing a binary NAND circuit and parsing the payload with its
input, gate and output counts recovers that very circuit, with its gate order, both operand
positions, and even repeated output selections unchanged.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Exact recovery of the ordered circuit after
encoding is proved here. -/
theorem decode_encode {n m : ℕ} (c : Circuit signature n m) :
    decode n c.size m (encode c) = some c := by
  cases c with
  | @mk s p f =>
    have hw := Nat.le_pow_clog (by decide : 1 < 2) (n + s)
    have hf := fields_roundTrip hw f []
    rw [List.append_nil] at hf
    simp [decode, encode, program_roundTrip p hw, hf]

/-- **Injectivity with known shape.** Fix $n$ input bits, $s$ binary NAND gates in evaluation
order, and $m$ output selectors. Two circuits of this shape with identical payloads coincide
as ordered circuits, not merely as Boolean functions.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Injectivity of the payload for fixed
dimensions is proved here. -/
theorem encode_injective (n s m : ℕ) :
    Function.Injective (fun c : {c : Circuit signature n m // c.size = s} ↦ encode c.val) := by
  intro a b h
  apply Subtype.ext
  apply Option.some.inj
  rw [← decode_encode a.val, ← decode_encode b.val, a.property, b.property]
  exact congrArg (decode n s m) h

/-- **Exact payload length.** A circuit with $n$ inputs, $s$ gates all computing binary NAND, and
$m$ designated outputs occupies $(2s + m)\lceil\log_2(n+s)\rceil$ bits in this fixed-shape
format. The field width is zero if $n+s ≤ 1$; no counts are included in the payload.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact length of this payload, excluding
the dimensions, is proved here. -/
theorem length_encode {n m : ℕ} (c : Circuit signature n m) :
    (encode c).length = (2 * c.size + m) * Nat.clog 2 (n + c.size) := by
  simp [encode, program_length, fields_length, Nat.add_mul]

/-- **Gate-count description bound under arity bounds.** Fix a gate budget $s ≥ 2$. A binary NAND
circuit with at most $s$ gates, $n ≤ 2s$ inputs and $m ≤ s$ outputs uses at most
$9s\lceil\log_2 s\rceil$ payload bits. The input count, actual gate count and output count
are external; unused inputs and repeated outputs are allowed within these bounds.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The payload bound under the stated
restrictions on circuit arities is proved here. -/
theorem length_encode_le {n m s : ℕ} (c : Circuit signature n m) (hc : c.size ≤ s) (hs : 2 ≤ s)
    (hn : n ≤ 2 * s) (hm : m ≤ s) : (encode c).length ≤ 9 * s * Nat.clog 2 s := by
  let q := Nat.clog 2 s
  have hq : 0 < q := Nat.clog_pos (by decide) hs
  have hpow : s ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hwidth : Nat.clog 2 (n + c.size) ≤ q + 2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [pow_add]
    omega
  rw [length_encode]
  calc
    _ ≤ (3 * s) * (3 * q) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by dsimp [q]; ring

/-- **Short descriptions for NAND-computable functions.** Suppose a Boolean function on $n$
inputs with $m$ outputs is computed by a binary NAND circuit using at most $s$ gates, where
$s ≥ 2$, $n ≤ 2s$, and $m ≤ s$. There is a bit payload of length at most $9s\lceil\log_2
s\rceil$ that, given the input, gate and output counts, decodes to a circuit computing that
function.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The existence of a short decodable payload
for the specified bounded circuits is proved here. -/
theorem exists_short_description {n m s : ℕ} {f : (Fin n → Bool) → Fin m → Bool}
    (hf : ∃ c : Circuit signature n m, c.size ≤ s ∧ c.Computes interpretation f)
    (hs : 2 ≤ s) (hn : n ≤ 2 * s) (hm : m ≤ s) :
    ∃ (bits : List Bool) (c : Circuit signature n m), bits.length ≤ 9 * s * Nat.clog 2 s ∧
      c.size ≤ s ∧ decode n c.size m bits = some c ∧ c.Computes interpretation f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨encode c, c, length_encode_le c hc hs hn hm, hc, decode_encode c, hcf⟩

end Cslib.Circuits.NandCode
