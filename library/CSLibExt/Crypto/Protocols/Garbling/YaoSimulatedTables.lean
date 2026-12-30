/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Garbling.PointAndPermute

/-!
# Yao's simulated tables decode to the prescribed output

Fix `κ` and a circuit of two-input Boolean gates, given as a straight-line program
(`Cslib.Circuits.Program`) whose gates are numbered `1, …, g` in order, together with circuit
outputs that are gate-output wires. Choose an active label `L_w = (k_w, p_w)` on every wire, with
`k_w ∈ {0,1}^κ` and `p_w ∈ {0,1}`, encoded as the key followed by the pointer bit
(`PointAndPermute.tokenBits`). Let `H` be any function from finite bit strings to
`{0,1}^{κ+1}`, let `h` be its last output bit, and read the gate query `H(k_a, k_b, i)` and the
output query `h(k_w, out, j)` through two encodings `encGate` and `encOut` of these tuples as bit
strings.

The simulated table of gate `i` with input wires `a`, `b` and output wire `c` holds
`H(k_a, k_b, i) ⊕ L_c` in slot `(p_a, p_b)` and arbitrary `(κ+1)`-bit strings in its other three
slots (`simGate`). The decoding table of a circuit-output wire `w` driven by gate `j`, with
prescribed bit `z_w`, holds `h(k_w, out, j) ⊕ z_w` in slot `p_w` and an arbitrary bit in its other
slot (`decodeTable`). Evaluating gate `i` selects the slot indexed by the two current pointer
bits and exclusive-ors it with `H` at the two current keys and `i` (`simEvalGate`); decoding an
output selects the slot indexed by its pointer and exclusive-ors it with `h` at its key and its
driving gate (`decodeOutput`).

These are the tables of the simulator of Yao's protocol, built from the active labels alone. They
are not main's garbling scheme `Cslib.Crypto.ProjectiveGarbling.yao` or `pointAndPermute`: the
gate pad here is one value `H(k_a, k_b, i)` of the two active keys and the gate number, rather
than a row cipher or a pad `F(A, t) ⊕ F(B, t)`, only the active slot of a table is determined,
and each output wire has its own two-entry decoding table instead of a permute bit.

`trace_simProgram` shows that evaluation recovers the chosen label on every wire, and
`yao_simulated_tables_decode` that the evaluation recovers the chosen label on every gate-output
wire and that decoding returns the prescribed bits in circuit-output order, for every choice of
labels, `H`, encodings and inactive entries. The encodings need not be injective or have disjoint
ranges; injective encodings with disjoint ranges are a special case.

`simProgram` and `trace_simProgram` follow `garbleProgram` and `trace_garbleProgram` of
`CSLibExt/Crypto/Protocols/Garbling/PointAndPermute`.

## References

* [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
  Computation* (§3.1.1, pp. 36–37, and §3.1.2, Figures 3.1–3.2, pp. 38–39)][evans2018pragmatic]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.ProjectiveGarbling.YaoSimulation

open Cslib.Circuits PointAndPermute

variable {κ n : ℕ}

/-- **A simulated garbled gate.** The gate's number and its table, a `(κ+1)`-bit string for each
pair of bits. -/
abbrev SimGate (κ : ℕ) := ℕ × (Bool → Bool → Fin (κ + 1) → Bool)

/-- **Simulated table of a gate.** For gate number `i` with active input labels `la = (k_a, p_a)`
and `lb = (k_b, p_b)` and active output label `lc`, slot `(p_a, p_b)` holds `H(k_a, k_b, i) ⊕ L_c`
(the gate query read through `encGate`, `L_c` as `tokenBits lc`), and every other slot `(α, β)`
holds the arbitrary string `J α β`. The gate number is stored with the table. -/
def simGate (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool) (i : ℕ)
    (J : Bool → Bool → Fin (κ + 1) → Bool) (la lb lc : (Fin κ → Bool) × Bool) : SimGate κ :=
  (i, fun α β =>
    if α = la.2 ∧ β = lb.2 then fun t => H (encGate la.1 lb.1 i) t ^^ tokenBits lc t
    else J α β)

/-- **Simulated garbled program.** Replace the line of each gate of a program by its simulated
table (`simGate`), numbering the gates `1, 2, …` in order and keeping their input wires. The
active labels are `si` on the circuit inputs and `sg` on the gate outputs, and `J i` gives the
inactive slots of the gate at position `i` (numbered `i + 1`). -/
def simProgram (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool)
    (si : Fin n → (Fin κ → Bool) × Bool) : {g : ℕ} →
    Program (binaryBasis (Bool → Bool → Bool)) n g → (Fin g → (Fin κ → Bool) × Bool) →
    (Fin g → Bool → Bool → Fin (κ + 1) → Bool) → Program (binaryBasis (SimGate κ)) n g
  | _, .empty, _, _ => .empty
  | g + 1, .gate p line, sg, J =>
    let prior := fun i : Fin g => sg i.castSucc
    let wires := Wire.elim si prior
    (simProgram H encGate si p prior fun i => J i.castSucc).gate
      ⟨simGate H encGate (g + 1) (J (Fin.last g)) (wires (line.wires 0)) (wires (line.wires 1))
        (sg (Fin.last g)), line.wires⟩

/-- **Evaluation of a simulated gate.** With current labels `(k_a, p_a)` and `(k_b, p_b)` on its
two input wires, gate number `i` selects slot `(p_a, p_b)` of its table, exclusive-ors it with
`H(k_a, k_b, i)` and reads the result as a key followed by a pointer bit. -/
def simEvalGate (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool) :
    Interpretation (binaryBasis (SimGate κ)) ((Fin κ → Bool) × Bool) :=
  fun gt x => ofTokenBits fun t => gt.2 (x 0).2 (x 1).2 t ^^ H (encGate (x 0).1 (x 1).1 gt.1) t

/-- **The output query.** `h(k, out, j)`: the last output bit of `H` at the encoding of the key
`k`, the output tag and the gate number `j`. -/
def outBit (H : List Bool → Fin (κ + 1) → Bool) (encOut : (Fin κ → Bool) → ℕ → List Bool)
    (k : Fin κ → Bool) (j : ℕ) : Bool :=
  H (encOut k j) (Fin.last κ)

/-- **Decoding table of an output wire.** For the output wire of gate `j` (numbered `j + 1`)
with active label `(k_w, p_w)` and prescribed bit `z`, slot `p_w` holds `h(k_w, out, j + 1) ⊕ z`
and the other slot holds the arbitrary bit `J'`. -/
def decodeTable (H : List Bool → Fin (κ + 1) → Bool) (encOut : (Fin κ → Bool) → ℕ → List Bool)
    {g : ℕ} (sg : Fin g → (Fin κ → Bool) × Bool) (z : Fin g → Bool) (J' : Fin g → Bool → Bool)
    (j : Fin g) : Bool → Bool :=
  fun β => if β = (sg j).2 then outBit H encOut (sg j).1 ((j : ℕ) + 1) ^^ z j else J' j β

/-- **Decoding an output.** For the output wire of gate `j` (numbered `j + 1`) with decoding
table `D` and resulting label `(k, p)`, select slot `p` of `D` and exclusive-or it with
`h(k, out, j + 1)`. -/
def decodeOutput (H : List Bool → Fin (κ + 1) → Bool) (encOut : (Fin κ → Bool) → ℕ → List Bool)
    {g : ℕ} (j : Fin g) (D : Bool → Bool) (l : (Fin κ → Bool) × Bool) : Bool :=
  D l.2 ^^ outBit H encOut l.1 ((j : ℕ) + 1)

/-- **A simulated gate evaluates to its active output label.** If the current labels on the two
input wires are the active labels `la`, `lb` used to build the table, evaluating the gate gives
the active output label `lc`, whatever the inactive slots. -/
theorem simEvalGate_simGate (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool) (i : ℕ)
    (J : Bool → Bool → Fin (κ + 1) → Bool) (la lb lc : (Fin κ → Bool) × Bool)
    (x : Fin 2 → (Fin κ → Bool) × Bool) (ha : x 0 = la) (hb : x 1 = lb) :
    simEvalGate H encGate (simGate H encGate i J la lb lc) x = lc := by
  subst ha hb
  conv_rhs => rw [← ofTokenBits_tokenBits lc]
  simp only [simEvalGate, simGate, and_self, ↓reduceIte]
  congr 1
  funext t
  cases H (encGate (x 0).1 (x 1).1 i) t <;> simp

/-- **Simulated evaluation recovers the active labels.** Starting from the active labels `si`
on the circuit inputs, evaluating the simulated garbled program gives on every wire its active
label, whatever the inactive slots `J` and the function `H`. -/
theorem trace_simProgram (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool) {g : ℕ}
    (p : Program (binaryBasis (Bool → Bool → Bool)) n g) (si : Fin n → (Fin κ → Bool) × Bool)
    (sg : Fin g → (Fin κ → Bool) × Bool) (J : Fin g → Bool → Bool → Fin (κ + 1) → Bool)
    (w : Wire n g) :
    (simProgram H encGate si p sg J).trace (simEvalGate H encGate) si w = Wire.elim si sg w := by
  induction p with
  | empty => cases w with
    | input i => rfl
    | gate i => exact Fin.elim0 i
  | @gate g p line ih =>
    cases w with
    | input i => rfl
    | gate i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [simProgram, Program.trace, Wire.elim, Program.eval_gate_last]
        apply simEvalGate_simGate
        · exact ih _ _ (line.wires 0)
        · exact ih _ _ (line.wires 1)
      · simp only [simProgram, Program.trace, Wire.elim, Program.eval_gate_castSucc]
        exact ih _ _ (.gate j)

/-- **Yao's simulated tables decode to the prescribed output.** Fix `κ`, a circuit of two-input
Boolean gates given as a straight-line program `p` with `g` gates numbered `1, …, g` in order, and
circuit outputs `o r` (`r < m`), each a gate-output wire. Choose active labels `L_w = (k_w, p_w)`
on all wires (`si` on the circuit inputs, `sg` on the gate outputs), any function `H` from bit
strings to `{0,1}^{κ+1}` with gate and output queries read through `encGate` and `encOut`,
prescribed bits `z`, and arbitrary inactive entries `J` (gate tables) and `J'` (decoding tables).
Build the simulated tables (`simProgram`) and the decoding tables (`decodeTable`). Then
evaluating the gates in order from the labels `si` recovers `sg i` on the output wire of the gate
at every position `i` (numbered `i + 1`), and decoding the circuit outputs returns `z (o r)` for
every `r`, in circuit-output order.

Source: [D. Evans, V. Kolesnikov and M. Rosulek, *A Pragmatic Introduction to Secure Multi-Party
Computation* (§3.1.1, pp. 36–37, and §3.1.2, Figures 3.1–3.2, pp. 38–39)][evans2018pragmatic]
(not read; unverified). -/
theorem yao_simulated_tables_decode (H : List Bool → Fin (κ + 1) → Bool)
    (encGate : (Fin κ → Bool) → (Fin κ → Bool) → ℕ → List Bool)
    (encOut : (Fin κ → Bool) → ℕ → List Bool) {g m : ℕ}
    (p : Program (binaryBasis (Bool → Bool → Bool)) n g) (o : Fin m → Fin g)
    (si : Fin n → (Fin κ → Bool) × Bool) (sg : Fin g → (Fin κ → Bool) × Bool)
    (z : Fin g → Bool) (J : Fin g → Bool → Bool → Fin (κ + 1) → Bool)
    (J' : Fin g → Bool → Bool) :
    (∀ i : Fin g,
      (simProgram H encGate si p sg J).trace (simEvalGate H encGate) si (.gate i) = sg i) ∧
    (fun r => decodeOutput H encOut (o r) (decodeTable H encOut sg z J' (o r))
      ((simProgram H encGate si p sg J).trace (simEvalGate H encGate) si (.gate (o r)))) =
      fun r => z (o r) := by
  refine ⟨fun i => trace_simProgram H encGate p si sg J (.gate i), ?_⟩
  funext r
  rw [trace_simProgram H encGate p si sg J (.gate (o r))]
  simp only [decodeOutput, decodeTable, Wire.elim, ↓reduceIte]
  cases outBit H encOut (sg (o r)).1 ((o r : ℕ) + 1) <;> simp

end Cslib.Crypto.ProjectiveGarbling.YaoSimulation
