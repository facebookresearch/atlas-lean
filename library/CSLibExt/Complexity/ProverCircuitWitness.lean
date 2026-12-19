/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# A circuit witness for an interactive prover

Instead of receiving an answer each round, the verifier receives one circuit before drawing its
private tape. It checks the wire numbers, then uses the same circuit throughout the conversation.
The circuit receives only an encoding of the public conversation and the current question.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, proof of Theorem 8.20, p. 162, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the replacement of the interactive prover by a circuit sent at the outset. It assumes
an implementing circuit for the honest strategy, not the class inclusion used to obtain one.
-/

public section

namespace ComplexityTheory.ProverWitness

open Cslib.Circuits Finset

local notation "Nand" => Signature.mk Unit (fun _ ↦ 2)
local notation "nandOp" => ((fun _ x ↦ !(x 0 && x 1)) : Interpretation Nand Bool)
local notation "Bits" => fun n : ℕ ↦ Fin n → Bool

/-- **A fixed-length message describing the prover's reply circuit.**
Store two ordered wire numbers for each of $s$ binary NAND gates and one for each of $a$
reply bits. All addresses occupy $u$ bits. Inputs come first, then gates in evaluation order.
Depending on the dimensions, a bit pattern may fail to describe a valid circuit.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. A circuit is the source's first message;
this fixed-width wire encoding specifies its bit cost for a single-gate basis. -/
abbrev Description (s a u : ℕ) := (Fin s → Fin 2 → BitVec u) × (Fin a → BitVec u)

private def numbering (n g : ℕ) := (Wire.equiv n g).trans finSumFinEquiv

private def word {n g : ℕ} (u : ℕ) (w : Wire n g) := BitVec.ofNat u (numbering n g w).val

private theorem word_val {n g u : ℕ} (h : n + g ≤ 2 ^ u) (w : Wire n g) :
    (word u w).toNat = (numbering n g w).val := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((numbering n g w).isLt.trans_le h)]

private def rows {n : ℕ} (u : ℕ) : {s : ℕ} → Program Nand n s → Fin s → Fin 2 → BitVec u
  | _, .empty => Fin.elim0
  | _, .gate p l => Fin.lastCases (fun t ↦ word u (l.wires t)) (rows u p)

private def parse {n u : ℕ} : (s : ℕ) → (Fin s → Fin 2 → BitVec u) → Option (Program Nand n s)
  | 0, _ => some .empty
  | s+1, g => do
    let p ← parse s (fun i ↦ g i.castSucc)
    let row := g (Fin.last s)
    if h : ∀ t, (row t).toNat < n + s then
      return p.gate ⟨(), fun t ↦ (numbering n s).symm ⟨(row t).toNat, h t⟩⟩
    else none

private theorem parse_rows {n s u : ℕ} (p : Program Nand n s) (h : n + s ≤ 2 ^ u) :
    parse s (rows u p) = some p := by
  induction p with
  | empty => rfl
  | @gate s p l ih =>
    obtain ⟨⟨⟩, args⟩ := l
    have h' : n + s ≤ 2^u := by omega
    simp [rows, parse, ih h', word_val h']

/-- **Check and decode the one-message prover description.**
For $n$ circuit inputs, gate $i$ may reference only the first $n+i$ wires. Every output must
reference one of the final $n+s$ wires. Reject a bad reference even in an unused gate; otherwise
return a circuit with the specified gate count and exactly $a$ output wires.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies the syntax checks needed
to interpret an arbitrary message as a strategy, or reject it before simulating any rounds. -/
def unpack {s a u : ℕ} (n : ℕ) (D : Description s a u) : Option (Circuit Nand n a) := do
  let p ← parse s D.1
  if h : ∀ i, (D.2 i).toNat < n + s then
    return ⟨p, fun i ↦ (numbering n s).symm ⟨(D.2 i).toNat, h i⟩⟩
  else none

/-- **Every bounded strategy circuit has a checked first message.**
For $n$ input bits and $s$ gates, let $u$ be the least natural number with $n+s\le 2^u$ (so
$u=0$ when $n+s\le1$). Every circuit with $a$ output bits decodes from a message of exactly
$(2s+a)u$ bits. Free output wires may be inputs,
repeated wires, or gates. There is no charge for announcing the fixed dimensions.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The polynomial-size circuit witness is
from the source; round-trip decoding and the finite bit count are supplied here. -/
theorem encodable {n a : ℕ} (C : Circuit Nand n a) :
    let u := Nat.clog 2 (n + C.size)
    (∃ D : Description C.size a u, unpack n D = some C) ∧
    Fintype.card (Description C.size a u) = 2 ^ ((2 * C.size + a) * u) := by
  intro u; have h : n + C.size ≤ 2 ^ u := Nat.le_pow_clog (by decide) _
  constructor
  · refine ⟨(rows u C.program, fun j ↦ word u (C.outputs j)), ?_⟩
    cases C with
    | mk p o => simp [unpack, parse_rows p h, word_val h]
  · have hw : Fintype.card (BitVec u) = 2 ^ u :=
      FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec u)
    simp only [Description, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hw,
      ← pow_mul, ← pow_add]
    congr 1; ring

/-- **Run a deterministic strategy against private verifier coins.**
The private tape and the public conversation determine each new question. Only the prior public
question/answer pairs (newest first) and the current question reach the prover. The returned
conversation includes one new pair per round.

Source: Arora and Barak, 8 January 2007 draft, Definition 8.5, p. 149, and Theorem 8.20 proof,
p. 162, <https://theory.cs.princeton.edu/complexity/book.pdf>. This fixes the input and makes
the separation between the verifier's private tape and the prover's view explicit. -/
def history {R Q A : Type*} (ask : R → List (Q × A) → Q) (reply : List (Q × A) → Q → A)
    (r : R) : ℕ → List (Q × A)
  | 0 => []
  | t+1 => let h := history ask reply r t; let q := ask r h; (q, reply h q) :: h

/-- **Verify the same up-front circuit throughout an adaptive conversation.**
Reject a malformed message. For a valid message, evaluate its circuit at each round on an $n$-bit
encoding of the public view and use all $a$ output bits as the reply. The terminal check may
inspect the verifier's private tape. The message is fixed before that tape is sampled.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The verifier runs both sides locally after
receiving a circuit. No further prover message and no description of the private tape is sent. -/
def verify {R Q : Type*} {n a s u : ℕ} (D : Description s a u) (t : ℕ)
    (ask : R → List (Q × Bits a) → Q) (view : List (Q × Bits a) → Q → Bits n)
    (check : R → List (Q × Bits a) → Bool) (r : R) : Bool :=
  match unpack n D with
  | none => false
  | some C => check r (history ask (fun h q ↦ C.eval nandOp (view h q)) r t)

/-- **Checking a single fixed circuit preserves interactive soundness.**
Let the set of private tapes be finite (it may be empty). Suppose every deterministic
public-history strategy is accepted on at most $B$ private tapes.
For any fixed message, of any dimensions, the one-message verifier also accepts on at most $B$
tapes. If decoding succeeds, the circuit induces one strategy simultaneously on all private
tapes. A malformed witness accepts on none. No assumption about an honest prover is needed.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is why the verifier need not trust
the submitted circuit. The count form specializes to probabilities for nonempty uniform tapes. -/
theorem soundness {R Q : Type*} [Fintype R] {n a s u : ℕ} (t B : ℕ)
    (ask : R → List (Q × Bits a) → Q) (view : List (Q × Bits a) → Q → Bits n)
    (check : R → List (Q × Bits a) → Bool)
    (hs : ∀ S, (univ.filter (fun r ↦ check r (history ask S r t))).card ≤ B)
    (D : Description s a u) : (univ.filter (fun r ↦ verify D t ask view check r)).card ≤ B := by
  cases e : unpack n D with
  | none => simp [verify, e]
  | some W => simpa only [verify, e] using hs (fun h q ↦ W.eval nandOp (view h q))

/-- **One circuit message reproduces every honest run.**
Suppose a circuit agrees with the honest strategy on its actual public views through $t$ rounds,
for every verifier tape. One message then reproduces every honest outcome; unreachable views
need not be represented faithfully. This pathwise assertion does not require a finite tape space
or a choice of law on it.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 8.20, p. 162,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the one-message replacement step.
The circuit existence hypothesis is explicit. Neither the PSPACE implementation of the TQBF
prover nor the class collapse is proved here. -/
theorem one_message {R Q : Type*} {n a : ℕ} (C : Circuit Nand n a) (t : ℕ)
    (ask : R → List (Q × Bits a) → Q) (view : List (Q × Bits a) → Q → Bits n)
    (check : R → List (Q × Bits a) → Bool) (P : List (Q × Bits a) → Q → Bits a)
    (honest : ∀ r i, i < t → let h := history ask P r i
      C.eval nandOp (view h (ask r h)) = P h (ask r h)) :
    ∃ D : Description C.size a (Nat.clog 2 (n + C.size)), ∀ r,
      verify D t ask view check r = check r (history ask P r t) := by
  obtain ⟨D, hD⟩ := (encodable C).1; refine ⟨D, fun r ↦ ?_⟩
  have replay (i) (hi : i ≤ t) : history ask (fun h q ↦ C.eval nandOp (view h q)) r i =
      history ask P r i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [history, ih (by omega), honest r i (by omega)]
  simp only [verify, hD, replay t le_rfl]

end ComplexityTheory.ProverWitness
