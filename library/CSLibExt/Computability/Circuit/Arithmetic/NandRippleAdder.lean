/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Adding binary words with NAND gates

Sharing matters twice: the first negated conjunction feeds both arms of an exclusive-or, and
its wire is still available when the carry is formed. The word circuit keeps completed sum
bits as wires and sends just the carry into the next stage.
-/

namespace Cslib.Circuits.NandAddition

local notation "Basis" => Signature.mk Unit (fun _ => 2)
local notation "NAND" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))
variable {m g : ℕ}

private def step (a b : Wire m g) : Line Basis m g := ⟨(), ![a, b]⟩

-- Four gates give exclusive-or at wire 3 while retaining the negated conjunction at wire 0.
private def start (a b : Fin m) : Program Basis m 4 :=
  let p : Program Basis m 1 := .gate .empty (step (.input a) (.input b))
  let q := p.gate (step (.input a) (.gate 0))
  let r := q.gate (step (.input b) (.gate 0))
  r.gate (step (.gate 1) (.gate 2))

/-- **Carry and parity of a pair.** A two-input, two-output Boolean circuit whose only operation
is binary NAND (negated conjunction). The first four gates form the parity bit. A fifth gate
inverts the first gate's result for the carry. Output order is carry, then parity.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The two-output shared NAND half-adder and
its output order are defined here. -/
public def half : Circuit Basis 2 2 :=
  ⟨(start 0 1).gate (step (.gate 0) (.gate 0)), ![.gate 4, .gate 3]⟩

/-- **Five NANDs add two bits.** For any Boolean inputs $a,b$, let $c,r$ be the first and second
outputs of the half-adder. Reading bits as zero or one, $2c+r=a+b$. Its program contains exactly
five binary NAND gates, with neither constants nor separate inversion gates.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The arithmetic identity and five-gate size
of the half-adder are proved here. -/
public theorem half_spec : half.size = 5 ∧ ∀ a b : Bool,
    let v := half.eval NAND ![a, b]
    2 * (v 0).toNat + (v 1).toNat = a.toNat + b.toNat := by decide

/-- **A carry stage with shared intermediates.** A Boolean circuit on two operand bits and a
carry input, in that order, built entirely from binary NAND. It combines the parity of the
operands with the incoming carry to get the low bit. The high bit reuses two negated
conjunctions already present in that calculation. The high bit is output first.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The NAND carry stage with shared operand
parity is defined here. -/
public def full : Circuit Basis 3 2 :=
  let p := (start (0 : Fin 3) 1).gate (step (.gate 3) (.input 2))
  let q := p.gate (step (.gate 3) (.gate 4))
  let r := q.gate (step (.input 2) (.gate 4))
  let s := r.gate (step (.gate 5) (.gate 6))
  ⟨s.gate (step (.gate 0) (.gate 4)), ![.gate 8, .gate 7]⟩

/-- **Nine NANDs add three bits.** For any bits $a,b,d$, interpreting Boolean values as zero or
one, the full-adder's carry $c$ and low bit $r$ satisfy $2c+r=a+b+d$. The nine gates counted
here are all two-input NANDs; fan-out of an existing wire is free.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The full-adder identity and exact nine-gate
count are proved here. -/
public theorem full_spec : full.size = 9 ∧ ∀ a b d : Bool,
    let v := full.eval NAND ![a, b, d]
    2 * (v 0).toNat + (v 1).toNat = a.toNat + b.toNat + d.toNat := by decide +kernel

private def extend {k : ℕ} (p : Circuit Basis m (k + 1)) (F : Circuit Basis 3 2) (a b : Fin m) :
    Circuit Basis m (k + 2) :=
  let feed := ![Wire.input a, Wire.input b, p.outputs 0]
  let new := Program.appendedWire feed ∘ F.outputs
  ⟨p.program.append feed F.program, Fin.cons (new 0) (Fin.cons (new 1)
    (fun i => (p.outputs i.succ).castAdd F.size))⟩

private theorem extend_eval {k : ℕ} (p : Circuit Basis m (k + 1)) (F : Circuit Basis 3 2)
    (a b : Fin m) (x : Fin m → Bool) :
    let y := p.eval NAND x
    let z := F.eval NAND ![x a, x b, y 0]
    (extend p F a b).eval NAND x = Fin.cons (z 0) (Fin.cons (z 1) (y ∘ Fin.succ)) := by
  let feed := ![Wire.input a, Wire.input b, p.outputs 0]
  have hf : (fun i => p.program.trace NAND x (feed i)) = ![x a, x b, p.eval NAND x 0] := by
    funext i; fin_cases i <;> rfl
  have new (e : Fin 2) := (Program.trace_append_appendedWire p.program feed NAND x F.program
    (F.outputs e)).trans (congrArg (fun v => F.eval NAND v e) hf)
  funext i; refine Fin.cases (new 0) (fun j => ?_) i
  refine Fin.cases (new 1) (fun j => ?_) j
  exact Program.trace_append_castAdd p.program feed NAND x F.program (p.outputs j.succ)

private def chain (H : Circuit Basis 2 2) (F : Circuit Basis 3 2) : (k : ℕ) →
    (Fin (k + 1) → Fin m) → (Fin (k + 1) → Fin m) → Circuit Basis m (k + 2)
  | 0, a, b => H.mapInputs ![a 0, b 0]
  | k + 1, a, b => extend (chain H F k (a ∘ Fin.succ) (b ∘ Fin.succ)) F (a 0) (b 0)

private theorem chain_size (H : Circuit Basis 2 2) (F : Circuit Basis 3 2) (k : ℕ)
    (a b : Fin (k + 1) → Fin m) : (chain H F k a b).size = H.size + k * F.size := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    change (chain H F k _ _).size + F.size = _
    rw [ih, Nat.succ_mul, Nat.add_assoc]

private abbrev value {n : ℕ} (v : Fin n → Bool) := (BitVec.ofBoolListBE (List.ofFn v)).toNat

private theorem place {n : ℕ} (v : Fin (n + 1) → Bool) :
    value v = (v 0).toNat * 2 ^ n + value (v ∘ Fin.succ) := by
  unfold value
  rw [List.ofFn_succ (f := v), BitVec.ofBoolListBE, BitVec.toNat_cons', Nat.shiftLeft_eq]
  simp only [List.length_ofFn, Function.comp_def]

private abbrev halfOK (H : Circuit Basis 2 2) := ∀ a b : Bool,
  let v := H.eval NAND ![a, b]; 2 * (v 0).toNat + (v 1).toNat = a.toNat + b.toNat
private abbrev fullOK (F : Circuit Basis 3 2) := ∀ a b d : Bool,
  let v := F.eval NAND ![a, b, d]; 2 * (v 0).toNat + (v 1).toNat = a.toNat + b.toNat + d.toNat

private theorem chain_value {H F} (hH : halfOK H) (hF : fullOK F) (k : ℕ)
    (a b : Fin (k + 1) → Fin m) (x : Fin m → Bool) :
    value ((chain H F k a b).eval NAND x) = value (x ∘ a) + value (x ∘ b) := by
  induction k with
  | zero =>
    rw [chain, Circuit.eval_mapInputs]
    have hc : x ∘ ![a 0, b 0] = ![x (a 0), x (b 0)] := by funext i; fin_cases i <;> rfl
    rw [hc]
    have one (v : Fin 1 → Bool) : value v = (v 0).toNat := by rw [place]; simp [value]; rfl
    rw [place, one, one, one]
    simpa [Nat.mul_comm, Function.comp_def] using hH (x (a 0)) (x (b 0))
  | succ k ih =>
    let y := (chain H F k (a ∘ Fin.succ) (b ∘ Fin.succ)).eval NAND x
    let z := F.eval NAND ![x (a 0), x (b 0), y 0]
    have hy : (y 0).toNat * 2 ^ (k + 1) + value (y ∘ Fin.succ) =
        value ((x ∘ a) ∘ Fin.succ) + value ((x ∘ b) ∘ Fin.succ) := (place y).symm.trans (ih _ _)
    have hz : 2 * (z 0).toNat + (z 1).toNat = _ := hF (x (a 0)) (x (b 0)) (y 0)
    rw [chain, extend_eval, place (x ∘ a), place (x ∘ b)]
    change value (Fin.cons (z 0) (Fin.cons (z 1) (y ∘ Fin.succ))) = _
    have cons {n} (u : Bool) (v : Fin n → Bool) :
        value (Fin.cons u v) = u.toNat * 2 ^ n + value v := by
      rw [place]; simp
    rw [cons, cons, pow_succ (2 : ℕ) (k + 1)]
    simp only [Function.comp_apply]
    calc
      _ = (2 * (z 0).toNat + (z 1).toNat) * 2^(k+1) + value (y ∘ Fin.succ) := by ring
      _ = _ := by rw [hz, Nat.add_mul, Nat.add_mul]; omega

private def blocks (H : Circuit Basis 2 2) (F : Circuit Basis 3 2) (k : ℕ) :=
  chain H F k (Fin.castAdd (k + 1)) (Fin.natAdd (k + 1))

/-- **Ripple addition with a NAND-only first stage.** At width $n=k+1$, put two unsigned words
on consecutive blocks of $n$ pins, most significant bit first. A half-adder processes their
lowest bits. Each successive full-adder consumes the next pair and the preceding carry. The
$n+1$ output bits run from the final carry down to the least significant sum bit. Every gate
is binary NAND; no zero carry wire is supplied externally.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The ripple circuit with one half-adder
followed by full adders is defined here. -/
public def ripple (k : ℕ) : Circuit Basis ((k + 1) + (k + 1)) (k + 2) := blocks half full k

/-- **Exact addition in linear NAND size.** For word width $n=k+1$, the ripple circuit uses
$5+9k$ two-input NANDs, at most $9n$. On any input split into two $n$-bit unsigned words, the
ordinary natural number read from all $n+1$ output bits is their sum, without reduction modulo
$2^n$. All three words are in most-significant-bit-first order. The basis has no constants;
at width zero there would be no wire to supply the first gate or an output.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Its exact carry-preserving sum and $5+9k$
gate count are proved here. -/
public theorem ripple_spec (k : ℕ) : (ripple k).size = 5 + 9*k ∧ (ripple k).size ≤ 9*(k+1) ∧
    ∀ x, (BitVec.ofBoolListBE (List.ofFn ((ripple k).eval NAND x))).toNat =
      (BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.castAdd (k+1)))).toNat +
      (BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.natAdd (k+1)))).toNat := by
  have h : (ripple k).size = 5 + 9*k := (chain_size half full k _ _).trans (by
    rw [half_spec.1, full_spec.1, Nat.mul_comm])
  exact ⟨h, by omega, fun x => chain_value half_spec.2 full_spec.2 k _ _ x⟩

-- To specialize an arbitrary full adder at carry zero, propagate constants during construction.
-- These tags are not gates. A mixed NAND either vanishes or becomes a tied-input NAND.
private abbrev Ref (k : ℕ) := Bool ⊕ Wire 2 k
private def readRef {k} (q : Program Basis 2 k) (x : Fin 2 → Bool) (r : Ref k) :=
  r.elim id (q.trace NAND x)
private def foldPair {k} : Ref k → Ref k → Bool ⊕ (Wire 2 k × Wire 2 k)
  | .inl a, .inl b => .inl (!(a && b))
  | .inl b, .inr w | .inr w, .inl b => if b then .inr (w, w) else .inl true
  | .inr u, .inr v => .inr (u, v)

private theorem fold_val {k} (q : Program Basis 2 k) (x : Fin 2 → Bool) (u v : Ref k) :
    (foldPair u v).elim id (fun w => !(q.trace NAND x w.1 && q.trace NAND x w.2)) =
      !(readRef q x u && readRef q x v) := by
  rcases u with a | a <;> rcases v with b | b
  · rfl
  · cases a <;> simp [foldPair, readRef]
  · cases b <;> simp [foldPair, readRef]
  · rfl

private def low (x : Fin 2 → Bool) := ![x 0, x 1, false]

private theorem residual (p : Program Basis 3 g) : ∃ k ≤ g, ∃ q : Program Basis 2 k,
    ∀ w, ∃ r : Ref k, ∀ x, readRef q x r = p.trace NAND (low x) w := by
  induction p with
  | empty =>
    refine ⟨0, le_rfl, .empty, fun w => ?_⟩
    cases w with
    | gate j => exact j.elim0
    | input i =>
      fin_cases i
      · exact ⟨.inr (.input 0), fun _ => rfl⟩
      · exact ⟨.inr (.input 1), fun _ => rfl⟩
      · exact ⟨.inl false, fun _ => rfl⟩
  | @gate g p l ih =>
    obtain ⟨k, hk, q, rep⟩ := ih
    obtain ⟨u, hu⟩ := rep (l.wires 0)
    obtain ⟨v, hv⟩ := rep (l.wires 1)
    have h (x) : (foldPair u v).elim id (fun w => !(q.trace NAND x w.1 && q.trace NAND x w.2)) =
        l.eval NAND (low x) (p.eval NAND (low x)) := by rw [fold_val, hu, hv]; rfl
    cases e : foldPair u v with
    | inl b =>
      refine ⟨k, by omega, q, fun w => Wire.lastCases ?_ (fun j => ?_) w⟩
      · refine ⟨.inl b, fun x => ?_⟩
        change b = (p.gate l).eval NAND (low x) (Fin.last g)
        rw [Program.eval_gate_last]; simpa only [e, Sum.elim_inl, id_eq] using h x
      · obtain ⟨r, hr⟩ := rep j
        exact ⟨r, fun x => (hr x).trans (Program.trace_gate_castSucc _ _ _ _ _).symm⟩
    | inr ws =>
      let L := step ws.1 ws.2
      refine ⟨k + 1, by omega, q.gate L, fun w => Wire.lastCases ?_ (fun j => ?_) w⟩
      · refine ⟨.inr (.gate (Fin.last k)), fun x => ?_⟩
        change (q.gate L).eval NAND x (Fin.last k) = (p.gate l).eval NAND (low x) (Fin.last g)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        change (!(q.trace NAND x ws.1 && q.trace NAND x ws.2)) = _
        simpa only [e, Sum.elim_inr] using h x
      · obtain ⟨r, hr⟩ := rep j
        cases r with
        | inl b => exact ⟨.inl b, fun x => (hr x).trans (Program.trace_gate_castSucc ..).symm⟩
        | inr z => exact ⟨.inr z.castSucc, fun x => (Program.trace_gate_castSucc ..).trans
            ((hr x).trans (Program.trace_gate_castSucc ..).symm)⟩

private theorem uniqueBits : ∀ a b c r : Bool, 2 * c.toNat + r.toNat = a.toNat + b.toNat →
    (![c, r] : Fin 2 → Bool) = ![a && b, a ^^ b] := by decide

private theorem bottom {F} (hf : fullOK F) : ∃ H, H.size ≤ F.size ∧ halfOK H := by
  obtain ⟨k, hk, q, rep⟩ := residual F.program
  have sem (x : Fin 2 → Bool) : F.eval NAND (low x) = ![x 0 && x 1, x 0 ^^ x 1] := by
    have h := uniqueBits (x 0) (x 1) (F.eval NAND (low x) 0) (F.eval NAND (low x) 1)
      (by simpa only [low, Bool.toNat_false, Nat.add_zero] using hf (x 0) (x 1) false)
    funext e; fin_cases e
    · exact congrFun h 0
    · exact congrFun h 1
  have live (e : Fin 2) : ∃ w, ∀ x, q.trace NAND x w = F.eval NAND (low x) e := by
    obtain ⟨r, hr⟩ := rep (F.outputs e)
    cases r with
    | inr w => exact ⟨w, hr⟩
    | inl b =>
      have hb (x : Fin 2 → Bool) : b = (![x 0 && x 1, x 0 ^^ x 1] : Fin 2 → Bool) e :=
        (hr x).trans (congrFun (sem x) e)
      have he := (hb ![false, false]).symm.trans (hb ![true, decide (e = 0)])
      fin_cases e <;> contradiction
  choose wires hw using live
  refine ⟨⟨q, wires⟩, hk, fun a b => ?_⟩
  change 2 * (q.trace NAND ![a, b] (wires 0)).toNat + (q.trace NAND ![a, b] (wires 1)).toNat = _
  rw [hw, hw]; exact hf a b false

/-- **A stage budget scales with word width.** Suppose a circuit with three Boolean inputs and two
outputs uses at most $c$ binary NAND gates and returns bits $u,v$ satisfying $2u+v=a+b+d$ on
all inputs $a,b,d$. For every width $n=k+1$ there is a pure NAND circuit with at most $cn$ gates
that adds two unsigned words. The inputs are consecutive blocks of $n$ bits; the $n+1$ outputs
give the exact sum. Each block and the output use the highest place first. No constant gate or
extra input pin supplies a starting carry.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The width-linear gate bound from an
arbitrary stage satisfying the stated specification is proved here. -/
public theorem exists_ripple_of_full {c : ℕ} (F : Circuit Basis 3 2) (hc : F.size ≤ c)
    (hf : ∀ a b d : Bool, let v := F.eval NAND ![a, b, d]
      2 * (v 0).toNat + (v 1).toNat = a.toNat + b.toNat + d.toNat) (k : ℕ) :
    ∃ A : Circuit Basis ((k + 1) + (k + 1)) (k + 2), A.size ≤ c * (k + 1) ∧
      ∀ x, (BitVec.ofBoolListBE (List.ofFn (A.eval NAND x))).toNat =
        (BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.castAdd (k + 1)))).toNat +
        (BitVec.ofBoolListBE (List.ofFn (x ∘ Fin.natAdd (k + 1)))).toNat := by
  obtain ⟨H, hH, hh⟩ := bottom hf
  refine ⟨blocks H F k, ?_, fun x => chain_value hh hf k _ _ x⟩
  unfold blocks; rw [chain_size, Nat.mul_succ, Nat.mul_comm c k, Nat.add_comm (k * c)]
  exact Nat.add_le_add (hH.trans hc) (Nat.mul_le_mul_left k hc)

end Cslib.Circuits.NandAddition
