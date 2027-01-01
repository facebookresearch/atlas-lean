/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Localization.FractionRing
import Cslib.Computability.Circuit.Synthesis

/-!
# Polynomial identity testing problems

Arithmetic circuits and formulas whose size counts input gates, the formal polynomial that a
circuit computes, and the identity testing problems ACIT, AFIT and SDIT, together with
black-box algorithms and hitting sets.

## Circuit model

Circuits are CSLib circuits (`Cslib.Circuits.Circuit`) over a signature of arithmetic gates, with
no free inputs and one output. Variables and constants label gates of fan-in zero, so the gate
count of CSLib counts them, and with no free inputs the output is always a gate. The gates are
listed in an order in which each one reads only earlier gates, which is how the acyclicity of the
circuit is expressed. Variables are indexed by a type $A$; for $x_1, \dots, x_n$ take
$A = \{0, \dots, n - 1\}$.

`ArithmeticCircuit` uses the other common convention: there constants and inputs are free operands
and only operations are gates. `exists_arithmeticCircuit_evaluate_eq` turns a circuit of this file
into one of those with as many gates and the same values.

Polynomials are elements of `MvPolynomial A I`, which are equal exactly when all their coefficients
agree. So $p = q$ always means formal identity, not agreement of values.

## Size measures

* Gate count: `Cslib.Circuits.Circuit.size`, input gates included.
* Number of wires: `edgeCount`.
* Gate count plus binary lengths of the constants: `integerBitSize` over $\mathbb{Z}$,
  `rationalBitSize` over $\mathbb{Q}$, and `divisionBitSize` for circuits with divisions.

## References

* [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds* (§2.3, pp. 12–13; §2.4, Definition 2.19, p. 15)][kabanets2003derandomizing]
  (not read; unverified): circuits, bit size, complexity, divisions, ACIT, AFIT and SDIT.
* [A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A Survey of Recent Results and Open
  Questions* (§1.1, Definition 1.1, pp. 2–3; Chapter 4, pp. 53–55)][shpilka2011arithmetic]
  (not read; unverified): the number of wires as size, black-box testing and hitting sets.
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic.PolynomialIdentityTesting

open Cslib.Circuits

universe u v w

variable {I : Type u} {A : Type v}

/-! ### Division-free circuits and formulas -/

/-- **Gate labels of a division-free arithmetic circuit.** For a set $I$ of constants and
variables $x_a$ indexed by $a \in A$, a gate is labelled by a variable $x_a$, by a constant
$r \in I$, by one of the binary operations $+$, $-$ and $\times$, or by the unary operation of
multiplication by a constant $r \in I$. -/
inductive GateLabel (I : Type u) (A : Type v)
  /-- An input gate labelled by the variable $x_a$. -/
  | var (a : A)
  /-- An input gate labelled by the constant $r$. -/
  | const (r : I)
  /-- An addition gate. -/
  | add
  /-- A subtraction gate. -/
  | sub
  /-- A multiplication gate. -/
  | mul
  /-- A gate multiplying its operand by the constant $r$. -/
  | scale (r : I)

/-- **Fan-in of division-free arithmetic gates.** For constants $I$ and variables indexed by $A$,
gates labelled by a variable or a constant have fan-in $0$, gates multiplying by a constant have
fan-in $1$, and addition, subtraction and multiplication gates have fan-in $2$. -/
def signature (I : Type u) (A : Type v) : Signature where
  Op := GateLabel I A
  Arity
    | .var _ | .const _ => 0
    | .scale _ => 1
    | .add | .sub | .mul => 2

/-- **Division-free arithmetic circuit.** A division-free arithmetic circuit over $I$ in the
variables $x_a$, $a \in A$, is a finite list of gates with one of them designated as output. Each
gate carries a label and has an ordered list of incoming wires from earlier gates, which may
repeat: none if the label is a variable or a constant in $I$, one if it is multiplication by a
constant in $I$, and two if it is $+$, $-$ or $\times$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
abbrev DivisionFreeCircuit (I : Type u) (A : Type v) := Circuit (signature I A) 0 1

section Measures

variable {σ : Signature.{w}} {n m : ℕ}

/-- **Fan-out of a gate.** Let $c$ be a circuit over any signature of gates. The fan-out of gate
$i$ of $c$ is the number of wires from $i$ into gates of $c$, where a gate that reads $i$ in
several positions counts once for each position. Designating $i$ as an output adds nothing. -/
def fanOut (c : Circuit σ n m) (i : Fin c.size) : ℕ :=
  ∑ j, (Finset.univ.filter fun k => (c.program.lines j).wires k = .gate i).card

/-- **Formula.** A circuit over any signature of gates is a formula if every gate has fan-out at
most $1$, wires repeated into the same gate counting separately. For a division-free arithmetic
circuit, all of whose variables and constants are gates, this is an arithmetic formula.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
def IsFormula (c : Circuit σ n m) : Prop := ∀ i, fanOut c i ≤ 1

/-- **Edge-count size.** The edge-count size of a circuit over any signature of gates is its
number of wires into gates: the sum of the fan-ins of its gates, so that repeated wires are
counted with multiplicity.

Source: [A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A Survey of Recent Results and Open
Questions* (§1.1, Definition 1.1, pp. 2–3)][shpilka2011arithmetic] (not read; unverified). -/
def edgeCount (c : Circuit σ n m) : ℕ := ∑ i, σ.Arity (c.program.lines i).op

/-- **Gate count with charged labels.** Given a natural number charged for each gate label, the
charged size of a circuit over any signature of gates is its number of gates plus the sum of the
charges of the labels of its gates. -/
def chargedSize (charge : σ.Op → ℕ) (c : Circuit σ n m) : ℕ :=
  c.size + ∑ i, charge (c.program.lines i).op

end Measures

/-- **Charge for the constants of a gate.** Given a length for each constant in $I$, a
division-free gate label is charged the length of its constant if it is a constant $r$ or
multiplication by a constant $r$, and nothing if it is a variable, $+$, $-$ or $\times$. -/
def constantCharge (bits : I → ℕ) : GateLabel I A → ℕ
  | .const r | .scale r => bits r
  | .var _ | .add | .sub | .mul => 0

/-- **Binary length of an integer.** The number of binary digits of $|r|$, which is $0$ for
$r = 0$; the sign is not charged. -/
def integerBits (r : ℤ) : ℕ := r.natAbs.size

/-- **Binary length of a rational number.** The binary length of the numerator plus the binary
length of the denominator of $r$ in lowest terms with positive denominator. -/
def rationalBits (r : ℚ) : ℕ := integerBits r.num + r.den.size

/-- **Bit size over the integers.** The size $|c|$ of a division-free arithmetic circuit $c$ over
$\mathbb{Z}$ is its number of gates, input gates included, plus the binary lengths of the
constants on its gates, each occurrence counted.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
def integerBitSize (c : DivisionFreeCircuit ℤ A) : ℕ :=
  chargedSize (constantCharge integerBits) c

/-- **Bit size over the rationals.** The bit size of a division-free arithmetic circuit over
$\mathbb{Q}$ is its number of gates, input gates included, plus the binary lengths of the
numerators and denominators of the constants on its gates, each occurrence counted. -/
def rationalBitSize (c : DivisionFreeCircuit ℚ A) : ℕ :=
  chargedSize (constantCharge rationalBits) c

/-! ### Formal polynomials -/

/-- **Meaning of division-free gates.** Let $S$ have addition, subtraction and multiplication,
and fix a value in $S$ for each constant in $I$ and for each variable $x_a$, $a \in A$. A gate
labelled by a variable or a constant has its value; $+$, $-$ and $\times$ give the sum, the first
operand minus the second, and the product; multiplication by $r$ multiplies the operand on the
left by the value of $r$. -/
def interpretation {S : Type w} [Add S] [Sub S] [Mul S] (constant : I → S) (input : A → S) :
    Interpretation (signature I A) S
  | .var a, _ => input a
  | .const r, _ => constant r
  | .add, t => t ⟨0, Nat.zero_lt_two⟩ + t ⟨1, Nat.one_lt_two⟩
  | .sub, t => t ⟨0, Nat.zero_lt_two⟩ - t ⟨1, Nat.one_lt_two⟩
  | .mul, t => t ⟨0, Nat.zero_lt_two⟩ * t ⟨1, Nat.one_lt_two⟩
  | .scale r, t => constant r * t ⟨0, Nat.zero_lt_one⟩

/-- **Gate values commute with ring homomorphisms.** Let $S$ and $T$ be commutative rings, let
$\varphi : S \to T$ be a ring homomorphism, and fix a value in $S$ for each constant in $I$ and
each variable $x_a$, $a \in A$. For every division-free arithmetic circuit over $I$, applying
$\varphi$ to its output value gives its output value for the images of the fixed values. -/
theorem map_eval_interpretation {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (constant : I → S) (input : A → S) (c : DivisionFreeCircuit I A) :
    φ (c.eval (interpretation constant input) Fin.elim0 0) =
      c.eval (interpretation (φ ∘ constant) (φ ∘ input)) Fin.elim0 0 := by
  let h : Homomorphism (interpretation constant input)
      (interpretation (φ ∘ constant) (φ ∘ input)) :=
    { map := φ
      homomorphic := fun op t => by cases op <;> simp [interpretation] }
  have := congrFun (c.map_eval h Fin.elim0) 0
  rwa [Subsingleton.elim (h.map ∘ Fin.elim0) Fin.elim0] at this

section Polynomial

variable [CommRing I]

/-- **Formal polynomial of a gate.** Let $I$ be a commutative ring and let $c$ be a division-free
arithmetic circuit over $I$ in the variables $x_a$, $a \in A$. Going through the gates in order, a
gate labelled $x_a$ or $r$ computes the polynomial $x_a$ or $r$, and a gate labelled by an
operation computes the sum, ordered difference, product or constant multiple of the polynomials of
the gates it reads. The formal polynomial of gate $i$ is the resulting element of
$I[x_a : a \in A]$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
noncomputable def gatePolynomial (c : DivisionFreeCircuit I A) (i : Fin c.size) :
    MvPolynomial A I :=
  c.program.eval (interpretation MvPolynomial.C MvPolynomial.X) Fin.elim0 i

/-- **Polynomial computed by a circuit.** Let $I$ be a commutative ring. The polynomial $p_c$
computed by a division-free arithmetic circuit $c$ over $I$ in the variables $x_a$, $a \in A$, is
the formal polynomial in $I[x_a : a \in A]$ of its output gate. -/
noncomputable def polynomial (c : DivisionFreeCircuit I A) : MvPolynomial A I :=
  c.eval (interpretation MvPolynomial.C MvPolynomial.X) Fin.elim0 0

/-- **The output gate computes the polynomial.** Let $I$ be a commutative ring. If the output of a
division-free arithmetic circuit $c$ over $I$ is gate $i$, then the polynomial computed by $c$ is
the formal polynomial of gate $i$. -/
theorem polynomial_eq_gatePolynomial (c : DivisionFreeCircuit I A) {i : Fin c.size}
    (h : c.outputs 0 = .gate i) : polynomial c = gatePolynomial c i := by
  simp [polynomial, gatePolynomial, Circuit.eval, h]

/-- **Evaluating the formal polynomial evaluates the circuit.** Let $I$ be a commutative ring, let
$c$ be a division-free arithmetic circuit over $I$ in the variables $x_a$, $a \in A$, and let
$\alpha \in I^A$. Then $p_c(\alpha)$ is the value of the output gate of $c$ when each $x_a$ is
given the value $\alpha_a$. -/
theorem eval_polynomial (c : DivisionFreeCircuit I A) (α : A → I) :
    MvPolynomial.eval α (polynomial c) = c.eval (interpretation id α) Fin.elim0 0 := by
  rw [polynomial, map_eval_interpretation]
  congr 2 <;> funext x <;> simp

/-- **Every polynomial is computed by a circuit.** Let $I$ be a commutative ring. For every
$q \in I[x_a : a \in A]$ there is a division-free arithmetic circuit over $I$ that computes $q$. -/
theorem exists_polynomial_eq (q : MvPolynomial A I) :
    ∃ c : DivisionFreeCircuit I A, polynomial c = q := by
  have key : ∃ cost, Synthesis (interpretation (I := I) (A := A) MvPolynomial.C MvPolynomial.X)
      (inputs 0) {fun _ => q} cost := by
    induction q using MvPolynomial.induction_on with
    | C r => exact ⟨1, Synthesis.nullary (σ := signature I A) (.const r) rfl⟩
    | add p q hp hq =>
      obtain ⟨k, hk⟩ := hp
      obtain ⟨l, hl⟩ := hq
      exact ⟨_, hk.binary hl (.add : GateLabel I A)⟩
    | mul_X p a hp =>
      obtain ⟨k, hk⟩ := hp
      exact ⟨_, hk.binary (Synthesis.nullary (σ := signature I A) (.var a) rfl)
        (.mul : GateLabel I A)⟩
  obtain ⟨cost, h⟩ := key
  obtain ⟨c, hc, -⟩ := h.exists_circuit
  exact ⟨c, congrFun (hc Fin.elim0) 0⟩

/-- **Arithmetic circuit complexity.** Let $I$ be a commutative ring and fix a size in
$\mathbb{N}$ for each division-free arithmetic circuit over $I$ in the variables $x_a$, $a \in A$.
The arithmetic circuit complexity of $q \in I[x_a : a \in A]$ for this size is the least size of a
circuit $c$ with $p_c(\alpha) = q(\alpha)$ for every $\alpha \in I^A$. Over a finite ring such a
circuit need not compute $q$ as a formal polynomial.

The sizes in use are the gate count `Cslib.Circuits.Circuit.size` and the edge count `edgeCount`
over any ring, and the bit sizes `integerBitSize` over $\mathbb{Z}$ and `rationalBitSize` over
$\mathbb{Q}$. The usual case is an integral domain $I$ and finitely many variables.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
noncomputable def arithmeticCircuitComplexity (size : DivisionFreeCircuit I A → ℕ)
    (q : MvPolynomial A I) : ℕ :=
  sInf {s | ∃ c : DivisionFreeCircuit I A,
    (∀ α : A → I, MvPolynomial.eval α (polynomial c) = MvPolynomial.eval α q) ∧ size c = s}

/-- **The arithmetic circuit complexity is attained.** Let $I$ be a commutative ring and fix a size
in $\mathbb{N}$ for each division-free arithmetic circuit over $I$ in the variables $x_a$,
$a \in A$. For every $q \in I[x_a : a \in A]$, the arithmetic circuit complexity of $q$ is the
size of some circuit $c$ with $p_c(\alpha) = q(\alpha)$ for every $\alpha \in I^A$, and it is at
most the size of every such circuit. -/
theorem arithmeticCircuitComplexity_isLeast (size : DivisionFreeCircuit I A → ℕ)
    (q : MvPolynomial A I) :
    IsLeast {s | ∃ c : DivisionFreeCircuit I A,
      (∀ α : A → I, MvPolynomial.eval α (polynomial c) = MvPolynomial.eval α q) ∧ size c = s}
      (arithmeticCircuitComplexity size q) := by
  obtain ⟨c, hc⟩ := exists_polynomial_eq q
  exact ⟨Nat.sInf_mem ⟨size c, c, fun α => by rw [hc], rfl⟩, fun s hs => Nat.sInf_le hs⟩

end Polynomial

/-! ### Circuits with free inputs and constants -/

/-- **Gate read by a wire.** In a list of $g$ gates with no free inputs, every wire comes from a
gate; this is its position among the $g$ gates. -/
def wireGate {g : ℕ} : Wire 0 g → Fin g := Wire.elim Fin.elim0 id

private def scalarGate [Zero I] {g : ℕ} : Line (signature I A) 0 g → ArithmeticGate I A g
  | ⟨.var a, _⟩ => .add (.input a) (.constant 0)
  | ⟨.const r, _⟩ => .add (.constant r) (.constant 0)
  | ⟨.add, t⟩ => .add (.node (wireGate (t ⟨0, Nat.zero_lt_two⟩)))
      (.node (wireGate (t ⟨1, Nat.one_lt_two⟩)))
  | ⟨.sub, t⟩ => .sub (.node (wireGate (t ⟨0, Nat.zero_lt_two⟩)))
      (.node (wireGate (t ⟨1, Nat.one_lt_two⟩)))
  | ⟨.mul, t⟩ => .mul (.node (wireGate (t ⟨0, Nat.zero_lt_two⟩)))
      (.node (wireGate (t ⟨1, Nat.one_lt_two⟩)))
  | ⟨.scale r, t⟩ => .mul (.constant r) (.node (wireGate (t ⟨0, Nat.zero_lt_one⟩)))

private def scalarGates [Zero I] : {g : ℕ} → Program (signature I A) 0 g →
    (i : Fin g) → ArithmeticGate I A i.val
  | _, .empty => fun i => i.elim0
  | _, .gate p l => Fin.snoc (α := fun i => ArithmeticGate I A i.val) (scalarGates p) (scalarGate l)

private theorem wire_elim {S : Type w} {g : ℕ} (t : Fin g → S) (x : Wire 0 g) :
    Wire.elim Fin.elim0 t x = t (wireGate x) := by
  cases x with
  | input j => exact j.elim0
  | gate j => rfl

private theorem scalarGate_evaluate [CommRing I] {g : ℕ} (l : Line (signature I A) 0 g)
    (α : A → I) (t : Fin g → I) :
    (scalarGate l).evaluate α t = l.eval (interpretation id α) Fin.elim0 t := by
  obtain ⟨op, wires⟩ := l
  cases op <;>
    simp [scalarGate, ArithmeticGate.evaluate, ArithmeticOperand.evaluate, Line.eval,
      interpretation, wire_elim]

private theorem evaluateNode_scalarGates [CommRing I] {g : ℕ} (p : Program (signature I A) 0 g)
    (o : Unit → ArithmeticOperand I A g) (α : A → I) (i : Fin g) :
    ArithmeticCircuit.evaluateNode ⟨g, scalarGates p, o⟩ α i =
      p.eval (interpretation id α) Fin.elim0 i := by
  induction p with
  | empty => exact i.elim0
  | @gate g p l ih =>
    have old (i : Fin g) : ArithmeticCircuit.evaluateNode ⟨g + 1, scalarGates (p.gate l), o⟩ α
        i.castSucc = p.eval (interpretation id α) Fin.elim0 i := by
      rw [← ih fun _ => .constant 0]
      induction i using WellFoundedLT.induction with
      | ind i hi =>
        rw [ArithmeticCircuit.evaluateNode, ArithmeticCircuit.evaluateNode]
        simp only [scalarGates, Fin.snoc_castSucc]
        congr 1
        funext j
        exact hi ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ArithmeticCircuit.evaluateNode, Program.eval_gate_last, ← scalarGate_evaluate]
      simp only [scalarGates, Fin.snoc_last]
      congr 1
      funext j
      exact old j
    · rw [old, Program.eval_gate_castSucc]

/-- **Translation to circuits with free inputs and constants.** Let $I$ be a commutative ring and
let $c$ be a division-free arithmetic circuit over $I$ in the variables $x_a$, $a \in A$. There is
an arithmetic circuit over $I$ with one output, in which constants and inputs are free operands,
that has as many gates as $c$ and whose value at every $\alpha \in I^A$ is $p_c(\alpha)$. -/
theorem exists_arithmeticCircuit_evaluate_eq [CommRing I] (c : DivisionFreeCircuit I A) :
    ∃ d : ArithmeticCircuit I A Unit, d.size = c.size ∧
      ∀ α : A → I, d.evaluate α () = MvPolynomial.eval α (polynomial c) := by
  refine ⟨⟨c.size, scalarGates c.program, fun _ => .node (wireGate (c.outputs 0))⟩, rfl,
    fun α => ?_⟩
  rw [eval_polynomial]
  exact (evaluateNode_scalarGates c.program _ α _).trans (wire_elim _ (c.outputs 0)).symm

/-! ### Circuits with divisions over the rationals -/

/-- **Gate labels of an arithmetic circuit with divisions.** For constants $I$ and variables
indexed by $A$, a gate label is a division-free gate label or the binary operation $\div$. -/
inductive DivisionGateLabel (I : Type u) (A : Type v)
  /-- A gate with a division-free label. -/
  | divisionFree (l : GateLabel I A)
  /-- A division gate: the first operand divided by the second. -/
  | div

/-- **Fan-in of arithmetic gates with divisions.** For constants $I$ and variables indexed by $A$,
a division gate has fan-in $2$, and every other gate has the fan-in of its division-free label. -/
def divisionSignature (I : Type u) (A : Type v) : Signature where
  Op := DivisionGateLabel I A
  Arity
    | .divisionFree l => (signature I A).Arity l
    | .div => 2

/-- **Arithmetic circuit with divisions over the rationals.** Such a circuit in the variables
$x_a$, $a \in A$, is a finite list of gates with one of them designated as output. Each gate is
labelled by a variable, a rational constant, multiplication by a rational constant, $+$, $-$,
$\times$ or $\div$, and has $0$, $0$, $1$, $2$, $2$, $2$ or $2$ ordered incoming wires from earlier
gates respectively, which may repeat.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
abbrev DivisionCircuit (A : Type v) := Circuit (divisionSignature ℚ A) 0 1

/-- **Charge for the constants of a gate with divisions.** Given a length for each constant in
$I$, a division gate is charged nothing and every other gate is charged the length of the constant
of its division-free label, or nothing if that label has no constant. -/
def divisionConstantCharge (bits : I → ℕ) : DivisionGateLabel I A → ℕ
  | .divisionFree l => constantCharge bits l
  | .div => 0

/-- **Bit size of a circuit with divisions.** The bit size of an arithmetic circuit with divisions
over $\mathbb{Q}$ is its number of gates, input gates included, plus the binary lengths of the
numerators and denominators of the constants on its gates, each occurrence counted. -/
def divisionBitSize (c : DivisionCircuit A) : ℕ :=
  chargedSize (divisionConstantCharge rationalBits) c

/-- **Meaning of gates with divisions.** Let $K$ be a field, and fix a value in $K$ for each
constant in $I$ and for each variable $x_a$, $a \in A$. A division gate gives the first operand
divided by the second, and every other gate has the meaning of its division-free label. Division
by $0$ is given the value $0$; the notions below exclude it wherever it matters. -/
def divisionInterpretation {K : Type w} [Field K] (constant : I → K) (input : A → K) :
    Interpretation (divisionSignature I A) K
  | .divisionFree l, t => interpretation constant input l t
  | .div, t => t ⟨0, Nat.zero_lt_two⟩ / t ⟨1, Nat.one_lt_two⟩

/-- **Denominator of a division gate.** For constants $I$ and variables indexed by $A$, the
denominator of a division gate is the wire carrying its second operand; a gate with a division-free
label has none. -/
def denominator {n g : ℕ} : Line (divisionSignature I A) n g → Option (Wire n g)
  | ⟨.divisionFree _, _⟩ => none
  | ⟨.div, t⟩ => some (t ⟨1, Nat.one_lt_two⟩)

/-- **Gates on which the output depends.** Let $c$ be a circuit with one output over any signature
of gates. The output of $c$ depends on gate $i$ if there is a path along wires, possibly empty,
from $i$ to the output. In particular an output gate counts as one of the gates on which the
output depends. -/
def OutputDependsOn {σ : Signature.{w}} {n : ℕ} (c : Circuit σ n 1) (i : Fin c.size) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ (j : Fin c.size) (k : Fin (σ.Arity (c.program.lines j).op)),
      y = .gate j ∧ (c.program.lines j).wires k = x)
    (.gate i) (c.outputs 0)

/-- **No division by zero that matters.** Let $K$ be a field, fix a value in $K$ for each rational
constant and for each variable $x_a$, $a \in A$, and let $c$ be an arithmetic circuit with
divisions over $\mathbb{Q}$. The condition says that every division gate on which the output of
$c$ depends has a denominator of nonzero value. The values are computed with division by $0$
giving $0$; this convention cannot rescue a circuit, since a gate whose value relies on it depends
on a division gate with zero denominator, which violates the condition itself. -/
def HasNonzeroDenominators {K : Type w} [Field K] (constant : ℚ → K) (input : A → K)
    (c : DivisionCircuit A) : Prop :=
  ∀ i, OutputDependsOn c i → ∀ d ∈ denominator (c.program.lines i),
    c.program.trace (divisionInterpretation constant input) Fin.elim0 d ≠ 0

/-- **Rational functions.** The field of fractions of $\mathbb{Z}[x_a : a \in A]$, that is, the
field $\mathbb{Q}(x_a : a \in A)$ of rational functions. -/
abbrev RationalFunction (A : Type v) := FractionRing (MvPolynomial A ℤ)

/-- **Rational function of a variable.** The variable $x_a$ as a rational function. -/
noncomputable def variableFunction (a : A) : RationalFunction A :=
  algebraMap (MvPolynomial A ℤ) (RationalFunction A) (MvPolynomial.X a)

/-- **Symbolic value of a circuit with divisions.** The value of the output gate of an arithmetic
circuit with divisions over $\mathbb{Q}$ when all gates are evaluated on rational functions, each
variable $x_a$ having the value $x_a$. It is meaningful when no division gate on which the output
depends has the zero rational function as denominator. -/
noncomputable def symbolicValue (c : DivisionCircuit A) : RationalFunction A :=
  c.eval (divisionInterpretation (fun r : ℚ => (r : RationalFunction A)) variableFunction)
    Fin.elim0 0

/-- **Rational function computed by a circuit.** An arithmetic circuit $c$ with divisions over
$\mathbb{Q}$ in the variables $x_a$, $a \in A$, computes the rational function $f / g$, for
$f, g \in \mathbb{Z}[x_a : a \in A]$, if no division gate on which its output depends computes a
quotient with identically zero denominator, $g \ne 0$, and the value of its output gate as a
rational function is $f / g$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
def ComputesFraction (c : DivisionCircuit A) (f g : MvPolynomial A ℤ) : Prop :=
  HasNonzeroDenominators (fun r : ℚ => (r : RationalFunction A)) variableFunction c ∧ g ≠ 0 ∧
    symbolicValue c =
      algebraMap _ (RationalFunction A) f / algebraMap _ (RationalFunction A) g

/-- **Circuits with divisions compute rational functions.** Let $c$ be an arithmetic circuit with
divisions over $\mathbb{Q}$ in the variables $x_a$, $a \in A$, such that no division gate on which
its output depends has the zero rational function as denominator. Then $c$ computes $f / g$ for
some $f, g \in \mathbb{Z}[x_a : a \in A]$ with $g \ne 0$. -/
theorem exists_computesFraction (c : DivisionCircuit A)
    (h : HasNonzeroDenominators (fun r : ℚ => (r : RationalFunction A)) variableFunction c) :
    ∃ f g, ComputesFraction c f g := by
  obtain ⟨f, g, hg, hfg⟩ := IsFractionRing.div_surjective (A := MvPolynomial A ℤ) (symbolicValue c)
  exact ⟨f, g, h, nonZeroDivisors.ne_zero hg, hfg.symm⟩

/-- **Integer polynomial computed by a circuit with divisions.** An arithmetic circuit $c$ with
divisions over $\mathbb{Q}$ in the variables $x_a$, $a \in A$, computes
$h \in \mathbb{Z}[x_a : a \in A]$ if it computes a rational function $f / g$, with
$f, g \in \mathbb{Z}[x_a : a \in A]$ and $g \ne 0$, for which $f = g h$ as formal polynomials.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
def ComputesIntegerPolynomial (c : DivisionCircuit A) (h : MvPolynomial A ℤ) : Prop :=
  ∃ f g, ComputesFraction c f g ∧ f = g * h

/-- **Computing an integer polynomial, without the fraction.** An arithmetic circuit $c$ with
divisions over $\mathbb{Q}$ in the variables $x_a$, $a \in A$, computes
$h \in \mathbb{Z}[x_a : a \in A]$ if and only if no division gate on which its output depends has
the zero rational function as denominator and the value of its output gate as a rational function
is $h$. -/
theorem computesIntegerPolynomial_iff (c : DivisionCircuit A) (h : MvPolynomial A ℤ) :
    ComputesIntegerPolynomial c h ↔
      HasNonzeroDenominators (fun r : ℚ => (r : RationalFunction A)) variableFunction c ∧
        symbolicValue c = algebraMap _ (RationalFunction A) h := by
  constructor
  · rintro ⟨f, g, ⟨hc, hg, hv⟩, rfl⟩
    have : algebraMap (MvPolynomial A ℤ) (RationalFunction A) g ≠ 0 := by
      simpa using hg
    exact ⟨hc, by rw [hv, map_mul, mul_div_cancel_left₀ _ this]⟩
  · rintro ⟨hc, hv⟩
    exact ⟨h, 1, ⟨hc, one_ne_zero, by simpa using hv⟩, (one_mul h).symm⟩

/-- **Circuit with divisions defined at an integer point.** An arithmetic circuit $c$ with
divisions over $\mathbb{Q}$ in the variables $x_a$, $a \in A$, is defined at
$\alpha \in \mathbb{Z}^A$ if no division gate on which its output depends divides by $0$ when the
gates are evaluated in $\mathbb{Q}$ with $x_a = \alpha_a$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.3, pp. 12–13)][kabanets2003derandomizing] (not read; unverified). -/
def IsDefinedAt (c : DivisionCircuit A) (α : A → ℤ) : Prop :=
  HasNonzeroDenominators id (fun a => (α a : ℚ)) c

/-! ### White-box problems -/

/-- **Arithmetic circuit identity testing (ACIT).** Let $I$ be a commutative ring. The instances of
ACIT over $I$ are the division-free arithmetic circuits $c$ over $I$ in the variables $x_a$,
$a \in A$, and the yes-instances are those whose polynomial $p_c$ is $0$, that is, has all
coefficients zero. The usual case is $I = \mathbb{Z}$, or another integral domain, and
$A = \{0, \dots, n - 1\}$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.4, Definition 2.19, p. 15)][kabanets2003derandomizing]
(not read; unverified). -/
def ACIT (I : Type u) (A : Type v) [CommRing I] : Set (DivisionFreeCircuit I A) :=
  {c | polynomial c = 0}

/-- **ACIT in terms of coefficients.** Let $I$ be a commutative ring. A division-free arithmetic
circuit $c$ over $I$ is a yes-instance of ACIT if and only if every coefficient of its polynomial
$p_c$ is $0$. -/
theorem mem_ACIT_iff_coeff [CommRing I] (c : DivisionFreeCircuit I A) :
    c ∈ ACIT I A ↔ ∀ m, (polynomial c).coeff m = 0 := by
  simp [ACIT, MvPolynomial.ext_iff]

/-- **Arithmetic formula identity testing (AFIT).** Let $I$ be a commutative ring. The instances of
AFIT over $I$ are the division-free arithmetic formulas $F$ over $I$ in the variables $x_a$,
$a \in A$, and the yes-instances are those whose polynomial $p_F$ is $0$, that is, has all
coefficients zero. The usual case is $I = \mathbb{Z}$, or another integral domain, and
$A = \{0, \dots, n - 1\}$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.4, Definition 2.19, p. 15)][kabanets2003derandomizing]
(not read; unverified). -/
def AFIT (I : Type u) (A : Type v) [CommRing I] :
    Set {F : DivisionFreeCircuit I A // IsFormula F} :=
  {F | polynomial F.1 = 0}

/-- **Matrix of polynomials of a symbolic matrix.** For an $n \times n$ matrix whose entries are
integers or variables among $x_1, \dots, x_n$, the same matrix with its entries read as
polynomials in $\mathbb{Z}[x_1, \dots, x_n]$. -/
noncomputable def symbolicMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℤ) :=
  M.map (Sum.elim MvPolynomial.C MvPolynomial.X)

/-- **Symbolic determinant identity testing (SDIT).** The instances of SDIT for $n \in \mathbb{N}$
are the $n \times n$ matrices with entries in $\mathbb{Z} \cup \{x_1, \dots, x_n\}$, and the
yes-instances are those whose determinant is the zero polynomial of $\mathbb{Z}[x_1, \dots, x_n]$.

Source: [V. Kabanets and R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving
Circuit Lower Bounds* (§2.4, Definition 2.19, p. 15)][kabanets2003derandomizing]
(not read; unverified). -/
def SDIT (n : ℕ) : Set (Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n)) :=
  {M | (symbolicMatrix M).det = 0}

/-! ### The black-box model -/

/-- **Point query.** For a set $E$ of values and variables indexed by $A$, a point query names a
point $a \in E^A$ and is answered by a value in $E$. -/
inductive PointQuery (E : Type u) (A : Type v) : Type u → Type (max u v)
  /-- Ask for the value at the point $a$. -/
  | valueAt (a : A → E) : PointQuery E A E

/-- **Black-box algorithm.** A deterministic black-box algorithm over $E$ in variables indexed by
$A$ is a query program: it either stops with a yes-or-no answer or queries a value at a point of
$E^A$ and continues in a way that depends on the value received, stopping after finitely many
queries whatever the values are. It sees nothing of the queried object except these values.

Source: [A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A Survey of Recent Results and Open
Questions* (Chapter 4, pp. 53–55)][shpilka2011arithmetic] (not read; unverified). -/
abbrev BlackBoxAlgorithm (E : Type u) (A : Type v) := FreeM (PointQuery E A) (ULift.{u} Bool)

section BlackBox

variable {F : Type w} {E : Type u} [Field F] [Field E] [Algebra F E]

/-- **Black box of a polynomial.** Let $E$ be a field extension of a field $F$ and let
$f \in F[x_a : a \in A]$. The black box of $f$ over $E$ answers the query at $\alpha \in E^A$ with
$f(\alpha) \in E$. -/
noncomputable def polynomialOracle (f : MvPolynomial A F) : {R : Type u} → PointQuery E A R → R
  | _, .valueAt α => MvPolynomial.aeval α f

/-- **Run of a black-box algorithm on a polynomial.** Let $E$ be a field extension of a field $F$.
The answer of a black-box algorithm over $E$ when each query at a point $\alpha \in E^A$ is
answered by the value $f(\alpha) \in E$ of the polynomial $f \in F[x_a : a \in A]$. For a circuit
$c$ over $F$, take $f = p_c$. -/
noncomputable def runOn (T : BlackBoxAlgorithm E A) (f : MvPolynomial A F) : Bool :=
  (T.eval (polynomialOracle f)).down

/-- **Hitting set.** Let $E$ be a field extension of a field $F$, with $E = F$ allowed, and let
$\mathcal{M}$ be a class of polynomials in $F[x_a : a \in A]$. A set $H \subseteq E^A$ is a hitting
set for $\mathcal{M}$ over $E$ if for every nonzero $f \in \mathcal{M}$ there is $\alpha \in H$
with $f(\alpha) \ne 0$ in $E$.

Source: [A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A Survey of Recent Results and Open
Questions* (§4.1, p. 55)][shpilka2011arithmetic] (not read; unverified). -/
def IsHittingSet (M : Set (MvPolynomial A F)) (H : Set (A → E)) : Prop :=
  ∀ f ∈ M, f ≠ 0 → ∃ α ∈ H, MvPolynomial.aeval α f ≠ 0

end BlackBox

end Cslib.Complexity.Algebraic.PolynomialIdentityTesting
