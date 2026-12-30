/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.PolynomialIdentityTesting
public import CSLibExt.Computability.Automata.TwoWayNA.ParikhEncoding
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Polynomial identity testing over the integers as decision problems on bitstrings

In the white-box model the input of an identity testing problem is an explicit description of the
circuit, formula or matrix. This file fixes such descriptions over $\mathbb{Z}$ and states ACIT,
AFIT and SDIT as `MetaMathlibExt.ComplexityTheory.DecisionProblem`s, the form in which membership
in a complexity class is stated.

A circuit is described by its number of variables, the list of its gates and the position of its
output gate; a matrix by the list of its rows. All numbers are written in binary, and pairs and
lists with the canonical `MetaMathlibExt.BitstringEncoding`. Bitstrings that describe no instance
are rejected. The byte layout is a choice of this file, not taken from a source.
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic.PolynomialIdentityTesting

open Cslib.Circuits MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-! ### Descriptions of circuits and matrices -/

/-- **Signed binary form of an integer.** An integer $r$ is described by the pair of a flag, true
exactly when $r < 0$, and the absolute value $|r|$. This is the library's sign and magnitude form
`Cslib.Automata.TwoWayParikh.signMagnitude`, under the name used for gates and matrix entries. -/
abbrev integerRecord := Cslib.Automata.TwoWayParikh.signMagnitude

/-- **Description of a gate.** In a circuit over $\mathbb{Z}$ in $n$ variables, a gate is described
by a number for the kind of its label, the integer constant on it, and two further numbers. The
kinds $0, \dots, 5$ are variable, constant, $+$, $-$, $\times$ and multiplication by a constant;
the constant is recorded as $0$ if there is none. The further numbers are the index of the
variable, or the positions of the gates read in order; an unused one is $0$. -/
def gateRecord {n g : ℕ} : Line (signature ℤ (Fin n)) 0 g → ℕ × (Bool × ℕ) × ℕ × ℕ
  | ⟨.var a, _⟩ => (0, integerRecord 0, a, 0)
  | ⟨.const r, _⟩ => (1, integerRecord r, 0, 0)
  | ⟨.add, t⟩ => (2, integerRecord 0, wireGate (t ⟨0, Nat.zero_lt_two⟩),
      wireGate (t ⟨1, Nat.one_lt_two⟩))
  | ⟨.sub, t⟩ => (3, integerRecord 0, wireGate (t ⟨0, Nat.zero_lt_two⟩),
      wireGate (t ⟨1, Nat.one_lt_two⟩))
  | ⟨.mul, t⟩ => (4, integerRecord 0, wireGate (t ⟨0, Nat.zero_lt_two⟩),
      wireGate (t ⟨1, Nat.one_lt_two⟩))
  | ⟨.scale r, t⟩ => (5, integerRecord r, wireGate (t ⟨0, Nat.zero_lt_one⟩), 0)

/-- **Description of a list of gates.** The descriptions of the gates of a circuit over
$\mathbb{Z}$ in $n$ variables, in order. -/
def gateRecords {n : ℕ} : {g : ℕ} → Program (signature ℤ (Fin n)) 0 g →
    List (ℕ × (Bool × ℕ) × ℕ × ℕ)
  | _, .empty => []
  | _, .gate p l => gateRecords p ++ [gateRecord l]

/-- **Bitstring describing a circuit.** A division-free arithmetic circuit over $\mathbb{Z}$ in $n$
variables is described by the canonical bitstring of the triple of $n$, the list of the
descriptions of its gates in order, and the position of its output gate. -/
def circuitCode {n : ℕ} (c : DivisionFreeCircuit ℤ (Fin n)) : List Bool :=
  bitEncode (n, gateRecords c.program, (wireGate (c.outputs 0)).val)

/-- **Description of a matrix entry.** An entry in $\mathbb{Z} \cup \{x_1, \dots, x_n\}$ is
described by whether it is a variable, together with the signed binary form of the integer, or of
the index of the variable counted from $0$. -/
def entryRecord {n : ℕ} : ℤ ⊕ Fin n → Bool × Bool × ℕ
  | .inl r => (false, integerRecord r)
  | .inr a => (true, integerRecord a)

/-- **Bitstring describing a symbolic matrix.** An $n \times n$ matrix with entries in
$\mathbb{Z} \cup \{x_1, \dots, x_n\}$ is described by the canonical bitstring of the list of its
rows, each the list of the descriptions of its entries in order. -/
def matrixCode {n : ℕ} (M : Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n)) : List Bool :=
  bitEncode (List.ofFn fun i => List.ofFn fun j => entryRecord (M i j))

private theorem bitEncode_injective {α : Type*} [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  toEncoding.encode_injective

private theorem integerRecord_injective : Function.Injective integerRecord := by
  intro r s h
  simp only [integerRecord, Cslib.Automata.TwoWayParikh.signMagnitude, Prod.mk.injEq,
    decide_eq_decide] at h
  omega

private theorem wireGate_injective {g : ℕ} : Function.Injective (wireGate (g := g)) := by
  intro x y h
  cases x with
  | input j => exact j.elim0
  | gate j => cases y with
    | input k => exact k.elim0
    | gate k => exact congrArg Wire.gate h

private theorem gateRecord_injective {n g : ℕ} :
    Function.Injective (gateRecord (n := n) (g := g)) := by
  rintro ⟨op, t⟩ ⟨op', t'⟩ h
  have two (t t' : Fin 2 → Wire 0 g) (h₀ : (wireGate (t 0)).val = (wireGate (t' 0)).val)
      (h₁ : (wireGate (t 1)).val = (wireGate (t' 1)).val) : t = t' :=
    funext <| Fin.forall_fin_two.mpr
      ⟨wireGate_injective (Fin.ext h₀), wireGate_injective (Fin.ext h₁)⟩
  have one (t t' : Fin 1 → Wire 0 g) (h₀ : (wireGate (t 0)).val = (wireGate (t' 0)).val) :
      t = t' :=
    funext <| Fin.forall_fin_one.mpr (wireGate_injective (Fin.ext h₀))
  cases op <;> cases op' <;>
    try (refine absurd (congrArg Prod.fst h) ?_; simp [gateRecord]; done)
  case var.var a b =>
    obtain rfl : a = b := Fin.ext (congrArg (fun x => x.2.2.1) h)
    exact congrArg (Line.mk _) (funext fun i => Fin.elim0 i)
  case const.const r s =>
    obtain rfl : r = s := integerRecord_injective (congrArg (fun x => x.2.1) h)
    exact congrArg (Line.mk _) (funext fun i => Fin.elim0 i)
  case scale.scale r s =>
    obtain rfl : r = s := integerRecord_injective (congrArg (fun x => x.2.1) h)
    exact congrArg (Line.mk _) (one t t' (congrArg (fun x => x.2.2.1) h))
  all_goals
    exact congrArg (Line.mk _)
      (two t t' (congrArg (fun x => x.2.2.1) h) (congrArg (fun x => x.2.2.2) h))

private theorem entryRecord_injective {n : ℕ} : Function.Injective (entryRecord (n := n)) := by
  rintro (r | a) (s | b) h
  · exact congrArg Sum.inl (integerRecord_injective (congrArg Prod.snd h))
  · exact absurd (congrArg Prod.fst h) Bool.false_ne_true
  · exact absurd (congrArg Prod.fst h).symm Bool.false_ne_true
  · exact congrArg Sum.inr
      (Fin.ext (Nat.cast_injective (integerRecord_injective (congrArg Prod.snd h))))

private theorem gateRecords_injective {n g : ℕ} :
    Function.Injective (gateRecords (n := n) (g := g)) := by
  intro p q h
  induction p with
  | empty => cases q; rfl
  | gate p l ih =>
    cases q with
    | gate q l' =>
      obtain ⟨hp, hl⟩ := List.append_inj' h rfl
      rw [ih hp, gateRecord_injective (List.singleton_injective hl)]

private theorem length_gateRecords {n g : ℕ} (p : Program (signature ℤ (Fin n)) 0 g) :
    (gateRecords p).length = g := by
  induction p with
  | empty => rfl
  | gate p l ih => simp [gateRecords, ih]

/-- **Distinct circuits have distinct descriptions.** Two division-free arithmetic circuits over
$\mathbb{Z}$, each in finitely many variables, that are described by the same bitstring have the
same number of variables and are the same circuit. -/
theorem circuitCode_injective :
    Function.Injective fun c : Σ n, DivisionFreeCircuit ℤ (Fin n) => circuitCode c.2 := by
  rintro ⟨n, @⟨g, p, o⟩⟩ ⟨n', @⟨g', p', o'⟩⟩ h
  obtain ⟨rfl, hp, ho⟩ : n = n' ∧ gateRecords p = gateRecords p' ∧
      (wireGate (o 0)).val = (wireGate (o' 0)).val := by
    simpa [circuitCode] using bitEncode_injective h
  obtain rfl : g = g' := by rw [← length_gateRecords p, hp, length_gateRecords]
  obtain rfl := gateRecords_injective hp
  obtain rfl : o = o' := by
    funext i
    rw [Subsingleton.elim i 0]
    exact wireGate_injective (Fin.ext ho)
  rfl

/-- **Distinct symbolic matrices have distinct descriptions.** Let $M$ be an $n \times n$ matrix
with entries in $\mathbb{Z} \cup \{x_1, \dots, x_n\}$ and $M'$ an $n' \times n'$ matrix with
entries in $\mathbb{Z} \cup \{x_1, \dots, x_{n'}\}$. If they are described by the same bitstring,
then $n = n'$ and $M = M'$. -/
theorem matrixCode_injective :
    Function.Injective fun M : Σ n, Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n) => matrixCode M.2 := by
  rintro ⟨n, M⟩ ⟨n', M'⟩ h
  have h := bitEncode_injective h
  obtain rfl : n = n' := by simpa using congrArg List.length h
  obtain rfl : M = M' := by
    funext i j
    exact entryRecord_injective
      (congrFun (List.ofFn_injective (congrFun (List.ofFn_injective h) i)) j)
  rfl

/-! ### The decision problems -/

open Classical in
/-- **ACIT over the integers as a decision problem.** The decision problem that accepts a bitstring
if and only if it describes a division-free arithmetic circuit over $\mathbb{Z}$, in some number
$n$ of variables, whose polynomial in $\mathbb{Z}[x_1, \dots, x_n]$ is $0$. -/
noncomputable def acitDecision : ComplexityTheory.DecisionProblem := fun x =>
  decide (∃ (n : ℕ) (c : DivisionFreeCircuit ℤ (Fin n)), circuitCode c = x ∧ c ∈ ACIT ℤ (Fin n))

open Classical in
/-- **AFIT over the integers as a decision problem.** The decision problem that accepts a bitstring
if and only if it describes a division-free arithmetic formula over $\mathbb{Z}$, in some number
$n$ of variables, whose polynomial in $\mathbb{Z}[x_1, \dots, x_n]$ is $0$. -/
noncomputable def afitDecision : ComplexityTheory.DecisionProblem := fun x =>
  decide (∃ (n : ℕ) (F : {F : DivisionFreeCircuit ℤ (Fin n) // IsFormula F}),
    circuitCode F.1 = x ∧ F ∈ AFIT ℤ (Fin n))

open Classical in
/-- **SDIT as a decision problem.** The decision problem that accepts a bitstring if and only if it
describes an $n \times n$ matrix with entries in $\mathbb{Z} \cup \{x_1, \dots, x_n\}$, for some
$n \in \mathbb{N}$, whose determinant is the zero polynomial of $\mathbb{Z}[x_1, \dots, x_n]$. -/
noncomputable def sditDecision : ComplexityTheory.DecisionProblem := fun x =>
  decide (∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n)), matrixCode M = x ∧ M ∈ SDIT n)

/-- **Answer of ACIT on a circuit.** For a division-free arithmetic circuit $c$ over $\mathbb{Z}$ in
$n$ variables, the decision problem ACIT accepts the bitstring describing $c$ if and only if $c$ is
a yes-instance, that is, $p_c = 0$. -/
theorem acitDecision_circuitCode {n : ℕ} (c : DivisionFreeCircuit ℤ (Fin n)) :
    acitDecision (circuitCode c) = true ↔ c ∈ ACIT ℤ (Fin n) := by
  simp only [acitDecision, decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨n, c, rfl, h⟩⟩
  rintro ⟨n', c', hc, h⟩
  cases @circuitCode_injective ⟨n', c'⟩ ⟨n, c⟩ hc
  exact h

/-- **Answer of AFIT on a circuit.** For a division-free arithmetic circuit $c$ over $\mathbb{Z}$ in
$n$ variables, the decision problem AFIT accepts the bitstring describing $c$ if and only if $c$ is
a formula and $p_c = 0$. -/
theorem afitDecision_circuitCode {n : ℕ} (c : DivisionFreeCircuit ℤ (Fin n)) :
    afitDecision (circuitCode c) = true ↔ ∃ h : IsFormula c, ⟨c, h⟩ ∈ AFIT ℤ (Fin n) := by
  simp only [afitDecision, decide_eq_true_eq]
  refine ⟨?_, fun ⟨h, hc⟩ => ⟨n, ⟨c, h⟩, rfl, hc⟩⟩
  rintro ⟨n', ⟨c', hF⟩, hc, h⟩
  cases @circuitCode_injective ⟨n', c'⟩ ⟨n, c⟩ hc
  exact ⟨hF, h⟩

/-- **Answer of SDIT on a matrix.** For an $n \times n$ matrix $M$ with entries in
$\mathbb{Z} \cup \{x_1, \dots, x_n\}$, the decision problem SDIT accepts the bitstring describing
$M$ if and only if $M$ is a yes-instance, that is, $\det M$ is the zero polynomial. -/
theorem sditDecision_matrixCode {n : ℕ} (M : Matrix (Fin n) (Fin n) (ℤ ⊕ Fin n)) :
    sditDecision (matrixCode M) = true ↔ M ∈ SDIT n := by
  simp only [sditDecision, decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨n, M, rfl, h⟩⟩
  rintro ⟨n', M', hM, h⟩
  cases @matrixCode_injective ⟨n', M'⟩ ⟨n, M⟩ hM
  exact h

end Cslib.Complexity.Algebraic.PolynomialIdentityTesting
