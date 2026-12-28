/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Oracle circuits and local circuit classes

An oracle circuit is a circuit over the De Morgan basis that may also contain oracle gates of any
fan-in, which answer membership queries to a fixed language. The local class
$[q, \ell, a]\text{-}\mathrm{Circuit}[s]$ collects the languages computed by families of oracle
circuits of size at most $s(N)$ with one fixed oracle, at most $q(N)$ oracle gates, each of fan-in
at most $\ell(N)$, and at most $a(N)$ oracle gates on any path from an input to the output. An
oracle formula is an oracle circuit without constants whose negations read inputs and whose gates
are each used once.

## Main definitions

* `Cslib.OracleCircuits.oracleCircuitClasses`: the local classes
  $[q, \ell, a]\text{-}\mathrm{Circuit}[s]$ together with the oracle formulas on each number of
  inputs.

## Conventions

* Oracle circuit: a one-output `Cslib.Circuits.Circuit` over `Cslib.Circuits.Boolean.Op` and an
  oracle operation of every arity `m`, which outputs the oracle's value at its `m` arguments.
* Size: `Circuit.size`, the number of gates; inputs and the output are free.
* Oracle gates on a path: counted along paths from an input to the output (`⊥` if there is none).
* Fan-out: occurrences as a gate argument, plus one for the output.
-/

set_option autoImplicit false

public section

namespace Cslib.OracleCircuits

open Cslib.Circuits MetaMathlibExt.ComplexityTheory

-- The operations of oracle circuits: the De Morgan operations, and for every `m` an oracle
-- operation of arity `m`, the oracle gate of fan-in `m`.
abbrev signature : Signature where
  Op := Boolean.Op ⊕ ℕ
  Arity
    | .inl op => Boolean.signature.Arity op
    | .inr m => m

-- The De Morgan operations act as in `Boolean.interpretation`; the oracle gate of fan-in `m`
-- outputs the value of the oracle `O` at the string of its `m` arguments.
def interpretation (O : List Bool → Bool) : Interpretation signature Bool
  | .inl op, x => Boolean.interpretation op x
  | .inr _, x => O (List.ofFn x)

variable {N : ℕ}

-- The number of oracle gates of a circuit.
def oracleGateCount (c : Circuit signature N 1) : ℕ :=
  (Finset.univ.filter fun j : Fin c.size => (c.program.lines j).op.isRight).card

-- Every oracle gate of the circuit has fan-in at most `ℓ`.
def OracleFanInAtMost (c : Circuit signature N 1) (ℓ : ℕ) : Prop :=
  ∀ j : Fin c.size, ∀ m : ℕ, (c.program.lines j).op = .inr m → m ≤ ℓ

-- For every gate, the largest number of oracle gates on a path from an input to the gate, the gate
-- included, and `⊥` when no input reaches the gate.
def oracleDepths {g : ℕ} (p : Program signature N g) : Fin g → WithBot ℕ :=
  match p with
  | .empty => Fin.elim0
  | .gate p line =>
      let prior := oracleDepths p
      Fin.lastCases
        ((Finset.univ.sup fun k => Wire.elim (fun _ => (0 : WithBot ℕ)) prior (line.wires k)) +
          if line.op.isRight then 1 else 0)
        prior

-- The adaptivity of a circuit: the largest number of oracle gates on a path from an input to the
-- output, and `⊥` when no input reaches the output.
def adaptivity (c : Circuit signature N 1) : WithBot ℕ :=
  Wire.elim (fun _ => 0) (oracleDepths c.program) (c.outputs 0)

-- The number of uses of a wire: its occurrences as an argument of a gate, plus one if it is the
-- output.
def uses (c : Circuit signature N 1) (w : Wire N c.size) : ℕ :=
  (Finset.univ.sum fun j : Fin c.size =>
    (Finset.univ.filter fun k : Fin (signature.Arity (c.program.lines j).op) =>
      (c.program.lines j).wires k = w).card) + if c.outputs 0 = w then 1 else 0

-- An oracle formula: no gate is a constant, every negation reads an input, and every gate, oracle
-- gates included, has exactly one use.
def IsFormula (c : Circuit signature N 1) : Prop :=
  (∀ j : Fin c.size, ∀ b : Bool, (c.program.lines j).op ≠ .inl (.const b)) ∧
  (∀ j : Fin c.size, ∀ k : Fin (signature.Arity (c.program.lines j).op),
    (c.program.lines j).op = .inl .not → ∃ i, (c.program.lines j).wires k = .input i) ∧
  ∀ j : Fin c.size, uses c (.gate j) = 1

-- The local class `[q, ℓ, a]-Circuit[s]`.
def localClass (q ℓ a s : ℕ → ℕ) : DecisionComplexityClass :=
  {L | ∃ O : List Bool → Bool, ∀ N, ∃ c : Circuit signature N 1,
    c.size ≤ s N ∧ oracleGateCount c ≤ q N ∧ OracleFanInAtMost c (ℓ N) ∧ adaptivity c ≤ a N ∧
      c.Computes (interpretation O) (single fun x => L (List.ofFn x))}

attribute [nolint docBlame] signature interpretation oracleGateCount OracleFanInAtMost oracleDepths
  adaptivity uses IsFormula localClass

/-- **Oracle circuits and local circuit classes.** An oracle circuit on $N$ inputs is a circuit
whose gates are Boolean gates of the De Morgan basis (binary AND, binary OR, NOT and the
constants $0$ and $1$) and oracle gates: for a fixed language $\mathcal{O} \subseteq \{0,1\}^*$,
an oracle gate of fan-in $m$ outputs $1$ exactly when the string $y_1 y_2 \cdots y_m$ of its
arguments belongs to $\mathcal{O}$. The size of an oracle circuit is its number of gates, every
gate counting one, an oracle gate of any fan-in included; input variables and the output are free.
Its adaptivity is the largest number of oracle gates on a path from an input variable to the
output.

For functions $q, \ell, a, s : \mathbb{N} \to \mathbb{N}$, the first component is the class
$[q, \ell, a]\text{-}\mathrm{Circuit}[s]$ of the languages $L \subseteq \{0,1\}^*$ for which
there are a language $\mathcal{O}$ and, for every input length $N$, an oracle circuit on $N$ inputs
with oracle gates to $\mathcal{O}$ that computes $L$ on $\{0,1\}^N$ and has size at most $s(N)$,
at most $q(N)$ oracle gates, each of fan-in at most $\ell(N)$, and at most $a(N)$ oracle gates on
every path from an input variable to the output. The same oracle serves every input length. When
no input variable reaches the output, the adaptivity bound holds for every $a(N)$.

The second component sends $N$ to the set of oracle formulas on $N$ inputs: the oracle circuits
whose Boolean gates are AND, OR and NOT gates, with no constant gate, in which every NOT gate reads
an input variable and every gate, oracle gates included, is used exactly once, the output counting
as one use. Input variables are not gates and may be read any number of times.

The circuit model, its De Morgan gates (binary AND, binary OR, NOT and the constants) and its size
(the number of gates) follow the prerequisite page on circuit complexity. Counting the output as one
use of a gate, and encoding oracle gates as one oracle operation for each fan-in, are introduced
here.

Source: as defined on the repository page [Oracle circuits and local circuit
classes](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/TheoryOfComputation/circuit-complexity/hardness-magnification/oracle-circuits-and-local-circuit-classes.md),
which credits L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal and R. Santhanam, "Beyond
Natural Proofs: Hardness Magnification and Locality", ITCS 2020 (not read; unverified). -/
def oracleCircuitClasses :
    ((ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → DecisionComplexityClass) ×
      ((N : ℕ) → Set (Circuit signature N 1)) :=
  (localClass, fun _ => {c | IsFormula c})

/-- **Membership in a local circuit class.** A language $L \subseteq \{0,1\}^*$ lies in
$[q, \ell, a]\text{-}\mathrm{Circuit}[s]$ exactly when there is a language $\mathcal{O}$ such that,
for every input length $N$, some oracle circuit on $N$ inputs with oracle gates to $\mathcal{O}$
has size at most $s(N)$, at most $q(N)$ oracle gates, each of fan-in at most $\ell(N)$, and
adaptivity at most $a(N)$, and computes $L$ on $\{0,1\}^N$.

Source: derived here. -/
theorem mem_oracleCircuitClasses_fst_iff (q ℓ a s : ℕ → ℕ) (L : List Bool → Bool) :
    L ∈ oracleCircuitClasses.1 q ℓ a s ↔ ∃ O : List Bool → Bool, ∀ N, ∃ c : Circuit signature N 1,
      c.size ≤ s N ∧ oracleGateCount c ≤ q N ∧ OracleFanInAtMost c (ℓ N) ∧ adaptivity c ≤ a N ∧
        c.Computes (interpretation O) (single fun x => L (List.ofFn x)) :=
  Iff.rfl

/-- **Membership among the oracle formulas.** An oracle circuit on $N$ inputs is an oracle formula
exactly when it has no constant gate, each of its NOT gates reads an input variable, and each of its
gates is used exactly once, the output counting as one use.

Source: derived here. -/
theorem mem_oracleCircuitClasses_snd_iff (c : Circuit signature N 1) :
    c ∈ oracleCircuitClasses.2 N ↔ IsFormula c :=
  Iff.rfl

/-- **Boolean gates of an oracle circuit.** A De Morgan gate of an oracle circuit computes its
Boolean operation, whatever the oracle.

Source: derived here. -/
@[simp]
theorem interpretation_inl (O : List Bool → Bool) (op : Boolean.Op)
    (x : Fin (Boolean.signature.Arity op) → Bool) :
    interpretation O (.inl op) x = Boolean.interpretation op x := by
  unfold interpretation
  rfl

/-- **Oracle gates of an oracle circuit.** An oracle gate of fan-in $m$ outputs $1$ exactly when the
string $y_1 y_2 \cdots y_m$ of its arguments belongs to the oracle language.

Source: derived here. -/
@[simp]
theorem interpretation_inr (O : List Bool → Bool) (m : ℕ) (x : Fin m → Bool) :
    interpretation O (.inr m) x = O (List.ofFn x) := by
  unfold interpretation
  rfl

/-- **Number of oracle gates.** The number of oracle gates of an oracle circuit is the number of its
gates whose operation is an oracle operation.

Source: derived here. -/
theorem oracleGateCount_def (c : Circuit signature N 1) :
    oracleGateCount c =
      (Finset.univ.filter fun j : Fin c.size => (c.program.lines j).op.isRight).card := by
  unfold oracleGateCount
  rfl

/-- **Bounded oracle fan-in.** Every oracle gate of an oracle circuit has fan-in at most $\ell$
exactly when each gate whose operation is the oracle operation of fan-in $m$ has $m \le \ell$.

Source: derived here. -/
theorem oracleFanInAtMost_iff (c : Circuit signature N 1) (ℓ : ℕ) :
    OracleFanInAtMost c ℓ ↔ ∀ j : Fin c.size, ∀ m : ℕ, (c.program.lines j).op = .inr m → m ≤ ℓ :=
  Iff.rfl

/-- **Oracle depths of the empty program.** A program without gates has no gate to record.

Source: derived here. -/
@[simp]
theorem oracleDepths_empty : oracleDepths (.empty : Program signature N 0) = Fin.elim0 := by
  unfold oracleDepths
  rfl

/-- **Oracle depths of a program with a last gate.** The earlier gates keep their values; the last
gate gets the largest value among its argument wires, an input wire counting $0$ and no argument
giving $\bot$, plus $1$ if it is an oracle gate.

Source: derived here. -/
@[simp]
theorem oracleDepths_gate {g : ℕ} (p : Program signature N g) (line : Line signature N g) :
    oracleDepths (p.gate line) =
      Fin.lastCases
        ((Finset.univ.sup fun k =>
            Wire.elim (fun _ => (0 : WithBot ℕ)) (oracleDepths p) (line.wires k)) +
          if line.op.isRight then 1 else 0)
        (oracleDepths p) := by
  conv_lhs => unfold oracleDepths

/-- **Adaptivity.** The adaptivity of an oracle circuit is $0$ when its output is an input variable,
and otherwise the value that the oracle depths assign to the output gate.

Source: derived here. -/
theorem adaptivity_def (c : Circuit signature N 1) :
    adaptivity c = Wire.elim (fun _ => 0) (oracleDepths c.program) (c.outputs 0) := by
  unfold adaptivity
  rfl

/-- **Uses of a wire.** The uses of a wire of an oracle circuit are its occurrences as an argument
of a gate, plus one if it is the output.

Source: derived here. -/
theorem uses_def (c : Circuit signature N 1) (w : Wire N c.size) :
    uses c w =
      (Finset.univ.sum fun j : Fin c.size =>
        (Finset.univ.filter fun k : Fin (signature.Arity (c.program.lines j).op) =>
          (c.program.lines j).wires k = w).card) + if c.outputs 0 = w then 1 else 0 := by
  unfold uses
  rfl

/-- **Oracle formulas.** An oracle circuit is an oracle formula exactly when none of its gates is a
constant, every NOT gate reads an input variable, and every gate has exactly one use.

Source: derived here. -/
theorem isFormula_iff (c : Circuit signature N 1) :
    IsFormula c ↔
      (∀ j : Fin c.size, ∀ b : Bool, (c.program.lines j).op ≠ .inl (.const b)) ∧
      (∀ j : Fin c.size, ∀ k : Fin (signature.Arity (c.program.lines j).op),
        (c.program.lines j).op = .inl .not → ∃ i, (c.program.lines j).wires k = .input i) ∧
      ∀ j : Fin c.size, uses c (.gate j) = 1 :=
  Iff.rfl

end Cslib.OracleCircuits
