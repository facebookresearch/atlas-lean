/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.DecodedSearch
public import CSLibExt.Computability.Complexity.SearchProblems
import Mathlib.Data.Fintype.Vector
import MathlibExt.Computability.EndOfTheLine

/-!
# END-OF-THE-LINE and the class PPAD

END-OF-THE-LINE as a search relation on bitstrings, and the class PPAD of the total search
problems that are polynomial-time reducible to it, with PPAD-hardness and PPAD-completeness.

An instance is a triple `(k, S, P)` of a number `k` of bits and two Boolean circuits `S` and `P`
from `{0,1}ᵏ` to `{0,1}ᵏ`, the successor and the predecessor candidate, with
`P(0ᵏ) = 0ᵏ ≠ S(0ᵏ)`. Its solutions are the vertices `x ∈ {0,1}ᵏ` with `P(S(x)) ≠ x`, the sinks
(possibly `0ᵏ`) of the directed graph with an arc `x → S(x)` whenever `P(S(x)) = x`, and those
with `x ≠ 0ᵏ` and `S(P(x)) ≠ x`, its sources other than `0ᵏ`. No instance with `k = 0` is
valid, since a circuit from `{0,1}⁰` to `{0,1}⁰` sends `0⁰` to `0⁰`.

A circuit is a list of gates in the format of CIRCUIT SAT
(`MetaMathlibExt.Complexity.NPComplete.CircuitSat`: AND, OR, NOT, input bits and constants)
together with a list of output wires. Instances and answers are coded by the canonical bitstring
encodings of `MetaMathlibExt.BitstringEncoding`, numbers in binary; a bitstring that does not
decode to a valid instance has exactly one answer, the empty bitstring
(`Cslib.Complexity.decodedSearch`). Search problems, `TFNP` and search reductions are those of
`Cslib.SearchProblemsWanted`.

## References

* [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium* (§3.1, pp. 201–202)][daskalakis2009nash]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat (CircuitRef EvalCircuit)
open Cslib.SearchProblemsWanted

/-! ### Boolean circuits -/

/-- **Boolean circuit codes.** A Boolean circuit code is a pair $(G, w)$ of a list $G$ of gates,
each a triple $(o, a, b)$ of natural numbers, and a list $w$ of output wires, natural numbers.
Evaluation reads the gates as this library's CIRCUIT SAT instances do: a gate is the AND
($o = 0$) or the OR ($o = 1$) of the wires $a$ and $b$, the NOT ($o = 2$) of the wire $a$, the
input bit $a$ ($o = 3$), or the constant true ($o = 4$) or false ($o \ge 5$); on $k$ input
bits, wire $v$ is input bit $v$ if $v < k$ and gate $v - k$ of $G$ otherwise.

Source: derived here. -/
abbrev BoolCircuitCode := List (ℕ × ℕ × ℕ) × List ℕ

namespace BoolCircuitCode

/-- **Evaluating a Boolean circuit code.** On the input bits $x = (x_0, \dots, x_{k-1})$, the
circuit code $(G, w)$ outputs the list of the values of its output wires $w_0, w_1, \dots$, in
order: wire $v$ carries $x_v$ if $v < k$, and otherwise the value under $x$ of gate $v - k$ of
$G$, as CIRCUIT SAT evaluates it, or false if $G$ has no such gate.

Source: derived here. -/
def eval (C : BoolCircuitCode) (x : List Bool) : List Bool :=
  C.2.map (CircuitRef x (EvalCircuit x C.1))

/-- **Circuits from $\{0,1\}^k$ to $\{0,1\}^k$.** The code $(G, w)$ is a circuit with $k$ input
bits and $k$ output bits when $k$ input bits and the gates $G$ form a well-formed CIRCUIT SAT
instance (every gate's operation code is at most $5$, and every input bit or gate that a gate
reads is an input bit or an earlier gate), $w$ has exactly $k$ wires, and every wire $v$ in $w$
is an input bit or a gate of $G$, that is, $v < k + |G|$.

Source: derived here. -/
def WellFormed (k : ℕ) (C : BoolCircuitCode) : Prop :=
  MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed (k, C.1) ∧ C.2.length = k ∧
    ∀ v ∈ C.2, v < k + C.1.length

/-- **Circuits from $\{0,1\}^k$ output $k$ bits.** If $C$ is a circuit code from $\{0,1\}^k$ to
$\{0,1\}^k$, its output on every list of input bits has length $k$.

Source: derived here. -/
theorem length_eval {k : ℕ} {C : BoolCircuitCode} (hC : C.WellFormed k) (x : List Bool) :
    (C.eval x).length = k := by
  simp [eval, hC.2.1]

end BoolCircuitCode

/-! ### END-OF-THE-LINE -/

namespace EndOfLine

/-- **END-OF-THE-LINE instance codes.** An instance code is a triple $(k, S, P)$ of a number $k$
of bits and two Boolean circuit codes, the successor candidate $S$ and the predecessor
candidate $P$.

Source: derived here, as codes of the instances of END OF THE LINE, pairs of circuits from
$\{0,1\}^n$ to $\{0,1\}^n$, in [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The
Complexity of Computing a Nash Equilibrium* (§3.1, p. 202)][daskalakis2009nash]. -/
abbrev Instance := ℕ × BoolCircuitCode × BoolCircuitCode

namespace Instance

/-- **Valid END-OF-THE-LINE instances.** The instance code $(k, S, P)$ is valid when the Boolean
circuit codes $S$ and $P$ are circuits from $\{0,1\}^k$ to $\{0,1\}^k$, with $P(0^k) = 0^k$ and
$S(0^k) \ne 0^k$.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, p. 202)][daskalakis2009nash], whose instances are the pairs of circuits
with $P(0^n) = 0^n \ne S(0^n)$; the codes are defined here. -/
def Valid (I : Instance) : Prop :=
  I.2.1.WellFormed I.1 ∧ I.2.2.WellFormed I.1 ∧
    I.2.2.eval (List.replicate I.1 false) = List.replicate I.1 false ∧
    I.2.1.eval (List.replicate I.1 false) ≠ List.replicate I.1 false

/-- **Solutions of END-OF-THE-LINE.** A solution of the instance code $(k, S, P)$ is a list $x$
of $k$ bits with $P(S(x)) \ne x$, or with $S(P(x)) \ne x$ and $x \ne 0^k$.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, p. 202)][daskalakis2009nash]; the codes are defined here. -/
def IsSolution (I : Instance) (x : List Bool) : Prop :=
  x.length = I.1 ∧ (I.2.2.eval (I.2.1.eval x) ≠ x ∨
    (I.2.1.eval (I.2.2.eval x) ≠ x ∧ x ≠ List.replicate I.1 false))

/-- **Valid instances have at least one bit.** If $(k, S, P)$ is valid then $k \ge 1$.

Source: derived here. -/
theorem pos_of_valid {I : Instance} (hI : I.Valid) : 0 < I.1 := by
  refine Nat.pos_of_ne_zero fun hk => hI.2.2.2 ?_
  have h := BoolCircuitCode.length_eval hI.1 (List.replicate I.1 false)
  rw [hk] at h ⊢
  simpa using h

/-- **Every valid END-OF-THE-LINE instance has a solution.** For a valid instance code
$(k, S, P)$, some list $x$ of $k$ bits has $P(S(x)) \ne x$, or $S(P(x)) \ne x$ and $x \ne 0^k$.

Source: derived here, for the totality of END OF THE LINE in [C. Daskalakis, P. W. Goldberg and
C. H. Papadimitriou, *The Complexity of Computing a Nash Equilibrium* (§3.1,
p. 202)][daskalakis2009nash]. -/
theorem exists_isSolution {I : Instance} (hI : I.Valid) : ∃ x, I.IsSolution x := by
  obtain ⟨hS, hP, hP0, hS0⟩ := hI
  let S' : List.Vector Bool I.1 → List.Vector Bool I.1 :=
    fun x => ⟨I.2.1.eval x.1, BoolCircuitCode.length_eval hS _⟩
  let P' : List.Vector Bool I.1 → List.Vector Bool I.1 :=
    fun x => ⟨I.2.2.eval x.1, BoolCircuitCode.length_eval hP _⟩
  let o : List.Vector Bool I.1 := ⟨List.replicate I.1 false, List.length_replicate⟩
  obtain ⟨x, hx⟩ := MathlibExt.Computability.EndOfTheLine.exists_solution S' P' o
    (Subtype.ext hP0) fun h => hS0 (congrArg Subtype.val h)
  refine ⟨x.1, x.2, ?_⟩
  rcases hx with hx | ⟨hx, hxo⟩
  · exact Or.inl fun h => hx (Subtype.ext h)
  · exact Or.inr ⟨fun h => hx (Subtype.ext h), fun h => hxo (Subtype.ext h)⟩

end Instance

end EndOfLine

/-- **END-OF-THE-LINE.** The search relation in which a bitstring that decodes to a valid instance
code $(k, S, P)$, of circuits $S$ and $P$ from $\{0,1\}^k$ to $\{0,1\}^k$ with
$P(0^k) = 0^k \ne S(0^k)$, has as answers exactly the encodings of the lists $x$ of $k$ bits
with $P(S(x)) \ne x$, or with $S(P(x)) \ne x$ and $x \ne 0^k$, and every other bitstring has
exactly the empty answer.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, p. 202)][daskalakis2009nash], whose instances are the pairs of circuits
with $P(0^n) = 0^n \ne S(0^n)$; the encoding of circuits and instances as bitstrings, and the
empty answer of every other bitstring, are defined here. -/
noncomputable def endOfLine : SearchRel :=
  decodedSearch EndOfLine.Instance.Valid fun _ I (x : List Bool) => I.IsSolution x

/-- **The END-OF-THE-LINE search relation is total.** Every bitstring has an answer in the
END-OF-THE-LINE search relation.

Source: derived here, for the totality of END OF THE LINE in [C. Daskalakis, P. W. Goldberg and
C. H. Papadimitriou, *The Complexity of Computing a Nash Equilibrium* (§3.1,
p. 202)][daskalakis2009nash]. -/
theorem endOfLine_total (s : List Bool) : ∃ y, endOfLine s y = true := by
  by_cases h : ∃ I, bitDecode s = some I ∧ EndOfLine.Instance.Valid I
  · obtain ⟨I, hs, hI⟩ := h
    obtain ⟨x, hx⟩ := EndOfLine.Instance.exists_isSolution hI
    exact ⟨bitEncode x, (decodedSearch_eq_true_iff_of_valid hs hI _).2 ⟨x, rfl, hx⟩⟩
  · push Not at h
    exact ⟨[], (decodedSearch_eq_true_iff_of_not_valid h _).2 rfl⟩

/-! ### PPAD -/

/-- **The class PPAD.** PPAD is the class of the total search problems that are polynomial-time
reducible to END-OF-THE-LINE: the search relations $R$ in TFNP with a search reduction from $R$
to the END-OF-THE-LINE search relation.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, pp. 201–202)][daskalakis2009nash], where the second map of a reduction
reads only the solution, while that of the search reductions used here also reads the
instance. -/
def PPAD : Set SearchRel :=
  { R | R ∈ TFNP ∧ SearchRed R endOfLine }

/-- **PPAD-hardness.** A search relation $R$ is PPAD-hard when every search relation in PPAD has
a search reduction to $R$; $R$ itself need not belong to PPAD.

Source: the reduction half of the definition of PPAD-completeness in [C. Daskalakis, P. W.
Goldberg and C. H. Papadimitriou, *The Complexity of Computing a Nash Equilibrium* (§3.1,
p. 202)][daskalakis2009nash]. -/
def PPADHard (R : SearchRel) : Prop :=
  ∀ R' ∈ PPAD, SearchRed R' R

/-- **PPAD-completeness.** A search relation $R$ is PPAD-complete when $R$ belongs to PPAD and is
PPAD-hard.

Source: [C. Daskalakis, P. W. Goldberg and C. H. Papadimitriou, *The Complexity of Computing a
Nash Equilibrium* (§3.1, p. 202)][daskalakis2009nash]. -/
def PPADComplete (R : SearchRel) : Prop :=
  R ∈ PPAD ∧ PPADHard R

end Cslib.Complexity
