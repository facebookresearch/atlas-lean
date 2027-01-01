/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete
public import CSLibExt.Algorithms.Lean.MDP.CircuitValue

/-!
# P-completeness and the monotone circuit value problem

A decision problem on bitstrings is P-complete under log-space many-one reductions when it lies in P
and every problem in P reduces to it by a log-space computable function that preserves the answer on
every input; the second condition alone is P-hardness. The monotone circuit value problem with
fan-in two accepts the encodings of nonempty circuits whose gates are inputs, or ANDs and ORs of two
earlier gates, and whose last gate is true.

**Setting.** Decision problems, the class P, log-space computable functions and log-space
many-one reductions are those of `Classes`; the encoding of circuits as triples $(n, C, x)$ of the
number of inputs, the list of gate records and the input bits, and the Circuit Value Problem, are
those of `CircuitValuePComplete`. Variables and gates are numbered from zero. At position $j$ the
allowed records are $(0, [i])$ for an input with value $x_i$, $i < n$, and $(3, [u, v])$ for an AND
or $(4, [u, v])$ for an OR, with $u, v < j$; the two references may coincide. Every other bitstring
is rejected, including the encodings of empty circuits and of circuits with negations.

* `PHard`, `PComplete`: P-hardness and P-completeness under log-space many-one reductions.
* `monotoneRecordCheck`, `IsMonotoneRecord`, `IsMonotoneGateList`, `mcvpDec`: the allowed records
  and the problem.
* `isMonotoneGateList_iff`: the allowed lists are exactly the well-formed, monotone, fan-in-two
  circuits.

## References

* C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
  Mathematics of Operations Research 12(3) (1987), Section 2, pp. 442–444, in substance.
* R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness
  Theory*, Oxford University Press (1995), Section 6.2 and Problems A.1.2–A.1.3, in substance.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory

/-- **P-hardness under log-space many-one reductions.** A decision problem $B$ on bitstrings is
P-hard when for every decision problem $A$ in P there is a log-space computable function $f$ from
bitstrings to bitstrings such that, for every bitstring $x$, $A$ accepts $x$ exactly when $B$
accepts $f(x)$. The function may depend on $A$.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, pp. 442–443, in substance. Introduced
here, as notation: this definition. -/
def PHard (B : DecisionProblem) : Prop :=
  ∀ A ∈ P, LogSpaceRed A B

/-- **P-completeness under log-space many-one reductions.** A decision problem on bitstrings is
P-complete when it belongs to P and is P-hard.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, pp. 442–443, in substance. Introduced
here, as notation: this definition. -/
def PComplete (B : DecisionProblem) : Prop :=
  B ∈ P ∧ PHard B

end Cslib.Complexity.Classes

namespace Cslib.Algorithms.Lean.MarkovDecision.CircuitValue

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete

/-- **The test of a gate record at position $j$.** For $n$ input variables, true for the record
$(0, [i])$ with $i < n$ and for the records $(3, [u, v])$ and $(4, [u, v])$ with $u, v < j$, and
false for every other record.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, p. 444, in substance. Introduced
here, as notation: this definition. -/
def monotoneRecordCheck (n j : ℕ) : CVGate → Bool
  | (0, [m]) => decide (m < n)
  | (3, [u, v]) => decide (u < j ∧ v < j)
  | (4, [u, v]) => decide (u < j ∧ v < j)
  | _ => false

/-- **The allowed gate records at position $j$.** For $n$ input variables, the record $(0, [i])$
with $i < n$, and the records $(3, [u, v])$ and $(4, [u, v])$ with $u, v < j$.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, p. 444, in substance. Introduced
here, as notation: this definition. -/
def IsMonotoneRecord (n j : ℕ) (g : CVGate) : Prop := monotoneRecordCheck n j g = true

/-- **The allowed records are decidable.**

Source: introduced here, as notation. -/
instance instDecidableIsMonotoneRecord (n j : ℕ) (g : CVGate) :
    Decidable (IsMonotoneRecord n j g) :=
  inferInstanceAs (Decidable (monotoneRecordCheck n j g = true))

/-- **Lists of allowed records.** Every record of the list is allowed at its position.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, p. 444, in substance. Introduced
here, as notation: this definition. -/
def IsMonotoneGateList (n : ℕ) (C : List CVGate) : Prop :=
  ∀ j (h : j < C.length), IsMonotoneRecord n j (C[j]'h)

/-- **Lists of allowed records are decidable.**

Source: introduced here, as notation. -/
instance instDecidableIsMonotoneGateList (n : ℕ) (C : List CVGate) :
    Decidable (IsMonotoneGateList n C) :=
  inferInstanceAs (Decidable (∀ j (h : j < C.length), IsMonotoneRecord n j (C[j]'h)))

/-- **The monotone circuit value problem with fan-in two.** It accepts a bitstring exactly when it
decodes to a triple $(n, C, x)$ with $C$ a nonempty list of allowed records, $x$ a list of $n$ bits,
and the last gate of $C$ true under $x$; it rejects every other bitstring.

Source: C. H. Papadimitriou and J. N. Tsitsiklis, *The complexity of Markov decision processes*,
Mathematics of Operations Research 12(3) (1987), Section 2, p. 444, in substance; R. Greenlaw, H.
J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford
University Press (1995), Problems A.1.2–A.1.3, in substance. Introduced here, as notation: this
definition. -/
noncomputable def mcvpDec : DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List CVGate × List Bool) x with
  | some m => decide (m.2.1 ≠ [] ∧ IsMonotoneGateList m.1 m.2.1 ∧ m.2.2.length = m.1 ∧
      (cvCircuitEval (n := m.1) m.2.1 m.2.2).getLast? = some true)
  | none => false

-- One allowed record, in terms of its decoded gate.
private theorem isMonotoneRecord_iff (n j : ℕ) (g : CVGate) :
    IsMonotoneRecord n j g ↔
      (∀ a ∈ gateInputs (acGateOfPair (n := n) g), a < j) ∧
      (match acGateOfPair (n := n) g with
        | .var _ => True
        | .andGate _ => True
        | .orGate _ => True
        | _ => False) ∧
      (match acGateOfPair (n := n) g with
        | .andGate l => l.length = 2
        | .orGate l => l.length = 2
        | _ => True) := by
  rcases g with ⟨k, r⟩
  rcases k with _ | _ | _ | _ | _ | k
  · rcases r with _ | ⟨m, _ | ⟨m', r⟩⟩ <;>
      simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair, gateInputs]
    by_cases hi : m < n <;> simp [hi]
  · rcases r with _ | ⟨b, _ | ⟨b', r⟩⟩ <;>
      simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair]
  · rcases r with _ | ⟨b, _ | ⟨b', r⟩⟩ <;>
      simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair]
  · rcases r with _ | ⟨u, _ | ⟨v, _ | ⟨w, r⟩⟩⟩ <;>
      simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair, gateInputs]
  · rcases r with _ | ⟨u, _ | ⟨v, _ | ⟨w, r⟩⟩⟩ <;>
      simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair, gateInputs]
  · simp [IsMonotoneRecord, monotoneRecordCheck, acGateOfPair]

/-- **A list of gate records is a list of allowed records exactly when its decoded circuit is well
formed, monotone and of fan-in two.**

Source: derived here. -/
theorem isMonotoneGateList_iff (n : ℕ) (C : List CVGate) :
    IsMonotoneGateList n C ↔ CVWellFormed (n := n) C ∧
      IsMonotoneCircuit (C.map (acGateOfPair (n := n))) ∧
      IsFanInTwo (C.map (acGateOfPair (n := n))) := by
  simp only [IsMonotoneGateList, CVWellFormed, WellFormedCircuit, IsMonotoneCircuit, IsFanInTwo,
    List.forall_mem_iff_getElem, List.length_map, List.getElem_map, isMonotoneRecord_iff]
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1, fun j hj => (h j hj).2.2⟩
  · rintro ⟨h1, h2, h3⟩ j hj
    exact ⟨h1 j hj, h2 j hj, h3 j hj⟩

end Cslib.Algorithms.Lean.MarkovDecision.CircuitValue
