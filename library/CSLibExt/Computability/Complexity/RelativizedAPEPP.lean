/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.RelativizedClasses
public import CSLibExt.Computability.Complexity.SearchProblems

/-!
# Explicit constructions relative to an oracle

A circuit with more output bits than input bits misses some output string. This module defines the
class of total search problems that reduce in polynomial time to finding a missing output of a
circuit with oracle gates and one more output than inputs, for a fixed oracle and for the oracles
at a level of the polynomial hierarchy, and reductions between search problems by polynomial-time
algorithms with an oracle.

## Main definitions

* `OracleAvoidInstance`, `OracleAvoidInstance.eval`: a Boolean oracle circuit with a list of output
  gates, and its output string.
* `OracleCircuitDescription`, `ofOracleDescription`: gate lists of numbers and the circuits they
  describe.
* `APEPPWithOracle O`, `APEPPSigma i`: the explicit-construction classes for the oracle `O` and for
  the oracles in $\Sigma_i^{\mathrm{P}}$.
* `SearchRedWithOracle O`: reductions between search problems in polynomial time with oracle `O`.

## Main results

* `OracleAvoidInstance.exists_missing_output`: for a circuit with $n$ inputs, some string of length
  $n+1$ is not an output.
* `SearchRedWithOracle.exists_answer`: a problem that reduces to a total problem is total.
-/

@[expose] public section

namespace Cslib.RelativizedAPEPP

open Cslib.Complexity Cslib.Complexity.Classes Cslib.SearchProblemsWanted

/-- **Oracle circuits with several outputs.** A number $n$ of inputs, a list of gates of a Boolean
oracle circuit on $n$ inputs (`BoolOracleGate`: input variables, constants, negations, binary
conjunctions and disjunctions, and oracle gates of any fan-in), and the list of the positions of
the gates whose values are the output bits, in order. -/
structure OracleAvoidInstance where
  /-- The number of inputs. -/
  n : ℕ
  /-- The gates, in order; a gate refers to earlier gates by their positions. -/
  gates : List (BoolOracleGate n)
  /-- The positions of the output gates, in order. -/
  outputs : List ℕ

/-- **Output of an oracle circuit with several outputs.** For an oracle $O$ and an input
$x \in \{0,1\}^n$, the string whose $j$-th bit is the value of the $j$-th output gate
(`boolOracleCircuitValues`). An output position that is not the position of a gate gives the value
false. -/
def OracleAvoidInstance.eval (O : List Bool → Bool) (I : OracleAvoidInstance)
    (x : Fin I.n → Bool) : List Bool :=
  I.outputs.map fun j => (boolOracleCircuitValues O I.gates x).getD j false

/-- **Gate-list descriptions of oracle circuits.** A description consists of the number of inputs,
the list of the gates, each given by an operation code and a list of numbers (`gateOfDescription`),
and the list of the positions of the output gates. As a bitstring, it is encoded with binary
numerals and the canonical encodings of pairs and lists. -/
abbrev OracleCircuitDescription := ℕ × List (ℕ × List ℕ) × List ℕ

/-- **The gate described by an operation code and a list of numbers.** For a circuit with `n`
inputs, code `0` with one number `i < n` is the input variable `i`; codes `1` and `2` with the empty
list are the constants false and true; code `3` with one position is a negation; codes `4` and `5`
with two positions are a conjunction and a disjunction; and code `6` with any list of positions is
an oracle gate, which applies the oracle to the string of the values at these positions. Nothing
else describes a gate. -/
def gateOfDescription (n : ℕ) : ℕ × List ℕ → Option (BoolOracleGate n)
  | (0, [i]) => if h : i < n then some (.var ⟨i, h⟩) else none
  | (1, []) => some (.const false)
  | (2, []) => some (.const true)
  | (3, [a]) => some (.notGate a)
  | (4, [a, b]) => some (.andGate a b)
  | (5, [a, b]) => some (.orGate a b)
  | (6, as) => some (.queryGate as)
  | _ => none

/-- **The oracle circuit of a description.** The oracle circuit with the described number of
inputs, gates and output positions, when every listed gate describes a gate (`gateOfDescription`),
and none otherwise. -/
def ofOracleDescription (d : OracleCircuitDescription) : Option OracleAvoidInstance :=
  (d.2.1.mapM (gateOfDescription d.1)).map fun gates => ⟨d.1, gates, d.2.2⟩

/-- **The explicit-construction class APEPP relative to an oracle.** Let $O$ be an oracle, a
function from bitstrings to truth values. A bitstring relation $R$ belongs to
$\mathrm{APEPP}_O$ if every input has an answer and there are polynomial-time maps $A$ and $g$ with
the following property. For every input $x$, $A(x)$ describes a Boolean circuit with oracle gates
for $O$, with $n$ inputs and $n+1$ outputs for some $n \ge 0$ (`ofOracleDescription`), and for every
string $y$ of length $n+1$ that is not the output of this circuit on any $n$-bit input,
$R(x, g(x,y))$ holds. The maps $A$ and $g$ make no use of the oracle.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified), for APEPP relative to an oracle. The encoding of circuits and the
restriction to one extra output bit are fixed here. -/
def APEPPWithOracle (O : List Bool → Bool) : Set SearchRel :=
  {R | (∀ x, ∃ y, R x y = true) ∧
    ∃ A : List Bool → OracleCircuitDescription, ∃ g : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime g ∧ ∀ x, ∃ I : OracleAvoidInstance,
        ofOracleDescription (A x) = some I ∧ I.outputs.length = I.n + 1 ∧
        ∀ y : List Bool, y.length = I.n + 1 → (∀ u : Fin I.n → Bool, I.eval O u ≠ y) →
          R x (g (x, y)) = true}

/-- **The explicit-construction class APEPP for circuits with $\Sigma_i^{\mathrm{P}}$ gates.** For a
natural number $i$, the class $\mathrm{APEPP}_{\Sigma_i^{\mathrm{P}}}$ consists of the bitstring
relations that belong to $\mathrm{APEPP}_L$ (`APEPPWithOracle`) for some language $L$ in
$\Sigma_i^{\mathrm{P}}$ (`SigmaK`). So the circuits have gates for one language in
$\Sigma_i^{\mathrm{P}}$, which depends on the relation and not on its input.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified). The formulation as a union over the languages in $\Sigma_i^{\mathrm{P}}$ is
fixed here. -/
def APEPPSigma (i : ℕ) : Set SearchRel :=
  {R | ∃ L ∈ SigmaK i, R ∈ APEPPWithOracle L}

/-- **Reductions between search problems with an oracle.** Let $O$ be an oracle, a function from
bitstrings to truth values. A bitstring relation $R$ reduces to a bitstring relation $R'$ in
polynomial time with oracle $O$ if there are maps $A$ and $B$, both computable by deterministic
polynomial-time algorithms with oracle $O$ (`IsPolyTimeWithOracle`), such that for every input $x$
and every answer $y$ of $R'$ on the input $A(x)$, the string $B(x,y)$ is an answer of $R$ on the
input $x$. No condition is imposed when $R'$ has no answer on $A(x)$, so the notion is meant for
relations $R'$ in which every input has an answer.

Source: [O. Korten, *The Hardest Explicit Construction*][korten2021hardest]
(not read; unverified), for reductions with an $\mathrm{NP}$ oracle. -/
def SearchRedWithOracle (O : List Bool → Bool) (R R' : SearchRel) : Prop :=
  ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → List Bool,
    IsPolyTimeWithOracle O A ∧ IsPolyTimeWithOracle O B ∧
      ∀ x y : List Bool, R' (A x) y = true → R x (B (x, y)) = true

/-- **An oracle circuit misses a string longer than its input.** Let $O$ be an oracle, a function
from bitstrings to truth values, and let $I$ be an oracle circuit with $n$ inputs and any list of
output positions. Then there is a string $y$ of length $n+1$ that is not the output of $I$ with
oracle $O$ on any $n$-bit input. This applies in particular to the circuits with $n+1$ outputs in
the definition of `APEPPWithOracle`.

Source: derived here, by the pigeonhole principle. -/
theorem OracleAvoidInstance.exists_missing_output (O : List Bool → Bool) (I : OracleAvoidInstance) :
    ∃ y : List Bool, y.length = I.n + 1 ∧ ∀ u : Fin I.n → Bool, I.eval O u ≠ y := by
  by_contra! h
  have hsurj : Function.Surjective fun (u : Fin I.n → Bool) (j : Fin (I.n + 1)) =>
      (I.eval O u).getD j false := by
    intro y
    obtain ⟨u, hu⟩ := h (List.ofFn y) (List.length_ofFn)
    refine ⟨u, funext fun j => ?_⟩
    dsimp only
    rw [hu, List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ j.isLt), List.getElem_ofFn]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ] at hcard
  have := Nat.two_pow_pos I.n
  omega

/-- **A problem that reduces to a total problem is total.** Let $O$ be an oracle, a function from
bitstrings to truth values, and let $R$ and $R'$ be bitstring relations such that $R$ reduces to
$R'$ in polynomial time with oracle $O$ and every input has an answer in $R'$. Then every input has
an answer in $R$.

Source: derived here. -/
theorem SearchRedWithOracle.exists_answer {O : List Bool → Bool} {R R' : SearchRel}
    (h : SearchRedWithOracle O R R') (hR' : ∀ x, ∃ y, R' x y = true) (x : List Bool) :
    ∃ y, R x y = true := by
  obtain ⟨A, B, -, -, hAB⟩ := h
  obtain ⟨y, hy⟩ := hR' (A x)
  exact ⟨B (x, y), hAB x y hy⟩

end Cslib.RelativizedAPEPP
