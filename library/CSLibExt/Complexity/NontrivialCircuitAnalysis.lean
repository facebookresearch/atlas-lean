/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card

/-!
# Non-trivial circuit analysis

A deterministic machine gets the bit encoding of a Boolean circuit with `n` inputs after
unused gate arguments have been cleared. For a fixed arity and gate bound, the remaining
arguments of a well-formed circuit are bounded: wire references point to input positions or
prior gates. The machine is not asked to read arbitrary encodings of the unused arguments.
Time is measured against `n`. A non-trivial bound saves every polynomial factor over `2^n`.
One machine works uniformly over a given class and size bound. Closure under projections is
a separate hypothesis about a class.

`IsNontrivialSAT` demands the correct answer on every circuit in scope. The half-density
`IsNontrivialGapUNSAT` demands rejection at count zero and acceptance at count at least `2^n / 2`,
with either answer allowed in between. Every non-trivial SAT machine meets these weaker
requirements without any change to its time bound. Acceptance-probability estimation (`CAPP`)
is a different specification, not a consequence of this restriction.

Sources: R. Williams, *Non-uniform ACC circuit lower bounds*, J. ACM 61 (2014),
[conference version](https://people.csail.mit.edu/rrw/acc-lbs-ccc.pdf), §3;
L. Chen, X. Lyu, R. Williams, *Almost-Everywhere Circuit Lower Bounds from Non-Trivial
Derandomization*, FOCS 2020, [ECCC TR20-150](https://eccc.weizmann.ac.il/report/2020/150/),
§1.1. Chen–Lyu–Williams use a one-third threshold there; the promise here uses one half.
-/

@[expose] public section

namespace Cslib.Complexity.NontrivialCircuitAnalysis

open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.Complexity.NPComplete.CircuitSat (CircuitSatInstance CircuitSatFeasible
  EvalCircuit GateValue WellFormed)

/-- Keep only the arguments used by the gate: two for AND and OR, one for NOT and variables,
and none for constants. The operation code is never changed. -/
def clearUnusedGateArguments : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (0, a, b) => (0, a, b)
  | (1, a, b) => (1, a, b)
  | (2, a, _) => (2, a, 0)
  | (3, a, _) => (3, a, 0)
  | (op + 4, _, _) => (op + 4, 0, 0)

/-- A gate's value depends only on its operation and its used arguments. -/
theorem gateValue_clearUnused (xs vs : List Bool) (g : ℕ × ℕ × ℕ) :
    GateValue xs vs (clearUnusedGateArguments g) = GateValue xs vs g := by
  rcases g with ⟨op, a, b⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | op + 5 => rfl

/-- The encoding fed to a circuit-analysis machine uses zero for all ignored arguments. -/
def circuitInputEncoding (c : CircuitSatInstance) : List Bool :=
  BitstringEncoding.bitEncode (α := CircuitSatInstance)
    (c.1, c.2.map clearUnusedGateArguments)

/-- Clearing the ignored arguments leaves every evaluated gate value unchanged. -/
theorem evalCircuit_clearUnused (xs : List Bool) (gs : List (ℕ × ℕ × ℕ)) :
    EvalCircuit xs (gs.map clearUnusedGateArguments) = EvalCircuit xs gs := by
  simp only [EvalCircuit, List.foldl_map, gateValue_clearUnused]

/-- Whether the circuit's last gate accepts this assignment. An empty circuit rejects. -/
def accepts (c : CircuitSatInstance) (x : Fin c.1 → Bool) : Bool :=
  (EvalCircuit (List.ofFn x) c.2).getLast? == some true

/-- The number of accepting assignments to *all* the input positions, including unused inputs. -/
def satisfyingAssignmentCount (c : CircuitSatInstance) : ℕ :=
  (Finset.univ.filter (fun x : Fin c.1 → Bool => accepts c x = true)).card

/-- A circuit instance is satisfiable exactly when its number of accepting assignments is
positive. -/
theorem satisfyingAssignmentCount_pos_iff (c : CircuitSatInstance) :
    0 < satisfyingAssignmentCount c ↔ CircuitSatFeasible c := by
  rw [satisfyingAssignmentCount, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn x, List.length_ofFn, ?_⟩
    simpa [accepts] using (Finset.mem_filter.mp hx).2
  · rintro ⟨xs, hlen, hxs⟩
    obtain ⟨n, gates⟩ := c
    change xs.length = n at hlen
    subst n
    let x : Fin xs.length → Bool := fun i => xs[i.val]
    have h : List.ofFn x = xs := List.ofFn_getElem
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [accepts, h] using hxs⟩⟩

/-- Semantic closure under projections: assign each old input a Boolean constant or a new input.
The witnessing circuit must have the new arity and be well formed. No size bound for this witness
is built into the closure property. -/
def ClosedUnderProjections (C : Set CircuitSatInstance) : Prop :=
  ∀ c ∈ C, WellFormed c → ∀ (m : ℕ) (p : Fin c.1 → Bool ⊕ Fin m),
    ∃ d ∈ C, ∃ hd : d.1 = m, WellFormed d ∧ ∀ x : Fin m → Bool,
      accepts d (fun i => x (i.cast hd)) = accepts c (fun i => (p i).elim id x)

/-- A circuit is in scope if it belongs to the class, is well formed, and has at most `s n`
listed gates, where `n` is its input arity. -/
def InScope (C : Set CircuitSatInstance) (s : ℕ → ℕ) (c : CircuitSatInstance) : Prop :=
  c ∈ C ∧ WellFormed c ∧ c.2.length ≤ s c.1

/-- A time bound of the form `2^n / n^ω(1)`: every polynomial power can be saved eventually.
Cross-multiplication avoids rounding, and `n + 1` avoids a special case at zero. -/
def SavesEveryPolynomial (time : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (n + 1) ^ k * time n ≤ 2 ^ n

/-- One deterministic machine outputs a valid value for every circuit in scope, with a uniform
non-trivial time bound as a function of the number of circuit inputs. There are no conditions on
malformed, out-of-class, or oversized instances. -/
def HasNontrivialAlgorithm {β : Type} [BitstringEncoding β]
    (C : Set CircuitSatInstance) (s : ℕ → ℕ) (valid : CircuitSatInstance → β → Prop) : Prop :=
  ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ time : ℕ → ℕ,
    SavesEveryPolynomial time ∧ ∀ c, InScope C s c → ∃ b, valid c b ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((circuitInputEncoding c).map M.inputAlphabet.invFun)
        (some ((BitstringEncoding.bitEncode b).map M.outputAlphabet.invFun)) (time c.1))

/-- Non-trivial circuit satisfiability: the output is true exactly for satisfiable circuits. -/
def IsNontrivialSAT (C : Set CircuitSatInstance) (s : ℕ → ℕ) : Prop :=
  HasNontrivialAlgorithm C s (fun c b : _ => b = true ↔ CircuitSatFeasible c)

/-- For Gap-UNSAT, reject an unsatisfiable circuit and accept one having at least half of its
input assignments satisfying. The inequality also gives the correct promise at arity zero. -/
def IsGapUNSATAnswer (c : CircuitSatInstance) (b : Bool) : Prop :=
  (satisfyingAssignmentCount c = 0 → b = false) ∧
    (2 ^ c.1 ≤ 2 * satisfyingAssignmentCount c → b = true)

/-- Non-trivial deterministic derandomization for the half-density Gap-UNSAT promise. The machine
is time-bounded on all in-scope circuits, with no constraint on its answer between the two cases. -/
def IsNontrivialGapUNSAT (C : Set CircuitSatInstance) (s : ℕ → ℕ) : Prop :=
  HasNontrivialAlgorithm C s IsGapUNSATAnswer

/-- A fraction `a/d` with `0 < d` and `a ≤ d` estimates the acceptance probability within
`1 / max 1 (number of gates)`. The inequality is the absolute-error test with denominators
cleared; the maximum makes the precision well defined even for an empty gate list. -/
def IsCAPPAnswer (c : CircuitSatInstance) (r : ℕ × ℕ) : Prop :=
  0 < r.2 ∧ r.1 ≤ r.2 ∧
    max 1 c.2.length * Nat.dist (r.1 * 2 ^ c.1) (satisfyingAssignmentCount c * r.2) ≤
      r.2 * 2 ^ c.1

/-- Non-trivial deterministic additive estimation of the acceptance probability (CAPP). -/
def IsNontrivialCAPP (C : Set CircuitSatInstance) (s : ℕ → ℕ) : Prop :=
  HasNontrivialAlgorithm C s IsCAPPAnswer

/-- An exact SAT answer satisfies the Gap-UNSAT promise. -/
theorem isGapUNSATAnswer_of_exact {c : CircuitSatInstance} {b : Bool}
    (h : b = true ↔ CircuitSatFeasible c) : IsGapUNSATAnswer c b := by
  constructor
  · intro hz
    cases b with
    | false => rfl
    | true =>
      have hp := (satisfyingAssignmentCount_pos_iff c).2 (h.1 rfl)
      exact (Nat.ne_of_gt hp hz).elim
  · intro hd
    apply h.2 ((satisfyingAssignmentCount_pos_iff c).1 ?_)
    by_contra! hn
    have hz : satisfyingAssignmentCount c = 0 := Nat.eq_zero_of_le_zero hn
    simp [hz] at hd

/-- The same machine and the same time bound for SAT solve the half-density promise. -/
theorem IsNontrivialSAT.isNontrivialGapUNSAT {C : Set CircuitSatInstance} {s : ℕ → ℕ}
    (h : IsNontrivialSAT C s) : IsNontrivialGapUNSAT C s := by
  obtain ⟨M, time, htime, run⟩ := h
  refine ⟨M, time, htime, fun c hc => ?_⟩
  obtain ⟨b, hb, hrun⟩ := run c hc
  exact ⟨b, isGapUNSATAnswer_of_exact hb, hrun⟩

end Cslib.Complexity.NontrivialCircuitAnalysis
