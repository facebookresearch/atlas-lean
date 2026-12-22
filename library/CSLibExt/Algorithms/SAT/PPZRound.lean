/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.RandomlyPermute
public import CSLibExt.Logics.Propositional.CNF.Restriction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-!
# Forced values and one PPZ round

We use the variables occurring in a list-based CNF. The eager model shuffles
all distinct variables first. The lazy model processes each variable as soon as
its Fisher–Yates swap fixes it, with the same assignment for every draw history
and guess vector. An unforced step uses its own fair bit, independent of the order
and of the other bits. The final assignment is tested against the original formula.

Paturi, Pudlák and Zane, *Satisfiability Coding Lemma*, FOCS 1997, §4.1,
[Algorithm A](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/PaturiPudlakZane_1997_focs.pdf)
selects a uniformly random remaining variable at each step. The eager shuffle
models that order law, not lazy execution. Ignoring identical literal copies
for forcing and breaking ties toward `true` are conventions for the project's
list representation, not extra rules stated by Algorithm A.
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.PPZ

open Cslib.Algorithms.Lean.TimeM
open Cslib.Logic.LegacyPL

/-- A partial Boolean assignment maps an unset variable to `none` and an assigned
variable to `some b`, where `b` is its assigned bit. -/
abbrev PartialAssignment := Nat → Option Bool

/-- **Forced to a polarity.** The variable `x` must be unset, and some clause must
contain `(x, b)`, contain no `(x, !b)`, and have all its literals on other variables
falsified by the partial assignment. Falsification requires an assigned opposite bit,
not an unset variable. Identical occurrences of `(x, b)` are treated as one literal
for this test; a clause with both polarities of `x`, or an empty clause, cannot force `x`. -/
def ForcedTo (formula : CNF) (assignment : PartialAssignment) (x : Nat) (b : Bool) : Prop :=
  assignment x = none ∧ ∃ clause ∈ formula,
    (x, b) ∈ clause ∧ (x, !b) ∉ clause ∧
      ∀ l ∈ clause, l.1 = x ∨ assignment l.1 = some (!l.2)

instance (formula : CNF) (assignment : PartialAssignment) (x : Nat) (b : Bool) :
    Decidable (ForcedTo formula assignment x b) := by
  unfold ForcedTo
  infer_instance

/-- Return the forced value of `x` if there is one. If distinct clauses force both
polarities, choose `true`, regardless of their order. -/
def forcedValue (formula : CNF) (assignment : PartialAssignment) (x : Nat) : Option Bool :=
  if ForcedTo formula assignment x true then some true
  else if ForcedTo formula assignment x false then some false
  else none

/-- The canonical shuffle input lists exactly the variables occurring in the formula,
in increasing order, without duplicates. -/
def formulaVariables (formula : CNF) : Vector Nat formula.vars.card :=
  ⟨(formula.vars.sort (· ≤ ·)).toArray, by simp⟩

@[simp]
theorem mem_formulaVariables {formula : CNF} {x : Nat} :
    x ∈ (formulaVariables formula).toList ↔ x ∈ formula.vars := by
  simp [formulaVariables, Vector.toList]

theorem formulaVariables_nodup (formula : CNF) : (formulaVariables formula).toList.Nodup := by
  simp [formulaVariables, Vector.toList]

/-- Update a partial assignment for one PPZ variable and a supplied guess. Leave an
already assigned variable alone; otherwise prefer its forced value to the guess. -/
def roundStep (formula : CNF) (assignment : PartialAssignment) (entry : Nat × Bool) :
    PartialAssignment :=
  let (x, guess) := entry
  match assignment x with
  | some _ => assignment
  | none =>
    let b := (forcedValue formula assignment x).getD guess
    fun y => if y = x then some b else assignment y

/-- **One PPZ round in a supplied order.** Starting with all variables unset, process the
entries of `order` from left to right. At position `i`, set the variable to its forced
value if present and to `guesses i` otherwise. Repeated entries are skipped once set;
for a PPZ order, `order` is a permutation of `formulaVariables formula` and no entries
are repeated. The total assignment returns `false` outside the processed variables. -/
def roundWithOrder {n : Nat} (formula : CNF) (order : Vector Nat n) (guesses : Fin n → Bool) :
    Nat → Bool :=
  let assignment := (List.ofFn fun i : Fin n => (order[i], guesses i)).foldl
    (roundStep formula) (fun _ => none)
  fun x => (assignment x).getD false

/-- **One PPZ round with supplied draws and guesses.** Run Fisher–Yates on the distinct
formula variables with the supplied legal draw history, then run PPZ in that order.
Each position has a supplied bit that is used only if its variable is unforced. -/
def roundWithDraws (formula : CNF)
    (draws : (i : Fin formula.vars.card) → Fin (formula.vars.card - i.val))
    (guesses : Fin formula.vars.card → Bool) : Nat → Bool :=
  roundWithOrder formula (randomlyPermute (formulaVariables formula) draws).ret guesses

/-- The original CNF is satisfied by the round's total assignment. In particular the
empty formula succeeds, whereas a formula with an empty clause never succeeds. -/
def Succeeds (formula : CNF) (assignment : Nat → Bool) : Prop :=
  formula.Satisfies assignment

/-- **Output distribution of one PPZ round.** Shuffle the variables by the ideal
Fisher–Yates law. Independently draw a uniformly random Boolean vector (one bit per
position), and run the deterministic round with that order and those guesses.
The unused bits at forced positions have no effect. This is an eager distributional
model, not an implementation that interleaves the shuffle and assignment steps. -/
noncomputable def roundDistribution (formula : CNF) : PMF (Nat → Bool) :=
  (randomlyPermuteDistribution (formulaVariables formula)).bind fun order =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin formula.vars.card → Bool)).map
      (roundWithOrder formula order.ret)

/-- Equivalently, pick a uniformly random permutation of the distinct formula variables,
independently of the fair guess bits. This equality is about the round's assignment law,
not its implementation schedule. -/
theorem roundDistribution_eq_uniform (formula : CNF) :
    roundDistribution formula =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin formula.vars.card))).bind
        fun σ => (Cslib.Probability.PMF.uniformOfFintype (Fin formula.vars.card → Bool)).map
          (roundWithOrder formula (Vector.ofFn fun i => (formulaVariables formula)[σ i])) := by
  rw [roundDistribution, randomlyPermuteDistribution_eq_map_uniform, PMF.bind_map]
  rfl

instance instDecidableSucceeds (formula : CNF) (assignment : Nat → Bool) :
    Decidable (Succeeds formula assignment) := by
  unfold Succeeds CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  infer_instance

/-- Interleave Fisher–Yates swaps and PPZ steps with supplied legal draws and guess bits.
Return the total assignment (false outside the formula) and whether it satisfies the CNF. -/
def lazyRoundWithDraws (formula : CNF)
    (draws : (i : Fin formula.vars.card) → Fin (formula.vars.card - i.val))
    (guesses : Fin formula.vars.card → Bool) : (Nat → Bool) × Bool :=
  let assignment := randomlyPermuteFold (formulaVariables formula) draws
    (fun a i x => roundStep formula a (x, guesses i)) (fun _ => none)
  let v := fun x => (assignment x).getD false
  (v, decide (Succeeds formula v))

/-- For every draw history and guess vector the lazy round gives the eager assignment
paired with the truth value of satisfaction of the original CNF. -/
theorem lazyRoundWithDraws_eq (formula : CNF)
    (draws : (i : Fin formula.vars.card) → Fin (formula.vars.card - i.val))
    (guesses : Fin formula.vars.card → Bool) :
    lazyRoundWithDraws formula draws guesses =
      let v := roundWithDraws formula draws guesses
      (v, decide (Succeeds formula v)) := by
  simp only [lazyRoundWithDraws, randomlyPermuteFold_eq_foldl, roundWithDraws, roundWithOrder,
    List.ofFn_eq_map, List.foldl_map]
  rfl

/-- **Forced values and the PPZ round.** Starting with the distinct variables of a CNF in
increasing order and all unset, use a uniform legal Fisher–Yates draw history. Immediately
after each swap, assign the variable just fixed. A clause forces an unset variable to a bit
if it contains the corresponding literal, not its opposite, and all literals on other
variables are already false. Prefer true if both bits are forced; if neither is forced,
use the independent fair bit for this position. Return the assignment (false off the
formula) and a success bit which is true exactly when it satisfies the original CNF.
With no variables there are no swaps or guesses, but the satisfaction test still applies. -/
noncomputable def lazyRound (formula : CNF) : PMF ((Nat → Bool) × Bool) := by
  letI : Nonempty ((i : Fin formula.vars.card) → Fin (formula.vars.card - i.val)) :=
    ⟨fun _ => ⟨0, by omega⟩⟩
  exact (Cslib.Probability.PMF.uniformOfFintype
    ((i : Fin formula.vars.card) → Fin (formula.vars.card - i.val))).bind fun draws =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin formula.vars.card → Bool)).map
        (lazyRoundWithDraws formula draws)

/-- The joint law of the lazy PPZ assignment and success bit is the eager assignment law
with its satisfaction test attached. -/
theorem lazyRound_eq_map (formula : CNF) :
    lazyRound formula =
      (roundDistribution formula).map fun v => (v, decide (Succeeds formula v)) := by
  rw [roundDistribution, randomlyPermuteDistribution, PMF.bind_map, PMF.map_bind, lazyRound]
  congr 1
  funext draws
  rw [Function.comp_apply, PMF.map_comp]
  congr 1
  funext guesses
  exact lazyRoundWithDraws_eq formula draws guesses

end Cslib.Algorithms.SAT.PPZ
