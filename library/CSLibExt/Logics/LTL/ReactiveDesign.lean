/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.GR1
public import CSLibExt.Logics.LTL.FragmentBuchi

/-!
# Reactive design specifications in LTL

`Cslib.LTL.reactiveDesignSpecification` builds an implication from environment assumptions
and system guarantees, each given by an initial condition, step constraints and recurrence tests.
For finitely many Boolean variables partitioned into inputs and outputs, the game translation
uses both initial conditions on the whole state, both step constraints and the GR(1) implication
between the recurrence conditions. Only infinite plays can win.
-/

@[expose] public section

namespace Cslib.LTL

universe u

/-- **Assume–guarantee specifications for reactive designs.** Let $V$ be a finite set of Boolean
variables. The environment controls the inputs $I \subseteq V$ and the system controls the
remaining variables. A state is the set of variables that are true. A specification is the LTL
implication from the environment condition to the system condition. Each condition conjoins a
propositional initial test, a finite conjunction of $\mathbf{G} B$ for step tests $B$, and a
finite conjunction of $\mathbf{G}\mathbf{F} J$ for propositional recurrence tests $J$. Empty
conjunctions mean truth. Initial and recurrence tests may use all of $V$. A step test is a
Boolean combination of current variables (left summand) and next variables $\mathbf{X}v$
(right summand). Both sides may inspect all current variables. Only inputs may occur under
next in the environment condition; the system condition may use any variable under next.
Finiteness of $V$ restricts the alphabet of the fragment; the translation itself does not
need to enumerate variables.

Source: [N. Piterman, A. Pnueli and Y. Sa'ar, *Synthesis of Reactive(1) Designs*
(VMCAI 2006, author copy, §2.1, PDF pp. 2–3 and §2.2, PDF p. 3)][piterman2006synthesis]
(not read; unverified). -/
def reactiveDesignSpecification {V : Type u} [_finite : Finite V] (inputs : Set V)
    (envInitial : PropFormula V) (envSteps : List (PropFormula (V ⊕ ↥inputs)))
    (envRecurrences : List (PropFormula V)) (sysInitial : PropFormula V)
    (sysSteps : List (PropFormula (V ⊕ V))) (sysRecurrences : List (PropFormula V)) : Formula V :=
  let side {N : Type u} (includeNext : N → V) (initial : PropFormula V)
      (steps : List (PropFormula (V ⊕ N))) (recurrences : List (PropFormula V)) : Formula V :=
    let rec step : PropFormula (V ⊕ N) → Formula V
      | .atom (.inl v) => .atom v
      | .atom (.inr n) => .next (.atom (includeNext n))
      | .top => .top
      | .not p => .not (step p)
      | .and p q => .and (step p) (step q)
    let safety := steps.foldr (fun b rest => Formula.and (step b).always rest) .top
    let justice := recurrences.foldr (fun j rest => Formula.and j.toLTL.eventually.always rest) .top
    .and initial.toLTL (.and safety justice)
  .imp (side Subtype.val envInitial envSteps envRecurrences)
    (side id sysInitial sysSteps sysRecurrences)

/-- **Game data for a reactive design.** For input and output sets $X,Y$ and natural numbers
$m,n$, take a game structure on $X \times Y$ whose input-only initial test is always true.
Only the whole-state test constrains the start. Equip the game with $m$ environment and $n$
system recurrence sets of states. Either family may be empty. -/
structure ReactiveDesignGame (X Y : Type u) (m n : ℕ) extends Games.GameStructure X Y where
  /-- The input-only initial constraint accepts every input. -/
  inputsFree : θe = Set.univ
  /-- The environment's $m$ recurrence sets. -/
  assumptions : Fin m → Set (X × Y)
  /-- The system's $n$ recurrence sets. -/
  guarantees : Fin n → Set (X × Y)

namespace ReactiveDesignGame

variable {X Y : Type u} {m n : ℕ} (G : ReactiveDesignGame X Y m n)

/-- **Maximal play of a reactive design game.** A sequence of input–output pairs is a play
exactly when it starts in the joint initial set and obeys these rules. At each step the next
input must be allowed at the current state, and the next output allowed there after that
input. With no final index all steps are required. With a final index $k \in \mathbb{N}$
only steps before $k$ are required, the state at $k$ must have no legal successor, and later
entries of the sequence are ignored. Indices start at zero.

Source: [N. Piterman, A. Pnueli and Y. Sa'ar, *Synthesis of Reactive(1) Designs*
(VMCAI 2006, author copy, §2.2, PDF pp. 3–4)][piterman2006synthesis] (not read; unverified). -/
def IsPlay (last : Option ℕ) (π : ℕ → X × Y) : Prop :=
  let step (s t : X × Y) := G.ρe s t.1 ∧ G.ρs s t.1 t.2
  π 0 ∈ G.θs ∧ match last with
    | none => ∀ i, step (π i) (π (i + 1))
    | some k => (∀ i < k, step (π i) (π (i + 1))) ∧ ∀ t, ¬ step (π k) t

/-- **System victory in a reactive design game.** A state sequence with an optional final
index is winning exactly when it is a play with no final index and, if it visits each
environment recurrence set infinitely often, it visits each system recurrence set infinitely
often. A condition over an empty family holds vacuously. No finite play wins.

Source: [N. Piterman, A. Pnueli and Y. Sa'ar, *Synthesis of Reactive(1) Designs*
(VMCAI 2006, author copy, §2.2, PDF pp. 3–4)][piterman2006synthesis] (not read; unverified). -/
def IsWinningPlay (last : Option ℕ) (π : ℕ → X × Y) : Prop :=
  G.IsPlay last π ∧ last = none ∧ Games.GR1Holds G.assumptions G.guarantees π

end ReactiveDesignGame

/-- **From a reactive design specification to game data.** Let $V$ be a finite set of Boolean
variables, with inputs $I \subseteq V$ and outputs $V \setminus I$. A state pairs the sets of
true inputs and true outputs. Given the two sides of an assume–guarantee specification, the
single initial test conjoins their propositional initial tests on the whole state. There is
no separate restriction on the initial input.

Each side conjoins its finite list of step tests. In each test the left summand reads the
current state and the right summand reads primed variables: just the proposed next inputs
for the environment, the proposed next inputs and outputs for the system. The two finite lists
of propositional recurrence tests give the state sets in the GR(1) objective: if every
environment test holds infinitely often then every system test must do so. Empty conjunctions
are true. Plays are maximal legal sequences from the joint initial set; the system wins just
the infinite plays satisfying the objective. Finiteness restricts the specification fragment;
the construction does not enumerate the variables.

Source: [N. Piterman, A. Pnueli and Y. Sa'ar, *Synthesis of Reactive(1) Designs*
(VMCAI 2006, author copy, §2.1, PDF p. 3 and §2.2, PDF pp. 3–4)][piterman2006synthesis]
(not read; unverified). -/
def reactiveDesignGame {V : Type u} [_finite : Finite V] (inputs : Set V)
    (envInitial : PropFormula V) (envSteps : List (PropFormula (V ⊕ ↥inputs)))
    (envRecurrences : List (PropFormula V)) (sysInitial : PropFormula V)
    (sysSteps : List (PropFormula (V ⊕ V))) (sysRecurrences : List (PropFormula V)) :
    ReactiveDesignGame (Set ↥inputs) (Set ↥(inputsᶜ : Set V))
      envRecurrences.length sysRecurrences.length :=
  let valuation (s : Set ↥inputs × Set ↥(inputsᶜ : Set V)) : Set V :=
    Subtype.val '' s.1 ∪ Subtype.val '' s.2
  let stepLetter {N : Type u} (now : Set V) (primed : Set N) : Set (V ⊕ N) :=
    {a | Sum.elim (· ∈ now) (· ∈ primed) a}
  { θe := Set.univ
    θs := {s | envInitial.eval (valuation s) ∧ sysInitial.eval (valuation s)}
    ρe := fun s x => ∀ b ∈ envSteps, b.eval (stepLetter (valuation s) x)
    ρs := fun s x y => ∀ b ∈ sysSteps, b.eval (stepLetter (valuation s) (valuation (x, y)))
    inputsFree := rfl
    assumptions := fun i => {s | (envRecurrences.get i).eval (valuation s)}
    guarantees := fun j => {s | (sysRecurrences.get j).eval (valuation s)} }

end Cslib.LTL
