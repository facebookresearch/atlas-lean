/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.Universal.Code
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.List.Basic

/-!
# State-symbol complexity and strong, semi-weak and weak universality

The state-symbol class `TM(m, n)` holds the deterministic single-tape, single-head Turing
machines with `m` control states and `n` tape symbols, one of them blank. A machine of the class
is `Machine m n`: states are `Fin m`, symbols are `Fin n`, and the partial transition function
sends a state and a scanned symbol either to nothing, which halts the machine, or to a new state,
a symbol to write and a direction to move in one step. Inhabiting `Fin m` with the initial state
and `Fin n` with the blank forces `m ≥ 1` and `n ≥ 1`.

A configuration carries the state, the head position and a bi-infinite tape, `Config m n`.
`Machine.step` writes and moves in a single step, `Machine.run` iterates it and
`Machine.HaltsAt` says that a run reaches a configuration with no successor.

`tapeOf b u l r v` is the tape `u^ω l r v^ω`: the written part split at the head, `r` from
position `0` and `l` ending at position `-1`, the background `v` repeated to the right and the
background `u` to the left, the symbol `b` standing in where a background is empty. The head
starts at cell `0`, the first letter of `r` when nonempty. An encoding can thus place content
on either side of the head, as the sources’ machines do.

Universality is stratified by what the backgrounds may be. `SimulatesAll` says that one
encoding, one decoding, one pair of backgrounds and one halting convention serve every machine
and input: the machine reaches a halting configuration exactly when the simulated one does, and
the content of that configuration decodes to the simulated output. `IsLocalConvention` is the
halting convention the weaker classes allow, a fixed pattern of the state and a window of fixed
radius around the head; its domain is finite, so it is decidable, and the explicit halting
transition is of this form with radius `0` (`isLocalConvention_step_eq_none`). `DecodesContent`
reads the content of a halting configuration — the initial written interval and all cells whose
final symbol differs from their initial symbol — from any window around the head that covers it,
every such window being required to decode alike, so that the output cannot depend on which covering
window was chosen.

- `IsStronglyUniversal`: both backgrounds are blank, so the tape is finitely initialized.
- `IsSemiWeaklyUniversal`: one background is a fixed nonempty word and the other is blank.
- `IsWeaklyUniversal`: both backgrounds are fixed nonempty words.

Two renderings are worth naming, neither of them stated by the sources. The halting convention
of the weaker classes is local rather than arbitrary. An arbitrary predicate on configurations
could encode the halting predicate, but this alone would not solve the output requirement.
The output is read from the content of the halting
configuration relative to the tape the run started on. On either background this content consists
of the initial written interval and all cells whose final symbol differs from their initial symbol.
A periodic background need not have finite nonblank support (the permitted nonempty word `[blank]`
does), and reading only some window of it would leave the output clause empty, since a decoding map
could answer from the window's length alone.

## References

* C. E. Shannon, "A universal Turing machine with two internal states", in *Automata Studies*,
  Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 157–165, Section 1:
  <https://doi.org/10.1515/9781400882618-007>
* Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240,
  1996, Section 1 (the class TM(m, n)) and Section 2, Definition 1 (p. 217, universality):
  <https://doi.org/10.1016/S0304-3975(96)00077-1>
* D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
  *Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1:
  <https://doi.org/10.1016/j.tcs.2008.09.051>
-/

@[expose] public section

namespace Cslib.Turing.Universal.StateSymbol

open Cslib.Turing.Universal

/-- **A machine of the state-symbol class `TM(m, n)`.** A deterministic single-tape, single-head
Turing machine with `m` internal states, `n` tape symbols, a distinguished blank symbol and a
partial transition function: at a state and a scanned symbol it either halts, or enters a state,
writes a symbol and moves one cell left or right. Since the initial state inhabits `Fin m` and
the blank inhabits `Fin n`, a machine of this class exists only for `m ≥ 1` and `n ≥ 1`.

Source: Y. Rogozhin, "Small universal Turing machines", *Theoretical Computer Science*
168(2):215–240, 1996, Section 1, and D. Woods and T. Neary, "The complexity of small universal
Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, Section 1. -/
structure Machine (m n : ℕ) where
  /-- The blank symbol. -/
  blank : Fin n
  /-- The initial state. -/
  start : Fin m
  /-- The transition function; `none` halts the machine. -/
  trans : Fin m → Fin n → Option (Fin m × Fin n × Turing.Dir)

/-- **A configuration of a machine of `TM(m, n)`.** The current state, the head position on the
bi-infinite tape, indexed by the integers, and the symbol in each cell. -/
structure Config (m n : ℕ) where
  /-- The current state. -/
  state : Fin m
  /-- The position of the head. -/
  head : ℤ
  /-- The symbol in each cell. -/
  tape : ℤ → Fin n

namespace Machine

variable {m n : ℕ}

/-- **One step.** At the scanned symbol the machine either halts, which is `none`, or enters the
new state, writes the new symbol in the scanned cell and moves one cell in the given
direction. -/
def step (U : Machine m n) (C : Config m n) : Option (Config m n) :=
  (U.trans C.state (C.tape C.head)).map fun qad =>
    { state := qad.1
      head := C.head + (match qad.2.2 with | Turing.Dir.left => -1 | Turing.Dir.right => 1)
      tape := Function.update C.tape C.head qad.2.1 }

/-- **The configuration after `k` steps**, or `none` once the machine has halted. -/
def run (U : Machine m n) (C : Config m n) : ℕ → Option (Config m n)
  | 0 => some C
  | k + 1 => (U.run C k).bind U.step

/-- **A halting run.** Started at `C`, the machine reaches `D` in some number of steps and has no
successor there, which is the explicit halting transition of the strong convention. -/
def HaltsAt (U : Machine m n) (C D : Config m n) : Prop :=
  (∃ k, U.run C k = some D) ∧ U.step D = none

/-- **The machine halts** when started at `C`. -/
def Halts (U : Machine m n) (C : Config m n) : Prop := ∃ D, U.HaltsAt C D

/-- **The window of the tape around the head**, the cells from `head - ℓ` to `head + ℓ`. It
reads both sides, since a halting configuration may carry content to the left of the head. -/
def readWindow (D : Config m n) (ℓ : ℕ) : List (Fin n) :=
  (List.range (2 * ℓ + 1)).map fun i => D.tape (D.head - ℓ + i)

end Machine

/-- **The tape `u^ω l r v^ω`.** The written part is split at the head: `r` occupies the cells
`0, …, |r| - 1` and `l` the cells `-|l|, …, -1`, its last letter in cell `-1`. The background `v`
repeats to the right of `r` and the background `u` to the left of `l`. The symbol `b` stands in
wherever a background is empty, so that `tapeOf b [] l r []` is the finitely initialized tape
`b^ω l r b^ω`. Splitting the written part this way lets an encoding place content on either side
of the head, as the sources' machines do. -/
def tapeOf {n : ℕ} (b : Fin n) (u l r v : List (Fin n)) : ℤ → Fin n := fun i =>
  if i < -(l.length : ℤ) then
    u.getD (u.length - 1 - ((-i - l.length - 1).toNat % u.length)) b
  else if i < 0 then l.getD (l.length - (-i).toNat) b
  else if i < r.length then r.getD i.toNat b
  else v.getD ((i - r.length).toNat % v.length) b

/-- **The initial configuration** of `U` on the tape `u^ω l r v^ω`, with the head at cell `0`
(the first letter of `r` when nonempty) and the machine in its initial state. -/
def initialConfig {m n : ℕ} (U : Machine m n) (u l r v : List (Fin n)) : Config m n :=
  { state := U.start, head := 0, tape := tapeOf U.blank u l r v }

/-- **A local halting convention.** The convention looks only at the state and at a window of
fixed radius `r` around the head: it holds exactly at the pairs of a state and a window that
belong to a fixed set `P`. Its domain is finite, so every such `P` is decidable. This is the
reading adopted here of the page's fixed computable halting convention, not a form the sources
state: a pattern they would allow could sit away from the head. The explicit halting transition
is of this form, with radius `0`. -/
def IsLocalConvention {m n : ℕ} (stop : Config m n → Prop) : Prop :=
  ∃ (r : ℕ) (P : Set (Fin m × (Fin (2 * r + 1) → Fin n))),
    ∀ D : Config m n,
      stop D ↔ (D.state, fun i : Fin (2 * r + 1) => D.tape (D.head + (i : ℕ) - (r : ℤ))) ∈ P

/-- **The content cells of a halting configuration.** The cells of the written part, `-|l|` to
`|r| - 1`, together with every cell whose symbol in `D` differs from its symbol in the tape `init`.
After a run of finitely many steps from the tape `init` only finitely many cells differ, so this
set is finite. -/
def ContentCells {m n : ℕ} (l r : List (Fin n)) (init : ℤ → Fin n) (D : Config m n) : Set ℤ :=
  {i | -(l.length : ℤ) ≤ i ∧ i < r.length} ∪ {i | D.tape i ≠ init i}

/-- **Decoding the content of a halting configuration.** Some window around the head contains
every content cell, and every window that does decodes to `out`.

The decoder cannot select a favorable window length: it must return the same value for
every covering window, including the smallest one. It may use the length as a bound on
computation if the answer is correct for every such window. On either background the content cells
are the initial written interval and all cells whose final symbol differs from their initial symbol;
a cell outside that interval that the machine changed and then restored is not one of them. -/
def DecodesContent {m n : ℕ} (l r : List (Fin n)) (init : ℤ → Fin n)
    (d : List (Fin n) → List ℕ) (D : Config m n) (out : List ℕ) : Prop :=
  (∃ ℓ : ℕ, ContentCells l r init D ⊆ Set.Icc (D.head - ℓ) (D.head + ℓ)) ∧
    ∀ ℓ : ℕ, ContentCells l r init D ⊆ Set.Icc (D.head - ℓ) (D.head + ℓ) →
      d (Machine.readWindow D ℓ) = out

/-- **Simulation of every machine and input under fixed backgrounds and a fixed halting
convention.** One encoding `e`, which gives the cells left of the head and the cells from the
head on, one decoding `d`, one pair of backgrounds `u`, `v` and one halting predicate `stop`, all
independent of the simulated machine and input, such that for every code `c` and input `x`:
started on `u^ω l r v^ω` with the head at cell `0` (the first letter of `r` when nonempty),
where `(l, r) = e (c, x)`, the machine `U` reaches a configuration satisfying `stop` exactly
when the machine of `c` halts on
`x`, and every such configuration decodes to the output of `c` on `x`.

The simulated machines are the codes of `Cslib.Turing.Universal.Code`, whose `evalSteps c x T` is
the output of the machine of `c` on `x` after at most `T` steps, and `none` when it has not
halted by then. -/
def SimulatesAll {m n : ℕ} (U : Machine m n) (stop : Config m n → Prop)
    (e : Code × List Bool → List (Fin n) × List (Fin n)) (d : List (Fin n) → List ℕ)
    (u v : List (Fin n)) : Prop :=
  ∀ (c : Code) (x : List Bool),
    ((∃ k D, U.run (initialConfig U u (e (c, x)).1 (e (c, x)).2 v) k = some D ∧ stop D)
        ↔ ∃ T, (Code.evalSteps c x T).isSome) ∧
      ∀ k D, U.run (initialConfig U u (e (c, x)).1 (e (c, x)).2 v) k = some D → stop D →
        ∀ T out, Code.evalSteps c x T = some out →
          DecodesContent (e (c, x)).1 (e (c, x)).2
            (tapeOf U.blank u (e (c, x)).1 (e (c, x)).2 v) d D out

/-- **Reaching a configuration with no successor is halting.** From a configuration `C`,
reaching a configuration with no successor is exactly `Machine.Halts C`. -/
theorem halts_iff_exists_run {m n : ℕ} (U : Machine m n) (C : Config m n) :
    (∃ k D, U.run C k = some D ∧ U.step D = none) ↔ U.Halts C := by
  constructor
  · rintro ⟨k, D, hk, hD⟩
    exact ⟨D, ⟨k, hk⟩, hD⟩
  · rintro ⟨D, ⟨k, hk⟩, hD⟩
    exact ⟨k, D, hk, hD⟩

/-- **The explicit halting transition is a local convention**, of radius `0`: it depends only on
the state and the scanned symbol. -/
theorem isLocalConvention_step_eq_none {m n : ℕ} (U : Machine m n) :
    IsLocalConvention fun D => U.step D = none := by
  classical
  refine ⟨0, {p | U.trans p.1 (p.2 ⟨0, by omega⟩) = none}, fun D => ?_⟩
  have h : D.head + ((⟨0, by omega⟩ : Fin (2 * 0 + 1)) : ℕ) - ((0 : ℕ) : ℤ) = D.head := by
    simp
  simp only [Machine.step, Set.mem_ofPred_eq, Option.map_eq_none_iff, h]

/-- **Strong, or standard, universality.** A machine of `TM(m, n)` is strongly universal if one
computable encoding and one computable decoding serve every machine and input on the finitely
initialized blank-background tape `b^ω l r b^ω`, the head at cell `0` (the first letter of `r`
when nonempty), halting by an explicit halting transition exactly when the simulated machine
halts, and the content of the
halting configuration decoding to its output, as `SimulatesAll` says.

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1, and Y. Rogozhin,
"Small universal Turing machines", *Theoretical Computer Science* 168(2):215–240, 1996,
Section 2, Definition 1 (p. 217). -/
def IsStronglyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n) × List (Fin n)) (d : List (Fin n) → List ℕ),
    Computable e ∧ Computable d ∧ SimulatesAll U (fun D => U.step D = none) e d [] []

/-- **Semi-weak universality.** One infinite side of the initial tape carries a fixed nonempty
word repeated and the other is blank: the machine simulates every machine and input on
`u^ω l r b^ω`, or symmetrically on `b^ω l r v^ω`, with the word independent of the simulated
machine and input. Termination is signalled by a local halting convention, which covers the
explicit halting transition as its radius-zero case, and the output is read from the content of
the halting configuration as `SimulatesAll` says.

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1. -/
def IsSemiWeaklyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n) × List (Fin n)) (d : List (Fin n) → List ℕ)
    (w : List (Fin n)) (stop : Config m n → Prop),
    Computable e ∧ Computable d ∧ w ≠ [] ∧ IsLocalConvention stop ∧
      (SimulatesAll U stop e d w [] ∨ SimulatesAll U stop e d [] w)

/-- **Weak universality.** Both infinite ends of the initial tape are periodic: the machine
simulates every machine and input on `u^ω l r v^ω` for fixed nonempty words `u` and `v`
independent of the simulated machine and input. Termination is signalled by a local halting
convention and the output is read from the content of the halting configuration, as
`SimulatesAll` says. The smallest weak machines need not stop explicitly (Woods and Neary,
Section 3.1, p. 446).

Source: D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey",
*Theoretical Computer Science* 410(4–5):443–450, 2009, Sections 1 and 3.1. -/
def IsWeaklyUniversal {m n : ℕ} (U : Machine m n) : Prop :=
  ∃ (e : Code × List Bool → List (Fin n) × List (Fin n)) (d : List (Fin n) → List ℕ)
    (u v : List (Fin n)) (stop : Config m n → Prop),
    Computable e ∧ Computable d ∧ u ≠ [] ∧ v ≠ [] ∧ IsLocalConvention stop ∧
      SimulatesAll U stop e d u v

end Cslib.Turing.Universal.StateSymbol
