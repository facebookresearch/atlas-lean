/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.RabinStreett
public import CSLibExt.Computability.Languages.BuchiDeterminism
public import CSLibExt.Logics.LTL.OmegaWord
public import Cslib.Computability.Automata.DA.ToNA

/-!
# Deterministic Rabin automata

We use the pair order of probabilistic model checking: the first component must be left
behind, the second must recur. `DA.Rabin.toNARabin` exchanges the components to use
`NA.Rabin` for acceptance. The run itself is `DA.run`, starting before the first letter.

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification Techniques
  for Probabilistic Systems* (§7.2, Definition 21 and Example 15)][forejt2011automated].
-/

@[expose] public section

namespace Cslib

open Automata Automata.ωAcceptor Filter

namespace Automata.DA

/-- **Deterministic Rabin automaton.** Over a finite alphabet, the machine has a finite
state space, one initial state and a total function giving the next state for each state
and letter. Its acceptance condition is a set of pairs $(L,K)$ of state sets, necessarily
finite and possibly empty. A pair requires finitely many visits to $L$ and infinitely many
visits to $K$ along the unique run; one such pair suffices.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, Definition 21)][forejt2011automated]. -/
structure Rabin (State Symbol : Type*) [Finite State] [Finite Symbol] extends DA State Symbol where
  /-- The pairs in finite-visit, infinite-visit order. -/
  accept : Set (Set State × Set State)

namespace Rabin

variable {State Symbol : Type*} [Finite State] [Finite Symbol]

/-- View the machine as a Rabin automaton with singleton initial and successor sets.
Each pair $(L,K)$ becomes $(E,F)=(K,L)$ in the convention of `NA.Rabin`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, Definition 21)][forejt2011automated]. -/
def toNARabin (a : Rabin State Symbol) : NA.Rabin State Symbol where
  toNA := a.toNA
  accept := Prod.swap '' a.accept

/-- Acceptance is that of the underlying Rabin automaton with the pair order exchanged. -/
instance instOmegaAcceptor : ωAcceptor (Rabin State Symbol) Symbol where
  Accepts a := Accepts a.toNARabin

/-- Every infinite input has exactly one run, beginning at the initial state and following
one transition per letter.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, after Definition 21)][forejt2011automated]. -/
theorem existsUnique_run (a : Rabin State Symbol) (w : ωSequence Symbol) :
    ∃! s, a.toNARabin.Run w s :=
  ⟨a.run w, toNA_run.mpr rfl, fun _ hs => (toNA_run.mp hs).symm⟩

/-- An infinite word belongs to the language exactly when some pair $(L,K)$ has the
following property: from some position on the run avoids $L$, and it visits $K$ at
arbitrarily late positions.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, after Definition 21)][forejt2011automated]. -/
theorem mem_language_iff {a : Rabin State Symbol} {w : ωSequence Symbol} :
    w ∈ language a ↔ ∃ p ∈ a.accept,
      (∀ᶠ n in atTop, a.run w n ∉ p.1) ∧ (∃ᶠ n in atTop, a.run w n ∈ p.2) := by
  change w ∈ language a.toNARabin ↔ _
  simp only [NA.Rabin.mem_language_iff, toNARabin, toNA_run, exists_eq_left', Set.exists_mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

end Rabin
end Automata.DA

namespace LTL

/-- With letters as atoms and equality as the valuation, $\mathbf{F}\mathbf{G}\,0$ over
$\{0,1\}$ has a two-state deterministic Rabin automaton but no deterministic Büchi
automaton. The exclusion for arbitrary Büchi state spaces, including infinite ones, is
derived here using `ωLanguage.Example.not_exists_da_buchi_eventuallyZero`.

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated Verification
Techniques for Probabilistic Systems* (§7.2, discussion after Definition 21 and
Example 15)][forejt2011automated], for the finite-state separation and two-state
Rabin example. -/
theorem eventually_always_zero_rabin_not_buchi :
    let L := Word.language Eq (.eventually (.always (.atom (0 : Fin 2))))
    (∃ a : DA.Rabin (Fin 2) (Fin 2), language a = L) ∧
      ¬ ∃ (S : Type) (b : DA.Buchi S (Fin 2)), language b = L := by
  have h : Word.language Eq (.eventually (.always (.atom (0 : Fin 2)))) =
      ωLanguage.Example.eventuallyZero := by
    apply ωLanguage.mem_ext
    intro w
    rw [Word.mem_language, Word.Satisfies.eventually_always_iff]
    simp only [Word.satisfiesAt_atom]
    rfl
  dsimp only
  rw [h]
  -- After the first step the state is the last letter, so visits lag letters by one.
  let a : DA.Rabin (Fin 2) (Fin 2) := {
    start := 1
    tr _ x := x
    accept := {({0}ᶜ, {0})} }
  refine ⟨⟨a, ?_⟩, ωLanguage.Example.not_exists_da_buchi_eventuallyZero⟩
  apply ωLanguage.mem_ext
  intro w
  have shift : (∀ᶠ n in atTop, a.run w n = 0) ↔ w ∈ ωLanguage.Example.eventuallyZero := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    rfl
  rw [DA.Rabin.mem_language_iff]
  simp only [a, Set.mem_singleton_iff, exists_eq_left, Set.mem_compl_iff, not_not]
  exact ⟨fun h => shift.mp h.1, fun h => ⟨shift.mpr h, (shift.mpr h).frequently⟩⟩

end LTL
end Cslib
