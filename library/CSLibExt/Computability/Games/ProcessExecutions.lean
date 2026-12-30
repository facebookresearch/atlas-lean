/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Set.Prod

/-!
# Process executions over data words

The action tag identifies the player. Both players use the same process identities, so
positions carrying the same mixed process have equal data even across a change of player.
-/

@[expose] public section

namespace Cslib.Games.ParameterizedSynthesis

/-- A population consists of three pairwise disjoint finite sets of process identities.

Source: ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
(`915ba62653a1`, Executions) (not read; unverified).

Source: [B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
fragments of first-order logic over data words* (§§2–3)][berard2020parameterized]
(not read; unverified). -/
structure Population (ι : Type*) where
  /-- Processes controlled by System alone. -/
  system : Finset ι
  /-- Processes controlled by Environment alone. -/
  environment : Finset ι
  /-- Processes controlled by both players. -/
  mixed : Finset ι
  /-- The two exclusive sets are disjoint. -/
  system_environment : Disjoint system environment
  /-- No System-only process is mixed. -/
  system_mixed : Disjoint system mixed
  /-- No Environment-only process is mixed. -/
  environment_mixed : Disjoint environment mixed

namespace Population

variable {ι : Type*} (P : Population ι) (S E : Type*)

/-- System events over the finite alphabet `S ⊕ E` pair a System action with a System-only
or mixed process. Finiteness restricts the alphabet of the game, though the product
formula itself does not require it.

Source: ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
(`915ba62653a1`, Executions) (not read; unverified).

Source: [B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
fragments of first-order logic over data words* (§§2–3)][berard2020parameterized]
(not read; unverified). -/
def systemEvents [_s : Finite S] [_e : Finite E] : Set ((S ⊕ E) × ι) :=
  Set.range Sum.inl ×ˢ ((P.system : Set ι) ∪ P.mixed)

/-- Environment events over the finite alphabet `S ⊕ E` pair an Environment action with an
Environment-only or mixed process. Finiteness restricts the alphabet of the game, though
the product formula itself does not require it.

Source: ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
(`915ba62653a1`, Executions) (not read; unverified).

Source: [B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
fragments of first-order logic over data words* (§§2–3)][berard2020parameterized]
(not read; unverified). -/
def environmentEvents [_s : Finite S] [_e : Finite E] : Set ((S ⊕ E) × ι) :=
  Set.range Sum.inr ×ˢ ((P.environment : Set ι) ∪ P.mixed)

variable [Finite S] [Finite E]

/-- An event is an action and a process identity allowed by one of the two event sets.

Source: ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
(`915ba62653a1`, Executions) (not read; unverified).

Source: [B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
fragments of first-order logic over data words* (§§2–3)][berard2020parameterized]
(not read; unverified). -/
abbrev Event := ↥(P.systemEvents S E ∪ P.environmentEvents S E)

/-- An execution is a finite word or an infinite sequence of permitted events over `S ⊕ E`.
In either case the second coordinate of each pair is the process identity.

Source: ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
(`915ba62653a1`, Executions) (not read; unverified).

Source: [B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, *Parameterized synthesis for
fragments of first-order logic over data words* (§§2–3)][berard2020parameterized]
(not read; unverified). -/
abbrev Execution := List (P.Event S E) ⊕ ωSequence (P.Event S E)

/-- Finite executions correspond to the register data words whose action and process
identity at every position form a permitted event. -/
def finiteExecutionEquiv :
    List (P.Event S E) ≃ {w : Automata.Register.DataWord (S ⊕ E) ι //
      ∀ a ∈ w.toList, a ∈ P.systemEvents S E ∪ P.environmentEvents S E} where
  toFun l := ⟨⟨l.unattach⟩, fun _ h => (List.mem_unattach.mp h).choose⟩
  invFun w := w.val.toList.attachWith _ w.property
  left_inv _ := List.map_injective_iff.mpr Subtype.val_injective
    (List.attachWith_map_subtype_val _)
  right_inv _ := Subtype.ext (Automata.Register.DataWord.ext (List.attachWith_map_subtype_val _))

variable {S E}

/-- Given an action of each player, both can use the same process identity precisely
when it belongs to the mixed set. -/
theorem shared_iff_mem_mixed (s : S) (e : E) (p : ι) :
    (Sum.inl s, p) ∈ P.systemEvents S E ∧ (Sum.inr e, p) ∈ P.environmentEvents S E ↔
      p ∈ P.mixed := by
  constructor
  · rintro ⟨⟨_, hs | hm⟩, ⟨_, he | hm'⟩⟩
    · exact (Finset.disjoint_left.mp P.system_environment hs he).elim
    · exact hm'
    · exact hm
    · exact hm
  · exact fun h => ⟨⟨⟨s, rfl⟩, Or.inr h⟩, ⟨⟨e, rfl⟩, Or.inr h⟩⟩

end Population

end Cslib.Games.ParameterizedSynthesis
