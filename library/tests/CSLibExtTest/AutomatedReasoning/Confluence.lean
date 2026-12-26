/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.Confluence
import Mathlib.Order.WellFounded

/-!
# Tests for the confluence notions of a relation

`CSLibExtTest.AutomatedReasoning.Confluence.down` reduces a natural number to any smaller one;
it is convergent. `CSLibExtTest.AutomatedReasoning.Confluence.fork` reduces `0 : Fin 3` to `1`
and to `2`, which are distinct normal forms; it is neither locally confluent nor Church–Rosser.
`CSLibExtTest.AutomatedReasoning.Confluence.stay` relates every natural number to itself; it is
confluent but not terminating, hence not convergent.
The examples apply `Cslib.AutomatedReasoning.confluence_characterizations` to each of its five
clauses.

## References

* [U. Waldmann, *Automated Reasoning I* (§4.3, p. 110)][waldmann2019ar1]
-/

namespace CSLibExtTest.AutomatedReasoning.Confluence

open Relation Cslib.AutomatedReasoning

private abbrev down (a b : ℕ) : Prop := b < a

private abbrev fork (a b : Fin 3) : Prop := a = 0 ∧ b ≠ 0

private abbrev stay (a b : ℕ) : Prop := a = b

example : Join (ReflTransGen down) 3 5 ∧ Convergent down := by
  obtain ⟨hjoin, _, hconf, _, hconv⟩ := confluence_characterizations ℕ down
  have hzero (b : ℕ) : ReflTransGen down b 0 := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact .refl
    · exact .single hb
  refine ⟨(hjoin 3 5).mpr ⟨0, hzero 3, hzero 5⟩, hconv.mpr ⟨?_, ?_⟩⟩
  · exact hconf.mpr fun _ b c _ _ => (hjoin b c).mpr ⟨0, hzero b, hzero c⟩
  · rintro ⟨f, hf⟩
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) f
    exact hn (hf n)

example : ¬ LocallyConfluent fork ∧ ¬ ChurchRosser fork := by
  obtain ⟨hjoin, hcr, _, hloc, _⟩ := confluence_characterizations (Fin 3) fork
  have hnot : ¬ Join (ReflTransGen fork) 1 2 := by
    intro h
    obtain ⟨d, h1, h2⟩ := (hjoin 1 2).mp h
    have e1 : (1 : Fin 3) = d := Normal.reflTransGen_eq (by simp [fork]) h1
    have e2 : (2 : Fin 3) = d := Normal.reflTransGen_eq (by simp [fork]) h2
    exact absurd (e1.trans e2.symm) (by decide)
  refine ⟨fun h => hnot (hloc.mp h 0 1 2 ⟨rfl, by decide⟩ ⟨rfl, by decide⟩),
    fun h => hnot (hcr.mp h 1 2 ?_)⟩
  have h10 : SymmGen fork 1 0 := Or.inr ⟨rfl, by decide⟩
  have h02 : SymmGen fork 0 2 := Or.inl ⟨rfl, by decide⟩
  exact (ReflTransGen.single h10).tail h02

example : Confluent stay ∧ ¬ Convergent stay := by
  obtain ⟨hjoin, _, hconf, _, hconv⟩ := confluence_characterizations ℕ stay
  have hc : Confluent stay := hconf.mpr fun a b c hab hac => by
    rw [reflTransGen_eq_self] at hab hac
    subst hab hac
    exact (hjoin a a).mpr ⟨a, .refl, .refl⟩
  exact ⟨hc, fun h => (hconv.mp h).2 ⟨fun _ => 0, fun _ => rfl⟩⟩

end CSLibExtTest.AutomatedReasoning.Confluence
