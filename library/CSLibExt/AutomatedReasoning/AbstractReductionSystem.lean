/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Abstract reduction systems

For a nonempty carrier and a binary relation,
`MathlibExt.Logic.AbstractReductionSystemWanted.abstract_reduction_system_characterizations`
characterizes exact-step reductions, relation closures, reducibility, normal forms,
termination and normalization using the existing relation definitions.

## Main results

* `MathlibExt.Logic.AbstractReductionSystemWanted.abstract_reduction_system_characterizations`

## References

* U. Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 1.2, p. 3,
  https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

@[expose] public section

namespace MathlibExt.Logic.AbstractReductionSystemWanted

universe u

open Relation

/-- An abstract reduction system consists of a nonempty carrier `A` and a binary relation `r`.
Its exact-step relations start with equality and compose with `r`; their positive and
nonnegative unions are the transitive and reflexive transitive closures. Reversing `r` gives
its inverse, adjoining the inverse gives its symmetric closure, and closing this under
reflexivity and transitivity gives the least equivalence relation containing `r`.
Reducibility means having a successor; a normal form is a reachable element with no successor.
Termination excludes infinite forward reduction chains, and normalization means that every
element has a normal form. `Terminating r` uses well-foundedness of the inverse relation.

Source: U. Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 1.2, p. 3,
https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf. -/
public theorem abstract_reduction_system_characterizations
    (A : Type u) [Nonempty A] (r : A → A → Prop) :
    (∀ a b : A, RelatesInSteps r a b 0 ↔ a = b) ∧
    (∀ (n : ℕ) (a b : A),
      RelatesInSteps r a b (n + 1) ↔
        Comp r (fun x y => RelatesInSteps r x y n) a b) ∧
    (∀ a b : A, TransGen r a b ↔ ∃ n : ℕ, 0 < n ∧ RelatesInSteps r a b n) ∧
    (∀ a b : A, ReflTransGen r a b ↔ TransGen r a b ∨ a = b) ∧
    (∀ a b : A, Function.swap r a b ↔ r b a) ∧
    (∀ a b : A, SymmGen r a b ↔ r a b ∨ Function.swap r a b) ∧
    (∀ a b : A, EqvGen r a b ↔ ReflTransGen (SymmGen r) a b) ∧
    (Equivalence (EqvGen r) ∧
      ∀ s : A → A → Prop, Equivalence s →
        (∀ a b : A, r a b → s a b) → ∀ a b : A, EqvGen r a b → s a b) ∧
    (∀ b : A, Reducible r b ↔ ∃ c : A, r b c) ∧
    (∀ b : A, Normal r b ↔ ¬ Reducible r b) ∧
    (∀ b c : A, (ReflTransGen r b c ∧ Normal r c) ↔
      (∃ n : ℕ, RelatesInSteps r b c n) ∧ ∀ d : A, ¬ r c d) ∧
    (Terminating r ↔ ¬ ∃ f : ℕ → A, ∀ n : ℕ, r (f n) (f (n + 1))) ∧
    (Normalizing r ↔ ∀ b : A, ∃ c : A, ReflTransGen r b c ∧ Normal r c)
    := by
  refine ⟨fun _ _ => RelatesInSteps.zero_iff, fun _ _ _ => RelatesInSteps.succ'_iff,
    ?_, ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_,
    ⟨EqvGen.is_equivalence r, ?_⟩, fun _ => Iff.rfl, fun _ => Iff.rfl,
    ?_, ?_, Iff.rfl⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨c, hac, hcb⟩ := TransGen.tail'_iff.mp h
      obtain ⟨n, hn⟩ := hac.relatesInSteps
      exact ⟨n + 1, Nat.zero_lt_succ n, .tail a c b n hn hcb⟩
    · rintro ⟨n, hn, h⟩
      cases n with
      | zero => exact (Nat.lt_irrefl 0 hn).elim
      | succ n =>
        obtain ⟨c, hac, hcb⟩ := h.succ
        exact TransGen.tail' hac.reflTransGen hcb
  · intro a b
    simpa only [or_comm, eq_comm] using
      (reflTransGen_iff_eq_or_transGen (r := r) (a := a) (b := b))
  · intro a b
    rw [EqvGen.reflTransGen_symmGen]
  · intro s hs hrs
    let := hs.isEquiv
    exact EqvGen.eqvGen_le hrs
  · intro b c
    constructor
    · rintro ⟨hbc, hc⟩
      exact ⟨hbc.relatesInSteps, fun d hd => hc ⟨d, hd⟩⟩
    · rintro ⟨⟨n, hn⟩, hc⟩
      exact ⟨hn.reflTransGen, fun ⟨d, hd⟩ => hc d hd⟩
  · constructor
    · intro h ⟨f, hf⟩
      exact (wellFounded_iff_isEmpty_descending_chain.mp h).false ⟨f, hf⟩
    · intro h
      apply wellFounded_iff_isEmpty_descending_chain.mpr
      exact ⟨fun ⟨f, hf⟩ => h ⟨f, hf⟩⟩

end MathlibExt.Logic.AbstractReductionSystemWanted
