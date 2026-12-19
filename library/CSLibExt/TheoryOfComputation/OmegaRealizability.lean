/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.OmegaRealizability

/-!
# Realizability of specifications over infinite words

`Cslib.Games.OmegaRealizabilityWanted.omega_realizability_iff` characterizes realizability,
finite-state realizability, and earlier-input realizability for finite proposition types.

## Main results

* `Cslib.Games.OmegaRealizabilityWanted.omega_realizability_iff`: the three notions agree
  with their corresponding strategy formulations.

## References

Sources: A. Pnueli and R. Rosner, "On the synthesis of a reactive module", POPL 1989;
R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", Journal of Computer and System Sciences 78(3):911–938 (2012), §§2.3–2.3.1.

Source: [E. Filiot, N. Jin and J.-F. Raskin, *An Antichain Algorithm for LTL Realizability*
(CAV 2009, §2, each output is chosen before the corresponding input)][filiot2009antichain].

Source: W. Thomas, "Church's problem and a tour through automata theory", Pillars of
Computer Science, LNCS 4800 (2008).
-/

@[expose] public section

namespace Cslib.Games.OmegaRealizabilityWanted

open Cslib.Automata

/-- **Realizability of specifications over infinite words.** For finite input and output
proposition types, realizability means that one strategy on nonempty input histories has
all its paired outcomes in the specification. Finite-state realizability means that such
a strategy is computed by a Mealy machine with finitely many states: it reads the current
input after processing the preceding inputs. In the earlier-input variant, the strategy
uses only preceding inputs, including the empty history for the initial output.

Sources: A. Pnueli and R. Rosner, "On the synthesis of a reactive module", POPL 1989;
R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1)
designs", Journal of Computer and System Sciences 78(3):911–938 (2012), §§2.3–2.3.1.

Source: [E. Filiot, N. Jin and J.-F. Raskin, *An Antichain Algorithm for LTL Realizability*
(CAV 2009, §2, each output is chosen before the corresponding input)][filiot2009antichain].

Source: W. Thomas, "Church's problem and a tour through automata theory", Pillars of
Computer Science, LNCS 4800 (2008). -/
public theorem omega_realizability_iff {I O : Type*} [Finite I] [Finite O]
    (Φ : ωLanguage (Set I × Set O)) :
    (OmegaRealizable Φ ↔
      ∃ f : {xs : List (Set I) // xs ≠ []} → Set O, ∀ x : ωSequence (Set I),
        x.zip Prod.mk (fun n ↦ f ⟨x.take (n + 1), by simp [ωSequence.take_succ]⟩) ∈ Φ) ∧
    (OmegaFiniteStateRealizable Φ ↔
      ∃ f : {xs : List (Set I) // xs ≠ []} → Set O,
        (∀ x : ωSequence (Set I),
          x.zip Prod.mk (fun n ↦ f ⟨x.take (n + 1), by simp [ωSequence.take_succ]⟩) ∈ Φ) ∧
        ∃ (Q : Type) (_ : Finite Q) (M : MealyMachine Q (Set I) (Set O)),
          ∀ xs : {xs : List (Set I) // xs ≠ []},
            f xs = (M.step (M.runState M.start xs.val.dropLast)
              (xs.val.getLast xs.property)).2) ∧
    (OmegaEarlierInputRealizable Φ ↔
      ∃ f : List (Set I) → Set O, ∀ x : ωSequence (Set I),
        x.zip Prod.mk (fun n ↦ f (x.take n)) ∈ Φ)
    := by
  refine ⟨Iff.rfl, ?_, Iff.rfl⟩
  constructor
  · rintro ⟨Q, hQ, M, hM⟩
    refine ⟨fun xs ↦ (M.step (M.runState M.start xs.val.dropLast)
      (xs.val.getLast xs.property)).2, ?_, Q, hQ, M, fun _ ↦ rfl⟩
    intro x
    convert hM x using 2
    apply ωSequence.ext
    intro n
    simp only [ωSequence.take_succ', List.dropLast_concat, List.getLast_concat]
  · rintro ⟨f, hf, Q, hQ, M, hMf⟩
    refine ⟨Q, hQ, M, ?_⟩
    intro x
    convert hf x using 2
    apply ωSequence.ext
    intro n
    simp only [hMf, ωSequence.take_succ', List.dropLast_concat, List.getLast_concat]

end Cslib.Games.OmegaRealizabilityWanted
