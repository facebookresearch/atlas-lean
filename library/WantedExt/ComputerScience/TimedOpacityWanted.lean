/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Security.TimedOpacity
public import Mathlib.Computability.Primrec.List

/-!
# Computing and deciding timed opacity

The input is the code of the finite automaton and its private location. The target is its
final location. Only the answers on codes in the stated class matter. With no parameters,
the zero function is the unique valuation. For L/U-PTAs the valuation is not an input:
we ask whether the set of successful valuations is empty.

## References

* [É. André, D. Lime, D. Marinho and J. Sun, *Guaranteeing Timed Opacity using Parametric
  Timed Model Checking* (ACM TOSEM 31(4), 2022; numbering of arXiv:2206.05438v1)][andre2022opacity].
-/

public section

namespace Cslib.Timed.ParametricTimedAutomaton

open Cslib.Decidability (TM2Decidable)

/-- For parameter-free timed automata one algorithm computes the durations via the private
location and those avoiding it as two finite lists of progressions of points or open unit
intervals. Their intersection represents precisely the opaque times: a set of times gives
opacity if and only if it is a subset of this intersection.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§5.1.2, Lemma 2, Prop. 1)][andre2022opacity].
The output uses `durationSet` to encode the disjunctions in the region construction. -/
theorem_wanted computable_opaqueTimes :
    ∃ f : ℕ → List (Bool × ℕ × ℕ) × List (Bool × ℕ × ℕ), Computable f ∧
      ∀ (A : ParametricTimedAutomaton) (secret : Fin A.locations), A.params = 0 →
        let out := f (A.inputCode secret)
        let via := durationSet out.1
        let avoiding := durationSet out.2
        via = A.durationsVia 0 secret A.final ∧ avoiding = A.durationsAvoiding 0 secret A.final ∧
          ∀ D, A.OpaqueFor 0 secret D ↔ D ⊆ via ∩ avoiding

/-- There is a multi-stack machine deciding full timed opacity on every parameter-free
input, including when the final location is unreachable.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(Prop. 2)][andre2022opacity]. -/
theorem_wanted tm2Decidable_fullyOpaque :
    ∃ p : ℕ → Prop, TM2Decidable p ∧
      ∀ (A : ParametricTimedAutomaton) (secret : Fin A.locations), A.params = 0 →
        (p (A.inputCode secret) ↔ A.FullyOpaque 0 secret)

/-- On L/U-PTAs, a multi-stack machine can decide whether there is no nonnegative rational
valuation giving opacity for a nonempty set of times.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§6.2, Thm. 2)][andre2022opacity]. -/
theorem_wanted tm2Decidable_opacityEmpty_on_isLU :
    ∃ p : ℕ → Prop, TM2Decidable p ∧
      ∀ (A : ParametricTimedAutomaton) (secret : Fin A.locations), A.IsLU →
        (p (A.inputCode secret) ↔ A.OpacityEmpty secret)

/-- No multi-stack machine decides on all L/U-PTAs whether there is no nonnegative rational
valuation giving full timed opacity.

Source: [André et al., *Guaranteeing Timed Opacity using Parametric Timed Model Checking*
(§7.2, p. 24, Thm. 4)][andre2022opacity]. -/
theorem_wanted not_tm2Decidable_fullOpacityEmpty_on_isLU :
    ¬ ∃ p : ℕ → Prop, TM2Decidable p ∧
      ∀ (A : ParametricTimedAutomaton) (secret : Fin A.locations), A.IsLU →
        (p (A.inputCode secret) ↔ A.FullOpacityEmpty secret)

end Cslib.Timed.ParametricTimedAutomaton
