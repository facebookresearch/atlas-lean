/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.SoundOptimalCompleteAbstractions

/-!
# Least fixed points of sound and complete abstractions
-/

public section

namespace Cslib.AbstractInterpretation

/-- Let `α : L₁ → L₂` and `γ : L₂ → L₁` form a Galois connection between complete lattices.
Suppose `c` and `a` are monotone endomaps of `L₁` and `L₂`, respectively. If `a` is a sound
and complete abstraction of `c`, so that `α (c x) ≤ a (α x)` and `a (α x) ≤ α (c x)` for every
`x : L₁`, then `α` maps the least fixed point of `c` to the least fixed point of `a`.

The source poses this equality as an exercise for a program's constraint functions. Here `c`
and `a` are arbitrary monotone endomaps satisfying the same conditions.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
October 15, 2026 (§12.2, pp. 181–182, Exercise 12.17; §12.3, pp. 189–191; §12.5, p. 196
and Exercise 12.48, p. 197)][moller2026spa]. -/
theorem_wanted abs_lfp_eq_of_sound_complete {L₁ L₂ : Type*}
    [CompleteLattice L₁] [CompleteLattice L₂] (α : L₁ →o L₂) (γ : L₂ →o L₁)
    (c : L₁ →o L₁) (a : L₂ →o L₂) :
    let p := (soundOptimalCompleteAbstractions L₁ L₂ L₁ L₂ α γ α γ).1
    GaloisConnection α γ → p.sound c a → p.complete c a → α (OrderHom.lfp c) = OrderHom.lfp a

end Cslib.AbstractInterpretation
