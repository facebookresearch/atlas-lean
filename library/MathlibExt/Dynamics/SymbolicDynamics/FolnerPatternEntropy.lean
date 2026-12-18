/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pattern entropy along a sequence of windows

The set of patterns of a set of configurations on a finite window, and the pattern entropy of a set
of configurations along a sequence of finite windows.
-/

@[expose] public section

namespace Cslib.FolnerPatternEntropyWanted

/-- **Restrictions of configurations to a finite window.**
The set of patterns of `X` on the finite set `E`: the restrictions to `E` of the
configurations `x ∈ X`, as functions `↥E → A`. Configurations are `G → A`, the type acted
on by the translation shifts `SymbolicDynamics.FullShift.mulShift`.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, notation `X_E`. -/
public def patternSet {G A : Type*} (X : Set (G → A)) (E : Finset G) : Set (↥E → A) :=
  Set.image (fun x e => x (e : G)) X

/-- **Pattern entropy along a Følner sequence.** For any sequence `F` of finite windows and any set
`X` of configurations, take the real limsup, as `n` tends to infinity, of
`Real.log (Nat.card (patternSet X (F n))) / (F n).card`. Here `Nat.card` is zero for an infinite
pattern set, `Real.log 0 = 0`, and division by zero gives zero. If the normalized logarithms have no
eventual real upper bound, the real limsup is taken to be zero. For a finite nonempty alphabet,
nonempty `X`, and a fixed right Følner sequence, this is the pattern entropy along `F` in (5.12).

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and new_,
[arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12). -/
public noncomputable def patternEntropy {G A : Type*} (F : ℕ → Finset G)
    (X : Set (G → A)) : ℝ :=
  Filter.limsup
    (fun n => Real.log ((Nat.card ↥(patternSet X (F n)) : ℕ) : ℝ) / ((F n).card : ℝ))
    Filter.atTop

end Cslib.FolnerPatternEntropyWanted
