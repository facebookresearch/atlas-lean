/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable

/-!
# No separable extension inside the completed perfect closure

For a complete field `E` of characteristic `p > 0`, the completion of the perfect closure
`E^rad` of `E` contains no separable extension of `E` other than `E` itself.
-/

@[expose] public section

namespace IntermediateField

/-- **No separable extension inside the completed perfect closure.** Let `p` be a prime and `E` a
complete normed field of characteristic `p`. Let `Ω` be a complete normed field containing `E`
with the same norm (`NormedAlgebra E Ω`, so that `‖e‖` is unchanged in `Ω`), containing for every
`n` a `p ^ n`-th root of every element of `E`, and in which the set `E^rad` of the `x` with
`x ^ p ^ n ∈ E` for some `n` is dense. Then `E^rad` is the perfect closure of `E` obtained by
adjoining all `p^n`-th roots, and `Ω` is a completion of `E^rad`, so that `Ω` stands for
`\widehat{E^rad}`. The statement: every intermediate field `F` of `Ω/E` that is separable over `E`
is `E` itself (`F = ⊥`); that is, no separable extension of `E` other than `E` is contained in the
completion of `E^rad`.

Source: J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois Representations_ (book draft,
2022), §5.2.3, Lemma 5.15, p. 124, state that a complete field of characteristic `p > 0` has no
nontrivial separable extension inside the completion of its perfect closure. -/
public theorem_wanted eq_bot_of_isSeparable_of_dense_perfectClosure
    (p : ℕ) [Fact p.Prime] (E Ω : Type*) [NormedField E] [NormedField Ω] [NormedAlgebra E Ω]
    [CharP E p] [CompleteSpace E] [CompleteSpace Ω]
    (hroot : ∀ (e : E) (n : ℕ), ∃ x : Ω, x ^ p ^ n = algebraMap E Ω e)
    (hdense : Dense {x : Ω | ∃ n : ℕ, x ^ p ^ n ∈ Set.range (algebraMap E Ω)})
    (F : IntermediateField E Ω) [Algebra.IsSeparable E F] :
    F = ⊥

end IntermediateField
