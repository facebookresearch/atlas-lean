/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ZeroSet

@[expose] public section

open Filter Topology

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

/-! The easy half of the analytic Nullstellensatz: if `fᵏ ∈ I`, then `f` vanishes on `Z(I)`. -/

example {n k : ℕ} {I : Ideal (holomorphicGerms n)} {f : holomorphicGerms n} (h : f ^ k ∈ I) :
    VanishesOn f (zeroSet I) :=
  radical_le_vanishingIdeal_zeroSet I ⟨k, h⟩

/-! The coordinate `z₁` vanishes on the set germ of the hyperplane `{z₁ = 0}`. -/

example {n : ℕ} : VanishesOn (z1 : holomorphicGerms (n + 1)) {z | z 0 = 0} :=
  (vanishesOn_ofAnalyticAt _).2 (Eventually.of_forall fun _ hz => hz)

/-! A germ vanishing on a whole neighbourhood of the origin is zero. -/

example {n : ℕ} (f : holomorphicGerms n) (hf : VanishesOn f Set.univ) : f = 0 := by
  have : f ∈ vanishingIdeal (zeroSet (⊥ : Ideal (holomorphicGerms n))) :=
    hf.mono (Eventually.of_forall fun _ _ => Set.mem_univ _)
  rwa [vanishingIdeal_zeroSet_bot, Submodule.mem_bot] at this

/-! Once the prime case is known, the Nullstellensatz `I(Z(I)) = √I` follows for every ideal; for
`n = 0` the prime case holds. -/

example (I : Ideal (holomorphicGerms 0)) : vanishingIdeal (zeroSet I) = I.radical :=
  vanishingIdeal_zeroSet_eq_radical_of_forall_isPrime
    (fun _ h𝔭 => (vanishingIdeal_zeroSet_of_isPrime_of_dim_zero h𝔭).le) I

end MathlibExtTest.SeveralComplexVariables
