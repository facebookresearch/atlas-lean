/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic

/-! # Packing whole fibers by a bijection -/

@[expose] public section

namespace Function

/-- Let `a : A → I` and `b : B → J` label two finite sets, with nonempty `J` and decidable
 equality on `J`. A bijection `A ≃ B` sending each fiber of `a` wholly into a fiber of `b`
 exists exactly when the source labels can be assigned to target labels so that, for each `j`,
 the number of source elements assigned to `j` equals the number of target elements labelled `j`.
 Neither label map need be surjective; an unused source label can be assigned arbitrarily.

Sources: M. Lafond, N. El-Mabrouk, K. T. Huber and V. Moulton, arXiv:1803.05866v1,
Lemma 3.1 (the partition step); the finite-fiber formulation is derived here. -/
theorem exists_equiv_factorsThrough_iff_fiber_card {A B I J : Type*}
    [Fintype A] [Fintype B] [Nonempty J] [DecidableEq J] (a : A → I) (b : B → J) :
    (∃ e : A ≃ B, (b ∘ e).FactorsThrough a) ↔
      ∃ f : I → J, ∀ j, Fintype.card {x // f (a x) = j} = Fintype.card {y // b y = j} := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, hf⟩ := (factorsThrough_iff _).mp he
    refine ⟨f, fun j => Fintype.card_congr (e.subtypeEquiv fun x => ?_)⟩
    change f (a x) = j ↔ b (e x) = j
    rw [show b (e x) = f (a x) from congrFun hf x]
  · rintro ⟨f, hf⟩
    let fibers (j : J) : {x // f (a x) = j} ≃ {y // b y = j} := Fintype.equivOfCardEq (hf j)
    refine ⟨Equiv.ofFiberEquiv (f := f ∘ a) (g := b) fibers, ?_⟩
    exact (factorsThrough_iff _).mpr ⟨f, funext (Equiv.ofFiberEquiv_map fibers)⟩

end Function
