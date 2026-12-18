/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WhitneyChromaticPolynomial
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

open SimpleGraph Finset Polynomial

-- The triangle's polynomial has the falling-factorial form, not X³ or an injective
-- coloring count divided by the number of color permutations.
private def triangleColorEquiv (q : ℕ) : (⊤ : SimpleGraph (Fin 3)).Coloring (Fin q) ≃
    (Fin 3 ↪ Fin q) where
  toFun c := ⟨c, Function.injective_iff_pairwise_ne.mpr (fun _ _ h => c.valid h)⟩
  invFun f := Coloring.mk f fun h => f.injective.ne h
  left_inv _ := rfl
  right_inv _ := rfl

example : (⊤ : SimpleGraph (Fin 3)).chromaticPolynomial = X * (X - 1) * (X - 2) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun t : ℕ => (t : ℤ) + 2) (by
    intro a b h; exact_mod_cast add_right_cancel h)).mono
  rintro _ ⟨t, rfl⟩
  change Polynomial.eval ((t : ℤ) + 2) _ = Polynomial.eval ((t : ℤ) + 2) _
  rw [show (t : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) by simp, eval_chromaticPolynomial,
    Fintype.card_congr (triangleColorEquiv _), Fintype.card_embedding_eq]
  simp [Nat.descFactorial_succ]; ring

-- With no edges, isolated vertices choose their colors independently. In particular
-- the empty graph has polynomial 1, even at zero colors.
example (V : Type*) [Fintype V] : (⊥ : SimpleGraph V).chromaticPolynomial = X ^ Fintype.card V := by
  classical
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Int.ofNat_injective).mono
  rintro _ ⟨q, rfl⟩
  change Polynomial.eval (q : ℤ) _ = Polynomial.eval (q : ℤ) _
  rw [eval_chromaticPolynomial, eval_pow, eval_X]
  let e : (⊥ : SimpleGraph V).Coloring (Fin q) ≃ (V → Fin q) :=
    ⟨fun c => c, fun f => Coloring.mk f (fun h => h.elim), fun _ => rfl, fun _ => rfl⟩
  simp [Fintype.card_congr e]
