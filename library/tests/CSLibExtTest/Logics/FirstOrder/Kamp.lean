/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Logics.FirstOrder.Kamp

open Cslib Cslib.LTL Cslib.LTL.Word Cslib.LTL.Word.Kamp Cslib.Logic.FOL

example (w : ωSequence Bool) : ¬ holds w (.prev .top) 0 := by simp [holds]

example (w : ωSequence Bool) (p q : Both Bool) : holds w (.since p q) 0 ↔ holds w q 0 := by
  simp [holds]

example (w : ωSequence Bool) (i : ℕ) : holds w (.prev (.atom true)) (i + 1) ↔ w i = true := by
  simp [holds]

example (w : ωSequence Bool) (p q : Both Bool) :
    holds w (.since p q) 1 ↔ holds w q 1 ∨ holds w q 0 ∧ holds w p 1 := by
  constructor
  · rintro ⟨d, hd, hq, hp⟩
    rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
    · exact .inl hq
    · exact .inr ⟨hq, hp 0 (by decide)⟩
  · rintro (h | ⟨hq, hp⟩)
    · exact ⟨0, by decide, h, by simp⟩
    · refine ⟨1, le_rfl, hq, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      exact hp

example (r : ℕ) (u v : List Bool) : code r (u ++ v) * code r [] = code r u * code r v := by
  change code r (u ++ v) * 1 = _
  rw [mul_one, code_append]

example (φ : (orderWordLanguage Bool).Formula (Fin 1)) :
    ∃ p : Formula Bool, ∀ w, At φ w 0 ↔ Satisfies (fun x a => x = a) w p :=
  ((ltl_fo_order_equivalence Bool).2 φ).2

example (φ : (orderWordLanguage Empty).Formula (Fin 1)) :
    ∃ p : Both Empty, ∀ w i, At φ w i ↔ holds w p i :=
  ((ltl_fo_order_equivalence Empty).2 φ).1
