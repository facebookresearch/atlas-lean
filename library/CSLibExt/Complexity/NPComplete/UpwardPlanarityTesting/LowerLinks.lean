/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Certificate

/-!
# Local verification of the sphere condition

Assign vertex labels from bottom to top. A choice of one lower neighbor suffices, because
successive lower neighbors in the link give the same prescription by triangle flatness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open SimpleGraph.UpwardFaces

/-- On a loopless triangular map with cyclically closed faces and symmetric incidence, connected
lower links make every flat binary edge labeling the agreement relation of vertex labels. -/
theorem LowerLinks.label {k : ℕ} {F : Fin k → Fin k → Fin k → Prop} (L : LowerLinks F)
    (rot : ∀ ⦃x y z⦄, F x y z → F y z x) (ne : ∀ ⦃x y z⦄, F x y z → x ≠ y)
    (rev : ∀ ⦃x y⦄, Edge F x y → Edge F y x)
    (l : Fin k → Fin k → Prop) (h : Flat F l) :
    ∃ p : Fin k → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y)) := by
  have aux (n : ℕ) : ∃ p : Fin k → Prop, ∀ x y, x.val < n → y.val < n → Edge F x y →
      (l x y ↔ (p x ↔ p y)) := by
    induction n with
    | zero => exact ⟨fun _ => False, fun _ _ hx => (Nat.not_lt_zero _ hx).elim⟩
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      let u (x : Fin k) := if x.val = n then ∃ i, Edge F x i ∧ i < x ∧ (l x i ↔ p i) else p x
      have old (i : Fin k) (hi : i.val < n) : u i ↔ p i := by simp [u, hi.ne]
      have lift (x y : Fin k) (hx : x.val = n) (hy : y.val < n) (e : Edge F x y) :
          l x y ↔ (u x ↔ u y) := by
        have yx : y < x := by omega
        have step (i j : Fin k) (hi : i < x) (hj : j < x) (g : F x i j) :
            (l x i ↔ p i) ↔ (l x j ↔ p j) := by
          have := hp i j (by omega) (by omega) ⟨x, rot g⟩
          have := h.2 g
          have := h.1 ⟨i, rot (rot g)⟩
          grind
        have here : u x ↔ (l x y ↔ p y) := by
          unfold u
          rw [ite_eq_left hx]
          refine ⟨?_, fun g => ⟨y, e, yx, g⟩⟩
          rintro ⟨i, ei, ix, hi⟩
          have path := L x i y ei e ix yx
          clear hy yx e
          induction path with
          | refl => exact hi
          | @tail j t _ edge ih =>
            rcases edge with ⟨hj, ht, g | g⟩
            · exact (step j t hj ht g).mp ih
            · exact (step t j ht hj g).mpr ih
        rw [here, old y hy]
        grind
      refine ⟨u, fun x y hx hy e => ?_⟩
      have nxy := ne e.choose_spec
      by_cases a : x.val = n
      · exact lift x y a (by omega) e
      by_cases b : y.val = n
      · rw [h.1 e, lift y x b (by omega) (rev e), iff_comm (a := u y)]
      rw [old x (by omega), old y (by omega)]
      exact hp x y (by omega) (by omega) e
  obtain ⟨p, hp⟩ := aux k
  exact ⟨p, fun x y => hp x y x.isLt y.isLt⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
