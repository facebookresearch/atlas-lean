/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SphereFaces
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Prod

open SphereFaces

-- One face but no dart: there is no surjectivity assumption on the empty map.
example : ∃ c : Unit → ZMod 2, ∀ _ : Empty, c () ≠ c () := by
  apply spherical (E := Empty) (fun _ => ()) (fun _ => ()) 1
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun d => isEmptyElim d
  · exact fun _ _ _ _ => rfl
  · exact fun h => isEmptyElim h.some
  · simp
  · simp

-- A loop has two ends at one vertex and two different incident faces.
example : ∃ c : Bool → ZMod 2, c false ≠ c true := by
  let turn := (Equiv.refl Unit).prodCongr Equiv.boolNot
  have h := spherical (fun _ : Unit × Bool => ()) Prod.snd turn (fun _ => rfl)
    (fun _ => rfl) (by
      intro d e _
      obtain ⟨k, hk⟩ := (show ∀ a b, ∃ k : Fin 2, (turn ^ k.val) a = b by decide) d e
      exact ⟨k.val, hk⟩) (fun _ _ _ _ => rfl) (fun _ b => ⟨((), b), rfl⟩)
    (by simp) (by simp)
  exact h.imp fun _ hc => hc ()

-- The two parallel edges have the same endpoints but opposite face orders.
example : ∃ c : Bool → ZMod 2, ∀ e : Bool, c (xor e false) ≠ c (xor e true) := by
  let turn := Equiv.boolNot.prodCongr (Equiv.refl Bool)
  apply spherical Prod.snd (fun d => xor d.1 d.2) turn
  · exact fun _ => rfl
  · decide
  · intro d e h
    have orbit : ∀ a b : Bool × Bool, a.2 = b.2 → ∃ k : Fin 2, (turn ^ k.val) a = b := by decide
    obtain ⟨k, hk⟩ := orbit d e h
    exact ⟨k.val, hk⟩
  · intro c h a b
    cases a <;> cases b <;> simp [h false]
  · exact fun _ b => ⟨(false, b), by simp⟩
  · simp
  · decide
