/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TrapSpaces
import Mathlib.Tactic.FinCases

/-! # Trap spaces: empty and zero-dimensional cases, a free bit and a two-bit oscillator -/

namespace AsynchronousBooleanNetworkTest

open AsynchronousBooleanNetwork Function Relation Set
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor)

example {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool)) : ¬ IsTrapSpace F ∅ :=
  fun h => not_nonempty_empty h.1.nonempty

example (F : (Fin 0 → Bool) → (Fin 0 → Bool)) (x : Fin 0 → Bool) :
    Minimal (IsTrapSpace F) {x} ∧ ¬ IsMotifAvoidant F {x} := by
  have hm := (minimal_trapSpace_singleton_iff F x).2 (funext fun i => i.elim0)
  exact ⟨hm, fun h => h.2 _ hm (Subset.refl _)⟩

-- The second bit can flip freely, but setting the first bit to true escapes the subcube.
example : let S : Set (Fin 2 → Bool) := {x | x 0 = false}
    IsTrapSpace (fun x i => if i = 0 then x i else !x i) S ∧
    ¬ IsTrapSpace (fun _ _ => true) S := by
  intro S
  have cube : IsSubcube S := ⟨{0}, fun _ => false, by ext; simp [S, EqOn]⟩
  rw [cube.isTrapSpace_iff_mapsTo, cube.isTrapSpace_iff_mapsTo]
  exact ⟨fun _ hx => hx, fun h => Bool.noConfusion (h (x := fun _ => false) rfl)⟩

-- Both bits read XOR. Asynchronously, 10 ↔ 11 ↔ 01 is closed; 00 is a separate sink.
-- The attractor's hull is the *whole* cube, so motif avoidance need not mean an escaping step.
example : ∃ A, IsMotifAvoidant (n := 2) (fun x _ => x 0 ^^ x 1) A ∧ subcubeHull A = univ := by
  let F (x : Fin 2 → Bool) (_ : Fin 2) := x 0 ^^ x 1
  let a (i : Fin 2) := decide (i = 0)
  let b (i : Fin 2) := decide (i = 1)
  let t (_ : Fin 2) := true
  let z (_ : Fin 2) := false
  let A : Set (Fin 2 → Bool) := {a, b, t}
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have ht : t ∈ A := by simp [A]
  have at' : update a 1 (F a 1) = t := by funext i; fin_cases i <;> rfl
  have bt : update b 0 (F b 0) = t := by funext i; fin_cases i <;> rfl
  have ta : update t 1 (F t 1) = a := by funext i; fin_cases i <;> rfl
  have tb : update t 0 (F t 0) = b := by funext i; fin_cases i <;> rfl
  have closed : ∀ x ∈ A, ∀ y, (transitionGraph F).Adj x y → y ∈ A := by
    rintro x hx y ⟨i, hi, rfl⟩
    simp only [A, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> fin_cases i
    · exact (hi rfl).elim
    · exact at'.symm ▸ ht
    · exact bt.symm ▸ ht
    · exact (hi rfl).elim
    · exact tb.symm ▸ hb
    · exact ta.symm ▸ ha
  have hub (x) (hx : x ∈ A) : ReflTransGen (transitionGraph F).Adj x t ∧
      ReflTransGen (transitionGraph F).Adj t x := by
    simp only [A, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨.single ⟨1, by decide, at'⟩, .single ⟨1, by decide, ta⟩⟩
    · exact ⟨.single ⟨0, by decide, bt⟩, .single ⟨0, by decide, tb⟩⟩
    · exact ⟨.refl, .refl⟩
  have attr : IsAttractor (transitionGraph F).Adj A := by
    refine ⟨⟨a, ha⟩, fun x hx => ?_⟩
    ext y
    constructor
    · intro path
      change ReflTransGen _ _ _ at path
      induction path with
      | refl => exact hx
      | tail _ e ih => exact closed _ ih _ e
    · exact fun hy => (hub x hx).1.trans (hub y hy).2
  have hull : subcubeHull A = univ := by
    refine eq_univ_of_forall fun x i c h => ?_
    have hc := h t ht
    fin_cases i
    · exact Bool.noConfusion ((h b hb).trans hc.symm)
    · exact Bool.noConfusion ((h a ha).trans hc.symm)
  refine ⟨A, ⟨attr, fun T hT sub => ?_⟩, hull⟩
  have full : subcubeHull A ⊆ T := (isLeast_subcubeHull attr.1).2 ⟨hT.1.1, sub⟩
  rw [hull] at full
  have hz := (minimal_trapSpace_singleton_iff F z).2 (by rfl)
  have az : a ∈ ({z} : Set _) := hT.2 hz.1 (fun _ _ => full (mem_univ _)) (sub ha)
  exact Bool.noConfusion (congrFun (mem_singleton_iff.mp az) 0)

end AsynchronousBooleanNetworkTest
