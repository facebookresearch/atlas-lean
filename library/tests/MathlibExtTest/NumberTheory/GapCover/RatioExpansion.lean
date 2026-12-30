/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.RatioExpansion
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover
open scoped BigOperators

-- A single modulus has at most one nonconstant support.
example (P A : Finset ℕ) (hp : ∀ p ∈ P, p.Coprime 3) (ha : ∀ q ∈ A, q.Coprime 3)
    (K : Bool × Bool → ZMod 3 → ℝ) (h0 : ∀ x, K (false, false) x = 1)
    (hm : ∑ a, |𝔼 u : (ZMod 3)ˣ, K a u| ≤ 1)
    (hd : ∑ a, 𝔼 u : (ZMod 3)ˣ, |K a u - 𝔼 v : (ZMod 3)ˣ, K a v| ≤ 1 / √(3 : ℝ)) :
    ∃ D : Finset ℕ, (∀ f ∈ D, 2 < f ∧ f ≤ 9) ∧
      ∑ s ∈ pairedMasks (fun _ : Unit => 3) 3, |∑ q ∈ A, ∑ p ∈ P,
        (K (s ()) ((q : ZMod 3) * (p : ZMod 3)⁻¹) - 𝔼 u : (ZMod 3)ˣ, K (s ()) u)| ≤
        ∑ f ∈ D, (√(exactEnergy f A) * √(exactEnergy f P)) / √f := by
  let : ∀ _ : Unit, Fact (Nat.Prime 3) := fun _ => ⟨by decide⟩
  obtain ⟨D, hD, h⟩ := ratio_expansion (fun _ : Unit => 3) P A
    (fun _ _ _ => Subsingleton.elim ..) (fun p h _ => hp p h) (fun q h _ => ha q h)
    3 2 (fun _ => by decide)
  refine ⟨D, hD, ?_⟩
  simpa using h (fun _ => K) (fun _ => 0) (by simp) (fun _ => h0)
    (fun _ => by simpa using hm) (fun _ => by simpa using hd)
