/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
public import MathlibExt.Combinatorics.RigidMajorityTapePreimages
import Mathlib.Tactic

/-! # Freezing times of simultaneous binary tape majority -/

@[expose] public section
namespace TapeFreeze

/-- **Each tape site takes the majority of its own bit and the two adjacent bits.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed tape cells. The synchronous majority step is
`MathlibExt.Combinatorics.RigidMajorityTapePreimages.smooth`. -/
abbrev tick (x : Int → Bool) (i : Int) :=
  MathlibExt.Combinatorics.RigidMajorityTapePreimages.smooth x i

/-- **The clock starts at the initial tape and updates all sites from the previous snapshot.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape configurations. This parallel clock is local. Defined here. -/
def tape (x : Int → Bool) : Nat → Int → Bool
  | 0 => x | n+1 => tick (tape x n)

/-- **A site flips on tick $t$ exactly when its initial radius-$t$ neighborhood was unstable.**
An initially unstable bit differs from both neighbors. Thus a nearest initially
stable site at distance $d$ permits exactly $d$ initial flips and then none. With
no stable site the alternating tape flips forever. No finite tape boundary or
asynchronous scheduling is assumed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape positions. The local majority evolution law is local. Proved here. -/
theorem clock (x : Int → Bool) :
    let flip := fun (n : Nat) (i : Int) => tape x (n+1) i≠tape x n i
    (∀ t i,flip t i ↔ ∀ j,i - (t : Int) ≤ j → j ≤ i + t → flip 0 j) ∧
      ∀ i (d : Nat),(∃ j,i - (d : Int) ≤ j ∧ j ≤ i + d ∧ ¬flip 0 j) →
        (∀ j,i - (d : Int) < j → j < i + d → flip 0 j) → ∀ t,flip t i ↔ t<d := by
  intro flip
  let active := fun (v : Int → Bool) (i : Int) => tick v i≠v i
  have local' (v : Int → Bool) i : active (tick v) i ↔
      active v (i-1) ∧ active v i ∧ active v (i+1) := by
    have truth (a b c d e : Bool) :
        let m := fun p q r : Bool => (p && q) || (p && r) || (q && r)
        (m (m a b c) (m b c d) (m c d e)≠m b c d) ↔
          (m a b c≠b ∧ m b c d≠c ∧ m c d e≠d) := by decide +revert
    have h := truth (v (i-2)) (v (i-1)) (v i) (v (i+1)) (v (i+2))
    simpa [active, tick, MathlibExt.Combinatorics.RigidMajorityTapePreimages.smooth,
      show i-1-1=i-2 by omega,show i+1+1=i+2 by omega] using h
  have all' t i : flip t i ↔ ∀ j,i - (t : Int) ≤ j → j ≤ i + t → flip 0 j := by
    induction t generalizing i with
    | zero =>
      simp only [Nat.cast_zero,sub_zero,add_zero]; exact ⟨fun h j a b => le_antisymm a b ▸ h,
        fun h => h _ le_rfl le_rfl⟩
    | succ t ih =>
      change active (tick (tape x t)) i ↔ _; rw [local']
      change flip t (i-1) ∧ flip t i ∧ flip t (i+1) ↔ _
      rw [ih,ih,ih]; constructor
      · rintro ⟨l,m,r⟩ j a b; by_cases left : j < i - (t : Int)
        · exact l j (by omega) (by omega)
        · by_cases right : i + t < j
          · exact r j (by omega) (by omega)
          · exact m j (by omega) (by omega)
      · intro h; exact
          ⟨fun j a b => h j (by omega) (by omega),fun j a b => h j (by omega) (by omega),
          fun j a b => h j (by omega) (by omega)⟩
  refine ⟨all',?_⟩; intro i d near far t; rw [all']; constructor
  · intro h; obtain ⟨j,l,r,no⟩ := near; by_contra! ge; exact no (h _ (by omega) (by omega))
  · intro lt j l r; exact far j (by omega) (by omega)

end TapeFreeze
