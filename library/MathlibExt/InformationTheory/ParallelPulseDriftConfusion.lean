/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Parallel timing drift in pulse positions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and decoding ambiguity, pp. 132–134. Vadhan treats ordinary substitution errors
and disjoint decoding balls. The parallel timing channel and exact reachable sets are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ParallelPulseDriftConfusion
variable {k : ℕ}

/-- **Ordered pulse configuration.** Sorted pulse positions lie within the given
integer interval, with no two pulses occupying the same position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and decoding ambiguity, pp. 132–134. Vadhan treats words over finite alphabets.
These positions describe the ones of a finite binary word of fixed weight. -/
def valid (n : ℤ) (x : Fin k → ℤ) := StrictMono x ∧ ∀ i,0≤x i ∧ x i<n

/-- **Reachable in a given number of ticks.** Each pulse may stay or move by one
unit in a tick. The positions at every tick must remain ordered and within bounds;
simultaneous motion into another pulse's vacated site is allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and decoding ambiguity, pp. 132–134. Vadhan uses a substitution channel. This
synchronous timing-error channel is defined here instead. -/
def reach (n : ℤ) (x : Fin k → ℤ) : ℕ → (Fin k → ℤ) → Prop
  | 0,y => valid n x ∧ x=y
  | t+1,y => valid n y ∧ ∃ z,reach n x t z ∧ ∀ i,|y i-z i|≤1

/-- **Parallel drift balls and their intersections.** For valid words with the same
number of pulses, a word is reachable in exactly $t$ ticks, including idle ticks, if and
only if each ordered position differs by at most $t$. Two possible inputs with separate
budgets have a common output exactly when each positional difference is at most the sum
of the two budgets. Neither intermediate collisions nor crossings are silently allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, codewords and decoding ambiguity, pp. 132–134. Vadhan relates decoding ambiguity to the
error balls of codewords. The radius formula for this ordered parallel channel and the two-budget
test are proved here. -/
theorem balls (n : ℤ) (x y : Fin k → ℤ) (vx : valid n x) (vy : valid n y) (e f : ℕ) :
    (reach n x e y ↔ ∀ i,|y i-x i|≤(e:ℤ)) ∧
      ((∃ z,reach n x e z ∧ reach n y f z) ↔ ∀ i,|y i-x i|≤(e:ℤ)+f) := by
  let split := fun (a b : Fin k → ℤ) (t : ℕ) i ↦ max (a i-t) (min (b i) (a i+t))
  have between (a b : Fin k → ℤ) t (ha : valid n a) (hb : valid n b) : valid n (split a b t) := by
    constructor
    · intro i j h; have h1 := ha.1 h; have h2 := hb.1 h
      dsimp [split]; omega
    · intro i; have h1 := ha.2 i; have h2 := hb.2 i; dsimp [split]; omega
  have cut (a b : Fin k → ℤ) (t u : ℕ) (bound : ∀ i,|b i-a i|≤(t:ℤ)+u) :
      (∀ i,|split a b t i-a i|≤(t:ℤ)) ∧ (∀ i,|b i-split a b t i|≤(u:ℤ)) := by
    constructor <;> intro i <;> rw [abs_le] <;>
      have h := abs_le.mp (bound i) <;> dsimp [split] <;> omega
  have endpoint (a : Fin k → ℤ) t z (h : reach n a t z) : valid n z := by
    cases t with | zero => exact h.2 ▸ h.1 | succ t => exact h.1
  have exactBall (a : Fin k → ℤ) (ha : valid n a) (t : ℕ) (b : Fin k → ℤ) (hb : valid n b) :
      reach n a t b ↔ ∀ i,|b i-a i|≤(t:ℤ) := by
    induction t generalizing b with
    | zero =>
      constructor
      · rintro ⟨_,rfl⟩ i; simp
      · intro h; refine ⟨ha,funext fun i ↦ ?_⟩; have z := abs_le.mp (h i); omega
    | succ t ih =>
      constructor
      · rintro ⟨_,z,path,last⟩ i; have q := abs_le.mp ((ih z (endpoint a t z path)).mp path i)
        have a := abs_le.mp (last i); rw [abs_le]; push_cast; omega
      · intro h; have s := cut a b t 1 (by simpa using h)
        exact ⟨hb,split a b t,(ih _ (between a b t ha hb)).mpr s.1,by simpa using s.2⟩
  refine ⟨exactBall x vx e y vy,⟨?_,?_⟩⟩
  · rintro ⟨z,p,q⟩ i; have a := abs_le.mp ((exactBall x vx e z (endpoint x e z p)).mp p i)
    have b := abs_le.mp ((exactBall y vy f z (endpoint y f z q)).mp q i); rw [abs_le]; omega
  · intro h; obtain ⟨l,r⟩ := cut x y e f h; let z := split x y e
    have vz := between x y e vx vy
    exact ⟨z,(exactBall x vx e z vz).mpr l,(exactBall y vy f z vz).mpr (fun i ↦ by
      rw [abs_sub_comm]; exact r i)⟩

end MathlibExt.InformationTheory.ParallelPulseDriftConfusion
