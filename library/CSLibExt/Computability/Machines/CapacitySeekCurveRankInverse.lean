/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Inverting the capacity sweep of batched seek bills -/

@[expose] public section
namespace SeekRanks
open Finset

/-- **Capacity $k$ charges the radii at zero-based ranks divisible by $k$.**
The input lists request radii farthest first. This is the farthest-first optimum
for returning half-tape trips, in units of one outward traversal per batch. Here
the forward pricing rule is supplied, rather than another route optimization.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The capacity observation is local. Defined here. -/
def bill (n : Nat) (f : Nat → ℤ) (k : Nat) :=
  ∑ j ∈ range n,if k ∣ j then f j else 0

/-- **Strip the last rank and remove its charge at exactly the capacities dividing its index.**
The zero-capacity entry is never queried. Values outside the requested rank range
have no observational meaning.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape cells. The rank reconstruction is local. Defined here. -/
def decode : Nat → (Nat → ℤ) → Nat → ℤ
  | 0,_,_ => 0
  | n+1,b,i => if n=0 then b 1 else
    let last := b n-b (n+1)
    if i=n then last else decode n (fun k => b k-if k ∣ n then last else 0) i

/-- **The positive capacity readings identify the ordered radii and test physical realizability.**
Fix a padded request count $n$, allowing radii equal to zero. Even arbitrary
integer readings at capacities one through $n$ have a unique signed rank profile
on the measured range. A physical profile exists exactly when that reconstruction
is nonnegative and nonincreasing. The number of extra requests at address zero is
not identifiable if no padded population is specified.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
unit tape motion. The capacity inverse is local. Proved here. -/
theorem inverse (n : Nat) (b : Nat → ℤ) :
    let ordered := fun f : Nat → ℤ => (∀ i < n,0≤f i) ∧ ∀ i j,i≤j → j < n → f j≤f i
    (∀ f,(∀ k,0 < k → k≤n → bill n f k=b k) ↔ ∀ i < n,f i=decode n b i) ∧
      ((∃ f,ordered f ∧ ∀ k,0 < k → k≤n → bill n f k=b k) ↔ ordered (decode n b)) := by
  intro ordered
  have atTop n (np : 0 < n) f k (nk : n≤k) : bill n f k=f 0 := by
    unfold bill; rw [sum_eq_single 0]; · simp
    · intro j m ne; have h := mem_range.mp m
      have no : ¬ k ∣ j := fun d => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d; omega
      simp [no]
    · intro no; exact (no (mem_range.mpr np)).elim
  have both n b (f : Nat → ℤ) : (∀ k,0 < k → k≤n → bill n f k=b k) ↔ ∀ i < n,f i=decode n b i := by
    induction n generalizing f b with
    | zero => constructor <;> intros <;> omega
    | succ n ih =>
      by_cases z : n=0
      · subst n; simpa [bill,decode,Nat.lt_one_iff] using (show
          (∀ k,0 < k → k≤1 → f 0=b k) ↔ ∀ i<1,f i=b 1 from by
          constructor
          · intro h i il; rw [show i=0 by omega]; exact h 1 (by decide) le_rfl
          · intro h k lo hi
            rw [show k=1 by omega]; exact h 0 (by decide))
      let L := b n-b (n+1); let b' := fun k => b k-(if k ∣ n then L else 0)
      have sn k : bill (n+1) f k=bill n f k+(if k ∣ n then f n else 0) := sum_range_succ ..
      constructor
      · intro obs
        have last : f n=L := by
          have a := obs n (by omega) (by omega); have c := obs (n+1) (by omega) le_rfl
          rw [sn,atTop n (by omega) f n le_rfl] at a
          rw [atTop (n+1) (by omega) _ _ le_rfl] at c; dsimp [L]
          simp only [dvd_refl,ite_true] at a; omega
        have old := (ih b' f).1 (by
          intro k lo hi; have h := obs k lo (by omega); rw [sn,last] at h; dsimp [b']; omega)
        intro i il; by_cases e : i=n
        · simpa [decode,z,e,L] using last
        · simpa [decode,z,e,L,b'] using old i (by omega)
      · intro arr; have last : f n=L := by simpa [decode,z,L] using arr n (by omega)
        have old := (ih b' f).2 (fun i hi => by simpa [decode,z,hi.ne,b',L] using arr i (by omega))
        intro k lo hi; by_cases e : k=n+1
        · subst k; rw [atTop _ (by omega) _ _ le_rfl]; have h := old n (by omega) le_rfl
          rw [atTop n (by omega) f n le_rfl] at h; dsimp [b',L] at h
          simp only [dvd_refl,ite_true] at h; omega
        · have h := old k lo (by omega); rw [sn,last,h]; dsimp [b']; omega
  refine ⟨fun f => both n b f,?_⟩; constructor
  · rintro ⟨f,⟨pos,inc⟩,obs⟩; have h := (both n b f).1 obs
    exact ⟨fun i hi => h i hi ▸ pos i hi,fun i j le hj => by
      rw [←h j hj,←h i (by omega)]; exact inc i j le hj⟩
  · intro h; exact ⟨_,h,(both ..).2 (fun _ _ => rfl)⟩

end SeekRanks
