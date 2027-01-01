/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Competing survivor budgets for four split rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures errors by Hamming distance. Here the center must be
fixed before learning the number of surviving rows.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FourRowSurvivorCenterObstruction

/-- **Largest centered mismatch across the four rows of a balanced binary array.**
Give the three unordered splits of four named rows their usual representatives:
row one is positive in each, and rows two, three and four are positive in just
the first, second and third split respectively. The integer arguments count
positive minus negative choices of center orientation in each split class.
Each term below is twice one row's mismatch count minus the word length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures the fraction of differing symbols. Here four
candidate rows and a center chosen before erasures give a signed mismatch profile. -/
def peak (x y z : ℤ) := max (max (x+y+z) (x-y-z)) (max (-x+y-z) (-x-y+z))

private theorem bounds (x y z t : ℤ) : peak x y z ≤ t ↔
    x+y+z≤t ∧ x-y-z≤t ∧ -x+y-z≤t ∧ -x-y+z≤t := by simp [peak,max_le_iff]

private theorem parityFit (n : ℕ) (x : ℤ) :
    (∃ j : ℤ, 0≤j ∧ j≤n ∧ x=2*j-n) ↔ -(n:ℤ)≤x ∧ x≤n ∧ x%2=(n:ℤ)%2 := by
  constructor
  · rintro ⟨j,l,h,rfl⟩; omega
  · intro h; exact ⟨(x+n)/2,by omega,by omega,by omega⟩

/-- **All three odd split inventories prevent one center from protecting both extremes.**
At every coordinate two rows show each binary symbol. Let $A,B,C$ be the
three split-class sizes, allowing empty classes. Within each class one may
choose either orientation independently at each site. For a single surviving
row use its worst centered mismatch; for three surviving rows the worst total,
centered at three halves of the length and doubled, is the peak with all
orientations reversed. For each budget separately the sharp centered bill is
the number of odd classes, except that three odd classes give one. A single
center meets both sharp bills precisely when not all three sizes are odd.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan uses Hamming distance to compare words. Here the decoder
competes against two different possible survivor counts, without choosing a new center between
them. -/
theorem extremes (A B C : ℕ) :
    let fit := fun n (x : ℤ) ↦ ∃ j : ℤ, 0≤j ∧ j≤(n:ℕ) ∧ x=2*j-n
    let good := fun x y z ↦ fit A x ∧ fit B y ∧ fit C z
    let a : ℤ := (A:ℤ)%2; let b : ℤ := (B:ℤ)%2; let c : ℤ := (C:ℤ)%2
    let t := if a+b+c=3 then 1 else a+b+c
    (∀ x y z,good x y z → t≤peak x y z ∧ t≤peak (-x) (-y) (-z)) ∧
      (∃ x y z,good x y z ∧ peak x y z=t) ∧
      (∃ x y z,good x y z ∧ peak (-x) (-y) (-z)=t) ∧
      ((∃ x y z,good x y z ∧ peak x y z=t ∧ peak (-x) (-y) (-z)=t) ↔ a+b+c≠3) := by
  intro fit good a b c t
  have pa : 0≤a ∧ a≤1 := by dsimp [a]; omega
  have pb : 0≤b ∧ b≤1 := by dsimp [b]; omega
  have pc : 0≤c ∧ c≤1 := by dsimp [c]; omega
  have neg (n : ℕ) (x : ℤ) (h : fit n x) : fit n (-x) := by
    obtain ⟨i,l,u,e⟩ := h; exact ⟨n-i,by omega,by omega,by omega⟩
  have flip x y z (h : good x y z) : good (-x) (-y) (-z) := ⟨neg _ _ h.1,neg _ _ h.2.1,neg _ _
      h.2.2⟩
  have lower x y z (h : good x y z) : t≤peak x y z := by
    obtain ⟨p,_,_,ep⟩ := h.1; obtain ⟨q,_,_,eq⟩ := h.2.1; obtain ⟨r,_,_,er⟩ := h.2.2
    by_contra! low; have e := (bounds x y z (t-1)).mp (by omega)
    dsimp only [t] at e; split at e <;> dsimp [a,b,c] at * <;> omega
  have canonical (n : ℕ) : fit n ((n:ℤ)%2) := (parityFit ..).mpr (by omega)
  have g : good a b c := ⟨canonical _,canonical _,canonical _⟩
  have both (h : a+b+c≠3) : peak a b c=t ∧ peak (-a) (-b) (-c)=t := by
    have s : t=a+b+c := by simp [t,h]
    constructor
    · apply le_antisymm _ (lower _ _ _ g); apply (bounds ..).mpr; omega
    · apply le_antisymm _ (lower _ _ _ (flip _ _ _ g)); apply (bounds ..).mpr; omega
  have single : ∃ x y z,good x y z ∧ peak x y z=t := by
    by_cases h : a+b+c=3
    · have q : good a b (-c) := ⟨g.1,g.2.1,neg _ _ g.2.2⟩
      refine ⟨a,b,-c,q,?_⟩; have s : t=1 := by simp [t,h]
      apply le_antisymm _ (lower _ _ _ q); apply (bounds ..).mpr; omega
    · exact ⟨a,b,c,g,(both h).1⟩
  refine ⟨fun x y z h ↦ ⟨lower _ _ _ h,lower _ _ _ (flip x y z h)⟩,single,?_,?_⟩
  · obtain ⟨x,y,z,h,e⟩ := single; exact ⟨-x,-y,-z,flip _ _ _ h,by simpa using e⟩
  · constructor
    · rintro ⟨x,y,z,h,hi,lo⟩ all
      have s : t=1 := by simp [t,all]
      have upper := (bounds ..).mp hi.le; have bot := (bounds ..).mp lo.le
      obtain ⟨p,_,_,ep⟩ := h.1; obtain ⟨q,_,_,eq⟩ := h.2.1; obtain ⟨r,_,_,er⟩ := h.2.2
      dsimp [a,b,c] at all; omega
    · intro h; exact ⟨a,b,c,g,(both h).1,(both h).2⟩

end MathlibExt.InformationTheory.FourRowSurvivorCenterObstruction
