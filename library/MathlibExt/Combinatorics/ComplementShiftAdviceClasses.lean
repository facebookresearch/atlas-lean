/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Complementary shift advice and minimal repairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering coin strings by shifts, pp. 57–58. Vadhan covers coin strings by translations of an
accepting set. The disjoint two-shift criterion, period class and count of nearest repairs are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ComplementShiftAdviceClasses
open Finset

/-- **Translation of binary coin strings.** A fixed mask toggles the coordinates
where it has a one. Applying an identical mask twice restores the original string.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering coin strings by shifts, pp. 57–58. Vadhan uses shifts of acceptable coin strings.
This operation expresses these translations. -/
def shift {C : Type*} (x z : C → Bool) := fun i ↦ x i ^^ z i

/-- **All complementary offsets form one period class if any exists.** For a Boolean
acceptance table, an offset gives a disjoint cover by the two translates exactly when it is
the sum of a known complementary offset and an ordinary period of the table. This compares
pointwise conditions and does not require the ambient cube to be finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering coin strings by shifts, pp. 57–58. Vadhan discusses covering coin strings with
translated acceptance sets. The exact disjoint-cover offset class is proved here. -/
theorem offsets {C : Type*} (f : (C → Bool) → Bool) (d : C → Bool)
    (flip : ∀ x, f (shift x d) = !f x) (z : C → Bool) :
    (∀ x,f (shift x z)= !f x) ↔ ∀ x,f (shift x (shift z d))=f x := by
  have pair x : shift x (shift z d)=shift (shift x z) d := by
    funext i; exact (Bool.xor_assoc ..).symm
  constructor
  · intro h x; rw [pair,flip,h,Bool.not_not]
  · intro h x; have e := h x; rw [pair,flip] at e
    cases a : f (shift x z) <;> cases b : f x <;> simp_all

/-- **Counting the closest repairs for a prescribed nonzero shift.** In a finite cube distinguish
a bit that the shift toggles and let the mask on the other coordinates be arbitrary. Each pair of
seeds exchanged by the shift must receive opposite answers. Count changes to the observed table at
both endpoints of every pair. Its minimum distance to an exact cover is the number of pairs with
matching original answers. There are exactly two independent choices on each such pair and none
elsewhere, giving a power of two for the number of optimal repairs. The parameter of a repaired
table is its bit on the zero slice; the one slice is forced.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering coin strings by shifts, pp. 57–58. Vadhan studies offsets of good seed sets. This
minimum-edit formula and the multiplicity of optimal tables are proved here. -/
theorem repair {C : Type*} [Fintype C] [DecidableEq C] (z : C → Bool)
    (f : Bool → (C → Bool) → Bool) :
    let X := C → Bool; let upper := fun x : X ↦ f true (shift x z)
    let bad := univ.filter (fun x : X ↦ f false x=upper x)
    let cost := fun b : X → Bool ↦ ∑ x : X, ((if b x=f false x then 0 else 1) +
      (if (!b x)=upper x then 0 else 1))
    IsLeast {k : ℕ | ∃ b,cost b=k} bad.card ∧
      Fintype.card {b : X → Bool // cost b=bad.card}=2^bad.card := by
  classical
  intro X upper bad cost
  have localCost (b : X → Bool) (x : X) :
      (if b x=f false x then 0 else 1)+(if (!b x)=upper x then 0 else 1)=
      (if f false x=upper x then 1 else 0)+
      (if f false x≠upper x ∧ b x≠f false x then 2 else (0:ℕ)) := by
    cases b x <;> cases f false x <;> cases upper x <;> decide
  have costEq b : cost b=bad.card+∑ x : X,if f false x≠upper x ∧ b x≠f false x then 2 else 0 := by
    dsimp only [cost]; simp_rw [localCost,sum_add_distrib]
    rw [show bad.card=_ from card_filter _ _]
  have best b : cost b=bad.card ↔ ∀ x : X,x∉bad → b x=f false x := by
    rw [costEq]; constructor
    · intro h x hx
      have zero : (∑ x : X,if f false x≠upper x ∧ b x≠f false x then 2 else 0)=0 := by omega
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le _)).mp zero x (mem_univ _)
      have ne : f false x≠upper x := fun eq ↦ hx (mem_filter.mpr ⟨mem_univ _,eq⟩)
      by_contra w; simp [ne,w] at e
    · intro h; have part x : (if f false x≠upper x ∧ b x≠f false x then 2 else (0:ℕ))=0 := by
        by_cases e : x∈bad
        · have c := (mem_filter.mp e).2; simp [c]
        · simp [h x e]
      simp [part]
  have extend (g : bad → Bool) : ∃ b : X → Bool,cost b=bad.card ∧
      (∀ x : bad,b x.val=g x) ∧ ∀ x : X,x∉bad → b x=f false x := by
    let b := fun x ↦ if e : x∈bad then g ⟨x,e⟩ else f false x
    have elsewhere x (hx : x∉bad) : b x=f false x := by simp [b,hx]
    exact ⟨b,(best b).mpr elsewhere,fun x ↦ by simp [b,x.property],elsewhere⟩
  let pick := fun g ↦ (extend g).choose
  let e : {b : X → Bool // cost b=bad.card} ≃ (bad → Bool) := {
    toFun := fun b i ↦ b.val i.val
    invFun := fun g ↦ ⟨pick g,(extend g).choose_spec.1⟩
    left_inv := by
      intro b; apply Subtype.ext; funext x; by_cases h : x∈bad
      · exact (extend _).choose_spec.2.1 ⟨x,h⟩
      · exact ((extend _).choose_spec.2.2 x h).trans (((best _).mp b.property x h).symm)
    right_inv := by intro g; funext x; exact (extend g).choose_spec.2.1 x }
  refine ⟨⟨⟨f false,(best _).mpr (by intros; rfl)⟩,?_⟩,?_⟩
  · rintro k ⟨b,rfl⟩; rw [costEq]; omega
  · simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool] using Fintype.card_congr e

end MathlibExt.Combinatorics.ComplementShiftAdviceClasses
