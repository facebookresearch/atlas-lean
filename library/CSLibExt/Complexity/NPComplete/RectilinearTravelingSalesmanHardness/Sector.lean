/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Matching
import Mathlib.Tactic.FinCases

/-!
# Five slots per constraint arm

The arms are the incidences of a signal with a constraint. Two permutations give
their cyclic orders at constraints and at signals. The five pairs of lanes at an
arm define five slots. Slot 2 runs around a constraint center. Slots 0 and 1
belong to one side and slots 3 and 4 to the other.

A constraint with no active arm traps the center. Two consecutive active arms
trap a two-slot cycle. With at most three arms this excludes every choice
except exactly one active arm.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm

variable {A : Type*}

@[expose] public section

/-- The successor on slots through constraints with all matchings off, for the cyclic
order `g` of arms at constraints. A fixed point of `g` gives a unary constraint whose
side cycles are separate. At every other arm the return from slot 1 goes to slot 3 of
the previous arm and that from slot 4 to slot 0 of the next. -/
def gate [DecidableEq A] (g : Perm A) : Perm (A × Fin 5) where
  toFun
    | (i, 0) => (i, 1)
    | (i, 1) => if g i = i then (i, 0) else (g.symm i, 3)
    | (i, 2) => (g i, 2)
    | (i, 3) => (i, 4)
    | (i, 4) => if g i = i then (i, 3) else (g i, 0)
  invFun
    | (i, 0) => if g i = i then (i, 1) else (g.symm i, 4)
    | (i, 1) => (i, 0)
    | (i, 2) => (g.symm i, 2)
    | (i, 3) => if g i = i then (i, 4) else (g i, 1)
    | (i, 4) => (i, 3)
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> by_cases h : g i = i <;>
      simp [h, g.apply_eq_iff_eq, g.symm_apply_eq, Ne.symm]
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> by_cases h : g i = i <;>
      simp [h, g.apply_eq_iff_eq, g.symm_apply_eq, Ne.symm]

/-- The permutation on slots with every wheel on, for the cyclic order `s` of arms
at signals. A main wheel visits slots 3, 2, 1 of each successive arm. Each gap
exchanges slot 0 of one arm with slot 4 of the next, including the last gap. -/
def wheels (s : Perm A) : Perm (A × Fin 5) where
  toFun
    | (i, 0) => (s i, 4)
    | (i, 1) => (s i, 3)
    | (i, 2) => (i, 1)
    | (i, 3) => (i, 2)
    | (i, 4) => (s.symm i, 0)
  invFun
    | (i, 0) => (s i, 4)
    | (i, 1) => (i, 2)
    | (i, 2) => (i, 3)
    | (i, 3) => (s.symm i, 1)
    | (i, 4) => (s.symm i, 0)
  left_inv := by rintro ⟨i, j⟩; fin_cases j <;> simp
  right_inv := by rintro ⟨i, j⟩; fin_cases j <;> simp

/-- An assignment marks arms by a predicate `b`. The mark is constant around each
signal (an orbit of `s`), and exactly one arm in each constraint (an orbit of `g`)
is marked. -/
def Assignment (g s : Perm A) (b : A → Prop) : Prop :=
  (∀ i, b (s i) ↔ b i) ∧ ∀ i, ∃! j, g.SameCycle i j ∧ b j

end

variable {g s : Perm A}

private theorem mem_short_orbit [Finite A] (h : ∀ i, g (g i) = i ∨ g (g (g i)) = i)
    {i j : A} (hij : g.SameCycle i j) : j = i ∨ j = g i ∨ g j = i := by
  obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
  clear hij
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with he | he | he
    · exact .inr (.inl (congrArg g he))
    · rw [he]
      exact (h i).imp_right .inr
    · exact .inl he

private theorem mem_of_invariant {B : Type*} [Finite B] {f : Perm B}
    (hf : f.IsCycleOn Set.univ) (P : Set B) (h : Set.MapsTo f P P) {i : B}
    (hi : i ∈ P) (j : B) : j ∈ P := by
  obtain ⟨n, rfl⟩ := (hf.2 (Set.mem_univ i) (Set.mem_univ j)).exists_nat_pow_eq
  rw [Perm.coe_pow]
  exact h.iterate n hi

/-- Suppose `g` and `s` give the constraint and signal orders of a finite set of arms,
with each constraint of size one, two or three. Let `a` be a permutation fixing or
advancing each slot by `wheels s`. If `a * gate g` has a single orbit on all slots,
then the arms advancing from slot 2 to slot 1 form an exact-one assignment. -/
public theorem assignment_of_cycle [Finite A] [DecidableEq A]
    (h : ∀ i, g (g i) = i ∨ g (g (g i)) = i)
    {a : Perm (A × Fin 5)} (ha : ∀ x, a x = x ∨ a x = wheels s x)
    (hc : (a * gate g).IsCycleOn Set.univ) :
    Assignment g s (fun i => a (i, 2) = (i, 1)) := by
  let b (i : A) := a (i, 2) = (i, 1)
  have rules (i : A) : (b (s i) ↔ b i) ∧ (b i → a (i, 3) = (i, 2)) := by
    have hnext : (wheels s).SameCycle (i, 2) (s i, 2) := ⟨3, rfl⟩
    have hprev : (wheels s).SameCycle (i, 2) (i, 3) := SameCycle.symm ⟨1, rfl⟩
    rcases matching_on_orbit ha (i, 2) with off | on
    · simp [b, off _ .rfl, off _ hnext]
    · have hi : b i := on _ .rfl
      have hj : b (s i) := on _ hnext
      exact ⟨iff_of_true hj hi, fun _ => on _ hprev⟩
  refine ⟨fun i => (rules i).1, ?_⟩
  have active (i : A) : ∃ j, g.SameCycle i j ∧ b j := by
    by_contra hn
    let center := {x : A × Fin 5 | g.SameCycle i x.1 ∧ x.2 = 2}
    have closed : Set.MapsTo (a * gate g) center center := by
      rintro ⟨j, k⟩ ⟨hj, hk⟩
      change k = 2 at hk
      subst k
      have hj' : g.SameCycle i (g j) := sameCycle_apply_right.mpr hj
      have hoff := (ha (g j, 2)).resolve_right fun he => hn ⟨_, hj', he⟩
      change a (g j, 2) ∈ center
      rw [hoff]
      exact ⟨hj', rfl⟩
    have hz := mem_of_invariant hc center closed (i := (i, 2)) ⟨.rfl, rfl⟩ (i, 0)
    exact (by decide : (0 : Fin 5) ≠ 2) hz.2
  have adjacent (j : A) (hj : b j) (hk : b (g j)) : g j = j := by
    by_contra hne
    let pair : Set (A × Fin 5) := {(j, 2), (g j, 1)}
    have closed : Set.MapsTo (a * gate g) pair pair := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · change a (g j, 2) ∈ pair
        rw [hk]
        exact Set.mem_insert_of_mem _ rfl
      · obtain rfl := Set.mem_singleton_iff.mp hx
        have he : gate g (g j, 1) = (j, 3) := by
          change (if g (g j) = g j then _ else _) = _
          rw [ite_eq_right (fun he => hne (g.injective he)), g.symm_apply_apply]
        rw [Perm.mul_apply, he, (rules j).2 hj]
        exact Set.mem_insert _ _
    have hz := mem_of_invariant hc pair closed (Set.mem_insert _ _) (j, 0)
    simp [pair] at hz
  intro i
  obtain ⟨j, hj, hj'⟩ := active i
  refine ⟨j, ⟨hj, hj'⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  rcases mem_short_orbit h (hj.symm.trans hk) with he | he | he
  · exact he
  · subst k
    exact adjacent j hj' hk'
  · subst j
    exact (adjacent k hk' hj').symm

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
