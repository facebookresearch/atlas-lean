/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.InfiniteFibre
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.Normalize
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Profiles with infinite fibres on a reference chart

In an infinite reduced system, take a finite reference set containing two distinct points.
Their commuting rows differ in infinitely many places. Since there are only finitely many
profiles, some profile with a mark and a nonmark has infinite fibre.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

open Bounds Fibre Subgroup

variable {G : Type} [Group G] {D H : Set G} {p : Nat → G} {x y : G}
  {n : Nat} {r : Nat → Nat → Nat} {P Q : Nat → Prop}

/- The points named by the chart, independent of redundant labels. -/
@[expose] public def points (p : Nat → G) (n : Nat) : Set G :=
  {x | ∃ i < n, p i = x}

/- The ambient points in finite fibres of the profile map. -/
@[expose] public def fewPoints (D H : Set G) : Set G := {x | x ∈ D ∧ (slice D H x).Finite}

/- A point in an infinite fibre, with at least one hit and at least one miss. -/
@[expose] public def varied (D H : Set G) (x : G) :=
  (slice D H x).Infinite ∧ (∃ i ∈ H, Commute i x) ∧ ∃ i ∈ H, ¬ Commute i x

/- The finite union of all finite profile fibres is finite. -/
public lemma fewPoints_finite (D : Set G) (h : H.Finite) : (fewPoints D H).Finite := by
  let B (S : Set G) := {x | x ∈ fewPoints D H ∧ {i | i ∈ H ∧ Commute i x} = S}
  have f (S : Set G) (_ : S ∈ 𝒫 H) : (B S).Finite := by
    by_cases ne : (B S).Nonempty
    · obtain ⟨x, ⟨_, fin⟩, eq⟩ := ne
      apply fin.subset
      rintro y ⟨⟨hy, _⟩, e⟩
      refine ⟨hy, fun i hi => ?_⟩
      have k := Set.ext_iff.mp (eq.trans e.symm) i
      simpa only [Set.mem_ofPred_eq, hi, true_and] using k
    rw [Set.not_nonempty_iff_eq_empty.mp ne]; exact Set.finite_empty
  apply (h.powerset.biUnion f).subset
  intro x hx
  have m : {i | i ∈ H ∧ Commute i x} ∈ 𝒫 H := Set.mem_powerset fun _ hi => hi.1
  exact Set.mem_biUnion m ⟨hx, rfl⟩

/- A nontrivial finite reference set has an infinite fibre of mixed incidence. -/
public lemma exists_varied (s : Reduced G D) (inf : D.Infinite) (hh : H.Finite)
    (sub : H ⊆ D) (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) : ∃ t ∈ D, varied D H t := by
  obtain ⟨t, ⟨ht, v⟩, q⟩ := (s.infiniteDifference inf (sub hx) (sub hy) ne).exists_notMem_finite
    (fewPoints_finite D hh)
  refine ⟨t, ht, fun h => q ⟨ht, h⟩, ?_⟩
  by_cases c : Commute x t
  · exact ⟨⟨x, hx, c⟩, y, hy, fun e => v ⟨fun _ => e, fun _ => c⟩⟩
  have u : Commute y t := by by_contra e; exact v (iff_of_false c e)
  exact ⟨⟨y, hy, u⟩, x, hx, c⟩

/- A point property and its traces on a fixed chart, allowing arbitrary padding. -/
@[expose] public def subjects (D : Set G) (p : Nat → G) (n : Nat) (f : G → Prop)
    (P : Nat → Prop) : Prop := ∃ x ∈ D, f x ∧ Trace p x n P

/- Label action, extended by the identity for out-of-range generators. -/
@[expose] public def action (n : Nat) (r : Nat → Nat → Nat) (g j : Nat) :=
  if g < n then r g j else j

/- All reflections in the chart preserve the index bound. -/
public lemma Realized.bounded (h : Realized D p n r) (g j : Nat) (hj : j < n) :
    action n r g j < n := by
  rw [action]; split
  · exact (h.2 _ ‹_› _ hj).1
  exact hj

/- A point can be described by its own commuting predicate. -/
public lemma ownTrace (p : Nat → G) (x : G) (n : Nat) :
    Trace p x n (fun i => Commute (p i) x) := fun _ _ => Iff.rfl

/- Profile agreement transfers across all labels. -/
private lemma Trace.ofSame (q : Trace p x n P) (h : same (points p n) x y) :
    Trace p y n P := fun i hi => (q i hi).trans (h (p i) ⟨i, hi, rfl⟩)

/- Two points realizing the same predicate belong to a single fibre. -/
private lemma Trace.same (q : Trace p x n P) (e : Trace p y n P) : same (points p n) x y := by
  rintro i ⟨j, hj, rfl⟩
  exact (q j hj).symm.trans (e j hj)

/- Reflection by a chart point preserves membership in a common fibre. -/
private lemma Realized.preserves (h : Realized D p n r) (s : Reduced G D)
    {i : Nat} (hi : i < n) (eq : same (points p n) x y) :
    same (points p n) (p i * x * (p i)⁻¹) (p i * y * (p i)⁻¹) :=
  ((ownTrace p x n).reflect h s i hi).same (((ownTrace p x n).ofSame eq).reflect h s i hi)

/- Invariant point properties give invariant families of traces. -/
public lemma Realized.family (h : Realized D p n r) (s : Reduced G D) {f : G → Prop}
    (invar : ∀ x ∈ D, f x → ∀ i < n, f (p i * x * (p i)⁻¹)) :
    Family n r (action n r) (subjects D p n f) where
  move T e i := by
    obtain ⟨t, ht, m, a⟩ := e
    by_cases hi : i < n
    · refine ⟨_, s.stable _ _ ht, invar _ ht m i hi, ?_⟩
      intro j hj
      simpa only [Function.comp_apply, action, ite_eq_left hi] using a.reflect h s i hi j hj
    refine ⟨_, ht, m, ?_⟩
    intro j hj
    simpa only [Function.comp_apply, action, ite_eq_right hi] using a j hj
  third _ e := by
    obtain ⟨_, _, _, a⟩ := e
    exact a.closed h

private lemma undo (s : Reduced G D) {a : G} (ha : a ∈ D) (x : G) :
    a * (a * x * a⁻¹) * a⁻¹ = x := by
  have e : a * a = 1 := by rw [← pow_two, s.sq a ha]
  rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, ← mul_inv_rev, e, inv_one, mul_one]

/- A chart reflection bijects each fibre with the reflected fibre and permutes the chart points. -/
public lemma Realized.varied (h : Realized D p n r) (s : Reduced G D)
    (x : G) (_ : x ∈ D) (b : varied D (points p n) x) (i : Nat) (hi : i < n) :
    varied D (points p n) (p i * x * (p i)⁻¹) := by
  let f (y : G) := p i * y * (p i)⁻¹
  obtain ⟨v, ⟨_, ⟨j, hj, rfl⟩, y⟩, _, ⟨k, hk, rfl⟩, z⟩ := b
  have tr := (ownTrace p (f x) n).reflect h s i hi
  change Trace p (f (f x)) n _ at tr
  have tw (u : G) : f (f u) = u := undo s (h.1 _) u
  rw [tw] at tr
  refine ⟨?_, ⟨_, ⟨r i j, (h.2 i hi j hj).1, rfl⟩, (tr j hj).mpr y⟩,
    _, ⟨r i k, (h.2 i hi k hk).1, rfl⟩, mt (tr _ hk).mp z⟩
  intro fin
  apply v
  apply (fin.image f).subset
  rintro u ⟨hu, eq⟩
  exact ⟨f u, ⟨s.stable _ _ hu, h.preserves s hi eq⟩, tw u⟩

/- Words on the labels are realized by conjugation in the subgroup they generate. -/
public lemma Trace.word (q : Trace p x n P) (h : Realized D p n r) (s : Reduced G D)
    (hx : x ∈ D) (w : Nat) :
    ∃ g ∈ closure (points p n), Trace p (g * x * g⁻¹) n (P ∘ act (action n r) w) := by
  let f (y : G) := ∃ g ∈ closure (points p n), g * x * g⁻¹ = y
  have a : Family n r (action n r) (subjects D p n f) := by
    apply h.family s
    rintro _ _ ⟨g, hg, rfl⟩ i hi
    exact ⟨p i * g, mul_mem (subset_closure ⟨i, hi, rfl⟩) hg, by simp [mul_assoc]⟩
  have e : subjects D p n f P := ⟨x, hx, ⟨1, one_mem _, by simp⟩, q⟩
  obtain ⟨_, _, ⟨g, hg, rfl⟩, t⟩ := Bounds.moved a e w
  exact ⟨_, hg, t⟩

/- A bit encoding names the same profile for every member of the fibre. -/
public lemma Profile.ofSame {m : Nat} (a : Profile p n m x) (eq : same (points p n) x y) :
    Profile p n m y := fun i hi => (eq (p i) ⟨i, hi, rfl⟩).symm.trans (a i hi)

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
