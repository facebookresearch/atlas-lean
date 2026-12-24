/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.AsynchronousBooleanNetwork
public import Mathlib.Order.Minimal

/-! # Trap spaces and motif-avoidant attractors

We order subcubes by inclusion of their state sets, not of the coordinates they fix.
Minimality among closed subcubes (`Minimal (IsTrapSpace F)`) differs from minimality
among all nonempty closed sets (attractors). We use `IsAttractor` for the asynchronous
transition graph throughout.

## References

The ATLAS page *Trap spaces and motif-avoidant attractors* credits
[S. Pastva et al., *An open problem: Why are motif-avoidant attractors so rare in asynchronous
Boolean networks?* (Preliminaries)][pastva2025motif] (not read; unverified).
-/

@[expose] public section

namespace AsynchronousBooleanNetwork

open Function Relation Set
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor forwardReachable)

variable {n : ℕ} {F : (Fin n → Bool) → (Fin n → Bool)} {A S : Set (Fin n → Bool)}

/-- A Boolean subcube fixes the bits in some index set `I` to prescribed values `c` and
leaves every other bit free. The whole cube and singletons are allowed, but not the empty set.

Source: [S. Pastva et al., *An open problem: Why are motif-avoidant attractors so rare in
asynchronous Boolean networks?* (Preliminaries)][pastva2025motif] (not read; unverified). -/
def IsSubcube (S : Set (Fin n → Bool)) : Prop :=
  ∃ (I : Set (Fin n)) (c : Fin n → Bool), S = {x | EqOn x c I}

/-- For a nonempty family of Boolean states, keep exactly the coordinate constraints common
to the whole family. For the empty family this imposes both values at every coordinate. -/
def subcubeHull (A : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  {x | ∀ i b, (∀ y ∈ A, y i = b) → x i = b}

/-- A trap space for the Boolean network `F` is a subcube closed under every enabled
single-coordinate update.

Source: [S. Pastva et al., *An open problem: Why are motif-avoidant attractors so rare in
asynchronous Boolean networks?* (Preliminaries)][pastva2025motif] (not read; unverified). -/
def IsTrapSpace (F : (Fin n → Bool) → (Fin n → Bool)) (S : Set (Fin n → Bool)) : Prop :=
  IsSubcube S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, (transitionGraph F).Adj x y → y ∈ S

/-- A motif-avoidant attractor of `F` is a terminal strongly connected component of its
asynchronous graph that lies in no inclusion-minimal trap space. A trap space is a set of
states specified by fixing some bits, closed under every enabled single-bit update.

Source: [S. Pastva et al., *An open problem: Why are motif-avoidant attractors so rare in
asynchronous Boolean networks?* (Preliminaries)][pastva2025motif] (not read; unverified). -/
def IsMotifAvoidant (F : (Fin n → Bool) → (Fin n → Bool)) (A : Set (Fin n → Bool)) : Prop :=
  IsAttractor (transitionGraph F).Adj A ∧ ∀ T, Minimal (IsTrapSpace F) T → ¬ A ⊆ T

/-- For a nonempty set of Boolean states, its coordinate hull is the least subcube
containing it, ordered by inclusion. -/
theorem isLeast_subcubeHull (hA : A.Nonempty) :
    IsLeast {S | IsSubcube S ∧ A ⊆ S} (subcubeHull A) := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨⟨⟨{i | ∀ y ∈ A, y i = c i}, c, ?_⟩, fun x hx _ _ h => h x hx⟩, ?_⟩
  · ext x
    constructor
    · exact fun hx i hi => hx i (c i) hi
    · intro hx i b h
      exact (hx (show i ∈ {j | ∀ y ∈ A, y j = c j} from
        fun y hy => (h y hy).trans (h c hc).symm)).trans (h c hc)
  · rintro _ ⟨⟨I, v, rfl⟩, h⟩ x hx i hi
    exact hx i (v i) fun y hy => h hy hi

/-- A Boolean subcube is closed under asynchronous updates exactly when the synchronous
map preserves it, i.e. when every fixed coordinate keeps its prescribed value at every
state of the subcube. -/
theorem IsSubcube.isTrapSpace_iff_mapsTo (hS : IsSubcube S) :
    IsTrapSpace F S ↔ MapsTo F S S := by
  refine ⟨fun h => ?_, fun h => ⟨hS, ?_⟩⟩
  · obtain ⟨I, c, rfl⟩ := hS
    intro x hx i hi
    by_cases e : F x i = x i
    · exact e.trans (hx hi)
    · simpa only [update_self] using h.2 hx ⟨i, e, rfl⟩ hi
  · obtain ⟨I, c, rfl⟩ := hS
    rintro x hx _ ⟨i, -, rfl⟩ j hj
    by_cases e : j = i
    · subst j
      rw [update_self]
      exact h hx hj
    · rw [update_of_ne e]
      exact hx hj

open scoped Classical in
/-- For any family of update blocks covering all coordinates, a subcube is a trap space
iff it is closed under each block update. All new values in a block use the same old state. -/
theorem IsSubcube.isTrapSpace_iff_blocks (hS : IsSubcube S) (blocks : Set (Set (Fin n)))
    (cover : ∀ i, ∃ B ∈ blocks, i ∈ B) :
    IsTrapSpace F S ↔ ∀ B ∈ blocks, MapsTo (fun x => B.piecewise (F x) x) S S := by
  rw [hS.isTrapSpace_iff_mapsTo]
  obtain ⟨I, c, rfl⟩ := hS
  constructor
  · intro h B _ x hx i hi
    by_cases e : i ∈ B
    · exact (piecewise_eq_of_mem B (F x) x e).trans (h hx hi)
    · exact (piecewise_eq_of_notMem B (F x) x e).trans (hx hi)
  · intro h x hx i hi
    obtain ⟨B, hB, e⟩ := cover i
    simpa only [piecewise_eq_of_mem _ _ _ e] using h B hB hx hi

/-- A subcube always has a state, even in dimension zero. -/
theorem IsSubcube.nonempty (hS : IsSubcube S) : S.Nonempty := by
  obtain ⟨I, c, rfl⟩ := hS
  exact ⟨c, eqOn_refl c I⟩

/-- A finite asynchronous path starting in a trap space cannot leave it. -/
theorem IsTrapSpace.forwardReachable_subset (hS : IsTrapSpace F S) {x} (hx : x ∈ S) :
    forwardReachable (transitionGraph F).Adj x ⊆ S := by
  intro y hy
  change ReflTransGen _ _ _ at hy
  induction hy with
  | refl => exact hx
  | tail _ e ih => exact hS.2 ih e

/-- If an asynchronous attractor meets a trap space, the whole attractor lies in it. -/
theorem IsTrapSpace.contains_attractor (hS : IsTrapSpace F S)
    (hA : IsAttractor (transitionGraph F).Adj A) {x} (hx : x ∈ A) (hs : x ∈ S) : A ⊆ S := by
  rw [← hA.2 x hx]
  exact hS.forwardReachable_subset hs

/-- Each trap space, minimal or not, contains an asynchronous attractor. -/
theorem IsTrapSpace.exists_attractor (hS : IsTrapSpace F S) :
    ∃ A, IsAttractor (transitionGraph F).Adj A ∧ A ⊆ S := by
  obtain ⟨x, hx⟩ := hS.1.nonempty
  obtain ⟨A, hA, y, hy, path⟩ := exists_reachable_attractor F x
  exact ⟨A, hA, hS.contains_attractor hA hy (hS.forwardReachable_subset hx path)⟩

/-- A singleton is an inclusion-minimal trap space exactly when its state is a fixed point. -/
theorem minimal_trapSpace_singleton_iff (F : (Fin n → Bool) → (Fin n → Bool)) (x : Fin n → Bool) :
    Minimal (IsTrapSpace F) {x} ↔ IsFixedPt F x := by
  have cube : IsSubcube {x} := ⟨univ, x, by ext y; simp [eqOn_univ]⟩
  constructor
  · exact fun h => (cube.isTrapSpace_iff_mapsTo.mp h.1) (mem_singleton x)
  · intro h
    refine ⟨cube.isTrapSpace_iff_mapsTo.mpr ?_, fun T hT sub => ?_⟩
    · rintro _ rfl
      exact h
    · exact (hT.1.nonempty.subset_singleton_iff.mp sub).ge

/-- Every motif-avoidant attractor is complex: it has at least two different states. -/
theorem IsMotifAvoidant.nontrivial (h : IsMotifAvoidant F A) : A.Nontrivial := by
  obtain ⟨x, hx⟩ := h.1.1
  by_contra hn
  obtain rfl := (not_nontrivial_iff.mp hn).eq_singleton_of_mem hx
  exact h.2 _ ((minimal_trapSpace_singleton_iff F x).2 ((singleton_isAttractor_iff F x).1 h.1))
    (Subset.refl _)

/-- Motif avoidance is equivalent to being an asynchronous attractor disjoint from every
minimal trap space. It is enough to test for an intersection rather than containment. -/
theorem isMotifAvoidant_iff_disjoint : IsMotifAvoidant F A ↔
    IsAttractor (transitionGraph F).Adj A ∧ ∀ T, Minimal (IsTrapSpace F) T → Disjoint A T := by
  refine and_congr_right fun hA => ⟨fun h T hT => disjoint_left.mpr ?_, fun h T hT sub => ?_⟩
  · exact fun _ hx ht => h T hT (hT.1.contains_attractor hA hx ht)
  · obtain ⟨x, hx⟩ := hA.1
    exact disjoint_left.mp (h T hT) hx (sub hx)

/-- The minimal trap spaces meet every asynchronous attractor exactly when there is no
motif-avoidant attractor. This does not assert uniqueness of the attractor in a trap space. -/
theorem covers_attractors_iff (F : (Fin n → Bool) → (Fin n → Bool)) :
    (∀ A, IsAttractor (transitionGraph F).Adj A →
      ∃ T, Minimal (IsTrapSpace F) T ∧ (A ∩ T).Nonempty) ↔ ¬ ∃ A, IsMotifAvoidant F A := by
  constructor
  · rintro cover ⟨A, h⟩
    obtain ⟨T, hT, x, hx, ht⟩ := cover A h.1
    exact disjoint_left.mp ((isMotifAvoidant_iff_disjoint.mp h).2 T hT) hx ht
  · intro h A hA
    by_contra hn
    exact h ⟨A, isMotifAvoidant_iff_disjoint.mpr ⟨hA, fun T hT =>
      disjoint_left.mpr fun x hx ht => hn ⟨T, hT, x, hx, ht⟩⟩⟩

/-- The smallest subcube containing a motif-avoidant attractor either admits an escaping
asynchronous step or is a trap space strictly containing a minimal trap space disjoint from
the attractor. In neither case is the hull a minimal trap space. -/
theorem IsMotifAvoidant.hull_dichotomy (h : IsMotifAvoidant F A) :
    (∃ x ∈ subcubeHull A, ∃ y, (transitionGraph F).Adj x y ∧ y ∉ subcubeHull A) ∨
    (IsTrapSpace F (subcubeHull A) ∧ ∃ T, Minimal (IsTrapSpace F) T ∧
      T ⊂ subcubeHull A ∧ Disjoint A T) := by
  obtain ⟨cube, sub⟩ := (isLeast_subcubeHull h.1.1).1
  by_cases ht : IsTrapSpace F (subcubeHull A)
  · obtain ⟨T, hT, hmin⟩ := exists_minimal_le_of_wellFoundedLT _ _ ht
    exact Or.inr ⟨ht, T, hmin, ⟨hT, fun e => h.2 T hmin (sub.trans e)⟩,
      (isMotifAvoidant_iff_disjoint.mp h).2 T hmin⟩
  · left
    by_contra hn
    exact ht ⟨cube, fun x hx y e => Classical.byContradiction fun hy => hn ⟨x, hx, y, e, hy⟩⟩

end AsynchronousBooleanNetwork
