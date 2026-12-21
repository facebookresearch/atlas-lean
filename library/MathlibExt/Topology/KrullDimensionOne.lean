/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

/-!
# Irreducible spaces of Krull dimension at most one

Let `T` be an irreducible T0 space of Krull dimension at most `1`. Every proper closed irreducible
subset of `T` has dimension at most `0`, hence is a single point. So every point of `T` is closed
or is a generic point of `T`, and, when `T` is noetherian, every proper closed subset of `T` is a
finite union of points, hence finite.

These are the facts about the irreducible `1`-dimensional special fibres of Weierstrass models
used to show that a morphism of Weierstrass models is quasi-finite.

## Main results

* `finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one`: in a noetherian irreducible T0
  space of Krull dimension at most `1`, every proper closed subset is finite.
* `isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one`: in an irreducible T0
  space of Krull dimension at most `1`, every point is closed or is a generic point.
* `isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one`: the same, in a
  quasi-sober space, with the generic point `genericPoint T`.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5, p. 2.
-/

@[expose] public section

open Set TopologicalSpace Topology Order

universe u

variable {T : Type u} [TopologicalSpace T]

namespace KrullDimOneAux

-- The Krull dimension of a nonempty subset is nonnegative.
private theorem topologicalKrullDim_nonneg {S : Set T} (hS : S.Nonempty) :
    0 ≤ topologicalKrullDim S := by
  obtain ⟨x, hx⟩ := hS
  have : Nonempty (IrreducibleCloseds S) :=
    ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact krullDim_nonneg

-- A proper closed subset of an irreducible space of dimension at most one has dimension at most
-- zero.
private theorem topologicalKrullDim_le_zero [IrreducibleSpace T] (h : topologicalKrullDim T ≤ 1)
    {Y : Set T} (hY : IsClosed Y) (hne : Y ≠ univ) : topologicalKrullDim Y ≤ 0 := by
  have h1 := (IrreducibleSpace.isIrreducible_univ
    T).topologicalKrullDim_add_one_le_of_isClosed_of_ne hY (subset_univ Y) hne
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ T).isHomeomorph] at h1
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp (h1.trans h)

-- A closed irreducible set of dimension at most zero in a T0 space is a subsingleton.
private theorem subsingleton_of_topologicalKrullDim_le_zero [T0Space T] {Z : Set T}
    (hZ : IsIrreducible Z) (hZc : IsClosed Z) (h : topologicalKrullDim Z ≤ 0) :
    Z.Subsingleton := by
  -- every point of `Z` is a generic point of `Z`
  have key : ∀ x ∈ Z, closure {x} = Z := by
    intro x hx
    by_contra hne
    have hsub : closure {x} ⊆ Z := closure_minimal (singleton_subset_iff.mpr hx) hZc
    have h1 := hZ.topologicalKrullDim_add_one_le_of_isClosed_of_ne isClosed_closure hsub hne
    have h0 := topologicalKrullDim_nonneg (S := closure {x}) ⟨x, subset_closure rfl⟩
    have : (1 : WithBot ℕ∞) ≤ 0 :=
      calc (1 : WithBot ℕ∞) = 0 + 1 := (zero_add 1).symm
        _ ≤ topologicalKrullDim (closure {x} : Set T) + 1 := by gcongr
        _ ≤ topologicalKrullDim Z := h1
        _ ≤ 0 := h
    exact absurd this (by decide)
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((key x hx).trans (key y hy).symm)).eq

end KrullDimOneAux

open KrullDimOneAux in
/-- **Proper closed subsets of a noetherian irreducible T0 space of dimension at most one are
finite.** Let `T` be a noetherian irreducible T0 space of Krull dimension at most `1`. Then every
closed subset `F ≠ T` is finite: it is a finite union of closed irreducible proper subsets, each of
dimension at most `0`, hence a single point.

This is the topological input of B. Conrad, *Minimal models for elliptic curves*
(21 November 2015), Example 2.5, p. 2: "the map f_k between irreducible 1-dimensional special
fibers must be quasi-finite". -/
theorem finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one [NoetherianSpace T]
    [T0Space T] [IrreducibleSpace T] (h : topologicalKrullDim T ≤ 1) {F : Set T}
    (hF : IsClosed F) (hne : F ≠ univ) : F.Finite := by
  obtain ⟨S, hS, hFS⟩ := NoetherianSpace.exists_finset_irreducible ⟨F, hF⟩
  have hFeq : F = ⋃ k ∈ S, (k : Set T) := by
    have := congrArg (fun C : Closeds T => (C : Set T)) hFS
    simpa [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion] using this
  rw [hFeq]
  refine S.finite_toSet.biUnion fun k hk => ?_
  have hkF : (k : Set T) ⊆ F := by
    rw [hFeq]
    exact subset_biUnion_of_mem (u := fun k : Closeds T => (k : Set T)) hk
  have hkne : (k : Set T) ≠ univ := fun hku => hne (eq_univ_of_univ_subset (hku ▸ hkF))
  exact (subsingleton_of_topologicalKrullDim_le_zero (hS ⟨k, hk⟩) k.isClosed
    (topologicalKrullDim_le_zero h k.isClosed hkne)).finite

open KrullDimOneAux in
/-- **Points of an irreducible space of dimension at most one.** Let `T` be an irreducible T0
space of Krull dimension at most `1`. Then every point of `T` is closed or is a generic point of
`T`: the closure of a point that is not a generic point is a proper closed irreducible subset, of
dimension at most `0`, hence the point itself.

This is used in B. Conrad, *Minimal models for elliptic curves* (21 November 2015), Example 2.5,
p. 2: "the map f_k between irreducible 1-dimensional special fibers must be quasi-finite". -/
theorem isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one [T0Space T]
    [IrreducibleSpace T] (h : topologicalKrullDim T ≤ 1) (x : T) :
    IsClosed ({x} : Set T) ∨ IsGenericPoint x univ := by
  by_cases hx : closure ({x} : Set T) = univ
  · exact Or.inr hx
  · left
    have hsub := subsingleton_of_topologicalKrullDim_le_zero isIrreducible_singleton.closure
      isClosed_closure (topologicalKrullDim_le_zero h isClosed_closure hx)
    have : closure ({x} : Set T) = {x} :=
      hsub.eq_singleton_of_mem (subset_closure rfl)
    rw [← this]
    exact isClosed_closure

/-- **Points of a quasi-sober irreducible space of dimension at most one.** Let `T` be a quasi-sober
irreducible T0 space of Krull dimension at most `1`. Then every point of `T` is closed or is the
generic point `genericPoint T` (see
`isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one`). -/
theorem isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one [QuasiSober T]
    [T0Space T] [IrreducibleSpace T] (h : topologicalKrullDim T ≤ 1) (x : T) :
    IsClosed ({x} : Set T) ∨ x = genericPoint T :=
  (isClosed_singleton_or_isGenericPoint_of_topologicalKrullDim_le_one h x).imp_right
    fun hx => hx.eq (genericPoint_spec T)
