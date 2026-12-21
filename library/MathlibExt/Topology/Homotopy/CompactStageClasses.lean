/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.HomotopyGroupFunctor
public import Mathlib.Topology.Coherent
import Mathlib.Tactic

/-! # Compact tests for based homotopy classes in increasing unions

The compact-stage proof adapts the escaping-sequence argument of ATLAS #42159,
`Topology/Compactness/KOmegaSequence.lean`, without assuming the stages compact. The
common-stage comparison for cubes adapts the loop argument of ATLAS #38234 and the
homotopy restriction in #38520. No transition map on homotopy classes is assumed injective.
-/
noncomputable section
open Set Topology Function HomotopyGroup ContinuousMap
open scoped unitInterval Topology.Homotopy

namespace HomotopyUnion
variable {X ι : Type*} [TopologicalSpace X]

/-- **Compact subsets are captured by a stage in a sequential weak union.**
An increasing sequence of subspaces covers a $T_1$ space and tests its topology by restriction.
Every compact subset lies in one stage, whether or not the stages themselves are compact or open.

Source: Follows the compact-image argument of J. P. May, *A Concise Course in Algebraic Topology*
([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)), University of
Chicago Press (1999); page numbers of the author's undated revised online edition, Chapter 9, §4,
final lemma on p. 67. The $T_1$ weak-topology formulation is derived here. -/
public theorem capture [T1Space X] (S : ℕ →o Set X) (cover : ⋃ n, S n = univ)
    (weak : IsCoherentWith (range S)) (K : Set X) (hK : IsCompact K) : ∃ n, K ⊆ S n := by
  classical
  by_contra miss
  choose x inside escapes using fun n ↦ Set.not_subset.mp (not_exists.mp miss n)
  have closed (Z : Set X) (sub : Z ⊆ range x) : IsClosed Z := by
    apply (weak.isClosed_iff).mpr; rintro _ ⟨n, rfl⟩
    have hf : (Z ∩ S n).Finite := ((finite_lt_nat n).image x).subset (by
      rintro z ⟨hz, hs⟩; obtain ⟨m, rfl⟩ := sub hz
      exact ⟨m, lt_of_not_ge (fun le ↦ escapes m (S.monotone le hs)), rfl⟩)
    have hp := hf.preimage (Subtype.val_injective (p := fun z ↦ z ∈ S n)).injOn
    convert hp.isClosed using 1; ext z; exact ⟨fun hz ↦ ⟨hz, z.property⟩, And.left⟩
  have compact := hK.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr inside)
  have fin := compact.finite (isDiscrete_iff_forall_mem_exists_isClosed.mpr fun Z hZ ↦
    ⟨Z, closed Z hZ, inter_eq_left.mpr hZ⟩)
  have covers (z : X) : ∃ n, z ∈ S n := mem_iUnion.mp (cover ▸ mem_univ z)
  choose t ht using covers
  obtain ⟨n, hn⟩ := (fin.image t).bddAbove
  exact escapes n (S.monotone (hn (mem_image_of_mem t (mem_range_self n))) (ht (x n)))

/-- **Cubical homotopy classes come from one compact-capturing stage.**
Suppose subspaces containing a common marked point capture every compact subset. Every
based cubical homotopy class in their union comes from a single stage. This includes the
empty coordinate set, where the classes describe path components.

Source: Derived from the representative argument in J. P. May, *A Concise Course in Algebraic
Topology* ([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)),
University of Chicago Press (1999); page numbers of the author's undated revised online edition,
Chapter 9, §4, final lemma on p. 67. -/
public theorem represented (S : ι → Set X) (x : X) (hx : ∀ i, x ∈ S i) (N : Type*) (cap :
    ∀ K : Set X, IsCompact K → ∃ i, K ⊆ S i)
    (a : HomotopyGroup N X x) : ∃ i, ∃ b : HomotopyGroup N (S i) ⟨x, hx i⟩,
      mapOfEq (subtypeVal (S i)) rfl b = a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨i, hi⟩ := cap (range p) (isCompact_range p.val.continuous)
  let q : GenLoop N (S i) ⟨x, hx i⟩ := ⟨⟨fun u ↦ ⟨p u, hi ⟨u, rfl⟩⟩, p.val.continuous.subtype_mk _⟩,
    fun u hu ↦ Subtype.ext (p.property u hu)⟩
  exact ⟨i, ⟦q⟧, rfl⟩

variable [Preorder ι] (S : ι →o Set X) (x : X) (hx : ∀ i, x ∈ S i)

/-- **Equality of based homotopy classes is detected at a common later stage.**
For a directed increasing family of based subspaces capturing every compact subset, two
classes from possibly different stages agree after ambient inclusion exactly when their
images already agree in one common later stage. A nullhomotopy need not fit in either
original stage.

Source: Derived here from the compact tests in J. P. May, *A Concise Course in Algebraic Topology*
([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)), University of
Chicago Press (1999); page numbers of the author's undated revised online edition, Chapter 9, §4,
final lemma on p. 67. -/
public theorem eventually_eq [IsDirectedOrder ι] (N : Type*)
    (cap : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ S i) {i j : ι}
    (a : HomotopyGroup N (S i) ⟨x, hx i⟩) (b : HomotopyGroup N (S j) ⟨x, hx j⟩) :
    mapOfEq (subtypeVal (S i)) rfl a = mapOfEq (subtypeVal (S j)) rfl b ↔
    ∃ k, ∃ h : i ≤ k, ∃ h' : j ≤ k,
      mapOfEq (inclusion (S.monotone h)) (y := (⟨x, hx k⟩ : S k)) rfl a =
      mapOfEq (inclusion (S.monotone h')) rfl b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  constructor
  · intro eq; obtain ⟨H⟩ := Quotient.exact eq
    obtain ⟨l, hl⟩ := cap (range H.toHomotopy.toContinuousMap) (isCompact_range H.continuous)
    obtain ⟨k, hik, hjk, hlk⟩ := directed_of₃ (· ≤ ·) i j l
    refine ⟨k, hik, hjk, Quotient.sound ⟨?_⟩⟩
    exact {toFun := fun z ↦ ⟨H z, S.monotone hlk (hl ⟨z, rfl⟩)⟩
           continuous_toFun := H.continuous.subtype_mk _
           map_zero_left := fun u ↦ Subtype.ext (H.apply_zero u)
           map_one_left := fun u ↦ Subtype.ext (H.apply_one u)
           prop' := fun t u hu ↦ Subtype.ext (H.eq_fst t hu)}
  · rintro ⟨k, hik, hjk, eq⟩
    exact congrArg (mapOfEq (N := N) (subtypeVal (S k)) (x := ⟨x, hx k⟩) rfl) eq

end HomotopyUnion
end
