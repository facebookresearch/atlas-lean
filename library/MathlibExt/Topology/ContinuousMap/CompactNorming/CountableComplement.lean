/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Universal
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# The countable-complement boundary
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

/-- The topology on `A` whose open sets are the empty set and the sets with countable
complement. -/
@[implicit_reducible]
def countableComplement (A : Type*) : TopologicalSpace A where
  IsOpen U := U.Nonempty → U ∈ Filter.cocountable
  isOpen_univ := fun _ => univ_mem
  isOpen_inter U V hU hV h :=
    inter_mem (hU (h.mono inter_subset_left)) (hV (h.mono inter_subset_right))
  isOpen_sUnion S hS := fun ⟨x,hx⟩ => by
    obtain ⟨U,hU,hx⟩ := mem_sUnion.mp hx
    exact mem_of_superset (hS U hU ⟨x,hx⟩) (subset_sUnion_of_mem hU)

universe v
variable {A : Type*}
lemma cc_open (s : Set A) : IsOpen[countableComplement A] s ↔ s.Nonempty → sᶜ.Countable := by
  change (_ → _ ∈ Filter.cocountable) ↔ _; simp only [Filter.mem_cocountable]

section
variable [t : TopologicalSpace A] (ht : t = countableComplement A)
include ht

lemma countable_closed {K : Set A} (h : K.Countable) : IsClosed K := by
  subst t; let := countableComplement A; apply isOpen_compl_iff.mp; intro _
  apply Filter.mem_cocountable.mpr; simpa using h

lemma countable_discrete {K : Set A} (h : K.Countable) : IsDiscrete K := by
  constructor; apply discreteTopology_iff_isOpen_singleton.mpr; intro x
  have c := countable_closed ht (h.mono (sdiff_subset : K \ {x.val} ⊆ K))
  convert c.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ K))) using 1
  ext y; simp [Subtype.ext_iff]

lemma irreducible_cc [Uncountable A] : PreirreducibleSpace A := by
  subst t; let := countableComplement A; constructor; intro U V
  simp only [univ_inter]; intro hU hV nu nv
  have hUV : (U ∩ V)ᶜ.Countable := Filter.mem_cocountable.mp (inter_mem (hU nu) (hV nv))
  by_contra! miss; rw [miss,compl_empty] at hUV; exact not_countable_univ hUV

/-- **Compact subsets in the countable-complement topology are exactly the finite subsets.**
With the empty set and all sets with countable complement as open sets, a subset is compact
exactly when it is finite. In particular, the full space is noncompact if its carrier is infinite.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem compact_cc (K : Set A) : IsCompact K ↔ K.Finite := by
  refine ⟨fun ck => ?_,Set.Finite.isCompact⟩
  by_contra! inf; let s := inf.natEmbedding
  let R : Set A := range fun n => (s n).val
  have cnt : R.Countable := countable_range _
  have sub : R ⊆ K := range_subset_iff.mpr fun n => (s n).property
  have cr : IsCompact R := ck.of_isClosed_subset (countable_closed ht cnt) sub
  have finite := cr.finite (countable_discrete ht cnt)
  exact (Set.infinite_range_of_injective (Subtype.val_injective.comp s.injective)) finite

end

/-- **A noncompact T₁ space can have a singleton that preserves every bounded-map distance.**
On an uncountable set with its countable-complement topology each singleton maps onto the
Stone–Čech compactification. This $T_1$ space
is noncompact, yet the sup and compact-open topologies agree for all metric targets.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem singleton_cc [Uncountable A] (x : A) : letI := countableComplement A
    T1Space A ∧ ¬ CompactSpace A ∧
    stoneCechUnit '' {x} = univ ∧ ∀ (Y : Type v) [MetricSpace Y],
      IsEmbedding (BoundedContinuousFunction.toContinuousMap : (A →ᵇ Y) → C(A, Y)) := by
  let := countableComplement A
  have sep : T1Space A := ⟨fun _ => countable_closed rfl (countable_singleton _)⟩
  have nc : ¬ CompactSpace A := fun h =>
    infinite_univ ((compact_cc (A := A) rfl univ).mp h.isCompact_univ)
  have irr := irreducible_cc (A := A) rfl
  have im := (PreirreducibleSpace.isPreirreducible_univ (X := A)).image stoneCechUnit
    continuous_stoneCechUnit.continuousOn
  have hit : Covers ({x} : Set A) := fun y => ⟨x,rfl,im.subsingleton
    (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))⟩
  exact ⟨sep,nc,(shadow_full isCompact_singleton).mp hit,
    fun _ _ => embedding_of_cover isCompact_singleton hit⟩

end ContinuousMap.CompactNorming
