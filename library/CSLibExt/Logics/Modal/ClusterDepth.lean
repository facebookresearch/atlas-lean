/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Chain

/-!
# Cluster depth of modal frames

The strict part of a transitive accessibility relation moves between distinct clusters.
Depth counts edges, not vertices. The supremum of the finite path lengths can be infinite
without any single infinite path.

## References

- [Á. Kurucz, *Combining modal logics*
  (§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal].
-/

@[expose] public section

namespace Cslib.Modal.ClusterDepth

variable {World : Type*}

/-- **Strict accessibility step.** From `x` to `y` there is an `R` step and no reverse `R` step.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
def StrictStep (R : World → World → Prop) (x y : World) : Prop := R x y ∧ ¬ R y x

private theorem strictStep_trans {R : World → World → Prop} (hR : IsTrans World R) :
    IsTrans World (StrictStep R) where
  trans x y z hxy hyz := ⟨hR.trans x y z hxy.1 hyz.1, fun hzx => hyz.2 (hR.trans z x y hzx hxy.1)⟩

/-- For a transitive accessibility relation, a list is a chain of strict steps exactly when
there is a strict step from each earlier entry to every later entry.

Source: derived here from
[Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
theorem isChain_iff_pairwise_of_transitive {R : World → World → Prop} (hR : IsTrans World R)
    (xs : List World) : xs.IsChain (StrictStep R) ↔ xs.Pairwise (StrictStep R) := by
  let : IsTrans World (StrictStep R) := strictStep_trans hR
  exact List.isChain_iff_pairwise

/-- **Finite strict path from a world.** There are `n` worlds after the starting world `x`,
and adjacent entries, including the start, are related by `StrictStep R`. The empty tail
is a path of length zero.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
def HasStrictPath (R : World → World → Prop) (x : World) (n : ℕ) : Prop :=
  ∃ tail : List World, tail.length = n ∧ (x :: tail).IsChain (StrictStep R)

private theorem hasStrictPath_zero (R : World → World → Prop) (x : World) :
    HasStrictPath R x 0 :=
  ⟨[], rfl, List.isChain_singleton x⟩

private theorem hasStrictPath_of_le {R : World → World → Prop} {x : World} {n m : ℕ}
    (h : n ≤ m) (hm : HasStrictPath R x m) : HasStrictPath R x n := by
  obtain ⟨tail, hlen, hchain⟩ := hm
  refine ⟨tail.take n, ?_, ?_⟩
  · rw [List.length_take, hlen, min_eq_left h]
  · simpa using hchain.take (n + 1)

/-- **Point depth.** The supremum in the extended natural numbers of the edge lengths of
finite strict paths starting at `x`. The value may be infinite even though each path counted
in the supremum is finite.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
noncomputable def pointDepth (R : World → World → Prop) (x : World) : ℕ∞ :=
  ⨆ n : {n : ℕ // HasStrictPath R x n}, (n.val : ℕ∞)

/-- A point has depth at least the natural number `n` exactly when a strict path of `n`
edges starts there.

Source: derived here from
[Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
theorem natCast_le_pointDepth_iff (R : World → World → Prop) (x : World) (n : ℕ) :
    (n : ℕ∞) ≤ pointDepth R x ↔ HasStrictPath R x n := by
  refine ⟨?_, fun h => le_iSup (fun m : {m : ℕ // HasStrictPath R x m} => (m.val : ℕ∞)) ⟨n, h⟩⟩
  intro h
  cases n with
  | zero => exact hasStrictPath_zero R x
  | succ n =>
    by_contra hn
    have hbound : pointDepth R x ≤ (n : ℕ∞) := by
      refine iSup_le fun m => ENat.natCast_le_natCast.mpr ?_
      exact Nat.lt_succ_iff.mp (lt_of_not_ge fun hm => hn (hasStrictPath_of_le hm m.property))
    exact (not_lt_of_ge hbound) ((ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)).trans_le h)

/-- Point depth equals `n` exactly when there is a strict path of `n` edges but none of
`n + 1` edges, both from that point.

Source: derived here from
[Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
theorem pointDepth_eq_natCast_iff (R : World → World → Prop) (x : World) (n : ℕ) :
    pointDepth R x = (n : ℕ∞) ↔ HasStrictPath R x n ∧ ¬ HasStrictPath R x (n + 1) := by
  constructor
  · intro heq
    refine ⟨(natCast_le_pointDepth_iff R x n).mp heq.ge, fun hnext => ?_⟩
    have hle := (natCast_le_pointDepth_iff R x (n + 1)).mpr hnext
    rw [heq] at hle
    exact Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp hle)
  · rintro ⟨hn, hnext⟩
    refine le_antisymm (iSup_le fun m => ENat.natCast_le_natCast.mpr ?_)
      ((natCast_le_pointDepth_iff R x n).mpr hn)
    exact Nat.lt_succ_iff.mp (lt_of_not_ge fun hm => hnext (hasStrictPath_of_le hm m.property))

/-- Point depth is infinite exactly when strict paths of every finite edge length start
at that point.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
theorem pointDepth_eq_top_iff (R : World → World → Prop) (x : World) :
    pointDepth R x = ⊤ ↔ ∀ n : ℕ, HasStrictPath R x n := by
  rw [ENat.eq_top_iff_forall_ge]
  exact forall_congr' fun n => natCast_le_pointDepth_iff R x n

/-- **Frame depth.** The supremum of the point depths for the accessibility relation `R`.
An empty world type has depth zero under the supremum convention.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
noncomputable def frameDepth (R : World → World → Prop) : ℕ∞ :=
  ⨆ x, pointDepth R x

/-- **Bimodal depth.** On a common world type, take the smaller of the two frame depths
computed separately for the two accessibility relations.

Source: [Á. Kurucz, *Combining modal logics*
(§3.4, author’s copy p. 33, before Theorem 34)][kurucz2007combiningmodal]. -/
noncomputable def bimodalDepth (R S : World → World → Prop) : ℕ∞ :=
  min (frameDepth R) (frameDepth S)

end Cslib.Modal.ClusterDepth
