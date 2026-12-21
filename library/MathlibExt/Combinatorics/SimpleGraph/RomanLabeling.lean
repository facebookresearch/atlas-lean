/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Roman dominating functions and the set of twos

A labeling uses zero, one, or two. Each required vertex labeled zero must have a neighbor
labeled two. Once the set of twos is fixed, all other labels can be chosen independently:
one exactly at required vertices without a two-neighbor and zero elsewhere.
-/

@[expose] public section

namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- **Roman domination on a specified set of vertices.** All labels lie in `{0,1,2}`.
A zero label on a required vertex must have an adjacent vertex labeled two. Taking the
required set to be the entire vertex set gives ordinary Roman domination.

Source: Alvarado, Dantas and Rautenbach, *Strong Equality of Roman and Weak Roman Domination in
Trees*, [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). Reference: J. D. Alvarado, S.
Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015). -/
def IsRomanOn (X : Set V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v ∈ X, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2

variable [DecidableEq V] [DecidableRel G.Adj]

/-- **Smallest labels with prescribed twos.** Give two to `D` and one to the required vertices
outside `D` with no neighbor in `D`. All others receive zero. This minimizes the labels
pointwise, not arbitrary nonmonotone prices for those labels.

Source: fixed-two-set form derived here from the Roman labeling definition in J. D. Alvarado, S.
Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def romanWithTwos (X D : Finset V) (v : V) : ℕ :=
  if v ∈ D then 2 else if v ∈ X ∧ ¬ ∃ u ∈ D, G.Adj v u then 1 else 0

/-- **Canonical fixed-two labels attain feasibility.** The vertices labeled two are
exactly the supplied set, including when vertices outside the required set serve as twos.

Source: proved here from J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of Roman
and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem romanWithTwos_spec (X D : Finset V) : G.IsRomanOn (X : Set V) (G.romanWithTwos X D) ∧
    ∀ v, G.romanWithTwos X D v = 2 ↔ v ∈ D := by
  have two (v : V) : G.romanWithTwos X D v = 2 ↔ v ∈ D := by
    unfold romanWithTwos; split <;> rename_i h
    · simp [h]
    · split <;> simp [h]
  refine ⟨⟨fun v => by unfold romanWithTwos; split <;> first | decide | split <;> decide,?_⟩,two⟩
  intro v required zero; change v ∈ X at required
  by_contra! none; have miss : ¬ ∃ u ∈ D, G.Adj v u := by
    rintro ⟨u,hu,adj⟩; exact none u adj ((two u).mpr hu)
  by_cases hv : v ∈ D <;> simp [romanWithTwos,hv,required,miss] at zero

/-- **The canonical labeling is pointwise minimal for fixed twos.** In particular it
never raises a nonnegatively weighted sum of labels. The result is about Roman labels,
not the distinct, weaker condition allowing transfer of a single unit after an attack.

Source: consequence derived here from the Roman labeling model of J. D. Alvarado, S. Dantas and
D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem romanWithTwos_le {X D : Finset V} {f : V → ℕ} (ok : G.IsRomanOn (X : Set V) f)
    (twos : ∀ v, v ∈ D ↔ f v = 2) (v : V) : G.romanWithTwos X D v ≤ f v := by
  unfold romanWithTwos; split
  next hv => exact ((twos v).mp hv).ge
  next =>
    split
    next one =>
      by_contra! small; obtain ⟨u,adj,e⟩ := ok.2 v one.1 (by omega)
      exact one.2 ⟨u,(twos u).mpr e,adj⟩
    next => exact Nat.zero_le _


/-- **The forced ones when the set of twos is fixed.** These are precisely the required
vertices outside `D` that have no neighbor in `D`. Isolated required vertices are included
unless they themselves carry two.

Source: fixed-two-set reformulation of J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong
Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015), [§1, p.
1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def romanForcedOnes (X D : Finset V) :=
  X.filter (fun v => v ∉ D ∧ ¬ ∃ u ∈ D, G.Adj v u)

/-- **The canonical weight counts twos twice and forced ones once.** This gives a
second, subset-based objective for the ordinary Roman number which charges even a vertex
that has no neighbor. Vertices outside the required set can still belong to `D`.

Source: derived here from the weight of a Roman function in J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem sum_romanWithTwos [Fintype V] (X D : Finset V) :
    (∑ v, G.romanWithTwos X D v) = 2*D.card + (G.romanForcedOnes X D).card := by
  have point (v) : G.romanWithTwos X D v =
      (if v ∈ D then 1 else 0) + (if v ∈ D then 1 else 0) +
      (if v ∈ G.romanForcedOnes X D then 1 else 0) := by
    by_cases m : v ∈ D
    · simp [romanWithTwos,romanForcedOnes,m]
    · simp [romanWithTwos,romanForcedOnes,m]
  simp only [point,Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter]; simp [two_mul]

/-- **Roman domination budget as a single choice of a set of twos.** On any finite
simple graph, a labeling of weight at most `K` exists precisely when some set of twos
and all its forced ones cost at most `K`. This does not assume the graph is a forest.

Source: subset characterization derived here from the Roman condition of J. D. Alvarado, S.
Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem exists_romanOn_le_iff [Fintype V] (X : Finset V) (K : ℕ) :
    (∃ f, G.IsRomanOn (X : Set V) f ∧ (∑ v, f v) ≤ K) ↔
      ∃ D : Finset V, 2*D.card + (G.romanForcedOnes X D).card ≤ K := by
  constructor
  · rintro ⟨f,ok,le⟩; let D := Finset.univ.filter (fun v => f v = 2)
    have exactTwo (v) : v ∈ D ↔ f v = 2 := by simp [D]
    refine ⟨D,?_⟩; rw [← G.sum_romanWithTwos]
    exact (Finset.sum_le_sum (fun v _ => G.romanWithTwos_le ok exactTwo v)).trans le
  · rintro ⟨D,le⟩; exact ⟨_,(G.romanWithTwos_spec X D).1,(G.sum_romanWithTwos X D).trans_le le⟩

end SimpleGraph
