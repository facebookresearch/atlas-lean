/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import CSLibExt.Computability.Languages.SingleRotationParseMarginalOrientations
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionsDyckPolygons
import Mathlib.Tactic

/-! # Consensus parse spans with compulsory brackets -/

@[expose] public section
namespace BracketVote
open Finset

/-- **A partial bracketing contains no crossing intervals in its inventory.**
A span is recorded by its start and exclusive end. The supplied universe can restrict
which spans are eligible, for example to nontrivial spans of one word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered parse spans. Partial consensus is local. Defined here. -/
abbrev Cross (u v : Nat × Nat) := RotationDeck.crosses u v

/-- **A consistent inventory has no two crossing members.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
parent and child spans. This partial inventory is local. Defined here. -/
abbrev Consistent (S : Finset (Nat × Nat)) := MetaMathlibExt.IsNoncrossingDiagonalSet S

private theorem consistent_iff {S : Finset (Nat × Nat)} :
    Consistent S ↔ ∀ u ∈ S, ∀ v ∈ S, ¬Cross u v := by
  constructor
  · intro h u hu v hv c
    exact c.elim (h u hu v hv) (h v hv u hu)
  · intro h u hu v hv c
    exact h u hu v hv (Or.inl c)

open scoped Classical in
/-- **Weighted votes determine the constrained consensus loss and every minimizing inventory.**
For finitely many noncrossing ballots with nonnegative integer weights, minimize weighted
span disagreement on a finite eligible universe containing the mandatory spans.
Mandatory spans may cross some strict-majority spans but not each other. Include
all unblocked strict majorities and exclude every optional strict minority. The
remaining tied spans may be added exactly when consistency is retained. Compared
with the unconstrained minimum, one pays the vote margin for every forced minority
and for every strict majority blocked by a mandatory span.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered parse shapes. The constrained median characterization is local. Proved here. -/
theorem medians {I : Type*} [Fintype I] (V K : Finset (Nat × Nat)) (pin : K ⊆ V)
    (ok : Consistent K) (T : I → Finset (Nat × Nat)) (valid : ∀ i, Consistent (T i)) (w : I → Nat) :
    let yes := fun v => ∑ i,if v ∈ T i then w i else 0; let W := ∑ i,w i
    let no := fun v => W-yes v; let blocked := fun v => ∃ u ∈ K,Cross v u
    let can := fun S => K ⊆ S ∧ S ⊆ V ∧ Consistent S
    let keep := K ∪ V.filter (fun v => ¬blocked v ∧ no v < yes v)
    let loss := fun (S : Finset (Nat × Nat)) => ∑ i,w i*∑ v ∈ V,if (v ∈ S) ↔ (v ∈ T i) then 0 else 1
    let floor' := ∑ v ∈ V,min (yes v) (no v)
    let fee := ∑ v ∈ V,if v ∈ K then no v-yes v else if blocked v then yes v-no v else 0
    can keep ∧ loss keep=floor'+fee ∧
      (∀ S,can S → floor'+fee ≤ loss S) ∧
      ∀ S,can S → (loss S=floor'+fee ↔ keep ⊆ S ∧ ∀ v ∈ S,v ∉ K → no v ≤ yes v) := by
  classical
  intro yes W no blocked can keep loss floor' fee
  have split (v) : yes v+no v=W := by
    have le : yes v ≤ W := sum_le_sum (fun i _ => by split <;> omega)
    dsimp [no]; omega
  have crossSymm {u v} : Cross u v → Cross v u := fun h => Or.symm h
  have compatible {u v} (a : no u < yes u) (b : no v < yes v) : ¬Cross u v := by
    intro c; have dis (i) : ¬(u ∈ T i ∧ v ∈ T i) :=
      fun h => consistent_iff.mp (valid i) u h.1 v h.2 c
    have le : yes u+yes v ≤ W := by
      dsimp only [yes,W]; rw [←sum_add_distrib]; apply sum_le_sum; intro i _
      by_cases p : u ∈ T i <;> by_cases q : v ∈ T i <;> simp_all
    have l := split u; have r := split v; omega
  have freeK {v} (m : v ∈ K) : ¬blocked v :=
    fun ⟨u,um,h⟩ => consistent_iff.mp ok v m u um h
  have feasible : can keep := by
    refine ⟨subset_union_left,union_subset pin (filter_subset ..),consistent_iff.mpr ?_⟩
    intro u um v vm
    rcases mem_union.mp um with uK|uA <;> rcases mem_union.mp vm with vK|vA
    · exact consistent_iff.mp ok u uK v vK
    · exact fun h => (mem_filter.mp vA).2.1 ⟨u,uK,crossSymm h⟩
    · exact fun h => (mem_filter.mp uA).2.1 ⟨v,vK,h⟩
    · exact compatible (mem_filter.mp uA).2.2 (mem_filter.mp vA).2.2
  let bill (S : Finset (Nat × Nat)) (v : Nat × Nat) := if v ∈ S then no v else yes v
  have expand (S) : loss S=∑ v ∈ V,bill S v := by
    dsimp only [loss]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro v _
    have complement : (∑ i,if v ∉ T i then w i else 0)+yes v=W := by
      dsimp only [yes,W]; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> omega
    by_cases m : v ∈ S
    · simp only [m,true_iff,bill,ite_true,mul_ite,mul_zero,mul_one];
      have eq := split v; simp only [ite_not] at complement; omega
    · simp [bill,m,yes,mul_ite]
  have cost (v) (m : v ∈ V) : bill keep v=min (yes v) (no v)+
      (if v ∈ K then no v-yes v else if blocked v then yes v-no v else 0) := by
    by_cases p : v ∈ K <;> by_cases q : blocked v <;> by_cases r : no v < yes v <;>
      simp [bill,keep,p,q,r,m] <;> omega
  have best : loss keep=floor'+fee := by
    rw [expand]; dsimp [floor',fee]; rw [←sum_add_distrib]; exact sum_congr rfl cost
  have point {S} (s : can S) {v} (m : v ∈ V) : bill keep v ≤ bill S v := by
    by_cases k : v ∈ K
    · simp [bill,keep,k,s.1 k]
    · by_cases block : blocked v
      · obtain ⟨u,um,c⟩ := block
        have vx : v ∉ S := fun vm => consistent_iff.mp s.2.2 v vm u (s.1 um) c
        have bad : blocked v := ⟨u,um,c⟩; simp [bill,keep,k,bad,vx]
      · by_cases vm : v ∈ S <;> by_cases le : no v < yes v <;>
          simp [bill,keep,m,k,block,vm,le] <;> omega
  refine ⟨feasible,best,?_,?_⟩
  · intro S s; rw [←best,expand,expand]; exact sum_le_sum (fun v m => point s m)
  · intro S s; rw [←best,expand,expand]; constructor
    · intro h; have every := (sum_eq_sum_iff_of_le (fun v m => point s m)).1 h.symm
      constructor
      · intro v m; rcases mem_union.mp m with k|vA
        · exact s.1 k
        · obtain ⟨vV,b,lt⟩ := mem_filter.mp vA; by_contra miss
          have e := every v vV; simp [bill,keep,vV,b,lt,miss] at e; omega
      · intro v vm k; have e := every v (s.2.1 vm); by_contra! lt
        simp [bill,keep,k,vm] at e; omega
    · rintro ⟨contains,nomin⟩; apply sum_congr rfl; intro v m
      by_cases vm : v ∈ S <;> by_cases km : v ∈ keep <;> simp only [bill,vm,km,ite_true,ite_false]
      · have off : v ∉ K := fun h => km (mem_union_left _ h)
        have b : ¬blocked v := fun ⟨u,um,c⟩ => consistent_iff.mp s.2.2 v vm u (s.1 um) c
        have le := nomin v vm off; simp [keep,m,off,b] at km; omega
      · exact (vm (contains km)).elim

end BracketVote
