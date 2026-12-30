/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TriangleIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Summing a two-slot shared hazard by first label and blocker

Count the first label, then one of its possible blockers, then the remaining labels in the
join. The second family is allowed to depend on that blocker. This does not require a
pointwise bound on the intersection of the blocker sets of the two specified labels.
-/

@[expose] public section

namespace FourFiveColouring

namespace JointHazard

open Finset TriangleIncidence

/- If the first label ranges over `A`, with at most `d` blocker choices per label, and the
remaining incidence fibre at a fixed first label and blocker has at most `m` rows, the total
number of shared-blocker incidences over `J` is at most `|A| d m`. -/
private theorem count_by_first {T E B : Type*} [DecidableEq E] [DecidableEq B]
    (J : Finset T) (a b : T → E) (K L : E → Finset B) (A : Finset E) {d m : ℕ}
    (ha : ∀ p ∈ J, a p ∈ A) (hd : ∀ e ∈ A, (K e).card ≤ d)
    (hf : ∀ e ∈ A, ∀ v ∈ K e, (J.filter fun p => a p = e ∧ v ∈ L (b p)).card ≤ m) :
    (∑ p ∈ J, (K (a p) ∩ L (b p)).card) ≤ A.card * d * m := by
  classical
  rw [← sum_fiberwise_of_maps_to ha (fun p => (K (a p) ∩ L (b p)).card)]
  calc
    _ ≤ ∑ _e ∈ A, d * m := by
      refine sum_le_sum fun e he => ?_
      calc
        _ = ∑ p ∈ J with a p = e, ∑ v ∈ K e, if v ∈ L (b p) then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(mem_filter.mp hp).2]
          simp
        _ = ∑ v ∈ K e, (J.filter fun p => a p = e ∧ v ∈ L (b p)).card := by
          rw [sum_comm]
          simp only [sum_boole,Nat.cast_id,filter_filter]
        _ ≤ ∑ _v ∈ K e, m := sum_le_sum fun v hv => hf e he v hv
        _ ≤ _ := by simpa using Nat.mul_le_mul_right m (hd e he)
    _ = _ := by simp [Nat.mul_assoc]

/-- **Labels incident to an original vertex.** For the finite catalogue $H$, the labels at anchor
$x$ form the union over $u$ of the labels owning the edge $xu$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def atAnchor {V C E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Chart E V C) (H : Finset E) (x : V) := univ.biUnion (G.edge H x)

/-- **Bounding the number of labels at an anchor.** On $n$ original vertices, if each support
coordinate has degree at most $d$ in $H$, then at most $nd$ labels of $H$ are incident to $x$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_atAnchor {V C E : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [DecidableEq E]
    (G : Chart E V C) (H : Finset E) (x : V) {d : ℕ} (hc : G.Cap H d) :
    (atAnchor G H x).card ≤ Fintype.card V * d := by
  simpa only [atAnchor,card_univ] using card_biUnion_le_card_mul univ _ d
    (fun u _ => G.edge_le H hc x u)

end JointHazard

attribute [inherit_doc JointHazard.atAnchor] JointHazard.atAnchor.eq_1

end FourFiveColouring
