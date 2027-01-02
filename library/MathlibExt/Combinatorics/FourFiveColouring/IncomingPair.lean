/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.NibbleSquareEnvelope
public import MathlibExt.Combinatorics.FourFiveColouring.RawPromotion
public import MathlibExt.Combinatorics.FourFiveColouring.SiblingHistory

public import MathlibExt.Combinatorics.FourFiveColouring.CrossActivation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Receiving-scale charges for rejected promotion attempts and for distinct fresh single
blockers. An unordered pair can be used in either orientation, but never twice as a single bit. -/

@[expose] public section

namespace FourFiveColouring

namespace IncomingPair

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare OutsideSandwich TrackedRows
open GroupedMoment OneRoundMarginal HistoryUnion unitInterval

/-- **Marks accompanied by a distinct outside activation.** For slot set $S$, outside set $O$ and
active set $X$, take $g\in S\cap X$ for which some $h\in O\cap X$ is different from $g$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def failed {E : Type*} [DecidableEq E] (S O X : Finset E) :=
  (S ∩ X).filter fun g => ∃ h ∈ O ∩ X, h ≠ g

private theorem failed_le {E : Type*} [DecidableEq E] (S O X : Finset E) :
    (failed S O X).card ≤ 2 * ((CrossActivation.pairs S O).filter (· ⊆ X)).card := by
  classical
  let J := (CrossActivation.pairs S O).filter (· ⊆ X)
  have sub : failed S O X ⊆ J.biUnion id := by
    intro g hg
    obtain ⟨hs,h,ho,hne⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨{g,h},mem_filter.mpr ⟨CrossActivation.mem_pairs.mpr
      ⟨g,(mem_inter.mp hs).1,h,(mem_inter.mp ho).1,hne.symm,rfl⟩,
      insert_subset (mem_inter.mp hs).2 (singleton_subset_iff.mpr (mem_inter.mp ho).2)⟩,
      mem_insert_self ..⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul J id 2 ?_).trans_eq (Nat.mul_comm ..))
  intro S hs
  obtain ⟨g,_,h,_,hne,rfl⟩ := CrossActivation.mem_pairs.mp (mem_filter.mp hs).1
  exact (card_pair hne).le

/-- **Incoming losses from distinct single blockers.** For an available root in an eligible
matching history on $n\geq2$ vertices with at most $n$ colours, take grade $j=0,1$ and independent
flags at rate $q$. With $W$ rows, slot cap $P$ and square blocker scale $d$, the count of marked
slots accompanied by a distinct activated outside blocker reaches twice the logarithmic quadratic
cutoff with budgets $9Wdq^2,6qdP+2P$ with probability at most $n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem distinct_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : Label V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 1) (q : I) :
    let n := Fintype.card V
    let J := stratum B M H e j
    let S := slots e M
    let K := killers (chart V C).support (system B) M H
    let O := fun U => outside K e (S U)
    let P := slotCap n j
    let d := SquareProxy.D n
    let r := SharedAsymptotic.order n
    let m := (J.card : ℝ) * 3 * (3 * d : ℕ) * (q : ℝ) ^ 2
    let c := (q : ℝ) * ((3*d*P + 3*(d*P) : ℕ) : ℝ) + 2 * P
    mass (atom q) (fun ω => 2 * cutoff 2 r m c ≤
      ∑ U ∈ J, ((failed (S U) (O U) (H ∩ raw ω)).card : ℝ)) ≤ 1 / (n : ℝ) ^ 10 := by
  classical
  intro n J S K O P d r m c
  have hpos : 0 < n := by dsimp [n]; omega
  have h2 : j ≤ 2 := by omega
  have hne : j ≠ 2 := by omega
  have left (i : Finset (Label V C)) (hi : i ∈ J) : (S i).card ≤ 3 := by
    rw [show (S i).card = 3-j from slot_card hi]; omega
  have right (i : Finset (Label V C)) (hi : i ∈ J) : (O i).card ≤ 3*d :=
    outside_size B M H hm hk e j hi
  have cov (g : Label V C) (_ : g ∈ H)
      (_ : Disjoint ((chart V C).support e) ((chart V C).support g)) :
      ((K e ∩ K g).card : ℝ) ≤ d := by
    apply Nat.cast_le.mpr ((card_le_card inter_subset_left).trans ?_)
    refine (card_le_card (killers_subset B H M hm e)).trans ?_
    exact (JointOverlap.blockers_size (OldColouring.degree_le_two hm) hk H e).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  have capO (g : Label V C) : (J.filter fun U => g ∈ O U).card ≤ d*P := by
    have h := outside_cap B M H hm hk hpos e he (hel e he).1 j h2 d (Nat.cast_nonneg _) cov g
    simp only [columnCap,ite_eq_right hne] at h
    exact_mod_cast h
  have tt := CrossActivation.tail J S O left right (fun g => slot_bound B M H hm hk hpos e g j h2)
    capO raw (atom q) (fun _ => MeasureTheory.measureReal_nonneg) q.2.1 (raw_law q) r
  let F := fun U => CrossActivation.pairs (S U) (O U)
  have ok (ω : Label V C → Bool) : (∑ U ∈ J, ((failed (S U) (O U) (H ∩ raw ω)).card : ℝ)) ≤
      2 * count J F (fun _ => 1) (raw ω) := by
    unfold count
    simp only [one_mul,mul_sum]
    apply sum_le_sum
    intro U _
    have hh := failed_le (S U) (O U) (H ∩ raw ω)
    have sub : ((F U).filter (· ⊆ H ∩ raw ω)) ⊆ (F U).filter (· ⊆ raw ω) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans inter_subset_right⟩
    exact_mod_cast hh.trans (Nat.mul_le_mul_left 2 (card_le_card sub))
  refine le_trans ?_ (tt.trans (SharedAsymptotic.failure_le hn))
  unfold mass
  refine sum_le_sum fun ω _ => ?_
  split
  · rename_i h
    split
    · rfl
    · rename_i hnot
      change ¬ cutoff 2 r m c ≤ count J F (fun _ => 1) (raw ω) at hnot
      linarith only [h,ok ω,lt_of_not_ge hnot]
  · split <;> first | exact MeasureTheory.measureReal_nonneg | rfl

end IncomingPair

end FourFiveColouring
