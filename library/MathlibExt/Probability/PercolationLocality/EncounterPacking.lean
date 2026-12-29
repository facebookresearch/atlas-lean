/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EncounterBalls
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Counting all encounter centers without choosing an invariant packing -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

private theorem packing {V : Type*} (B : V → Finset V) (h : ∀ x, x ∈ B x) (X : Finset V) :
    ∃ P ⊆ X, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (B x) (B y)) ∧
      ∀ x ∈ X, ∃ y ∈ P, ¬Disjoint (B x) (B y) := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp, by simp⟩
  | @insert a X ha ih =>
    obtain ⟨P,hP,hpair,hcov⟩ := ih
    by_cases hex : ∃ y ∈ P, ¬Disjoint (B a) (B y)
    · exact ⟨P,hP.trans (Finset.subset_insert ..),hpair, fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun he => he ▸ hex) (hcov x)⟩
    · refine ⟨insert a P, Finset.insert_subset_insert _ hP, ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with ex | hxP <;>
          rcases Finset.mem_insert.mp hy with ey | hyP
        · exact (hne (ex.trans ey.symm)).elim
        · subst x; exact not_not.mp fun H => hex ⟨_,hyP,H⟩
        · subst y; exact Disjoint.symm (not_not.mp fun H => hex ⟨_,hxP,H⟩)
        · exact hpair _ hxP _ hyP hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨_,Finset.mem_insert_self .., Finset.not_disjoint_iff.mpr ⟨_,h _,h _⟩⟩
        · obtain ⟨y,hy,hxy⟩ := hcov x hx
          exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

/-- **Bound for all encounter centers.** A finite set $X$ of not necessarily separated encounter
centers has cardinality at most the number of terminals times the maximum size of a doubled ball.
Only existence of a finite packing is used, not an equivariant choice of one.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem all_encounter_count {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (J : SimpleGraph V) (X T : Finset V) (r N : ℕ)
    (hN : ∀ x ∈ X, (closedWalkBall G x (r + r)).card ≤ N)
    (hp : ∀ x ∈ X, ConnectedPatch J (closedWalkBall G x r : Set V) x)
    (hc : ∀ x ∈ X, ∀ t ∈ T, J.Reachable t x)
    (he : ∀ x ∈ X, ThreeTerminalBranches J (closedWalkBall G x r : Set V) T) :
    X.card ≤ T.card * N := by
  classical
  obtain ⟨P,hP,hpair,hcov⟩ := packing (fun x => closedWalkBall G x r)
    (fun x => mem_closedWalkBall.mpr ⟨.nil, Nat.zero_le r⟩) X
  have hle : P.card ≤ T.card := by
    by_cases hne : P.Nonempty
    · have H := connected_encounter_count J P T (fun x => (closedWalkBall G x r : Set V)) hne
        (fun x hx => hp x (hP hx))
        (fun x hx y hy hn => Finset.disjoint_coe.mpr (hpair x hx y hy hn))
        (fun x hx => hc x (hP hx)) (fun x hx => he x (hP hx))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let U x := closedWalkBall G x (r + r)
  have hU : X ⊆ P.biUnion U := by
    intro x hx
    obtain ⟨y, hy, ht⟩ := hcov x hx
    obtain ⟨z,hzx,hzy⟩ := Finset.not_disjoint_iff.mp ht
    obtain ⟨a, ha⟩ := mem_closedWalkBall.mp hzx
    obtain ⟨b, hb⟩ := mem_closedWalkBall.mp hzy
    refine Finset.mem_biUnion.mpr ⟨y,hy,mem_closedWalkBall.mpr ⟨a.reverse.append b, ?_⟩⟩
    simpa only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] using
      add_le_add ha hb
  calc X.card ≤ _ := Finset.card_le_card hU
       _ ≤ ∑ y ∈ P, (U y).card := Finset.card_biUnion_le
       _ ≤ ∑ _y ∈ P, N := Finset.sum_le_sum fun y hy => hN y (hP hy)
       _ = P.card * N := by rw [Finset.sum_const, nsmul_eq_mul]; norm_cast
       _ ≤ _ := Nat.mul_le_mul_right _ hle

end MathlibExt.Probability.PercolationLocality
