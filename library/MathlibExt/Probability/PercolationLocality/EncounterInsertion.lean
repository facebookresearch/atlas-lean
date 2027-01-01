/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.EncounterProbability
public import MathlibExt.Probability.PercolationLocality.FinitePatterns

/-! # Inserting the bonds of a ball to join three different high-reaching clusters -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation SimpleGraph
open scoped NNReal

/-- **Target hit by an open component.** The open root cluster contains at least one member
of the deterministic vertex set $S$, with no restriction on the connecting path.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def targetHit {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) : Set (Sym2 V → Bool) :=
  {ω | ∃ z ∈ S, z ∈ gcluster G ω x}

/-- **A target hit is a finite-witness event.** It suffices that the cluster contains a finite
set meeting the target $S$: a single vertex always witnesses a hit.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem targetHit_eq_witness {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) :
    targetHit G S x = clusterWitness G x (fun T => ∃ z ∈ T, z ∈ S) := by
  classical
  ext ω
  constructor
  · rintro ⟨z,hz,hr⟩
    exact ⟨{z},⟨z,Finset.mem_singleton_self _,hz⟩,fun u hu => (Finset.mem_singleton.mp hu) ▸ hr⟩
  · rintro ⟨T,⟨z,hz,hs⟩,hT⟩; exact ⟨z,hs,hT z hz⟩

/-- **Three high clusters become one encounter.** If three vertices $x,y,z$ inside the ball are
in pairwise distinct open components, all hitting a target outside the ball, forcing all internal
bonds open joins them. Deleting the ball afterwards still separates their three high terminals.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem encounter_after_filling {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (D : V → V → ℝ) (o : V) (r : ℕ) (a : ℝ) (S : Set V)
    (hs : ∀ z ∈ S, a ≤ D o z ∧ z ∉ closedWalkBall G o r) (x y : V)
    (hx : x ∈ closedWalkBall G o r) (hy : y ∈ closedWalkBall G o r)
    (ω : Sym2 V → Bool) (ho : ω ∈ targetHit G S o) (h₁ : ω ∈ targetHit G S x)
    (h₂ : ω ∈ targetHit G S y) (hn₁ : x ∉ gcluster G ω o) (hn₂ : y ∉ gcluster G ω x)
    (hn₃ : y ∉ gcluster G ω o) : let F := (closedWalkBall G o r).sym2
    HighEncounter G (openSubgraph G (fixPattern F (fun _ => true) ω)) D r a o := by
  classical
  let B := closedWalkBall G o r
  let F := B.sym2
  let η := fixPattern F (fun _ => true) ω
  let J := openSubgraph G η
  let H := openSubgraph G ω
  have he {u v : V} (hu : u ∈ B) (hv : v ∈ B) (h : G.Adj u v) : J.Adj u v := by
    have hm : s(u,v) ∈ F := Finset.mem_sym2_iff.mpr (fun z hz =>
      (Sym2.mem_iff.mp hz).elim (fun eq => eq ▸ hu) (fun eq => eq ▸ hv))
    exact ⟨⟨dite_eq_left hm,h.ne⟩,h⟩
  have hpatch : ConnectedPatch J (B : Set V) o := connected_patch_of_ball_edges G J o r
    (fun _ hu _ hv ha => he hu hv ha)
  have hle : H ≤ J := by
    intro u v h
    refine ⟨⟨?_,h.1.2⟩,h.2⟩
    change η s(u,v) = true
    by_cases hm : s(u,v) ∈ F
    · exact dite_eq_left hm
    · exact (dite_eq_right hm).trans h.1.1
  have hoff : withinGraph J (B : Set V)ᶜ ≤ H := by
    intro u v h
    obtain ⟨hj,hu,_⟩ := withinGraph_adj.mp h
    have hm : s(u,v) ∉ F := fun hi => hu (Finset.mem_sym2_iff.mp hi u (Sym2.mem_mk_left ..))
    have hb : η s(u,v) = ω s(u,v) := dite_eq_right hm
    exact ⟨⟨hb.symm.trans hj.1.1,hj.1.2⟩,hj.2⟩
  have hroot (z : V) (hz : z ∈ B) : J.Reachable o z :=
    (hpatch.2 z hz).symm.mono (show withinGraph J (B : Set V) ≤ J from inf_le_left)
  obtain ⟨u,hu,hou⟩ := ho
  obtain ⟨v,hv,hxv⟩ := h₁
  obtain ⟨w,hw,hyw⟩ := h₂
  refine (highEncounter_iff (G := G)).mpr ⟨hpatch,u,v,w,⟨hou.mono hle,hs u hu⟩,
    ⟨(hroot x hx).trans (hxv.mono hle),hs v hv⟩,⟨(hroot y hy).trans (hyw.mono hle),hs w hw⟩,
    fun h => hn₁ (hou.trans ((h.mono hoff).trans hxv.symm)),
    fun h => hn₂ (hxv.trans ((h.mono hoff).trans hyw.symm)),
    fun h => hn₃ (hou.trans ((h.mono hoff).trans hyw.symm))⟩

end MathlibExt.Probability.PercolationLocality
