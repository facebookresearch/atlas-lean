/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Synchronizer
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-!
# Exclusive runs simulated by synchronous ones

Synchronous runs cannot break symmetry, so they cannot follow an exclusive run on the graph itself.
They follow one on the bipartite double cover instead, whose vertices are two copies of every vertex
and whose edges join a copy of a vertex to the other copy of each neighbor. Each side of the double
cover is an independent set, so an exclusive schedule can move one whole side and then the other,
and a synchronous machine whose vertices hold the states of both copies simulates that run. The
double cover may be disconnected, but each of its components covers the graph, and exclusive runs
lift to it, so a machine gives the graph and the component the same verdict.

## Main results

* `Decides.synchronous_of_exclusive`, `FlagDecides.synchronous_of_exclusive`: what is decided under
  exclusive selection and weak fairness is decided under synchronous selection.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type} {M : DistMachine Λ} {G : LabeledGraph Λ}

/-! ## Components of the bipartite double cover -/

/-- The projection of the bipartite double cover. -/
private def coverProj {V : Type} : V ⊕ V → V := Sum.elim id id

private theorem doubleCover_adj {V : Type} {G : SimpleGraph V} {x y : V ⊕ V} :
    G.bipartiteDoubleCover.Adj x y ↔ G.Adj (coverProj x) (coverProj y) ∧ x.isLeft ≠ y.isLeft := by
  rcases x with x | x <;> rcases y with y | y <;> simp [coverProj]

/-- A connected component of the bipartite double cover, labeled through the projection. -/
private def coverGraph (G : LabeledGraph Λ)
    (c : G.graph.G.bipartiteDoubleCover.ConnectedComponent) : LabeledGraph Λ where
  graph := { V := c, fin := inferInstance, G := c.toSimpleGraph }
  labeling x := G.labeling (coverProj x.1)
  connected := c.connected_toSimpleGraph

variable {c : G.graph.G.bipartiteDoubleCover.ConnectedComponent}

private theorem coverGraph_adj {x y : (coverGraph G c).graph.V} :
    (coverGraph G c).graph.G.Adj x y ↔
      G.graph.G.Adj (coverProj x.1) (coverProj y.1) ∧ x.1.isLeft ≠ y.1.isLeft :=
  doubleCover_adj

private theorem eq_of_coverProj_eq {V : Type} {x y : V ⊕ V} (h : coverProj x = coverProj y)
    (h' : x.isLeft = y.isLeft) : x = y := by
  rcases x with x | x <;> rcases y with y | y <;> simp_all [coverProj]

private theorem coverGraph_nbrCover (β : ℕ) (x : (coverGraph G c).graph.V) :
    NbrCover β (coverGraph G c) G (fun x => coverProj x.1) x where
  map _ hw := (coverGraph_adj.1 hw).1
  lift w' hw' := by
    have hadj : G.graph.G.bipartiteDoubleCover.Adj x.1
        (if x.1.isLeft then Sum.inr w' else Sum.inl w') := by
      rw [doubleCover_adj]
      by_cases h : x.1.isLeft = true
      · simpa [h, coverProj] using hw'
      · simp only [h, Bool.false_eq_true, ite_false]
        simpa [h, coverProj] using hw'
    refine ⟨⟨_, c.mem_supp_of_adj_mem_supp x.2 hadj⟩, hadj, ?_⟩
    by_cases h : x.1.isLeft = true <;> simp [h, coverProj]
  inj := Or.inr fun y hy z hz hyz => Subtype.ext <| eq_of_coverProj_eq hyz <| by
    have h1 := (coverGraph_adj.1 hy).2
    have h2 := (coverGraph_adj.1 hz).2
    revert h1 h2
    cases x.1.isLeft <;> cases y.1.isLeft <;> cases z.1.isLeft <;> simp

/-! ## Alternating the two sides -/

/-- The selections that move the two sides of the double cover in turn. -/
private def alternate (G : LabeledGraph Λ) (c : G.graph.G.bipartiteDoubleCover.ConnectedComponent)
    (t : ℕ) : Set (coverGraph G c).graph.V :=
  {x | x.1.isLeft = !t.bodd}

private theorem alternate_indep (t : ℕ) :
    ∀ x ∈ alternate G c t, ∀ y ∈ alternate G c t, ¬ (coverGraph G c).graph.G.Adj x y :=
  fun _ (hx : _ = _) _ (hy : _ = _) h => (coverGraph_adj.1 h).2 (hx.trans hy.symm)

private theorem alternate_infinite (x : (coverGraph G c).graph.V) (n : ℕ) :
    ∃ i ≥ n, x ∈ alternate G c i := by
  by_cases h : x.1.isLeft = true
  · exact ⟨2 * n, by omega, by change x.1.isLeft = _; simp [h]⟩
  · exact ⟨2 * n + 1, by omega, by change x.1.isLeft = _; simp [h]⟩

open Classical in
/-- The machine whose vertices hold the states of `M` at their two copies in the double cover, and
move them in turn. -/
private noncomputable abbrev pairs (M : DistMachine Λ) : DistMachine Λ where
  Q := M.Q × M.Q × Bool
  finite := inferInstance
  β := M.β
  βpos := M.βpos
  init l := (M.init l, M.init l, false)
  trans x N :=
    if x.2.2 then (x.1, M.trans x.2.1 (pushCount (fun y => y.1) N), false)
    else (M.trans x.1 (pushCount (fun y => y.2.1) N), x.2.1, true)
  accept := {x | x.1 ∈ M.accept ∧ x.2.1 ∈ M.accept}
  reject := {x | x.1 ∈ M.reject ∧ x.2.1 ∈ M.reject}
  disjoint := Set.disjoint_left.2 fun _ h h' => Set.disjoint_left.1 M.disjoint h.1 h'.1

/-- The synchronous run of `pairs M` holds the alternating run on the double cover. -/
private theorem pairs_inv (t : ℕ) :
    (∀ v, (run (pairs M) G (fun _ => Set.univ) t v).2.2 = t.bodd) ∧
    ∀ x : (coverGraph G c).graph.V, run M (coverGraph G c) (alternate G c) t x =
      if x.1.isLeft then (run (pairs M) G (fun _ => Set.univ) t (coverProj x.1)).1
      else (run (pairs M) G (fun _ => Set.univ) t (coverProj x.1)).2.1 := by
  induction t with
  | zero =>
    refine ⟨fun v => rfl, fun x => ?_⟩
    change M.init (G.labeling (coverProj x.1)) = if x.1.isLeft then
      M.init (G.labeling (coverProj x.1)) else M.init (G.labeling (coverProj x.1))
    rw [ite_self]
  | succ t ih =>
    obtain ⟨hphase, hrun⟩ := ih
    set C := run (pairs M) G (fun _ => Set.univ) t with hC
    have hstep : ∀ v, run (pairs M) G (fun _ => Set.univ) (t + 1) v =
        if t.bodd then ((C v).1, M.trans (C v).2.1 (neighborCount M G (fun w => (C w).1) v), false)
        else (M.trans (C v).1 (neighborCount M G (fun w => (C w).2.1) v), (C v).2.1, true) := by
      intro v
      have h1 : pushCount (fun y : (pairs M).Q => y.1) (neighborCount (pairs M) G C v) =
          neighborCount M G (fun w => (C w).1) v :=
        funext fun q => Fin.ext (pushCount_neighborCount (pairs M) (fun _ _ => rfl) q)
      have h2 : pushCount (fun y : (pairs M).Q => y.2.1) (neighborCount (pairs M) G C v) =
          neighborCount M G (fun w => (C w).2.1) v :=
        funext fun q => Fin.ext (pushCount_neighborCount (pairs M) (fun _ _ => rfl) q)
      rw [run_succ, ← hC, step_of_mem (Set.mem_univ v), ← h1, ← h2, ← hphase v]
    refine ⟨fun v => ?_, fun x => ?_⟩
    · rw [hstep v, Nat.bodd_succ]
      cases t.bodd <;> rfl
    · have hcount : ∀ D : G.graph.V → M.Q,
          (∀ y, (coverGraph G c).graph.G.Adj x y →
            run M (coverGraph G c) (alternate G c) t y = D (coverProj y.1)) →
          neighborCount M (coverGraph G c) (run M (coverGraph G c) (alternate G c) t) x =
            neighborCount M G D (coverProj x.1) :=
        fun D hD => neighborCount_eq_of_cover (coverGraph_nbrCover M.β x) hD
      rw [hstep, run_succ]
      have hx := hrun x
      cases hb : t.bodd <;> cases hl : x.1.isLeft
      · rw [step_of_notMem (by change ¬ (x.1.isLeft = !t.bodd); simp [hb, hl]), hx]
        simp [hl]
      · rw [step_of_mem (by change x.1.isLeft = !t.bodd; simp [hb, hl]), hx,
          hcount (fun w => (C w).2.1) fun y hy => ?_]
        · simp [hl]
        · have := (coverGraph_adj.1 hy).2
          rw [hrun y, hC]
          rw [hl] at this
          simp [this.symm]
      · rw [step_of_mem (by change x.1.isLeft = !t.bodd; simp [hb, hl]), hx,
          hcount (fun w => (C w).1) fun y hy => ?_]
        · simp [hl]
        · have := (coverGraph_adj.1 hy).2
          rw [hrun y, hC]
          rw [hl] at this
          simp [this.symm]
      · rw [step_of_notMem (by change ¬ (x.1.isLeft = !t.bodd); simp [hb, hl]), hx]
        simp [hl]

/-- A vertex of the double cover, in its component. -/
private def coverVertex (G : LabeledGraph Λ) (x : G.graph.V ⊕ G.graph.V) :
    (coverGraph G (G.graph.G.bipartiteDoubleCover.connectedComponentMk x)).graph.V :=
  ⟨x, rfl⟩

private theorem pairs_eventuallyIn {Y : Set M.Q}
    (h : ∀ c, EventuallyIn (run M (coverGraph G c) (alternate G c)) Y) :
    EventuallyIn (run (pairs M) G fun _ => Set.univ) {x | x.1 ∈ Y ∧ x.2.1 ∈ Y} := by
  classical
  choose I hI using h
  have := Fintype.ofFinite G.graph.V
  let J : G.graph.V ⊕ G.graph.V → ℕ := fun x =>
    I (G.graph.G.bipartiteDoubleCover.connectedComponentMk x)
  refine ⟨Finset.univ.sup J, fun i hi v => ⟨?_, ?_⟩⟩
  · have h1 := hI (G.graph.G.bipartiteDoubleCover.connectedComponentMk (Sum.inl v)) i
      ((Finset.le_sup (f := J) (Finset.mem_univ _)).trans hi) (coverVertex G (Sum.inl v))
    rw [(pairs_inv i).2] at h1
    simpa [coverProj, coverVertex] using h1
  · have h1 := hI (G.graph.G.bipartiteDoubleCover.connectedComponentMk (Sum.inr v)) i
      ((Finset.le_sup (f := J) (Finset.mem_univ _)).trans hi) (coverVertex G (Sum.inr v))
    rw [(pairs_inv i).2] at h1
    simpa [coverProj, coverVertex] using h1

private theorem pairs_visits {Y : Set M.Q} :
    Visits (run (pairs M) G fun _ => Set.univ) {x | x.1 ∈ Y ∨ x.2.1 ∈ Y} ↔
      ∃ c, Visits (run M (coverGraph G c) (alternate G c)) Y := by
  constructor
  · rintro ⟨i, v, hv | hv⟩
    · refine ⟨G.graph.G.bipartiteDoubleCover.connectedComponentMk (Sum.inl v), i,
        coverVertex G (Sum.inl v), ?_⟩
      rw [(pairs_inv i).2]
      simpa [coverProj, coverVertex] using hv
    · refine ⟨G.graph.G.bipartiteDoubleCover.connectedComponentMk (Sum.inr v), i,
        coverVertex G (Sum.inr v), ?_⟩
      rw [(pairs_inv i).2]
      simpa [coverProj, coverVertex] using hv
  · rintro ⟨c, i, x, hx⟩
    rw [(pairs_inv i).2] at hx
    refine ⟨i, coverProj x.1, ?_⟩
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inr hx

/-! ## The simulation -/

/-- Weakly fair exclusive runs on `G` lift to such runs on the components of the double cover. -/
private theorem exists_lift (M : DistMachine Λ) (G : LabeledGraph Λ)
    (c : G.graph.G.bipartiteDoubleCover.ConnectedComponent) :
    ∃ σ ∈ fairSchedules SelectionMode.exclusive FairnessMode.weak G.graph.V,
    ∃ τ ∈ fairSchedules SelectionMode.exclusive FairnessMode.weak (coverGraph G c).graph.V,
      (∀ Y, EventuallyIn (run M (coverGraph G c) τ) Y → ¬ EventuallyIn (run M G σ) Yᶜ) ∧
      ∀ Y, Visits (run M (coverGraph G c) τ) Y → Visits (run M G σ) Y := by
  obtain ⟨σ, hσ⟩ := fair_nonempty SelectionMode.exclusive FairnessMode.weak G.graph.V
  let π : (coverGraph G c).graph.V → G.graph.V := fun x => coverProj x.1
  obtain ⟨τ, hτ, h1, h2⟩ := exists_exclusive_schedule M (coverGraph G c) (fun i => π ⁻¹' σ i)
    (fun i x hx y hy hxy => by
      obtain ⟨v, hv⟩ := fair_permitted hσ i
      have hx' : π x ∈ σ i := hx
      have hy' : π y ∈ σ i := hy
      rw [hv] at hx' hy'
      have h3 := (coverGraph_adj.1 hxy).1
      rw [show coverProj x.1 = v from hx', show coverProj y.1 = v from hy'] at h3
      exact G.graph.G.irrefl h3)
    (fun x n => fair_exists_ge hσ (π x) n)
  have hrun : ∀ i, run M (coverGraph G c) (fun i => π ⁻¹' σ i) i = run M G σ i ∘ π :=
    run_comp_of_cover (coverGraph_nbrCover M.β) (fun _ => rfl) σ
  refine ⟨σ, hσ, τ, hτ, fun Y hY hY' => ?_, fun Y hY => ?_⟩
  · obtain ⟨I, hI⟩ := h1 Y hY
    obtain ⟨J, hJ⟩ := hY'
    let x : (coverGraph G c).graph.V := Classical.arbitrary _
    have h3 := hI (max I J) (le_max_left _ _) x
    rw [hrun] at h3
    exact hJ (max I J) (le_max_right _ _) (π x) h3
  · obtain ⟨i, x, hx⟩ := (h2 Y).1 hY
    rw [hrun] at hx
    exact ⟨i, π x, hx⟩

private theorem Decides.coverGraph_mem_iff {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.exclusive FairnessMode.weak L) : coverGraph G c ∈ L ↔ G ∈ L := by
  obtain ⟨σ, hσ, τ, hτ, h1, -⟩ := exists_lift M G c
  have hsub : ∀ {r : ℕ → G.graph.V → M.Q} {Y Z : Set M.Q}, Disjoint Y Z → EventuallyIn r Z →
      EventuallyIn r Yᶜ := by
    rintro r Y Z hd ⟨I, hI⟩
    exact ⟨I, fun i hi v hv => Set.disjoint_left.1 hd hv (hI i hi v)⟩
  constructor
  · intro hc
    by_contra hG
    exact h1 _ ((h _).1 hc τ hτ) (hsub M.disjoint ((h G).2 hG σ hσ))
  · intro hG
    by_contra hc
    exact h1 _ ((h _).2 hc τ hτ) (hsub M.disjoint.symm ((h G).1 hG σ hσ))

private theorem FlagDecides.coverGraph_mem_iff {Ya Yr : Set M.Q} {L : Set (LabeledGraph Λ)}
    (h : FlagDecides M Ya Yr SelectionMode.exclusive FairnessMode.weak L) :
    coverGraph G c ∈ L ↔ G ∈ L := by
  obtain ⟨σ, hσ, τ, hτ, -, h1⟩ := exists_lift M G c
  constructor
  · intro hc
    by_contra hG
    exact ((h G).2 hG σ hσ).2 (h1 _ ((h _).1 hc τ hτ).1)
  · intro hG
    by_contra hc
    exact ((h G).1 hG σ hσ).2 (h1 _ ((h _).2 hc τ hτ).1)

/-- **From exclusive to synchronous selection, stable consensus.** What a machine decides under
exclusive selection and weak fairness, a machine with the same counting bound decides under
synchronous selection and weak fairness. -/
theorem Decides.synchronous_of_exclusive {L : Set (LabeledGraph Λ)}
    (h : Decides M SelectionMode.exclusive FairnessMode.weak L) :
    ∃ M' : DistMachine Λ, M'.β = M.β ∧
      Decides M' SelectionMode.synchronous FairnessMode.weak L := by
  refine ⟨pairs M, rfl, fun G => ?_⟩
  constructor
  · intro hG σ hσ
    rw [fair_synchronous hσ]
    refine pairs_eventuallyIn fun c => ?_
    obtain ⟨τ, hτ, h1, -⟩ := exists_exclusive_schedule M (coverGraph G c) (alternate G c)
      alternate_indep alternate_infinite
    exact h1 _ ((h _).1 (h.coverGraph_mem_iff.2 hG) τ hτ)
  · intro hG σ hσ
    rw [fair_synchronous hσ]
    refine pairs_eventuallyIn fun c => ?_
    obtain ⟨τ, hτ, h1, -⟩ := exists_exclusive_schedule M (coverGraph G c) (alternate G c)
      alternate_indep alternate_infinite
    exact h1 _ ((h _).2 (fun hc => hG (h.coverGraph_mem_iff.1 hc)) τ hτ)

/-- **From exclusive to synchronous selection, by flags.** What a machine decides by flags under
exclusive selection and weak fairness, a machine with the same counting bound decides by flags under
synchronous selection and weak fairness. -/
theorem FlagDecides.synchronous_of_exclusive {Ya Yr : Set M.Q} {L : Set (LabeledGraph Λ)}
    (h : FlagDecides M Ya Yr SelectionMode.exclusive FairnessMode.weak L) :
    ∃ (M' : DistMachine Λ) (Ya' Yr' : Set M'.Q), M'.β = M.β ∧
      FlagDecides M' Ya' Yr' SelectionMode.synchronous FairnessMode.weak L := by
  refine ⟨pairs M, {x | x.1 ∈ Ya ∨ x.2.1 ∈ Ya}, {x | x.1 ∈ Yr ∨ x.2.1 ∈ Yr}, rfl, fun G => ?_⟩
  let c₀ : G.graph.G.bipartiteDoubleCover.ConnectedComponent :=
    G.graph.G.bipartiteDoubleCover.connectedComponentMk (Sum.inl (Classical.arbitrary _))
  constructor
  · intro hG σ hσ
    rw [fair_synchronous hσ, pairs_visits, pairs_visits]
    have key : ∀ c, Visits (run M (coverGraph G c) (alternate G c)) Ya ∧
        ¬ Visits (run M (coverGraph G c) (alternate G c)) Yr := by
      intro c
      obtain ⟨τ, hτ, -, h1⟩ := exists_exclusive_schedule M (coverGraph G c) (alternate G c)
        alternate_indep alternate_infinite
      rw [← h1, ← h1]
      exact (h _).1 (h.coverGraph_mem_iff.2 hG) τ hτ
    exact ⟨⟨c₀, (key c₀).1⟩, fun ⟨c, hc⟩ => (key c).2 hc⟩
  · intro hG σ hσ
    rw [fair_synchronous hσ, pairs_visits, pairs_visits]
    have key : ∀ c, Visits (run M (coverGraph G c) (alternate G c)) Yr ∧
        ¬ Visits (run M (coverGraph G c) (alternate G c)) Ya := by
      intro c
      obtain ⟨τ, hτ, -, h1⟩ := exists_exclusive_schedule M (coverGraph G c) (alternate G c)
        alternate_indep alternate_infinite
      rw [← h1, ← h1]
      exact (h _).2 (fun hc => hG (h.coverGraph_mem_iff.1 hc)) τ hτ
    exact ⟨⟨c₀, (key c₀).1⟩, fun ⟨c, hc⟩ => (key c).2 hc⟩

end Cslib.DistributedAutomataSchedulers
