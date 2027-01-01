/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ActiveList
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RealSegments

/-!
# The edge list and the real drawing

For a well-formed instance, feasibility is equivalent to a natural
coordinate chart on its list of edges. In the extension to all vertices
we place isolated vertices at distinct negative abscissas.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {i : RectilinearPlanarityInstance}

/-- A drawing of a well-formed instance yields a real chart of the listed pairs. -/
theorem RectilinearPlanarityFeasible.chart (h : RectilinearPlanarityFeasible i)
    (hw : WellFormed i) : ∃ p : ℕ → ℝ × ℝ, Chart (Listed i.2) p := by
  obtain ⟨f,hf⟩ := h
  by_cases hn : 0 < i.1
  · let g := fun a => if h : a < i.1 then (⟨a,h⟩ : Fin i.1) else ⟨0,hn⟩
    have val (a) (ha : a < i.1) : (g a).val = a := by simp [g, ha]
    have bound {a b} (he : Listed i.2 a b) (v) (hv : v = a ∨ v = b) : (g v).val = v := by
      obtain ⟨ha,hb,_⟩ := hw.2 (a,b) he
      rcases hv with rfl | rfl
      · exact val _ ha
      · exact val _ hb
    refine ⟨f ∘ g, hf.chart ?_ ?_⟩
    · intro a b he
      obtain ⟨ha,hb,hab,_⟩ := hw.2 (a,b) he
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun e => hab ((val a ha).symm.trans ((congrArg Fin.val e).trans (val b hb))),
        .inl (by rw [val a ha, val b hb]; exact he)⟩
    · intro a b c d he hg v w hv hw e
      exact (bound he v hv).symm.trans ((congrArg Fin.val e).trans (bound hg w hw))
  · have no {a b} (he : Listed i.2 a b) : False := hn (Nat.zero_lt_of_lt (hw.2 (a,b) he).1)
    exact ⟨fun _ => (0,0), fun _ _ he => (no he).elim, fun _ _ _ _ he => (no he).elim⟩

/-- A natural coordinate chart on all listed pairs suffices for
feasibility of the instance, even if its edge list has repetitions. -/
theorem Chart.feasible {p : ℕ → ℕ × ℕ} (h : Chart (Listed i.2) p) :
    RectilinearPlanarityFeasible i := by
  classical
  let g := Graph i
  let active (a : Fin i.1) := ∃ b, g.Adj a b
  let q := Prod.map (Nat.cast : ℕ → ℝ) (Nat.cast : ℕ → ℝ) ∘ p ∘ Fin.val (n := i.1)
  let f (a : Fin i.1) : ℝ × ℝ := if active a then q a else (-(a.val : ℝ) - 1, 0)
  have hp : Chart g.Adj (p ∘ Fin.val) := by
    apply h.pull
    · intro a b he
      rw [show g = Graph i from rfl, Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at he
      exact he.2
    · exact fun _ _ _ _ _ _ _ _ _ _ => Fin.ext
  have hq : Chart g.Adj q :=
    hp.map ((Nat.strictMono_cast (α := ℝ)).strictMonoOn Set.univ)
      (by simp)
  have act {a b} (he : g.Adj a b) : f a = q a := ite_eq_left (show active a from ⟨b, he⟩)
  have chart : Chart g.Adj f := by
    constructor
    · intro a b he
      rw [act he, act he.symm]
      exact hq.axis he
    · intro a b c d he hg
      rw [compatible_iff, act he, act he.symm, act hg, act hg.symm]
      exact compatible_iff.mp (hq.meet he hg)
  have nonneg {a b} (he : g.Adj a b) : 0 ≤ (f a).1 := by
    rw [act he]
    exact Nat.cast_nonneg _
  have neg {a} (ha : ¬ active a) : (f a).1 < 0 := by
    simp only [f, ite_eq_right ha]
    exact sub_neg.mpr (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) zero_lt_one)
  refine ⟨f, chart.drawing ?_ ?_⟩
  · intro a b hab
    by_cases ha : active a <;> by_cases hb : active b
    · exact chart.inj ha.choose_spec hb.choose_spec (.inl rfl) (.inl rfl) hab
    · exact ((neg hb).not_ge (hab ▸ nonneg ha.choose_spec)).elim
    · exact ((neg ha).not_ge (hab.symm ▸ nonneg hb.choose_spec)).elim
    · apply Fin.ext
      simpa [f, ha, hb] using congrArg Prod.fst hab
  · intro a b he v hv
    by_contra hn
    exact (neg hn).not_ge ((le_min (nonneg he) (nonneg he.symm)).trans hv.1.1)

/-- A well-formed instance is feasible exactly when its list of edges
has a chart with natural coordinates. -/
theorem WellFormed.feasible_iff (hw : WellFormed i) :
    RectilinearPlanarityFeasible i ↔ ∃ p : ℕ → ℕ × ℕ, Chart (Listed i.2) p := by
  refine ⟨fun h => ?_, fun ⟨_,hp⟩ => hp.feasible⟩
  obtain ⟨_,hp⟩ := h.chart hw
  obtain ⟨q,hq,_⟩ := hp.rank
  exact ⟨q,hq⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
