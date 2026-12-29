/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SphericalDrawing

open Graph

noncomputable section

namespace SphericalDrawingTest

private abbrev pointGraph : Graph Unit Empty := Graph.noEdge Set.univ Empty

private def isolatedVertex : pointGraph.vertexSet := ⟨(), Set.mem_univ _⟩

private def isolatedDrawing (p : DrawingSphere) : SphericalDrawing pointGraph where
  finite_vertices := Set.toFinite _
  finite_edges := Set.toFinite _
  vertex := ⟨fun _ => p, fun _ _ _ => Subsingleton.elim _ _⟩
  edgeTrace e := e.val.elim
  edgeTrace_spec e := e.val.elim
  vertex_mem_edgeTrace e _ := e.val.elim
  edgeTrace_inter_subset {e} := e.val.elim

-- The carrier includes isolated vertices, and no face contains one.
example (p : DrawingSphere) : p ∈ (isolatedDrawing p).carrier :=
  Set.mem_union_left _ ⟨isolatedVertex, rfl⟩

example (p : DrawingSphere) {F : Set DrawingSphere} (hF : F ∈ (isolatedDrawing p).faces) :
    p ∉ F := by
  rcases hF with ⟨x, _, rfl⟩
  intro hp
  exact connectedComponentIn_subset _ _ hp (Set.mem_union_left _ ⟨isolatedVertex, rfl⟩)

-- A Jordan curve with a marked point realizes the one-loop bouquet.
private abbrev oneLoop : Graph Unit Unit := Graph.bouquet () Set.univ

private noncomputable abbrev LoopCircle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private def oneLoopDrawing (c : LoopCircle → DrawingSphere) (hc : Continuous c)
    (hi : Function.Injective c) (q : LoopCircle) : SphericalDrawing oneLoop where
  finite_vertices := Set.toFinite _
  finite_edges := Set.toFinite _
  vertex := ⟨fun _ => c q, fun _ _ _ => Subsingleton.elim _ _⟩
  edgeTrace _ := Set.range c
  edgeTrace_spec e := by
    let v : oneLoop.vertexSet := ⟨(), by simp [oneLoop, Graph.bouquet, Graph.banana]⟩
    refine ⟨v, v, ?_, Or.inr ⟨rfl, c, hc, hi, ⟨q, rfl⟩, rfl⟩⟩
    simp [oneLoop, v]
  vertex_mem_edgeTrace e v := by
    change c q ∈ Set.range c ↔ _
    simp [oneLoop, Subsingleton.elim v.val (), show c q ∈ Set.range c from ⟨q, rfl⟩]
  edgeTrace_inter_subset {e f} h := (h (Subsingleton.elim e f)).elim

example (c : LoopCircle → DrawingSphere) (hc : Continuous c) (hi : Function.Injective c)
    (q : LoopCircle) (e : oneLoop.edgeSet) : (oneLoopDrawing c hc hi q).edgeTrace e = Set.range c :=
  rfl

-- Two simple arcs sharing both ends realize a graph with two parallel edges.
private abbrev twoParallel : Graph Bool Bool := Graph.banana false true Set.univ

private def leftVertex : twoParallel.vertexSet := ⟨false, by simp [twoParallel, Graph.banana]⟩

private def rightVertex : twoParallel.vertexSet := ⟨true, by simp [twoParallel, Graph.banana]⟩

private def parallelVertex (a : unitInterval → DrawingSphere) (ha : Function.Injective a) :
    twoParallel.vertexSet ↪ DrawingSphere where
  toFun v := if v.val then a 1 else a 0
  inj' := by
    intro u v h
    apply Subtype.ext
    have h01 : a 0 ≠ a 1 := fun h' => zero_ne_one (ha h')
    change (if u.val then a 1 else a 0) = (if v.val then a 1 else a 0) at h
    cases hu : u.val <;> cases hv : v.val <;> simp_all

private def parallelArc (a b : unitInterval → DrawingSphere) (e : twoParallel.edgeSet) :
    unitInterval → DrawingSphere := if e.val then b else a

private theorem parallel_inc (e : twoParallel.edgeSet) (v : twoParallel.vertexSet) :
    twoParallel.Inc e.val v.val := by
  rw [Graph.banana_inc]
  refine ⟨Set.mem_univ _, ?_⟩
  cases v.val <;> simp

private def parallelDrawing (a b : unitInterval → DrawingSphere) (ha : Function.Injective a)
    (hb : Function.Injective b) (hca : Continuous a) (hcb : Continuous b)
    (h0 : b 0 = a 0) (h1 : b 1 = a 1)
    (hab : Set.range a ∩ Set.range b ⊆ ({a 0, a 1} : Set DrawingSphere)) :
    SphericalDrawing twoParallel where
  finite_vertices := Set.toFinite _
  finite_edges := Set.toFinite _
  vertex := parallelVertex a ha
  edgeTrace e := Set.range (parallelArc a b e)
  edgeTrace_spec e := by
    refine ⟨leftVertex, rightVertex, ?_, Or.inl ⟨?_, parallelArc a b e, ?_, ?_, ?_, ?_, rfl⟩⟩
    · exact ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    · intro h
      have := congrArg Subtype.val h
      exact Bool.false_ne_true this
    · cases he : e.val <;> simp [parallelArc, he, hca, hcb]
    · cases he : e.val <;> simp [parallelArc, he, ha, hb]
    · change parallelArc a b e 0 = a 0
      cases he : e.val <;> simp [parallelArc, he, h0]
    · change parallelArc a b e 1 = a 1
      cases he : e.val <;> simp [parallelArc, he, h1]
  vertex_mem_edgeTrace e v := by
    refine iff_of_true ?_ (parallel_inc e v)
    change (if v.val then a 1 else a 0) ∈ Set.range (parallelArc a b e)
    cases v.val
    · exact ⟨0, by cases he : e.val <;> simp [parallelArc, he, h0]⟩
    · exact ⟨1, by cases he : e.val <;> simp [parallelArc, he, h1]⟩
  edgeTrace_inter_subset {e f} hef := by
    intro x hx
    have hv : e.val ≠ f.val := fun h => hef (Subtype.ext h)
    have hx' : x ∈ ({a 0, a 1} : Set DrawingSphere) := by
      cases he : e.val <;> cases hf : f.val
      · exact (hv (he.trans hf.symm)).elim
      · exact hab (by simpa [parallelArc, he, hf] using hx)
      · have h : x ∈ Set.range b ∩ Set.range a := by simpa [parallelArc, he, hf] using hx
        exact hab ⟨h.2, h.1⟩
      · exact (hv (he.trans hf.symm)).elim
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨leftVertex, ⟨parallel_inc e _, parallel_inc f _⟩, rfl⟩
    · exact ⟨rightVertex, ⟨parallel_inc e _, parallel_inc f _⟩, rfl⟩

example (a b : unitInterval → DrawingSphere) (ha : Function.Injective a)
    (hb : Function.Injective b) (hca : Continuous a) (hcb : Continuous b)
    (h0 : b 0 = a 0) (h1 : b 1 = a 1)
    (hab : Set.range a ∩ Set.range b ⊆ ({a 0, a 1} : Set DrawingSphere)) :
    let D := parallelDrawing a b ha hb hca hcb h0 h1 hab
    D.edgeTrace ⟨false, Set.mem_univ _⟩ ∩ D.edgeTrace ⟨true, Set.mem_univ _⟩ = {a 0, a 1} := by
  change Set.range a ∩ Set.range b = _
  refine Set.Subset.antisymm hab ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨⟨0, rfl⟩, ⟨0, h0⟩⟩
  · exact ⟨⟨1, rfl⟩, ⟨1, h1⟩⟩

-- Distinct edge traces cannot overlap away from drawn vertices.
example {V E : Type*} {G : Graph V E} (D : SphericalDrawing G) {e f : G.edgeSet}
    (hef : e ≠ f) {x : DrawingSphere} (he : x ∈ D.edgeTrace e) (hf : x ∈ D.edgeTrace f)
    (hx : x ∉ Set.range D.vertex) : False := by
  obtain ⟨v, _, hv⟩ := D.edgeTrace_inter_subset hef ⟨he, hf⟩
  exact hx ⟨v, hv⟩

end SphericalDrawingTest
