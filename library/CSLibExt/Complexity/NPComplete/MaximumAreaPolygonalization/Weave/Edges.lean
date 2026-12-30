/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Tracks
import Mathlib.Data.List.Chain

/-!
# Segments along wires and around switches

Join the two central tracks at the disk and the two outer tracks at
the switch. The other tracks run directly between polygon vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Switch Wires

variable {m : Multiset Stamp} {v : Z}

private theorem splice {l r b : List Z} {x y : Z}
    (hl : l.IsChain (Ink m v)) (hr : r.IsChain (Ink m v))
    (hx : l.getLast? = some x) (hy : r.head? = some y)
    (hb : (x :: (b ++ [y])).IsChain (Ink m v)) :
    (l ++ b ++ r).IsChain (Ink m v) := by
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hy
  simp only [List.append_assoc, List.singleton_append]
  exact List.isChain_split.mpr ⟨hl, List.isChain_cons_split.mpr ⟨hb, hr⟩⟩

/-- Reversing an ink chain gives another by `List.isChain_reverse` and `Ink.symm`. -/
private theorem reverse_ink {l : List Z} (h : l.IsChain (Ink m v)) :
    l.reverse.IsChain (Ink m v) :=
  List.isChain_reverse.mpr (h.imp fun _ _ he => he.symm)

/-- By `List.isChain_map` and `Stamp.draw`, placing a chain of template
segments at a stamp in the chart gives an ink chain. -/
private theorem draw_chain {a : Stamp} {l : List Z} (ha : a ∈ m)
    (h : l.IsChain (segmentIn a.part.shape)) :
    (l.map (a.pose.put v)).IsChain (Ink m v) :=
  (List.isChain_map _).mpr (h.imp fun _ _ he => Stamp.draw ha he)

variable {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable}

/-- Apply `mem_chart` to the source stamp of a cable in a finite family. -/
private theorem first_mem (c : E → Cable) (e : E) :
    (⟨(c e).start, .first (c e).src⟩ : Stamp) ∈ chart c :=
  mem_chart c e List.mem_cons_self

/-- Apply `mem_chart` to the disk stamp of a cable in a finite family. -/
private theorem last_mem (c : E → Cable) (e : E) :
    (⟨(c e).stop, .last (c e).dst⟩ : Stamp) ∈ chart c :=
  mem_chart c e (by simp [Cable.stamps])

private theorem main_chain (h : Weave g c) (v : Z) (e : E) :
    (((Cable.bundles v c).paths g).word (.main, e)).IsChain (Ink (chart c) v) := by
  have center (f : E) (i j) (hex : (c f).dst.extra i = [])
      (he : segmentIn (c f).src.shape ((c f).src.sw j) ((c f).src.mouth.send i)) :
      ((c f).start.put v ((c f).src.sw j) :: (c f).track v i).IsChain (Ink (chart c) v) ∧
      ((c f).start.put v ((c f).src.sw j) :: (c f).track v i).getLast? =
        some ((c f).stop.put v ((c f).dst.mouth.take i)) := by
    obtain ⟨hh, ht, hc⟩ := Cable.track_spec (h.fit f) (fun _ => mem_chart c f) v i
    have hp := hc [] (by simp [Sink.lead, hex])
    rw [List.append_nil] at hp
    constructor
    · apply hp.cons
      rw [hh]
      simpa using Stamp.draw (v := v) (first_mem c f) he
    · rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ ((c f).nonempty v i), ht]
      simp [Sink.tip, Sink.lead, hex]
  obtain ⟨_, _, _, _, h₂, _, hb, _⟩ := (c e).dst.test
  have h₃ := (c (g.t e)).dst.test.2.2.2.2.2.1
  obtain ⟨hl, hx⟩ := center e 2 0 h₂ (c e).src.test.2.2.1
  obtain ⟨hr, hy⟩ := center (g.t e) 3 1 h₃ (c (g.t e)).src.test.2.2.2.1
  have hd := draw_chain (v := v) (last_mem c e) hb
  simp only [List.map_cons, List.map_append, List.map_nil] at hd
  have hz := splice hl (reverse_ink hr) hx (List.head?_reverse.trans hy)
    (b := (c e).dst.around.map ((c e).stop.put v))
  rw [(h.rear e).1, (h.rear e).2] at hz
  rw [Bundles.main_word]
  simpa only [Cable.bundles, List.reverse_cons, List.cons_append, List.append_assoc] using hz hd

private theorem incoming_chain (h : Weave g c) (v : Z) (e : E) :
    (((Cable.bundles v c).paths g).word (.incoming, e)).IsChain (Ink (chart c) v) := by
  let f := g.t.symm e
  have ha := h.rear f
  simp only [f, Equiv.apply_symm_apply] at ha
  obtain ⟨hx, _, hl⟩ := Cable.track_spec (h.fit e) (fun _ => mem_chart c e) v 5
  obtain ⟨hy, _, hr⟩ := Cable.track_spec (h.fit (g.s e)) (fun _ => mem_chart c (g.s e)) v 0
  have left := hl [(c f).stop.put v ((c f).dst.join 2)] (by
    rw [ha.1, ha.2, ← List.map_singleton (f := (c f).stop.put v), ← List.map_append]
    exact draw_chain (last_mem c f) (c f).dst.test.2.2.1)
  have right := hr [(c (g.s e)).stop.put v ((c (g.s e)).dst.join 1)] (by
    rw [← List.map_singleton (f := (c (g.s e)).stop.put v), ← List.map_append]
    exact draw_chain (last_mem c _) (c (g.s e)).dst.test.2.1)
  have hb := draw_chain (v := v) (first_mem c e) (c e).src.test.2.2.2.2.2.2.1
  simp only [List.map_cons, List.map_append, List.map_nil] at hb
  have hz := splice (reverse_ink left) right
    (x := (c e).start.put v ((c e).src.mouth.send 5))
    (y := (c (g.s e)).start.put v ((c (g.s e)).src.mouth.send 0))
    (b := (c e).src.around.map ((c e).start.put v))
    (by rw [List.getLast?_reverse]; simp [hx]) (by simp [hy])
    (by rw [(h.front e).1, (h.front e).2]; exact hb)
  rw [Bundles.incoming_word _ _ _ (h.privateDisk e)]
  simpa only [Cable.bundles, f, List.reverse_append, List.reverse_singleton,
    List.nil_append, List.cons_append, List.append_assoc] using hz

/-- In a finite weave, the full coordinate word of every wire at any
translation is a chain of segments of the placed templates. -/
public theorem Weave.word_chain (h : Weave g c) (v : Z) (i : Contact E) :
    (((Cable.bundles v c).paths g).word i).IsChain (Ink (chart c) v) := by
  obtain ⟨k, e⟩ := i
  cases k with
  | main => exact main_chain h v e
  | incoming => exact incoming_chain h v e
  | leaf =>
    rw [Bundles.leaf_word _ _ _ (h.privateDisk e)]
    obtain ⟨hx, _, ht⟩ := Cable.track_spec (h.fit e) (fun _ => mem_chart c e) v 4
    have ha := h.rear (g.t.symm e)
    rw [Equiv.apply_symm_apply] at ha
    apply List.IsChain.cons
    · apply ht
      simp only [Cable.bundles, ha.1, ha.2]
      rw [← List.map_singleton (f := (c (g.t.symm e)).stop.put v), ← List.map_append]
      exact draw_chain (last_mem c _) (c (g.t.symm e)).dst.test.2.2.2.1
    · simpa [Cable.bundles, hx] using
        Stamp.draw (v := v) (first_mem c e) (c e).src.test.2.2.2.2.1
  | outgoing =>
    rw [Bundles.outgoing_word _ _ _ (h.privateDisk e)]
    obtain ⟨hx, _, ht⟩ := Cable.track_spec (h.fit (g.s e)) (fun _ => mem_chart c (g.s e)) v 1
    have hc := ht [(c (g.s e)).stop.put v ((c (g.s e)).dst.join 0)] (by
      rw [← List.map_singleton (f := (c (g.s e)).stop.put v), ← List.map_append]
      exact draw_chain (last_mem c _) (c (g.s e)).dst.test.1)
    have he : ((c e).start.put v ((c e).src.sw 3) ::
        ((c (g.s e)).track v 1 ++ [(c (g.s e)).stop.put v ((c (g.s e)).dst.join 0)])).IsChain
          (Ink (chart c) v) := by
      apply hc.cons
      simpa [hx, (h.front e).1, (h.front e).2] using
        Stamp.draw (v := v) (first_mem c e) (c e).src.test.2.2.2.2.2.1
    simpa [Cable.bundles] using reverse_ink he

private theorem polygon_edges (h : Weave g c) (v : Z) (i : Contact E) :
    let p := (Cable.bundles v c).paths g
    Ink (chart c) v (p.second i) (p.first i) ∧
    Ink (chart c) v (p.second i) (p.first (Medial.advance g i)) := by
  obtain ⟨k, e⟩ := i
  have sw := (c e).src.test
  have disk (f : E) := (c f).dst.test
  cases k with
  | main =>
    obtain ⟨_, _, _, _, _, _, _, ha, hb, _⟩ := sw
    exact ⟨(Stamp.draw (first_mem c e) ha).symm, Stamp.draw (first_mem c e) hb⟩
  | leaf =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, hb, _⟩ := sw
    refine ⟨(Stamp.draw (first_mem c e) ha).symm, ?_⟩
    change Ink _ _ _ ((c (g.s e)).start.put v ((c (g.s e)).src.sw 0))
    rw [(h.front e).1, (h.front e).2]
    exact Stamp.draw (first_mem c e) hb
  | outgoing =>
    obtain ⟨_, _, _, _, _, _, _, ha, hb, _⟩ := disk (g.s e)
    refine ⟨(Stamp.draw (last_mem c _) ha).symm, ?_⟩
    change Ink _ _ _ ((Cable.bundles v c).join (g.t.symm (g.face e)) 2)
    simp only [Diagram.face, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    exact Stamp.draw (last_mem c _) hb
  | incoming =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, hb, _⟩ := disk (g.t.symm e)
    refine ⟨(Stamp.draw (last_mem c _) ha).symm, ?_⟩
    change Ink _ _ _ ((Cable.bundles v c).join (g.s (g.face.symm e)) 0)
    have hf : g.s (g.face.symm e) = g.t.symm e :=
      g.s.apply_symm_apply (g.t.symm e)
    rw [hf]
    exact Stamp.draw (last_mem c _) hb

/-- In a finite weave at any translation with a cut at an internal
vertex of a subdivided wiring, every directed edge, including the
wire step at the cut, is drawn by a placed template in one direction
or the other. -/
public theorem Weave.directed_ink (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ (u : p.Vertex) (hu : p.OpenAt u) (x y : p.Vertex),
      (p.wiring u hu).Edge (Medial.advance g) x y →
        Ink (chart c) v (p.atVertex x) (p.atVertex y) := by
  intro p u hu x y he
  rcases he with ⟨hx, rfl⟩ | ⟨i, rfl, hy⟩
  · have hi : x.2.val < (p.mid x.1).length + 1 := by
      have hd := (p.wiring u hu).decrease x hx
      change _ < (p.mid x.1).length + 1 - x.2.val at hd
      omega
    change Ink _ _ (p.atVertex x) (p.atVertex (p.advance x))
    have hc : (p.word x.1).IsChain (Ink (chart c) v) := h.word_chain v x.1
    have hl : x.2.val + 1 < (p.word x.1).length := by simp [Paths.word]; omega
    simpa only [Paths.atVertex, Paths.advance, min_eq_left (Nat.succ_le_of_lt hi)] using
      hc.getElem x.2.val hl
  · have hs : p.atVertex ((p.wiring u hu).second i) = p.second i := by
      change p.atVertex (p.stop (g.disk.symm i)) = _
      rw [Paths.stop_coord, Equiv.apply_symm_apply]
    rw [hs]
    rcases hy with rfl | rfl
    · exact (polygon_edges h v i).1
    · exact (polygon_edges h v i).2

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
