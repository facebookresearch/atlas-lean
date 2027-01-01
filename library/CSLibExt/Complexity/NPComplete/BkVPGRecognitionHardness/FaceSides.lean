/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.FaceSys
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Parity
import Mathlib.Tactic.NormNum

/-!
# Sides of the faces of a mesh drawing

The side of a face is the side of its loop away from the rest of the network. In a good system of
faces, the sides of different faces are disjoint. Take a point with positive coordinates on the
loops of two different faces that lies only on the wall of a common side `e` and on connectors of
`e`; then the four cells around it are on the sides of these two faces.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition StatMech.Lattice

namespace MeshDrawing

namespace FaceSys

variable {α β : Type} {D : MeshDrawing α β} {ends : β → α × α}
  {ι : Type} (S : FaceSys D ends ι)

/- A grid face on the side of the loop of `F` away from the rest of the network. -/
def CellIn (F : ι) (f : ℤ × ℤ) : Prop :=
  ∃ p, S.rest F p ∧ wind (csteps (S.loop F)) f ≠ wind (csteps (S.loop F)) ((p.1 : ℤ), (p.2 : ℤ))

/- A point off the loop of `F`, on its side. -/
def PtIn (F : ι) (c : ℕ × ℕ) : Prop := c ∉ S.loop F ∧ S.CellIn F ((c.1 : ℤ), (c.2 : ℤ))

/- The conditions under which the sides of the faces are disjoint: the edges off the sides of each
face are linked, the network has a point off each loop, each of two different faces has a side that
is no side of the other, and no point of a loop has two odd coordinates. -/
structure Good : Prop where
  conn : ∀ F F1 i1 F2 i2, ¬ S.IsEdge F (S.ce F1 i1) → ¬ S.IsEdge F (S.ce F2 i2) →
    Relation.ReflTransGen (S.EdgeRel F) (S.ce F1 i1) (S.ce F2 i2)
  ne : ∀ F, ∃ p, S.rest F p
  dist : ∀ F F', F ≠ F' → ∃ j, ¬ S.IsEdge F' (S.ce F j)
  par : ∀ F, ∀ c ∈ S.loop F, ¬ OddOdd c

private theorem two_valued (F : ι) : ∃ σ : ℤ, σ ≠ 0 ∧ ∀ x : ℤ × ℤ,
    wind (csteps (S.loop F)) x = 0 ∨ wind (csteps (S.loop F)) x = σ := by
  obtain ⟨σ, hσ, two, -, -⟩ := jordan (S.simple F)
  exact ⟨σ, by rcases hσ with rfl | rfl <;> norm_num, fun x => by simpa using two ![x.1, x.2]⟩

/- The side value of a face of a good system: the cells on its side are exactly those with this
winding number. -/
private theorem side_value (hG : S.Good) (F : ι) : ∃ ω r : ℤ, ω ≠ r ∧
    (∀ p, S.rest F p → wind (csteps (S.loop F)) ((p.1 : ℤ), (p.2 : ℤ)) = r) ∧
    ∀ x, S.CellIn F x ↔ wind (csteps (S.loop F)) x = ω := by
  obtain ⟨σ, hσ, two⟩ := S.two_valued F
  obtain ⟨p0, hp0⟩ := hG.ne F
  set r := wind (csteps (S.loop F)) ((p0.1 : ℤ), (p0.2 : ℤ))
  have hr : ∀ p, S.rest F p → wind (csteps (S.loop F)) ((p.1 : ℤ), (p.2 : ℤ)) = r :=
    fun p hp => S.rest_wind (hG.conn F) hp hp0
  refine ⟨σ - r, r, ?_, hr, fun x => ?_⟩
  · rcases two (p0.1, p0.2) with h | h <;> simp only [r, h] <;> omega
  · constructor
    · rintro ⟨p, hp, hx⟩
      rw [hr p hp] at hx
      rcases two x with h | h <;> rcases two (p0.1, p0.2) with h' | h' <;>
        simp only [r] at hx ⊢ <;> rw [h] at hx ⊢ <;> rw [h'] at hx ⊢ <;> omega
    · intro hx
      refine ⟨p0, hp0, ?_⟩
      rw [hx]
      rcases two (p0.1, p0.2) with h' | h' <;> simp only [r, h'] <;> omega

/- **In a good system, the sides of two different faces are disjoint.** -/
theorem cell_disj (hG : S.Good) {F F' : ι} (hFF : F ≠ F') (x : ℤ × ℤ) :
    ¬ (S.CellIn F x ∧ S.CellIn F' x) := by
  obtain ⟨ω, r, hωr, hr, hside⟩ := S.side_value hG F
  obtain ⟨ω', r', hωr', hr', hside'⟩ := S.side_value hG F'
  obtain ⟨σ, hσ, two⟩ := S.two_valued F
  obtain ⟨j, hj⟩ := hG.dist F F' hFF
  obtain ⟨n0, -, -⟩ := S.inc F j
  set e := S.ce F j
  have hc := gend_mem (D := D) n0 (S.hok F j).1 (S.hok F j).2 (z := (ends e).1) (.inl rfl)
  set c := D.gend ends (ends e).1 e
  have hcL : c ∈ S.loop F := S.gam_loop j c hc
  have hcR' : S.rest F' c := S.gam_rest F j hj c hc
  have hl : S.loop F ≠ [] := List.ne_nil_of_mem hcL
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.mp hcL
  have hstep : (c, (S.loop F)[(k + 1) % (S.loop F).length]'(Nat.mod_lt _ (by omega))) ∈
      csteps (S.loop F) := by
    rw [mem_csteps_iff hl]; exact ⟨k, hk, by rw [hkc]⟩
  obtain ⟨f1, f2, hf1, hf2, hd⟩ := side_faces (S.simple F) hstep
  have hoff' : ∀ e' ∈ csteps (S.loop F'), e'.1 ≠ c ∧ e'.2 ≠ c := fun e' he' =>
    ⟨fun h => hcR'.2 (h ▸ (mem_csteps he').1), fun h => hcR'.2 (h ▸ (mem_csteps he').2)⟩
  have w1 := wind_around (closed_csteps _) (S.simple F').adj hoff' hf1
  have w2 := wind_around (closed_csteps _) (S.simple F').adj hoff' hf2
  have hrc := hr' c hcR'
  obtain ⟨p0, hp0⟩ := hG.ne F
  have hp0r := hr p0 hp0
  -- one of `f1`, `f2` is on the side of `F`
  obtain ⟨G, hG1, hG2⟩ : ∃ G : ℤ × ℤ, wind (csteps (S.loop F)) G = ω ∧
      wind (csteps (S.loop F')) G = r' := by
    by_cases h1 : wind (csteps (S.loop F)) f1 = r
    · have h2 : wind (csteps (S.loop F)) f2 ≠ r := by
        intro h2; rw [h1, h2] at hd; omega
      exact ⟨f2, (hside f2).mp ⟨p0, hp0, by rw [hp0r]; exact h2⟩, by rw [w2, hrc]⟩
    · exact ⟨f1, (hside f1).mp ⟨p0, hp0, by rw [hp0r]; exact h1⟩, by rw [w1, hrc]⟩
  have H1 : ∀ c' ∈ S.loop F', c' ∉ S.loop F →
      wind (csteps (S.loop F)) ((c'.1 : ℤ), (c'.2 : ℤ)) ≠ ω := by
    intro c' hc' hc'L
    obtain ⟨k', hk'⟩ := S.mem_loop.mp hc'
    rw [hr c' ⟨⟨F', k', hk'⟩, hc'L⟩]; exact hωr.symm
  have g1 : wind (csteps (S.loop F)) ((![G.1, G.2] : Site 2) 0, (![G.1, G.2] : Site 2) 1) = ω := by
    simpa using hG1
  have g2 : wind (csteps (S.loop F')) ((![G.1, G.2] : Site 2) 0, (![G.1, G.2] : Site 2) 1) ≠
    ω' := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hG2]; exact hωr'.symm
  have key := side_disjoint_par (S.simple F) (S.simple F') (hG.par F) (hG.par F') H1 g1 g2
  rintro ⟨hx, hx'⟩
  exact key ![x.1, x.2] (by simpa using (hside x).mp hx) (by simpa using (hside' x).mp hx')

/- In a good system, the side value is one of the two winding numbers of the loop. -/
theorem omega_val (hG : S.Good) (F : ι) : ∃ ω r : ℤ, ω ≠ r ∧
    (∀ p, S.rest F p → wind (csteps (S.loop F)) ((p.1 : ℤ), (p.2 : ℤ)) = r) ∧
    (∀ x, S.CellIn F x ↔ wind (csteps (S.loop F)) x = ω) ∧
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (∀ f : Site 2, wind (csteps (S.loop F)) (f 0, f 1) = 0 ∨
      wind (csteps (S.loop F)) (f 0, f 1) = σ) ∧ (ω = 0 ∨ ω = σ) := by
  obtain ⟨ω, r, hωr, hr, hside⟩ := S.side_value hG F
  obtain ⟨σ, hσ, two, -, -⟩ := jordan (S.simple F)
  refine ⟨ω, r, hωr, hr, hside, σ, hσ, two, ?_⟩
  -- a cell next to the loop has winding `ω`
  obtain ⟨p0, hp0⟩ := hG.ne F
  have hl : S.loop F ≠ [] := by
    intro h; have := (S.simple F).three; rw [h] at this; simp at this
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hl
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.mp hc
  have hstep : (c, (S.loop F)[(k + 1) % (S.loop F).length]'(Nat.mod_lt _ (by omega))) ∈
      csteps (S.loop F) := by
    rw [mem_csteps_iff hl]; exact ⟨k, hk, by rw [hkc]⟩
  obtain ⟨f1, f2, -, -, hd⟩ := side_faces (S.simple F) hstep
  have t : ∀ x : ℤ × ℤ, wind (csteps (S.loop F)) x = 0 ∨ wind (csteps (S.loop F)) x = σ :=
    fun x => by simpa using two ![x.1, x.2]
  have hp0r := hr p0 hp0
  by_cases h1 : wind (csteps (S.loop F)) f1 = r
  · have h2 : wind (csteps (S.loop F)) f2 ≠ r := by intro h2; rw [h1, h2] at hd; omega
    have := (hside f2).mp ⟨p0, hp0, by rw [hp0r]; exact h2⟩
    rw [← this]; exact t f2
  · have := (hside f1).mp ⟨p0, hp0, by rw [hp0r]; exact h1⟩
    rw [← this]; exact t f1

/- In a good system, the cells around a network point off the loop of `F` are not on the side of
`F`. -/
theorem not_cellIn_of_rest (hG : S.Good) {F : ι} {c : ℕ × ℕ} (hc : S.rest F c) :
    ∀ g, Around c g → ¬ S.CellIn F g := by
  intro g hg hin
  obtain ⟨ω, r, hωr, hr, hside, -⟩ := S.omega_val hG F
  have hoff : ∀ e' ∈ csteps (S.loop F), e'.1 ≠ c ∧ e'.2 ≠ c := fun e' he' =>
    ⟨fun h => hc.2 (h ▸ (mem_csteps he').1), fun h => hc.2 (h ▸ (mem_csteps he').2)⟩
  have := wind_around (closed_csteps _) (S.simple F).adj hoff hg
  rw [(hside g).mp hin, hr c hc] at this
  exact hωr this

/- Consecutive points of a list, in either order. -/
private def Consec (P : List (ℕ × ℕ)) (c d : ℕ × ℕ) : Prop := (c, d) ∈ steps P ∨ (d, c) ∈ steps P

private theorem consec_reverse {P : List (ℕ × ℕ)} {c d : ℕ × ℕ} : Consec P.reverse c d ↔
    Consec P c d := by
  unfold Consec
  rw [steps_reverse]
  simp only [List.mem_reverse, List.mem_map]
  constructor
  · rintro (⟨⟨a, b⟩, h, he⟩ | ⟨⟨a, b⟩, h, he⟩) <;> simp only [Prod.mk.injEq] at he <;>
      obtain ⟨rfl, rfl⟩ := he
    · exact .inr h
    · exact .inl h
  · rintro (h | h)
    · exact .inr ⟨_, h, rfl⟩
    · exact .inl ⟨_, h, rfl⟩

private theorem consec_mem {P : List (ℕ × ℕ)} {c d : ℕ × ℕ} (h : Consec P c d) : c ∈ P := by
  rcases h with h | h
  · exact (List.of_mem_zip h).1
  · exact List.mem_of_mem_tail (List.of_mem_zip h).2

private theorem loop_consec (F : ι) (c d : ℕ × ℕ) :
    ((c, d) ∈ csteps (S.loop F) ∨ (d, c) ∈ csteps (S.loop F)) ↔ ∃ k, Consec (S.arc F k) c d := by
  have h := csteps_arcLoop (S.arcCycle F)
  unfold loop
  rw [h]
  simp only [List.mem_flatten, List.mem_map, List.mem_ofFn, Consec]
  constructor
  · rintro (⟨l, ⟨l', ⟨k, rfl⟩, rfl⟩, hl⟩ | ⟨l, ⟨l', ⟨k, rfl⟩, rfl⟩, hl⟩)
    · exact ⟨k, .inl hl⟩
    · exact ⟨k, .inr hl⟩
  · rintro ⟨k, hl | hl⟩
    · exact .inl ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hl⟩
    · exact .inr ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hl⟩

private theorem consec_dgam {x : α} {e : β} {c d : ℕ × ℕ} :
    Consec (D.dgam ends x e) c d ↔ Consec (D.gam ends e) c d := by
  unfold dgam; split_ifs
  · rfl
  · exact consec_reverse

private theorem kap_arc (F : ι) (j : Fin 4) {z : α} (hz : z = S.cx F j ∨ z = S.cx F (j + 1))
    {c d : ℕ × ℕ}
    (h : Consec (D.kap ends z (S.ce F j)) c d) : ∃ k, Consec (S.arc F k) c d := by
  rcases hz with rfl | rfl
  · refine ⟨⟨4 * (j - 1).val + 3, by omega⟩, ?_⟩
    rw [S.arc_m3, sub_add_cancel]; exact consec_reverse.mpr h
  · exact ⟨_, by rw [S.arc_m1]; exact h⟩

private theorem ends_corner (F : ι) (j : Fin 4) :
    ((ends (S.ce F j)).1 = S.cx F j ∨ (ends (S.ce F j)).1 = S.cx F (j + 1)) ∧
    ((ends (S.ce F j)).2 = S.cx F j ∨ (ends (S.ce F j)).2 = S.cx F (j + 1)) := by
  obtain ⟨he | he, -⟩ := S.J F j <;> rw [he] <;> simp

/- At a point lying only on an edge wall and its connectors, the steps of the loop of a face with
that side are the steps of the cores of the edge and of its two connectors. -/
private theorem edge_steps {F : ι} {j : Fin 4} {c : ℕ × ℕ}
    (hw : ∀ w, D.ok w → c ∈ D.wall w → w = .edge (S.ce F j) ∨
      w = .conn (ends (S.ce F j)).1 (S.ce F j) ∨ w = .conn (ends (S.ce F j)).2 (S.ce F j))
    (d : ℕ × ℕ) : (∃ k, Consec (S.arc F k) c d) ↔ Consec (D.gam ends (S.ce F j)) c d ∨
      Consec (D.kap ends (ends (S.ce F j)).1 (S.ce F j)) c d ∨
      Consec (D.kap ends (ends (S.ce F j)).2 (S.ce F j)) c d := by
  constructor
  · rintro ⟨k, hk⟩
    have hck := consec_mem hk
    have hwall := hw _ (S.wall_ok F k) (S.arc_sub F k c hck)
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := S.arc_cases F k <;>
      rw [h1] at hwall <;> rw [h2] at hk
    · simp only [MWall.edge.injEq, reduceCtorEq, or_false] at hwall
      left; rw [← hwall]; exact consec_dgam.mp hk
    · simp only [reduceCtorEq, MWall.conn.injEq, false_or] at hwall
      rcases hwall with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; left; rw [← h3, ← h4]; exact hk
      · right; right; rw [← h3, ← h4]; exact hk
    · simp at hwall
    · simp only [reduceCtorEq, MWall.conn.injEq, false_or] at hwall
      rw [consec_reverse] at hk
      rcases hwall with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; left; rw [← h3, ← h4]; exact hk
      · right; right; rw [← h3, ← h4]; exact hk
  · rintro (h | h | h)
    · exact ⟨_, by rw [S.arc_m0]; exact consec_dgam.mpr h⟩
    · exact S.kap_arc F j (S.ends_corner F j).1 h
    · exact S.kap_arc F j (S.ends_corner F j).2 h

private theorem step_of_mem {L : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ L) : ∃ d,
    (c, d) ∈ csteps L := by
  have hl : L ≠ [] := List.ne_nil_of_mem hc
  obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.mp hc
  exact ⟨_, (mem_csteps_iff hl).mpr ⟨k, hk, by rw [hkc]⟩⟩

/- **Crossing a door.** In a good system, take a point with positive coordinates on the loop of `F`
that lies only on the wall of a side `e` of `F` and on connectors of `e`, where `e` is also a side
of another face `F'`. Then each of the four cells around the point is on the side of `F` or on that
of `F'`. -/
theorem door_cells (hG : S.Good) {F F' : ι} (hFF : F ≠ F') {j j' : Fin 4}
    (hj : S.ce F' j' = S.ce F j) {c : ℕ × ℕ} (hcL : c ∈ S.loop F)
    (hw : ∀ w, D.ok w → c ∈ D.wall w → w = .edge (S.ce F j) ∨
      w = .conn (ends (S.ce F j)).1 (S.ce F j) ∨ w = .conn (ends (S.ce F j)).2 (S.ce F j))
    (hx : 1 ≤ c.1) (hy : 1 ≤ c.2) : ∀ g, Around c g → S.CellIn F g ∨ S.CellIn F' g := by
  have hw' : ∀ w, D.ok w → c ∈ D.wall w → w = .edge (S.ce F' j') ∨
      w = .conn (ends (S.ce F' j')).1 (S.ce F' j') ∨
        w = .conn (ends (S.ce F' j')).2 (S.ce F' j') := by
    rw [hj]; exact hw
  have same : ∀ d, ((c, d) ∈ csteps (S.loop F) ∨ (d, c) ∈ csteps (S.loop F)) ↔
      ((c, d) ∈ csteps (S.loop F') ∨ (d, c) ∈ csteps (S.loop F')) := by
    intro d
    rw [S.loop_consec, S.loop_consec, S.edge_steps hw, S.edge_steps hw', hj]
  obtain ⟨d0, hd0⟩ := step_of_mem hcL
  have hcL' : c ∈ S.loop F' := by
    rcases (same d0).mp (.inl hd0) with h | h
    · exact (mem_csteps h).1
    · exact (mem_csteps h).2
  obtain ⟨ω1, r1, -, -, hs1, σ1, hσ1, two1, hω1⟩ := S.omega_val hG F
  obtain ⟨ω2, r2, -, -, hs2, σ2, hσ2, two2, hω2⟩ := S.omega_val hG F'
  obtain ⟨x, y⟩ := c
  have key := four_faces (S.simple F) (S.simple F') hx hy (ω1 := ω1) (ω2 := ω2)
    (fun d _ => same d) ⟨d0, hd0⟩ ⟨σ1, hσ1, two1, hω1⟩ ⟨σ2, hσ2, two2, hω2⟩
    (fun f ⟨h1, h2⟩ => S.cell_disj hG hFF f ⟨(hs1 f).mpr h1, (hs2 f).mpr h2⟩)
  intro g hg
  rcases key g hg with h | h
  · exact .inl ((hs1 g).mpr h)
  · exact .inr ((hs2 g).mpr h)

end FaceSys

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
