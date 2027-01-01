/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Mesh

/-!
# Cores of connectors

With an orientation of every edge, the core of the edge wall is fixed once for both faces
beside it. The core of a connector is a piece from the core of its edge wall to its vertex wall
whose interior avoids both; it meets the core of the edge wall exactly where that core ends.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

namespace MeshDrawing

variable {α β : Type} (D : MeshDrawing α β) (ends : β → α × α)

/- The core of edge wall `e`, in the orientation given by `ends`. -/
noncomputable def gam (e : β) : List (ℕ × ℕ) := D.gamma (ends e).1 (ends e).2 e

open Classical in
/- The core of edge wall `e`, run from the connector of `x` to the other one. -/
noncomputable def dgam (x : α) (e : β) : List (ℕ × ℕ) :=
  if (ends e).1 = x then D.gam ends e else (D.gam ends e).reverse

open Classical in
/- The point where the core of `e` meets the connector of `x`. -/
noncomputable def gend (x : α) (e : β) : ℕ × ℕ :=
  if (ends e).1 = x then ((D.gam ends e).head?.getD (0, 0)) else
    ((D.gam ends e).getLast?.getD (0, 0))

theorem gam_props (e : β) (he : (ends e).1 ≠ (ends e).2) (o1 : D.ok (.conn (ends e).1 e))
    (o2 : D.ok (.conn (ends e).2 e)) :
    (∀ c ∈ D.gam ends e, c ∈ D.wall (.conn (ends e).1 e) → c = D.gend ends (ends e).1 e) ∧
    (∀ c ∈ D.gam ends e, c ∈ D.wall (.conn (ends e).2 e) → c = D.gend ends (ends e).2 e) ∧
    D.gend ends (ends e).1 e ∈ D.gam ends e ∧ D.gend ends (ends e).2 e ∈ D.gam ends e ∧
    D.gend ends (ends e).1 e ∈ D.wall (.conn (ends e).1 e) ∧
    D.gend ends (ends e).2 e ∈ D.wall (.conn (ends e).2 e) := by
  obtain ⟨cx, cy, hh, hl, h1, h2, h3, h4, -⟩ := D.gamma_props (ends e).1 (ends e).2 e he o1 o2
  have g1 : D.gend ends (ends e).1 e = cx := by simp [gend, gam, hh]
  have g2 : D.gend ends (ends e).2 e = cy := by
    simp only [gend, gam, ite_eq_right he, hl, Option.getD_some]
  rw [g1, g2]
  exact ⟨h3, h4, List.mem_of_head? hh, List.mem_of_getLast? hl, h1, h2⟩

private theorem edge_vert_disj (x : α) (e : β) (oe : D.ok (.edge e)) (ox : D.ok (.vert x)) :
    ∀ c ∈ D.wall (.edge e), c ∉ D.wall (.vert x) :=
  D.disj _ _ oe ox (by simp) (by simp [MWall.Adj])

/- Indices of the core of the connector of `x` on `e`, from the core of `e` to the
vertex wall of `x`. -/
noncomputable def kapIdx (x : α) (e : β) : ℕ × ℕ :=
  if h : (∃ c ∈ D.wall (.conn x e), c ∈ D.gam ends e) ∧
    (∃ c ∈ D.wall (.conn x e), c ∈ D.wall (.vert x)) then
    (Classical.choose (exists_clean _ (· ∈ D.gam ends e) (· ∈ D.wall (.vert x)) h.1 h.2),
     Classical.choose (Classical.choose_spec
       (exists_clean _ (· ∈ D.gam ends e) (· ∈ D.wall (.vert x)) h.1 h.2)))
  else (0, 0)

private theorem kapIdx_spec (x : α) (e : β)
    (h : (∃ c ∈ D.wall (.conn x e), c ∈ D.gam ends e) ∧
      (∃ c ∈ D.wall (.conn x e), c ∈ D.wall (.vert x))) :
    ∃ (hi : (D.kapIdx ends x e).1 < (D.wall (.conn x e)).length)
      (hj : (D.kapIdx ends x e).2 < (D.wall (.conn x e)).length),
      (D.wall (.conn x e))[(D.kapIdx ends x e).1] ∈ D.gam ends e ∧
      (D.wall (.conn x e))[(D.kapIdx ends x e).2] ∈ D.wall (.vert x) ∧
      ∀ m (hm : m < (D.wall (.conn x e)).length),
        min (D.kapIdx ends x e).1 (D.kapIdx ends x e).2 < m →
        m < max (D.kapIdx ends x e).1 (D.kapIdx ends x e).2 →
        (D.wall (.conn x e))[m] ∉ D.gam ends e ∧ (D.wall (.conn x e))[m] ∉ D.wall (.vert x) := by
  unfold kapIdx
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_clean _ (· ∈ D.gam ends e) (· ∈ D.wall (.vert x)) h.1 h.2))

/- The core of the connector of `x` on `e`. -/
noncomputable def kap (x : α) (e : β) : List (ℕ × ℕ) :=
  between (D.wall (.conn x e)) (D.kapIdx ends x e).1 (D.kapIdx ends x e).2

theorem kap_props (x : α) (e : β) (he : (ends e).1 ≠ (ends e).2)
    (hx : x = (ends e).1 ∨ x = (ends e).2) (o1 : D.ok (.conn (ends e).1 e))
    (o2 : D.ok (.conn (ends e).2 e)) :
    ∃ cv, (D.kap ends x e).head? = some (D.gend ends x e) ∧ (D.kap ends x e).getLast? = some cv ∧
      cv ∈ D.wall (.vert x) ∧
      (∀ c ∈ D.kap ends x e, c ∈ D.gam ends e → c = D.gend ends x e) ∧
      (∀ c ∈ D.kap ends x e, c ∈ D.wall (.vert x) → c = cv) ∧
      2 ≤ (D.kap ends x e).length ∧ (D.kap ends x e).Nodup ∧ (D.kap ends x e).IsChain GridAdj ∧
      ∀ c ∈ D.kap ends x e, c ∈ D.wall (.conn x e) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := D.gam_props ends e he o1 o2
  have ox : D.ok (.conn x e) := by rcases hx with rfl | rfl <;> assumption
  have hg : D.gend ends x e ∈ D.gam ends e ∧ D.gend ends x e ∈ D.wall (.conn x e) ∧
      ∀ c ∈ D.gam ends e, c ∈ D.wall (.conn x e) → c = D.gend ends x e := by
    rcases hx with rfl | rfl
    · exact ⟨g3, g5, g1⟩
    · exact ⟨g4, g6, g2⟩
  have h : (∃ c ∈ D.wall (.conn x e), c ∈ D.gam ends e) ∧
      (∃ c ∈ D.wall (.conn x e), c ∈ D.wall (.vert x)) := by
    obtain ⟨⟨c, hc1, hc2⟩, -⟩ := D.meet x e ox
    exact ⟨⟨_, hg.2.1, hg.1⟩, ⟨c, hc1, hc2⟩⟩
  obtain ⟨hi, hj, h1, h2, h3⟩ := D.kapIdx_spec ends x e h
  set i := (D.kapIdx ends x e).1
  set j := (D.kapIdx ends x e).2
  have hP := D.path (.conn x e) ox
  have hEV := D.edge_vert_disj x e (D.okc x e ox).2 (D.okc x e ox).1
  have h1' : (D.wall (.conn x e))[i] = D.gend ends x e :=
    hg.2.2 _ h1 (List.getElem_mem _)
  have hne : i ≠ j := by
    intro e'
    have : (D.wall (.conn x e))[i] = (D.wall (.conn x e))[j] := getElem_congr rfl e' _
    exact hEV _ (D.gamma_props _ _ e he o1 o2 |>.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 _
      (by rw [this] at h1; exact h1)) h2
  refine ⟨_, by rw [kap, head?_between hi, List.getElem?_eq_getElem hi, h1'],
    (getLast?_between hj).trans (List.getElem?_eq_getElem hj), h2, ?_, ?_, ?_,
    nodup_between hP.2.1 _ _, isChain_between hP.2.2 _ _, fun c hc => between_sub hc⟩
  · intro c hc hcg
    obtain ⟨m, hm1, hm2, hm, rfl⟩ := mem_between hc
    have : m = i ∨ m = j ∨ (min i j < m ∧ m < max i j) := by omega
    rcases this with h | h | ⟨a, b⟩
    · rw [getElem_congr rfl h _, h1']
    · rw [getElem_congr rfl h _] at hcg
      exact absurd h2 (hEV _ (D.gamma_props _ _ e he o1 o2
        |>.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 _ hcg))
    · exact absurd hcg (h3 m hm a b).1
  · intro c hc hcv
    obtain ⟨m, hm1, hm2, hm, rfl⟩ := mem_between hc
    have : m = i ∨ m = j ∨ (min i j < m ∧ m < max i j) := by omega
    rcases this with h | h | ⟨a, b⟩
    · rw [getElem_congr rfl h _] at hcv
      exact absurd hcv (hEV _ (D.gamma_props _ _ e he o1 o2
        |>.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2 _ h1))
    · exact getElem_congr rfl h _
    · exact absurd hcv (h3 m hm a b).2
  · change 2 ≤ (between _ i j).length
    rw [length_between hi hj]; omega

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
