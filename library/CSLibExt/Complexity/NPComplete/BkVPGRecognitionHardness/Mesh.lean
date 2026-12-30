/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Arcs
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Sausage

/-!
# Drawings of meshes

A mesh has a wall for each vertex and each edge, and a connector for each incidence, meeting only
its vertex wall and its edge wall. The core of an edge wall is a piece between its two connectors
whose interior avoids both; it meets each connector at one end only.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- Walls of a mesh: one per vertex, one per edge and one connector per incidence. -/
inductive MWall (α β : Type) where
  | vert (x : α)
  | edge (e : β)
  | conn (x : α) (e : β)
deriving DecidableEq

/- The only meetings between walls: a connector meets its vertex wall and its edge wall. -/
def MWall.Adj {α β : Type} : MWall α β → MWall α β → Prop
  | .conn x _, .vert y => x = y
  | .conn _ e, .edge f => e = f
  | .vert y, .conn x _ => x = y
  | .edge f, .conn _ e => e = f
  | _, _ => False

/- A drawing of the existing walls of a mesh: grid paths; a connector meets its two walls, any two
other walls are disjoint. -/
structure MeshDrawing (α β : Type) where
  /- The walls that exist. -/
  ok : MWall α β → Prop
  wall : MWall α β → List (ℕ × ℕ)
  path : ∀ w, ok w → IsGridPath (wall w)
  okc : ∀ x e, ok (.conn x e) → ok (.vert x) ∧ ok (.edge e)
  meet : ∀ x e, ok (.conn x e) → (∃ c ∈ wall (.conn x e), c ∈ wall (.vert x)) ∧
    (∃ c ∈ wall (.conn x e), c ∈ wall (.edge e))
  disj : ∀ w w', ok w → ok w' → w ≠ w' → ¬ w.Adj w' → ∀ c ∈ wall w, c ∉ wall w'

namespace MeshDrawing

variable {α β : Type} (D : MeshDrawing α β)

/- Indices of the core of the edge wall `e` between the connectors of `x` and `y`. -/
noncomputable def gammaIdx (x y : α) (e : β) : ℕ × ℕ :=
  if h : (∃ c ∈ D.wall (.edge e), c ∈ D.wall (.conn x e)) ∧
      (∃ c ∈ D.wall (.edge e), c ∈ D.wall (.conn y e)) then
    let P := D.wall (.edge e)
    (Classical.choose (exists_clean P (· ∈ D.wall (.conn x e)) (· ∈ D.wall (.conn y e)) h.1 h.2),
     Classical.choose (Classical.choose_spec
       (exists_clean P (· ∈ D.wall (.conn x e)) (· ∈ D.wall (.conn y e)) h.1 h.2)))
  else (0, 0)

private theorem gammaIdx_spec (x y : α) (e : β) (ox : D.ok (.conn x e))
    (oy : D.ok (.conn y e)) :
    ∃ (hi : (D.gammaIdx x y e).1 < (D.wall (.edge e)).length)
      (hj : (D.gammaIdx x y e).2 < (D.wall (.edge e)).length),
      (D.wall (.edge e))[(D.gammaIdx x y e).1] ∈ D.wall (.conn x e) ∧
      (D.wall (.edge e))[(D.gammaIdx x y e).2] ∈ D.wall (.conn y e) ∧
      ∀ m (hm : m < (D.wall (.edge e)).length),
        min (D.gammaIdx x y e).1 (D.gammaIdx x y e).2 < m →
        m < max (D.gammaIdx x y e).1 (D.gammaIdx x y e).2 →
        (D.wall (.edge e))[m] ∉ D.wall (.conn x e) ∧
          (D.wall (.edge e))[m] ∉ D.wall (.conn y e) := by
  have h : (∃ c ∈ D.wall (.edge e), c ∈ D.wall (.conn x e)) ∧
      (∃ c ∈ D.wall (.edge e), c ∈ D.wall (.conn y e)) := by
    obtain ⟨-, c, hc1, hc2⟩ := D.meet x e ox
    obtain ⟨-, d, hd1, hd2⟩ := D.meet y e oy
    exact ⟨⟨c, hc2, hc1⟩, ⟨d, hd2, hd1⟩⟩
  unfold gammaIdx
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_clean _ (· ∈ D.wall (.conn x e)) (· ∈ D.wall (.conn y e)) h.1 h.2))

/- The core of edge wall `e`, from the connector of `x` to the connector of `y`. -/
noncomputable def gamma (x y : α) (e : β) : List (ℕ × ℕ) :=
  between (D.wall (.edge e)) (D.gammaIdx x y e).1 (D.gammaIdx x y e).2

private theorem conn_disj {x y : α} {e : β} (hxy : x ≠ y) (ox : D.ok (.conn x e))
    (oy : D.ok (.conn y e)) : ∀ c ∈ D.wall (.conn x e), c ∉ D.wall (.conn y e) :=
  D.disj _ _ ox oy (by simp [hxy]) (by simp [MWall.Adj])

theorem gamma_props (x y : α) (e : β) (hxy : x ≠ y) (ox : D.ok (.conn x e))
    (oy : D.ok (.conn y e)) :
    ∃ cx cy, (D.gamma x y e).head? = some cx ∧ (D.gamma x y e).getLast? = some cy ∧
      cx ∈ D.wall (.conn x e) ∧ cy ∈ D.wall (.conn y e) ∧
      (∀ c ∈ D.gamma x y e, c ∈ D.wall (.conn x e) → c = cx) ∧
      (∀ c ∈ D.gamma x y e, c ∈ D.wall (.conn y e) → c = cy) ∧
      2 ≤ (D.gamma x y e).length ∧ (D.gamma x y e).Nodup ∧ (D.gamma x y e).IsChain GridAdj ∧
      ∀ c ∈ D.gamma x y e, c ∈ D.wall (.edge e) := by
  obtain ⟨hi, hj, h1, h2, h3⟩ := D.gammaIdx_spec x y e ox oy
  set i := (D.gammaIdx x y e).1
  set j := (D.gammaIdx x y e).2
  have hP := D.path (.edge e) (D.okc x e ox).2
  have hne : i ≠ j := by
    intro e'
    have h2' : (D.wall (.edge e))[i] ∈ D.wall (.conn y e) := by
      have : (D.wall (.edge e))[i] = (D.wall (.edge e))[j] := getElem_congr rfl e' _
      rw [this]; exact h2
    exact D.conn_disj hxy ox oy _ h1 h2'
  refine ⟨_, _, (head?_between hi).trans (List.getElem?_eq_getElem hi),
    (getLast?_between hj).trans (List.getElem?_eq_getElem hj), h1, h2, ?_, ?_, ?_,
    nodup_between hP.2.1 _ _, isChain_between hP.2.2 _ _, fun c hc => between_sub hc⟩
  · intro c hc hcx
    obtain ⟨m, hm1, hm2, hm, rfl⟩ := mem_between hc
    have : m = i ∨ m = j ∨ (min i j < m ∧ m < max i j) := by omega
    rcases this with h | h | ⟨a, b⟩
    · exact getElem_congr rfl h _
    · have : (D.wall (.edge e))[m] = (D.wall (.edge e))[j] := getElem_congr rfl h _
      rw [this] at hcx; exact absurd h2 (D.conn_disj hxy ox oy _ hcx)
    · exact absurd hcx (h3 m hm a b).1
  · intro c hc hcy
    obtain ⟨m, hm1, hm2, hm, rfl⟩ := mem_between hc
    have : m = i ∨ m = j ∨ (min i j < m ∧ m < max i j) := by omega
    rcases this with h | h | ⟨a, b⟩
    · have : (D.wall (.edge e))[m] = (D.wall (.edge e))[i] := getElem_congr rfl h _
      rw [this] at hcy; exact absurd hcy (D.conn_disj hxy ox oy _ h1)
    · exact getElem_congr rfl h _
    · exact absurd hcy (h3 m hm a b).2
  · change 2 ≤ (between _ i j).length
    rw [length_between hi hj]; omega

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
