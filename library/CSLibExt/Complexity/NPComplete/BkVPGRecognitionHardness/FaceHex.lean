/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Face
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.HexIdx

/-!
# Hex in a quadrilateral face

Two paths through a quadrilateral face of a mesh drawing, one between the cores of opposite
edges `e 0`, `e 2` and the other between `e 1`, `e 3`, with their inner points on the same side of
the face loop (inside or outside), meet.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

namespace MeshDrawing

variable {α β : Type} (D : MeshDrawing α β) (ends : β → α × α)

private theorem arcLoop_sixteen (A : Fin 16 → List (ℕ × ℕ)) :
    arcLoop A = ((A 0).dropLast ++ (A 1).dropLast ++ (A 2).dropLast ++ (A 3).dropLast) ++
      ((A 4).dropLast ++ (A 5).dropLast ++ (A 6).dropLast ++ (A 7).dropLast) ++
      ((A 8).dropLast ++ (A 9).dropLast ++ (A 10).dropLast ++ (A 11).dropLast) ++
      ((A 12).dropLast ++ (A 13).dropLast ++ (A 14).dropLast ++ (A 15).dropLast) := by
  simp [arcLoop, List.ofFn_succ, List.append_assoc]

/- A point of the core of an edge wall, run from `x` to `y`, that is not on the connector of `y` is
not its last point. -/
private theorem mem_dropLast_dgam {x y : α} {e : β} (h : Joins ends x y e)
    (oe : D.ok (.conn (ends e).1 e) ∧ D.ok (.conn (ends e).2 e)) {c : ℕ × ℕ}
    (hc : c ∈ D.dgam ends x e) (hy : c ∉ D.wall (.conn y e)) : c ∈ (D.dgam ends x e).dropLast := by
  obtain ⟨-, d2, -, -, -, -, -, -⟩ := D.dgam_props ends h oe
  have hne : D.dgam ends x e ≠ [] := List.ne_nil_of_mem hc
  rw [← List.dropLast_append_getLast hne, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hc
  · exfalso
    simp only [List.mem_singleton] at hc
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at d2
    obtain ⟨-, -, -, -, -, g6⟩ := D.gam_props ends e (joins_inc ends h).1 oe.1 oe.2
    have hyc : D.gend ends y e ∈ D.wall (.conn y e) := by
      rcases (joins_inc ends h).2.2 with hy' | hy'
      · rw [hy']; exact (D.gam_props ends e (joins_inc ends h).1 oe.1 oe.2).2.2.2.2.1
      · rw [hy']; exact g6
    exact hy (hc ▸ d2 ▸ hyc)

/- **Hex in a quadrilateral face.** A path from the core of `e 1` to that of `e 3` and a path from
the core of `e 0` to that of `e 2` share an inner point, if both have inner points, all on one side
of the face loop, and no end on the core of `e i` lies on the connector of `x (i + 1)` on `e i`. -/
theorem hex_face {x : Fin 4 → α} {e : Fin 4 → β} (hx : Function.Injective x)
    (he : Function.Injective e) (J : ∀ i, Joins ends (x i) (x (i + 1)) (e i))
    (hok : ∀ i, D.ok (.conn (ends (e i)).1 (e i)) ∧ D.ok (.conn (ends (e i)).2 (e i)))
    (hov : ∀ i, D.ok (.vert (x i))) (s : Bool)
    {p p' q q' : ℕ × ℕ}
    (hp : p ∈ D.dgam ends (x 1) (e 1)) (hp2 : p ∉ D.wall (.conn (x 2) (e 1)))
    (hp' : p' ∈ D.dgam ends (x 3) (e 3)) (hp'0 : p' ∉ D.wall (.conn (x 0) (e 3)))
    (hq : q ∈ D.dgam ends (x 0) (e 0)) (hq1 : q ∉ D.wall (.conn (x 1) (e 0)))
    (hq' : q' ∈ D.dgam ends (x 2) (e 2)) (hq'3 : q' ∉ D.wall (.conn (x 3) (e 2)))
    {N : List (ℕ × ℕ)} (hN : N ≠ []) (hPc : (p :: N ++ [p']).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ arcLoop (D.faceArc ends x e) ∧
      (wind (csteps (arcLoop (D.faceArc ends x e))) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0 ↔ s = true))
    {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (q :: M ++ [q']).IsChain GridAdj)
    (hMin : ∀ c ∈ M, c ∉ arcLoop (D.faceArc ends x e) ∧
      (wind (csteps (arcLoop (D.faceArc ends x e))) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0 ↔ s = true)) :
    ∃ c ∈ M, c ∈ N := by
  by_contra hno
  push Not at hno
  have hL := D.face_simpleLoop ends hx he J hok hov
  have a0 : D.faceArc ends x e 0 = D.dgam ends (x 0) (e 0) := D.faceArc_m0 ends x e 0 0 rfl rfl
  have a4 : D.faceArc ends x e 4 = D.dgam ends (x 1) (e 1) := D.faceArc_m0 ends x e 4 1 rfl rfl
  have a8 : D.faceArc ends x e 8 = D.dgam ends (x 2) (e 2) := D.faceArc_m0 ends x e 8 2 rfl rfl
  have a12 : D.faceArc ends x e 12 = D.dgam ends (x 3) (e 3) :=
    D.faceArc_m0 ends x e 12 3 rfl rfl
  have J0 : Joins ends (x 0) (x 1) (e 0) := J 0
  have J1 : Joins ends (x 1) (x 2) (e 1) := J 1
  have J2 : Joins ends (x 2) (x 3) (e 2) := J 2
  have J3 : Joins ends (x 3) (x 0) (e 3) := J 3
  have d0 := D.mem_dropLast_dgam ends J0 (hok 0) hq hq1
  have d4 := D.mem_dropLast_dgam ends J1 (hok 1) hp hp2
  have d8 := D.mem_dropLast_dgam ends J2 (hok 2) hq' hq'3
  have d12 := D.mem_dropLast_dgam ends J3 (hok 3) hp' hp'0
  rw [← a0] at d0; rw [← a4] at d4; rw [← a8] at d8; rw [← a12] at d12
  rw [arcLoop_sixteen] at hL hNin hMin
  cases s
  · exact hex4_out hL (by simp [d0]) (by simp [d4]) (by simp [d8]) (by simp [d12]) hN hPc
      (fun c hc => ⟨(hNin c hc).1, by have := (hNin c hc).2; simpa using this⟩) hM hQc
      (fun c hc => ⟨(hMin c hc).1, by have := (hMin c hc).2; simpa using this⟩) hno
  · exact hex4 hL (by simp [d0]) (by simp [d4]) (by simp [d8]) (by simp [d12]) hN hPc
      (fun c hc => ⟨(hNin c hc).1, by have := (hNin c hc).2; simpa using this⟩) hM hQc
      (fun c hc => ⟨(hMin c hc).1, by have := (hMin c hc).2; simpa using this⟩) hno

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
