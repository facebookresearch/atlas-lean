/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Extend
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Rotation

/-!
# Passing to the core with one exposed hub

After rotation, all the edges of the shortened cap fan are present. Edges not internal
to the new regions are independent of the choice of extreme paths. Hence it suffices
to extend one restriction to a triangulation and use that extension for all paths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {u : Fin n}

namespace Model

variable (M : Model t I) (u : Fin n) (A : Graph I)

private theorem shortened (bits : Slot n → Bool) :
    M.inside (some u) (fun _ => initial n) bits ≤ M.rotate u bits A (lastPos n) := by
  have inc (r x y) (h : M.piece (some u) (fun _ => initial n) bits r x y) :
      M.piece none (threshold u (lastPos n)) bits r x y := by
    cases r with
    | inr => exact h
    | inl v =>
      by_cases he : v = u
      · subst v
        obtain ⟨i,j,hs,rfl,rfl⟩ := h
        refine ⟨i,j,?_,rfl,rfl⟩
        simp only [Spoke, start, threshold, initial, ↓reduceIte, Fin.val_one,
          Fin.val_zero, reduceCtorEq, Fin.lt_def] at hs ⊢
        have hj : j.val ≤ (lastPos n).val := Fin.le_last _
        omega
      · simpa only [piece, start, threshold, Option.some.injEq, Ne.symm he, he,
          reduceCtorEq, ↓reduceIte] using h
  intro x y h
  obtain ⟨r,he|he⟩ := from_bundle h
  · exact .inl (to_bundle h.ne (inc r _ _ he))
  · exact .inl (to_bundle h.ne.symm (inc r _ _ he)).symm

private theorem fixed (ht : Clean t) (gp : GeneralPosition (pts I)) (bits bits' : Slot n → Bool)
    {x y : Fin I.1} (he : (M.rotate u bits A (lastPos n)).Adj x y)
    (hn : ¬ ∃ r, x ∈ M.region (some u) r ∧ y ∈ M.region (some u) r) :
    (M.rotate u bits' A (lastPos n)).Adj x y := by
  have same {a c : Fin I.1} (h : ¬ ∃ r, a ∈ M.region (some u) r ∧ c ∈ M.region (some u) r)
      (r) (hr : M.piece none (threshold u (lastPos n)) bits r a c) :
      M.piece none (threshold u (lastPos n)) bits' r a c := by
    cases r with
    | inl => exact hr
    | inr e =>
      have h₀ := (M.tiling e (bits e) ht gp).ends a c hr
      exact (h ⟨.inr e,h₀.2⟩).elim
  have ne := he.ne
  rcases he with h | h
  · obtain ⟨r,hr|hr⟩ := from_bundle h
    · exact .inl (to_bundle ne (same hn r hr))
    · have hn' : ¬ ∃ r, y ∈ M.region (some u) r ∧ x ∈ M.region (some u) r := by
        rintro ⟨s,hy,hx⟩; exact hn ⟨s,hx,hy⟩
      exact .inl (to_bundle ne.symm (same hn' r hr)).symm
  · exact .inr h

/-- Whenever every rotated graph is a triangulation and the coefficients are clean,
one exposed core triangulation containing the walls reproduces them all. -/
theorem expose (ht : Clean t) (C : Core M (some u))
    (h : ∀ b, IsTriangulation I (M.rotate u b A (lastPos n))) :
    ∃ G, IsTriangulation C.small G ∧ C.rim ≤ G ∧
      ∀ b, M.rotate u b A (lastPos n) = M.draw (some u) (fun _ => initial n) b (G.map C.embed) := by
  let b₀ : Slot n → Bool := fun _ => false
  have gp := M.gp ht C.three_full
  obtain ⟨G,hg,hr,hs⟩ := C.extend gp (h b₀)
    ((M.keep_walls _ _ _).trans (M.shortened u A b₀))
  refine ⟨G,hg,hr,fun b => C.recover ht (h b) (M.shortened u A b) hg hr ?_⟩
  exact fun _ _ he hn => hs (M.fixed u A ht gp b b₀ he hn)

end Model

/-- From a triangulated closed core in clean coordinates containing the rim, one can
open the cap at `u` within the depth bound. The destination core works for all bits. -/
theorem Core.opening (C : Core M none) (D : Core M (some u)) (ht : Clean t)
    {G : Graph C.small} (hg : IsTriangulation C.small G) (hr : C.rim ≤ G) :
    ∃ H, IsTriangulation D.small H ∧ D.rim ≤ H ∧ ∀ b,
      Moves I (M.draw none (fun _ => initial n) b (G.map C.embed))
        (M.draw (some u) (fun _ => initial n) b (H.map D.embed)) (depth n) := by
  have tri (b j) : IsTriangulation I (M.rotate u b (G.map C.embed) j) :=
    C.triangulation ht (threshold u j) b hg hr
  obtain ⟨H,hH,hR,eq⟩ := M.expose u (G.map C.embed) ht D (fun b => tri b _)
  refine ⟨H,hH,hR,fun b => ?_⟩
  rw [← eq b]
  exact M.open_cap u b _ (tri b)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
