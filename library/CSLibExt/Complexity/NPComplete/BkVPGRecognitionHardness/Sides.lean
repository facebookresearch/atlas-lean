/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.HexIdx
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Face

/-!
# Sides of two simple loops

A side of a simple loop is connected (discrete Jordan theorem), so a walk of faces inside it crosses
no step of a second loop whose new steps all touch the other side of the first loop: the side lies
on one side of the second loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open StatMech.Lattice

private theorem step_of_image_adj {L : List (ℕ × ℕ)} (h : SimpleLoop L) {c d : ℕ × ℕ}
    (hcd : (imageGraph (loopGraph L h)).Adj (nsite c) (nsite d)) :
    (c, d) ∈ csteps L ∨ (d, c) ∈ csteps L := by
  have hl : L ≠ [] := by intro h'; have := h.three; simp [h'] at this
  obtain ⟨i, j, hij, hi, hj⟩ := hcd
  have hi' : L[i.val] = c := nsite_injective hi
  have hj' : L[j.val] = d := nsite_injective hj
  change (SimpleGraph.cycleGraph L.length).Adj i j at hij
  rcases SimpleGraph.cycleGraph_adj'.mp hij with h1 | h1
  · right
    rw [mem_csteps_iff hl]
    refine ⟨j.val, j.isLt, ?_⟩
    have := succ_of_sub_eq_one h1
    rw [← hi', ← hj']
    congr 1
    exact getElem_congr rfl this _
  · left
    rw [mem_csteps_iff hl]
    refine ⟨i.val, i.isLt, ?_⟩
    have := succ_of_sub_eq_one h1
    rw [← hi', ← hj']
    congr 1
    exact getElem_congr rfl this _

/- `p` is a corner of the unit face with lower left corner `a`. -/
private def Corner (p a : Site 2) : Prop :=
  (p 0 = a 0 ∨ p 0 = a 0 + 1) ∧ (p 1 = a 1 ∨ p 1 = a 1 + 1)

private theorem shared_corners {a b : Site 2} (hab : (hypercubicLattice 2).Adj a b) {p q : Site 2}
    (h : sharedPrimalEdge a b = s(p, q)) : Corner p a ∧ Corner q a := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  rw [site_eta a, site_eta b] at h
  rcases (show (b 0 = a 0 + 1 ∧ b 1 = a 1) ∨ (b 0 = a 0 - 1 ∧ b 1 = a 1) ∨
      (b 0 = a 0 ∧ b 1 = a 1 + 1) ∨ (b 0 = a 0 ∧ b 1 = a 1 - 1) by omega)
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at h
  · rw [sharedPrimalEdge_right, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Corner, faceCorner10, faceCorner11]
  · rw [sharedPrimalEdge_left, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Corner, faceCorner00, faceCorner01]
  · rw [sharedPrimalEdge_top, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Corner, faceCorner01, faceCorner11]
  · rw [sharedPrimalEdge_bottom, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Corner, faceCorner00, faceCorner10]

private theorem around_of_corner {c : ℕ × ℕ} {a : Site 2} (h : Corner (nsite c) a) : Around c
    (a 0, a 1) := by
  simp only [Corner, nsite, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  simp only [Around]
  omega

/- **Face sides of two loops.** Let `L` and `L'` be simple loops. If the points of every step of
`L'` that is not a step of `L` include one off `L` on the side of `L` other than `ω`, and some face
on the `ω` side of `L` is off the `ω'` side of `L'`, then no face is on both. -/
theorem side_disjoint {L L' : List (ℕ × ℕ)} (h : SimpleLoop L) (h' : SimpleLoop L') {ω ω' : ℤ}
    (H1 : ∀ c d, (c, d) ∈ csteps L' → (c, d) ∉ csteps L → (d, c) ∉ csteps L →
      (c ∉ L ∧ wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) ≠ ω) ∨
      (d ∉ L ∧ wind (csteps L) ((d.1 : ℤ), (d.2 : ℤ)) ≠ ω))
    {G : Site 2} (hG : wind (csteps L) (G 0, G 1) = ω) (hG' : wind (csteps L') (G 0, G 1) ≠ ω') :
    ∀ F : Site 2, wind (csteps L) (F 0, F 1) = ω → wind (csteps L') (F 0, F 1) ≠ ω' := by
  intro F hF
  obtain ⟨σ, -, -, reach0, reachσ⟩ := jordan h
  have hreach : (whb_faceRegion (imageGraph (loopGraph L h))).Reachable F G := by
    by_cases hω : ω = 0
    · subst hω; exact (reach0 F hF).trans (reach0 G hG).symm
    · exact reachσ F G (hF ▸ hω) (hG ▸ hω)
  have hcl : ∀ c, c ∉ L → ∀ a : Site 2, Around c (a 0, a 1) →
      wind (csteps L) (a 0, a 1) = wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) := by
    intro c hc a ha
    refine wind_around (closed_csteps L) h.adj (fun e he => ⟨fun e1 => ?_, fun e2 => ?_⟩) ha
    · exact hc (by rw [← e1]; exact (mem_csteps he).1)
    · exact hc (by rw [← e2]; exact (mem_csteps he).2)
  -- along a walk inside the `ω` side of `L`, the winding of `L'` does not change
  have step : ∀ a b : Site 2, (whb_faceRegion (imageGraph (loopGraph L h))).Adj a b →
      wind (csteps L) (a 0, a 1) = ω →
      wind (csteps L') (a 0, a 1) = wind (csteps L') (b 0, b 1) := by
    intro a b hab ha
    by_cases hin : sharedPrimalEdge a b ∈ (imageGraph (loopGraph L' h')).edgeSet
    · exfalso
      obtain ⟨p, q, e, -, -⟩ := sharedPrimalEdge_corners hab.1
      rw [e] at hin
      obtain ⟨⟨c, -, rfl⟩, ⟨d, -, rfl⟩⟩ := mem_image_edgeSet h' hin
      obtain ⟨k1, k2⟩ := shared_corners hab.1 e
      have hnotL : s(nsite c, nsite d) ∉ (imageGraph (loopGraph L h)).edgeSet := by
        have := hab.2; rwa [e] at this
      rcases step_of_image_adj h' hin with hs | hs
      · rcases H1 c d hs (fun h1 => hnotL (image_adj_of_step h h1))
            (fun h1 => hnotL (by have := image_adj_of_step h h1; exact this.symm)) with
          ⟨hc, hw⟩ | ⟨hd, hw⟩
        · exact hw (by rw [← hcl c hc a (around_of_corner k1)]; exact ha)
        · exact hw (by rw [← hcl d hd a (around_of_corner k2)]; exact ha)
      · rcases H1 d c hs (fun h1 => hnotL (by have := image_adj_of_step h h1; exact this.symm))
            (fun h1 => hnotL (image_adj_of_step h h1)) with ⟨hd, hw⟩ | ⟨hc, hw⟩
        · exact hw (by rw [← hcl d hd a (around_of_corner k2)]; exact ha)
        · exact hw (by rw [← hcl c hc a (around_of_corner k1)]; exact ha)
    · exact wind_eq_of_faceRegion_adj h' ⟨hab.1, hin⟩
  obtain ⟨w⟩ := hreach
  have key : ∀ a b (w : (whb_faceRegion (imageGraph (loopGraph L h))).Walk a b),
      wind (csteps L) (a 0, a 1) = ω → wind (csteps L') (a 0, a 1) =
        wind (csteps L') (b 0, b 1) := by
    intro a b w
    induction w with
    | nil => intro _; rfl
    | cons hadj w ih =>
      intro ha
      rw [step _ _ hadj ha]
      exact ih ((wind_eq_of_faceRegion_adj h hadj).symm.trans ha)
  rw [key F G w hF]
  exact hG'

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
