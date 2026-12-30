/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Entry
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Join

/-!
# Traversal order of the extreme paths

Choose the upper row first when the selected end agrees with the path bit. Switching
the path bit reverses the roles of the rows without changing the traversal direction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

variable {n : ℕ} {I : Instance} {t : Coeff n} (M : Model t I) (e : Slot n) (s b : Bool)

/-- The graph joins the selected hub to both corners of the near side. -/
def Joined (G : Graph I) := ∀ r, G.Adj (M.apex e s) (M.endPt e s r)

/-- Characterization of the directed path in terms of its two traversals, up to the
order of the endpoints of each bridge. -/
theorem path_order (z : Sym2 (Fin I.1)) :
    (∃ i j, PathPair b i j ∧ z = s(M.atStep e true i, M.atStep e false j)) ↔
    (∃ i, z = s(M.rail e s (!(s == b)) 0, M.rail e s (s == b) i)) ∨
    ∃ j, z = s(M.rail e s (s == b) (Fin.last _), M.rail e s (!(s == b)) j) := by
  have first (r : Bool) : (∃ i, z = s(M.rail e s (!r) 0, M.rail e s r i)) ↔
      ∃ i, z = s(M.atStep e (!r) (endAt n s), M.atStep e r i) := by
    simp only [rail,(travel_ends n s).1]
    exact ((travel_bij n s).2.exists
      (p := fun i => z = s(M.atStep e (!r) (endAt n s), M.atStep e r i))).symm
  have second (r : Bool) : (∃ j, z = s(M.rail e s r (Fin.last _), M.rail e s (!r) j)) ↔
      ∃ j, z = s(M.atStep e r (endAt n (!s)), M.atStep e (!r) j) := by
    simp only [rail,(travel_ends n s).2]
    exact ((travel_bij n s).2.exists
      (p := fun j => z = s(M.atStep e r (endAt n (!s)), M.atStep e (!r) j))).symm
  have h : (∃ i j, PathPair b i j ∧ z = s(M.atStep e true i, M.atStep e false j)) ↔
      (∃ j, z = s(M.atStep e true (endAt n (!b)), M.atStep e false j)) ∨
      ∃ i, z = s(M.atStep e false (endAt n b), M.atStep e true i) := by
    constructor
    · rintro ⟨i,j,h,rfl⟩
      rcases h with rfl | rfl
      · exact .inl ⟨j,rfl⟩
      · exact .inr ⟨i,Sym2.eq_swap⟩
    · rintro (⟨j,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨_,j,.inl rfl,rfl⟩
      · exact ⟨i,_,.inr rfl,Sym2.eq_swap⟩
  rw [h,first,second]
  cases s <;> cases b <;> first | exact Iff.rfl | exact or_comm

/-- The graph contains the directed local filling and the two near spokes, so in clean
coordinates it is ready to traverse the path in this order. -/
theorem ready (ht : Clean t) {G : Graph I} (hj : M.Joined e s G)
    (hf : ∀ x y, M.filled e b x y → G.Adj x y) :
    Ready I G (M.apex e s) (M.rail e s (s == b)) (M.rail e s (!(s == b))) := by
  let r := s == b
  have first : Leg I (M.rail e s r) (M.rail e s (!r) 0) (M.apex e s) :=
    M.leg e ht s r _
  have second : Leg I (M.rail e s (!r)) (M.rail e s r (Fin.last _)) (M.apex e s) := by
    have h := M.leg e ht s (!r) (travel s (Fin.last (span n)))
    rw [Bool.not_not] at h
    exact h
  have reach {x y : Fin I.1}
      (h : (∃ i, s(x,y) = s(M.rail e s (!r) 0, M.rail e s r i)) ∨
        ∃ j, s(x,y) = s(M.rail e s r (Fin.last _), M.rail e s (!r) j)) : G.Adj x y := by
    obtain ⟨i,j,hp,he⟩ := (M.path_order e s b _).mpr h
    rw [← G.mem_edgeSet,he]
    exact hf _ _ (.inr ⟨i,j,hp,rfl,rfl⟩)
  have next (r : Bool) (i : Fin (span n)) :
      G.Adj (M.atStep e r i.castSucc) (M.atStep e r i.succ) :=
    hf _ _ (.inl ⟨r,i.castSucc,i.succ,⟨Nat.zero_le _,Fin.castSucc_lt_succ,.inl rfl⟩,rfl,rfl⟩)
  have edge (a : Bool) (i : Fin (span n)) :
      G.Adj (M.rail e s a i.castSucc) (M.rail e s a i.succ) := by
    cases s
    · exact next a i
    · simp only [rail,travel,↓reduceIte,Fin.rev_castSucc,Fin.rev_succ]
      exact (next a i.rev).symm
  change Ready I G _ (M.rail e s r) (M.rail e s (!r))
  refine ⟨first,second,?_,?_,?_,?_,fun i => reach (.inl ⟨i,rfl⟩),
    fun j => reach (.inr ⟨j,rfl⟩),edge _,edge _⟩
  · intro i j; cases r <;> simp [rail,atStep,rowPt]
  · simp only [rail,(travel_ends n s).1]
    cases r
    · exact M.entrance e s ht
    · exact (M.entrance e s ht).swap
  · rw [rail,(travel_ends n s).1]; exact (hj _).symm
  · rw [rail,(travel_ends n s).1]; exact hj _

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
