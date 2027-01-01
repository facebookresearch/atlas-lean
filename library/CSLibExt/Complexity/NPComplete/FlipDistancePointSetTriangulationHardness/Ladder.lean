/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Strip
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Cover

/-!
# The two extreme fillings of a lens

Use the same two fans in both states. Between them the bridges follow two sides of
the index square. A missing bridge crosses the one at the bend of that path.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {I : Instance} {t : Coeff n}

/-- The path moving along the top row first for `false` and the bottom row first for `true`. -/
def PathPair (b : Bool) (i j : Step n) := i = endAt n (!b) ∨ j = endAt n b

/-- Two bridges of the same extreme path do not run in opposite orders. -/
theorem compatible {b : Bool} {i j k l : Step n} (h : PathPair b i j) (h' : PathPair b k l) :
    ¬ ((i < k ∧ l < j) ∨ (k < i ∧ j < l)) := by
  cases b <;> simp only [PathPair, endAt, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_last, Fin.lt_def] at h h' ⊢ <;> omega

namespace Model

variable (M : Model t I) (e : Slot n) (b : Bool)

/-- All numbered vertices of one lens. -/
def chain : Set (Fin I.1) := {x | mark (M.idx.symm x) = .inr e}

/-- The two crescent fans. -/
def Crescents (x y : Fin I.1) := ∃ r, Fan (M.atStep e r) 0 1 x y

/-- Bridges of the selected extreme path, directed from the upper to the lower row. -/
def Middle (x y : Fin I.1) := ∃ i j, PathPair b i j ∧ x = M.atStep e true i ∧ y = M.atStep e false j

/-- The directed filling of a lens combines its two fans and one bridge path. -/
def filled (x y : Fin I.1) := M.Crescents e x y ∨ M.Middle e b x y

/-- Every indexed row point belongs to its chain. -/
theorem mem_chain (r : Bool) (i : Step n) : M.atStep e r i ∈ M.chain e := by
  simp [chain, atStep, rowPt, mark]

/-- Every point of a chain has a row and index in that chain. -/
theorem chain_cases {x : Fin I.1} (hx : x ∈ M.chain e) : ∃ r i, x = M.atStep e r i := by
  obtain ⟨r,i,hi⟩ := row_of_mark (show mark (M.idx.symm x) = .inr e from hx)
  exact ⟨r,i,(M.idx.apply_symm_apply _).symm.trans (congrArg M.idx hi)⟩

/-- The four rim segments are present in either extreme filling in one orientation. -/
theorem rim_filled {x y : Fin I.1} (h : M.Rim e x y) : M.filled e b x y ∨ M.filled e b y x := by
  rcases h with ⟨r,rfl,rfl⟩ | ⟨s,rfl,rfl⟩
  · have hs := span_pos n
    have he : Spoke 0 1 (0 : Step n) (Fin.last _) :=
      ⟨le_rfl,hs,.inr (.inl ⟨rfl,hs⟩)⟩
    exact .inl (.inl ⟨r,0,Fin.last _,he,rfl,rfl⟩)
  · refine .inr (.inr ⟨endAt n s,endAt n s,?_,rfl,rfl⟩)
    cases b <;> cases s <;> simp [PathPair]

/-- The two fans and one extreme bridge path form a maximal noncrossing family on
this lens in clean coordinates and general position. -/
theorem tiling (ht : Clean t) (gp : GeneralPosition (pts I)) :
    Tiling (pts I) (M.chain e) (M.filled e b) := by
  have fan (r : Bool) := (M.row_arc gp e r).fan 0 1 (Nat.succ_lt_succ (span_pos n))
  constructor
  · rintro _ _ (⟨r,i,j,h,rfl,rfl⟩ | ⟨i,j,_,rfl,rfl⟩)
    · exact ⟨(M.row_arc gp e r).1.ne h.2.1.ne,M.mem_chain e _ _,M.mem_chain e _ _⟩
    · exact ⟨by simp [atStep,rowPt], M.mem_chain e _ _,M.mem_chain e _ _⟩
  · rintro x y a c (⟨r,h⟩ | ⟨i,j,h,rfl,rfl⟩) (⟨s,h'⟩ | ⟨k,l,h',rfl,rfl⟩) hc
    · by_cases he : s = r
      · subst s; exact (fan r).planar _ _ _ _ h h' hc
      obtain rfl : s = !r := by cases r <;> cases s <;> simp_all
      obtain ⟨i,j,hij,rfl,rfl⟩ := h
      obtain ⟨k,l,_,rfl,rfl⟩ := h'
      exact M.apart e ht r hij.2.1 k l hc
    · obtain ⟨i,j,hij,rfl,rfl⟩ := h
      exact M.chord_bridge e ht r hij.2.1 k l hc
    · obtain ⟨k,l,hkl,rfl,rfl⟩ := h'
      exact M.chord_bridge e ht s hkl.2.1 i j hc.symm
    · exact compatible h h' ((M.bridge_cross e ht _ _ _ _).mp hc)
  · have diff (i j : Step n) (he : ¬ M.filled e b (M.atStep e true i) (M.atStep e false j)) :
        ∃ x y, M.filled e b x y ∧ Crosses (pts I) (M.atStep e true i) (M.atStep e false j) x y := by
      have hn : ¬ PathPair b i j := fun h => he (.inr ⟨i,j,h,rfl,rfl⟩)
      refine ⟨_,_,.inr ⟨endAt n (!b),endAt n b,.inl rfl,rfl,rfl⟩,?_⟩
      rw [M.bridge_cross e ht]
      cases b <;> simp only [PathPair, endAt, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_last, Fin.lt_def] at hn ⊢ <;> omega
    intro x y hx hy hn he he'
    obtain ⟨r,i,rfl⟩ := M.chain_cases e hx
    obtain ⟨s,j,rfl⟩ := M.chain_cases e hy
    by_cases h : r = s
    · subst s
      obtain ⟨x,y,hxy,hc⟩ := (fan r).full _ _ ⟨i,Nat.zero_le _,rfl⟩ ⟨j,Nat.zero_le _,rfl⟩ hn
        (fun h => he (.inl ⟨r,h⟩)) (fun h => he' (.inl ⟨r,h⟩))
      exact ⟨x,y,.inl ⟨r,hxy⟩,hc⟩
    cases r <;> cases s
    · contradiction
    · obtain ⟨x,y,hxy,hc⟩ := diff j i he'
      exact ⟨x,y,hxy,hc.swap_left⟩
    · exact diff i j he
    · contradiction

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
