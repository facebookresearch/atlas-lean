/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Equivalence
import Mathlib.Tactic.FinCases

/-!
# Constant instances for the boundary cases

A triangle with identical edge lists needs no flips. The empty bit string fails to
decode. These two strings suffice for all source graphs on fewer than two vertices
and all invalid inputs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp Internal.Geometry
open ConstrainedTriangulation (coord)

/-- The integer right triangle, with all three edges listed twice, once per graph,
and allowance one. -/
def triangle : Instance :=
  (3,[parts (0,0),parts (1,0),parts (0,1)],[(0,1),(0,2),(1,2)],[(0,1),(0,2),(1,2)],1)

private theorem triangle_gp : GeneralPosition (pts triangle) := by
  have inj : ∀ a b : Fin 3, coord (pointSet triangle) a = coord (pointSet triangle) b → a = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have strict : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      area (coord (pointSet triangle) a) (coord (pointSet triangle) b)
        (coord (pointSet triangle) c) ≠ 0 := by decide
  constructor
  · intro a b he
    apply inj
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst he))
      (Int.cast_injective (congrArg Prod.snd he))
  · intro a b c hab hbc hac hc
    have ho : Orient (pts triangle) a b c = 0 := (collinear_iff_cross_eq_zero _ _ _).mp hc
    rw [pts,orient_point_eq_int,Int.cast_eq_zero] at ho
    exact strict a b c hab hbc hac ho

/-- The encoded triangle is a fixed accepted input. -/
theorem triangle_yes : flipDistancePointSetTriangulationDec (bitEncode triangle) = true := by
  have gp := triangle_gp
  have ht : IsTriangulation triangle (T₁ triangle) := by
    apply (isTriangulation_iff gp _).mpr
    constructor
    · intro a b c d _ _ hc
      obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := hc.distinct
      have impossible : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a ≠ c → a ≠ d →
          b ≠ c → b ≠ d → False := by intros; omega
      exact impossible a b c d hab hcd hac had hbc hbd
    · have adj : ∀ i j : Fin 3, i ≠ j → ((i.val,j.val) ∈ triangle.2.2.1 ∨
          (j.val,i.val) ∈ triangle.2.2.1) := by decide
      intro a b hn he
      exact (he ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn,adj _ _ hn⟩)).elim
  have lists : triangle.2.2.1.Nodup ∧ ∀ e ∈ triangle.2.2.1,
      e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 ∧ (e.2,e.1) ∉ triangle.2.2.1 := by decide
  apply (accept _).mpr
  refine ⟨⟨rfl,?_,gp.2,lists,lists,ht,ht,by decide⟩,.nil,Nat.zero_le _⟩
  intro i j he
  apply gp.1
  simp only [pts,ConstrainedTriangulation.point,he]

/-- The empty word fails the instance decoder. -/
theorem empty_no : flipDistancePointSetTriangulationDec [] = false := by
  rfl

/-- With the correct number of bits, a graph on at most one vertex admits a vertex
cover of any requested size not exceeding the vertex count. -/
theorem tiny_cover {n k : ℕ} (hn : n < 2) (hk : k ≤ n) {bits : List Bool}
    (hb : bits.length = pairsCount n) : vertexCoverDec (encodeKG k n bits) = true := by
  rw [cover_iff hb hk]
  refine ⟨∅,by simp,?_⟩
  intro e
  have he : e.lo.val < e.hi.val := e.lt
  omega

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
