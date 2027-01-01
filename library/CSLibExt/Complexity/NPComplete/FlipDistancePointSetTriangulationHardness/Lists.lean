/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Output
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.FinRange

/-!
# Encoding a numbered point set and two normalized edge lists

The vertices run in the order of the equivalence `number`. Test pairs of indices and
emit only edges in increasing orientation. The well-formedness of the edge lists does
not rely on the point set being in general position.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Cslib.Complexity.Karp
open ConstrainedTriangulation (coord point)

variable {N n : ℕ} {t : Coeff n}

/-- Store each integer by its two nonnegative parts. -/
def parts (p : ℤ × ℤ) := ((p.1.toNat,(-p.1).toNat),(p.2.toNat,(-p.2).toNat))

open Classical in
/-- Enumerate precisely the increasing pairs satisfying `R`, in row-major order. -/
noncomputable def edgeList (N : ℕ) (R : Fin N → Fin N → Prop) : List (ℕ × ℕ) :=
  (((List.finRange N) ×ˢ (List.finRange N)).filter fun p => decide (p.1 < p.2 ∧ R p.1 p.2)).map
    fun p => (p.1.val,p.2.val)

/-- The emitted list has no duplicates. Each pair has distinct endpoints below `N`,
and its reversal is absent, by `List.Nodup.product` and injectivity of `Fin.val`. -/
theorem normalized (N : ℕ) (R : Fin N → Fin N → Prop) :
    (edgeList N R).Nodup ∧ ∀ e ∈ edgeList N R, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧
      (e.2,e.1) ∉ edgeList N R := by
  classical
  have lt (e) (h : e ∈ edgeList N R) : e.1 < e.2 ∧ e.2 < N := by
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨(of_decide_eq_true (List.mem_filter.mp hp).2).1,j.isLt⟩
  constructor
  · apply List.Nodup.map
    · intro a b h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
    · exact ((List.nodup_finRange N).product (List.nodup_finRange N)).filter _
  · intro e h
    have he := lt _ h
    exact ⟨he.1.trans he.2,he.2,he.1.ne,fun hr => he.1.not_ge (lt _ hr).1.le⟩

/-- The simple graph recovered from the list is the intended graph if `R` is its
adjacency relation. -/
theorem graph_eq {R : Fin N → Fin N → Prop} {G : SimpleGraph (Fin N)}
    (h : ∀ i j, G.Adj i j ↔ R i j) : edgeGraph N (edgeList N R) = G := by
  classical
  have mem (i j : Fin N) : (i.val,j.val) ∈ edgeList N R ↔ i < j ∧ G.Adj i j := by
    constructor
    · intro he
      obtain ⟨⟨a,b⟩,ha,heq⟩ := List.mem_map.mp he
      obtain rfl : a = i := Fin.ext (congrArg Prod.fst heq)
      obtain rfl : b = j := Fin.ext (congrArg Prod.snd heq)
      have hd := of_decide_eq_true (List.mem_filter.mp ha).2
      exact ⟨hd.1,(h _ _).mpr hd.2⟩
    · rintro ⟨hlt,he⟩
      exact List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_finRange _,List.mem_finRange _⟩,decide_eq_true ⟨hlt,(h _ _).mp he⟩⟩,rfl⟩
  ext i j
  rw [edgeGraph,SimpleGraph.fromRel_adj,mem,mem]
  constructor
  · rintro ⟨_,⟨_,he⟩ | ⟨_,he⟩⟩
    · exact he
    · exact he.symm
  · intro he
    exact ⟨he.ne,(lt_or_gt_of_ne he.ne).imp (fun h => ⟨h,he⟩) (fun h => ⟨h,he.symm⟩)⟩

/-- The original edge predicate with the vertex numbers as arguments. -/
def numbered (t : Coeff n) (b : Slot n → Bool) (i j : Fin (count n)) :=
  OutputEdge t b ((number n).symm i) ((number n).symm j)

/-- The raw flip instance for a choice of coordinates, a target cover size and the
active pair bits. No graph search appears in its definition. -/
noncomputable def instanceOf (t : Coeff n) (k : ℕ) (b : Slot n → Bool) : Instance :=
  (count n, List.ofFn fun i => parts (site t ((number n).symm i)),
    edgeList (count n) (numbered t (fun _ => false)), edgeList (count n) (numbered t b),
    allowance n k)

/-- The raw point list realizes the specified coordinates, by `Int.toNat_sub_toNat_neg`. -/
noncomputable def model (t : Coeff n) (k : ℕ) (b : Slot n → Bool) : Model t (instanceOf t k b) where
  idx := number n
  at_site := by
    intro p
    let xy (i : Fin (count n)) := parts (site t ((number n).symm i))
    have hn : (number n p).val < (List.ofFn xy).length := by
      rw [List.length_ofFn]; exact (number n p).isLt
    have he : (List.ofFn xy).getD (number n p).val ((0,0),(0,0)) = parts (site t p) := by
      rw [List.getD_eq_getElem _ _ hn,List.getElem_ofFn]
      exact congrArg (fun a => parts (site t a)) ((number n).symm_apply_apply p)
    have eq := congrArg Internal.RawArith.coordOf he
    exact eq.trans (by simp only [Internal.RawArith.coordOf,parts,Int.toNat_sub_toNat_neg])

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
