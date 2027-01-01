/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphsDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import MathlibExt.Computability.TuringMachine.Composition

/-!
# From SAT to domination in chordal graphs

Use the very same polynomial-time map as for split graphs. The two languages need not
agree on arbitrary strings: they agree on the converter's range, since it emits only
split graphs or an undecodable string. This includes the zero-budget and fallback cases.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BitstringEncoding DominatingSet SimpleGraph
open DominatingSetSplitGraphs (IsSplitGraph dominatingSetSplitGraphsDec)
open DominatingSetSplitGraphs.Reduction

/-- An independent-side vertex in an induced cycle would have two adjacent neighbours.
Thus vertices 0 and 2 would both lie in the clique, also impossible. -/
private theorem split_chordal {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsSplitGraph G)
    (m : ℕ) (hm : 4 ≤ m) : ¬ (cycleGraph m).IsIndContained G := by
  obtain ⟨C, clique, indep⟩ := h
  rintro ⟨f⟩
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let d : Fin m := ⟨2, by omega⟩
  let e : Fin m := ⟨3, by omega⟩
  have mid (u v w : Fin m) (hu : (cycleGraph m).Adj u v) (hw : (cycleGraph m).Adj v w)
      (hne : u ≠ w) (huw : ¬ (cycleGraph m).Adj u w) : f v ∈ C := by
    by_contra hv
    have neighbor (x : Fin m) (hx : (cycleGraph m).Adj v x) : f x ∈ C := by
      by_contra hno
      have he := f.map_rel_iff.mpr hx
      exact indep (Finset.mem_compl.mpr hv) (Finset.mem_compl.mpr hno) he.ne he
    exact huw (f.map_rel_iff.mp (clique (neighbor u hu.symm) (neighbor w hw) (f.injective.ne hne)))
  have pd : f d ∈ C := by
    apply mid b d e <;> grind [cycleGraph_adj', Fin.coe_int_sub_eq_ite]
  let z : Fin m := ⟨m - 1, by omega⟩
  have pa : f a ∈ C := by
    apply mid z a b <;> grind [cycleGraph_adj', Fin.coe_int_sub_eq_ite]
  have had := f.map_rel_iff.mp (clique pa pd (f.injective.ne (by simp [a, d, Fin.ext_iff])))
  rw [cycleGraph_adj'] at had
  grind [Fin.coe_int_sub_eq_ite]

private theorem agree (i : DominatingSetInstance) (h : IsSplitGraph (Graph i)) :
    dominatingSetSplitGraphsDec (bitEncode i) = dominatingSetChordalGraphsDec (bitEncode i) := by
  classical
  simp only [dominatingSetSplitGraphsDec, dominatingSetChordalGraphsDec, bitDecode_bitEncode]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro he
    obtain ⟨⟨h₁, -, hb⟩, hd⟩ := of_decide_eq_true he
    exact decide_eq_true ⟨⟨h₁, split_chordal h, hb⟩, hd⟩
  · intro he
    obtain ⟨⟨h₁, -, hb⟩, hd⟩ := of_decide_eq_true he
    exact decide_eq_true ⟨⟨h₁, h, hb⟩, hd⟩

/-- On a validated matrix the original vertices form the clique. Every emitted edge
has its smaller endpoint in this clique, so all remaining vertices are independent. -/
private theorem build_split {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length) (k : ℕ) :
    IsSplitGraph (Graph ((build n bs).1, (build n bs).2, k)) := by
  have g := good_build h
  let C := Finset.univ.filter (fun x : Fin (build n bs).1 => x.val < n)
  refine ⟨C, ?_, ?_⟩
  · intro u hu v hv hne
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨hne, ?_⟩
    change (u.val, v.val) ∈ (build n bs).2 ∨ (v.val, u.val) ∈ (build n bs).2
    rw [g.low _ _ hv', g.low _ _ hu', List.map_fst_zip h.ge, mem_pairs, mem_pairs]
    omega
  · intro u hu v hv _ he
    have low (x y : Fin (build n bs).1) (hxy : (x.val, y.val) ∈ (build n bs).2) : x ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g.ends _ hxy).1⟩
    rcases he.2 with huv | hvu
    · exact Finset.mem_compl.mp hu (low u v huv)
    · exact Finset.mem_compl.mp hv (low v u hvu)

private theorem convert_agree (x : List Bool) :
    dominatingSetSplitGraphsDec (convert x) = dominatingSetChordalGraphsDec (convert x) := by
  unfold convert
  cases hp : CliquePrepare.parse x with
  | none => rfl
  | some q =>
    obtain ⟨k, n, bs⟩ := q
    simp only [output]
    split
    · split
      · rfl
      · apply agree ((1, [], 1) : DominatingSetInstance)
        refine ⟨Finset.univ, ?_, ?_⟩
        · intro u _ v _ hne
          exact False.elim (hne (Subsingleton.elim _ _))
        · intro u hu
          exact False.elim (Finset.mem_compl.mp hu (Finset.mem_univ u))
    · exact agree _ (build_split (CliqueReduction.mem_parse hp).2 k)

/-- **SAT reduces to DOMINATING SET for chordal graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Booth and Johnson (1982); Garey and Johnson (1979), [GT2].
-/
public theorem satDec_polyManyOneRed_dominatingSetChordalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetChordalGraphsDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convert ∘ isToVc, isPolyTime_isToVc.comp poly_convert,
      fun x => (correct x).trans (convert_agree (isToVc x))⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs
