/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetLocallyConnectedDefs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DOMINATING SET on locally connected graphs

`satDec_polyManyOneRed_dominatingSetLocallyConnected` uses the split graph construction.
The original vertices form a clique and each additional vertex sees two clique vertices.
We replace the accepting singleton by a single edge to avoid an empty neighbourhood.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open DominatingSetSplitGraphs.Reduction
open DominatingSetSplitGraphs (dominatingSetSplitGraphsDec)
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section Helpers

variable {n : ℕ} {bs : List Bool}

private theorem splitShape {a : DominatingSetSplitGraphs.Reduction.Acc}
    (h : bs.length = (pairs n).length)
    (g : Good n ((pairs n).zip bs) a) (k : ℕ) :
    DominatingSetSplitGraphs.IsSplitGraph (Graph (a.1, a.2, k)) ∧
      (2 ≤ n → ∀ v, ((Graph (a.1, a.2, k)).induce
        ((Graph (a.1, a.2, k)).neighborSet v)).Connected) := by
  let G := Graph (a.1, a.2, k)
  let low (x : Fin a.1) := x.val < n
  have adj (x y : Fin a.1) : G.Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ a.2 ∨ (y.val, x.val) ∈ a.2) :=
    SimpleGraph.fromRel_adj _ _ _
  have edge {x y : Fin a.1} (e : G.Adj x y) : low x ∨ low y :=
    ((adj x y).mp e).2.imp (fun m => (g.ends _ m).1) (fun m => (g.ends _ m).1)
  have clique {x y : Fin a.1} (hx : low x) (hy : low y) (ne : x ≠ y) : G.Adj x y := by
    apply (adj x y).mpr
    refine ⟨ne, ?_⟩
    rw [g.low _ _ hy, g.low _ _ hx, List.map_fst_zip h.ge, mem_pairs, mem_pairs]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with l | l
    · exact .inl ⟨l, hy⟩
    · exact .inr ⟨l, hx⟩
  constructor
  · refine ⟨Finset.univ.filter (fun x : Fin a.1 => x.val < n), ?_, ?_⟩
    · intro x hx y hy
      exact clique (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · intro x hx y hy _ e
      rcases edge e with l | l
      · exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩)
      · exact (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l⟩)
  intro hn v
  obtain ⟨f, tags, _⟩ := g.tags
  have other (x z : Fin a.1) (high : ¬low x) : ∃ u, low u ∧ G.Adj x u ∧ u ≠ z := by
    obtain ⟨m, inc⟩ := tags x (le_of_not_gt high) x.isLt
    obtain ⟨lt, bound⟩ := mem_pairs.mp (List.of_mem_zip m).1
    have pick (i : ℕ) (hi : i < n) (hm : (i, x.val) ∈ a.2) (hz : i ≠ z.val) :
        ∃ u, low u ∧ G.Adj x u ∧ u ≠ z := by
      let u : Fin a.1 := ⟨i, hi.trans_le g.lo⟩
      have hu : low u := hi
      exact ⟨u, hu, (adj x u).mpr ⟨fun eq => high (eq.symm ▸ hu), .inr hm⟩,
        fun eq => hz (congrArg Fin.val eq)⟩
    by_cases eq : (f x).1 = z.val
    · exact pick _ bound ((inc _).mpr (.inr rfl)) (by omega)
    · exact pick _ (lt.trans bound) ((inc _).mpr (.inl rfl)) eq
  have root : ∃ u, low u ∧ G.Adj v u := by
    by_cases hv : low v
    · let i := if v.val = 0 then 1 else 0
      have hi : i < n := by unfold i; split <;> omega
      let u : Fin a.1 := ⟨i, hi.trans_le g.lo⟩
      refine ⟨u, hi, clique hv hi ?_⟩
      intro eq
      have : v.val = i := congrArg Fin.val eq
      unfold i at this
      split at this <;> omega
    · obtain ⟨u, l, e, _⟩ := other v v hv
      exact ⟨u, l, e⟩
  obtain ⟨r, lr, er⟩ := root
  let R : G.neighborSet v := ⟨r, er⟩
  let H := G.induce (G.neighborSet v)
  have direct (x : G.neighborSet v) (l : low x.val) : H.Reachable x R := by
    by_cases eq : x = R
    · subst x
      exact .refl _
    exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
      (clique l lr (fun e => eq (Subtype.ext e))))
  have path (x : G.neighborSet v) : H.Reachable x R := by
    by_cases l : low x.val
    · exact direct x l
    obtain ⟨u, lu, eu, ne⟩ := other x.val v l
    have lv := (edge (show G.Adj v x.val from x.property)).resolve_right l
    let y : G.neighborSet v := ⟨u, clique lv lu ne.symm⟩
    have e : H.Adj x y := SimpleGraph.induce_adj.mpr eu
    exact e.reachable.trans (direct y lu)
  haveI : Nonempty (G.neighborSet v) := ⟨R⟩
  exact ⟨fun x y => (path x).trans (path y).symm⟩

private theorem polyMatch (w : List Bool) :
    IsPolyTime (fun x : List Bool => decide (x = w)) := by
  induction w with
  | nil =>
    convert polyIsEmpty using 1
    funext x
    cases x <;> rfl
  | cons b w ih =>
    have self : IsPolyTime (fun x : List Bool => x) :=
      isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
    have p := IsPolyTime.combine (fun e h => !e && decide (h = b)) polyIsEmpty (polyHead self)
    have q := IsPolyTime.combine Bool.and p (polyTail.comp ih)
    convert q using 1
    funext x
    cases x <;> simp
    rfl

private def pairYes := bitEncode ((2, [(0, 1)], 1) : DominatingSetInstance)

private def repair (x : List Bool) := if decide (x = yes) then pairYes else x

private theorem polyRepair : IsPolyTime repair :=
  polyIte (polyMatch yes) (polyConst pairYes)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst)

private theorem singleton : dominatingSetSplitGraphsDec yes =
    dominatingSetLocallyConnectedDec (repair yes) := by
  have h : [false].length = (pairs 2).length := by decide
  have localPair := (splitShape h (good_build h) 1).2 le_rfl
  rw [Bool.eq_iff_iff]
  simp only [repair, eq_self, decide_true, ↓reduceIte, yes, pairYes, dominatingSetSplitGraphsDec,
    dominatingSetLocallyConnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · intro _
    refine ⟨⟨by simp [DominatingSet.WellFormed], by decide, by decide, localPair⟩, {0}, by simp, ?_⟩
    intro v
    by_cases hv : v = 0
    · exact .inl (by simp [hv])
    refine .inr ⟨0, by simp, (SimpleGraph.fromRel_adj _ _ _).mpr ⟨Ne.symm hv, .inl ?_⟩⟩
    have he : v.val = 1 := by
      exact (show ∀ i : Fin 2, i ≠ 0 → i.val = 1 by decide) v hv
    change (0, v.val) ∈ ([(0, 1)] : List (ℕ × ℕ))
    simp [he]
  · intro _
    have h₁ : ([] : List Bool).length = (pairs 1).length := rfl
    exact ⟨⟨by simp [DominatingSet.WellFormed], (splitShape h₁ (good_build h₁) 1).1,
        by decide, le_rfl⟩,
      Finset.univ, by simp, fun _ => .inl (Finset.mem_univ _)⟩

private theorem built (h : bs.length = (pairs n).length) (k : ℕ) :
    dominatingSetSplitGraphsDec (bitEncode ((build n bs).1, (build n bs).2, k)) =
      dominatingSetLocallyConnectedDec
        (repair (bitEncode ((build n bs).1, (build n bs).2, k))) := by
  generalize ha : build n bs = b
  by_cases eq : bitEncode (b.1, b.2, k) = yes
  · rw [eq]
    exact singleton
  have g := good_build h
  rw [ha] at g
  obtain ⟨hs, hl⟩ := splitShape h g k
  rw [Bool.eq_iff_iff]
  simp only [repair, eq, decide_false, Bool.false_eq_true, ↓reduceIte,
    dominatingSetSplitGraphsDec, dominatingSetLocallyConnectedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨wf, _, pos, le⟩, dom⟩
    have hn : 2 ≤ n := by
      change 0 < k at pos
      change k ≤ b.1 at le
      by_contra! small
      have upper := g.hi
      have emp : pairs n = [] := by
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl
      simp [emp] at upper
      have one : b.1 = 1 := by omega
      have budget : k = 1 := by omega
      have nil : b.2 = [] := by
        have sz := g.size
        simpa [emp] using sz
      exact eq (by rw [one, budget, nil]; rfl)
    exact ⟨⟨wf, pos, le, hl hn⟩, dom⟩
  · rintro ⟨⟨wf, pos, le, _⟩, dom⟩
    exact ⟨⟨wf, hs, pos, le⟩, dom⟩

private theorem converted (x : List Bool) :
    dominatingSetSplitGraphsDec (convert x) =
      dominatingSetLocallyConnectedDec (repair (convert x)) := by
  have bad : dominatingSetSplitGraphsDec [] = dominatingSetLocallyConnectedDec (repair []) := rfl
  unfold convert
  cases hp : CliquePrepare.parse x with
  | none => exact bad
  | some p =>
    obtain ⟨k, n, bs⟩ := p
    simp only [output]
    split
    · split
      · exact bad
      · exact singleton
    · exact built (CliqueReduction.mem_parse hp).2 k

end Helpers

/-- **SAT reduces to DOMINATING SET on locally connected graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2]; ISGCI (`gc_932`, note
1506). -/
public theorem satDec_polyManyOneRed_dominatingSetLocallyConnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetLocallyConnectedDec
    := by
  apply (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
  exact ⟨repair ∘ convert ∘ isToVc,
    (isPolyTime_isToVc.comp poly_convert).comp polyRepair,
    fun x => (correct x).trans (converted (isToVc x))⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLocallyConnected
