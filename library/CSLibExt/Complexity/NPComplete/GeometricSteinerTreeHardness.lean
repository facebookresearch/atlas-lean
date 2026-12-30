/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.EmitGrid
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-! # NP-hardness of GEOMETRIC STEINER TREE -/

public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open ExactCoverBy3Sets (ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)

namespace Internal.Routing

private def goodTriple (n : ℕ) (s : List ℕ) : Bool :=
  decide (s.length = 3 ∧ s.getD 0 0 ≠ s.getD 1 0 ∧ s.getD 0 0 ≠ s.getD 2 0 ∧
    s.getD 1 0 ≠ s.getD 2 0 ∧ s.getD 0 0 < n ∧ s.getD 1 0 < n ∧ s.getD 2 0 < n)

private def check (x : Input) := x.2.all (goodTriple (rows x))

private theorem check_iff (x : Input) : check x = true ↔ ExactCoverBy3Sets.WellFormed x := by
  rw [check, List.all_eq_true]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  by_cases h : s.length = 3
  · obtain ⟨a,b,c,rfl⟩ : ∃ a b c, s = [a,b,c] := by
      match s with
      | [a,b,c] => exact ⟨a,b,c,rfl⟩
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at h
    simp [goodTriple, rows, List.getD]
    tauto
  · simp [goodTriple, h]

open PolyRaw in
private theorem check_raw : PolyRaw check := by
  apply all_comp snd
  have hn := (fst (β := List ℕ)).comp Raw.rows_raw
  have ls : PolyRaw (fun p : Input × List ℕ => p.2) := snd
  have g (i : ℕ) := (ls.pair (const i)).comp (BinaryNatGcd.raw_getD 0)
  have ne (i j : ℕ) := (not_comp (decide_eq (g i) (g j))).congr fun _ => decide_not.symm
  exact decide_and (decide_eq (ls.comp length) (const 3)) (decide_and (ne 0 1)
    (decide_and (ne 0 2) (decide_and (ne 1 2)
      (decide_and (decide_lt (g 0) hn) (decide_and (decide_lt (g 1) hn) (decide_lt (g 2) hn))))))

private theorem size_le {x : Input} (wf : ExactCoverBy3Sets.WellFormed x)
    (hs : ExactCoverBy3SetsFeasible x) : rows x ≤ cols x := by
  obtain ⟨c, hc, hu⟩ := hs
  have hsub : Finset.range (rows x) ⊆ x.2.flatten.toFinset := by
    intro i hi
    obtain ⟨s, ⟨hs, his⟩, _⟩ := hu i (Finset.mem_range.mp hi)
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨s, hc.subset hs, his⟩)
  have hlen : x.2.flatten.length = cols x := by
    rw [List.length_flatten]
    have he : x.2.map List.length = x.2.map (fun _ => 3) :=
      List.map_congr_left fun s h => (wf s h).1
    rw [he, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    rfl
  simpa only [Finset.card_range, hlen] using
    (Finset.card_le_card hsub).trans (List.toFinset_card_le _)

private def reject : GeometricSteinerTreeInstance := ([], 0)

private def instanceFor (f : Input → List Code) (x : Input) : GeometricSteinerTreeInstance :=
  (f x, (pts (f x)).card + budget x - 1)

private def seed : Input := (1, [[0,1,2]])

private def convert (f : Input → List Code) (x : Input) : GeometricSteinerTreeInstance :=
  if check x then
    if rows x = 0 then instanceFor f seed
    else if cols x < rows x then reject else instanceFor f x
  else reject

private theorem convert_raw {f : Input → List Code} (hf : PolyRaw f) : PolyRaw (convert f) := by
  have he : PolyRaw (instanceFor f) :=
    hf.pair (((hf.comp rawCard).natAdd Raw.budget_raw).natSub (PolyRaw.const 1))
  exact check_raw.ite ((Raw.rows_raw.decide_eq (PolyRaw.const 0)).ite_comp
    (PolyRaw.const (instanceFor f seed))
    ((Raw.cols_raw.decide_lt Raw.rows_raw).ite_comp (PolyRaw.const reject) he))
    (PolyRaw.const reject)

private theorem instanceFor_correct {f : Input → List Code} (hf : ∀ x, pts (f x) = cappedLayout x)
    {x : Input} (hw : ExactCoverBy3Sets.WellFormed x) (hm : 0 < rows x) (h : rows x ≤ cols x) :
    WellFormed (instanceFor f x) ∧ (ExactCoverBy3SetsFeasible x ↔
      GeometricSteinerTreeFeasible (instanceFor f x)) := by
  have hp : points (instanceFor f x) = layout x := (hf x).trans (cappedLayout_eq hm h)
  have hlarge : 2 ≤ budget x := by
    have h₀ : rows x ≤ rows x * (2 * cols x + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold budget
    unfold rows at *
    omega
  refine ⟨?_, feasible_layout hw hm hp ?_⟩
  · change 0 < (pts (f x)).card + budget x - 1
    omega
  · change (pts (f x)).card + budget x - 1 + 1 = (pts (f x)).card + budget x
    omega

private theorem convert_correct {f : Input → List Code} (hf : ∀ x, pts (f x) = cappedLayout x)
    (x : Input) :
    (ExactCoverBy3Sets.WellFormed x ∧ ExactCoverBy3SetsFeasible x) ↔
      (WellFormed (convert f x) ∧ GeometricSteinerTreeFeasible (convert f x)) := by
  classical
  simp only [convert, check_iff]
  split
  next hw =>
    rw [and_iff_right hw]
    split
    next hm =>
      have h₀ : ExactCoverBy3SetsFeasible x :=
        ⟨[], List.nil_sublist _, fun i hi => by change i < rows x at hi; omega⟩
      have hw' : ExactCoverBy3Sets.WellFormed seed := by simp [seed, ExactCoverBy3Sets.WellFormed]
      have hs : ExactCoverBy3SetsFeasible seed := by
        refine ⟨[[0,1,2]], List.Sublist.refl _, ?_⟩
        intro i hi
        change i < 3 at hi
        refine ⟨[0,1,2], ⟨by simp, by simp; omega⟩, fun s h => List.mem_singleton.mp h.1⟩
      obtain ⟨hwf, hyes⟩ := instanceFor_correct hf hw' (by decide) (by decide)
      exact iff_of_true h₀ ⟨hwf, hyes.mp hs⟩
    next hm =>
      split
      next hbad =>
        exact iff_of_false (fun h => hbad.not_ge (size_le hw h)) (fun h => Nat.lt_irrefl 0 h.1)
      next hle =>
        obtain ⟨hwf, hiff⟩ := instanceFor_correct hf hw (Nat.pos_of_ne_zero hm) (le_of_not_gt hle)
        exact hiff.trans (and_iff_right hwf).symm
  next hn => exact iff_of_false (fun h => hn h.1) (fun h => Nat.lt_irrefl 0 h.1)

private theorem reduceExact : Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec
    geometricSteinerTreeDec := by
  obtain ⟨f, hf, hpts⟩ := Raw.capped_raw
  have hc : PolyCanonical Input := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  refine ⟨fun x => bitEncode ((bitDecode (α := Input) x).elim reject (convert f)),
    (PolyRaw.decodeElim hc hd (convert_raw hf) reject).comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [exactCoverBy3SetsDec, geometricSteinerTreeDec, hx, reject, WellFormed]
  | some i =>
    simp only [exactCoverBy3SetsDec, geometricSteinerTreeDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (convert_correct hpts i)

end Internal.Routing

/-- **SAT reduces to GEOMETRIC STEINER TREE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND13]; Garey, Graham, and
Johnson (1977). -/
public theorem satDec_polyManyOneRed_geometricSteinerTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geometricSteinerTreeDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans Internal.Routing.reduceExact

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree
