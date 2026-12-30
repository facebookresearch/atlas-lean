/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP

A Boolean mask selects bids by position. The verifier checks that every bid lists distinct
items below the item count, that no item occurs twice across the selected bids, and that their
prices sum to at least the target. For a well-formed feasible instance, the mask built from a
winning set has one bit per bid and its encoding takes at most three times the length of the
canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat)

/-! ### Distinct items below a bound, through the GRAPH COLORING check -/

private theorem polyCons (b : Bool) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => b :: f s) :=
  (PolyRaw.cons (PolyRaw.const b) (PolyRaw.of_bits hf)).isPolyTime

/-- For framed raw numbers `p`, the frames `delimit (delimit (true :: p))`: the encodings of the
pairs `(2 p + 1, 0)`. -/
private def colorEdges : List Bool → List Bool :=
  blocks [true, true, true, true] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

/-- Range and distinctness check for a sequence `I` of framed naturals with raw bound `mR`.
For `m` decoded from `mR`, run the GRAPH COLORING check of `(2 m + 1, E, 2 m + 1)` with
certificate `E`, where `E` lists `(2 p + 1, 0)` for the numbers `p` in the frames of `I`. -/
public def gcOK (mR I : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
    (delimit (true :: mR) ++ (delimit (colorEdges I) ++ (true :: mR))) (colorEdges I)

/-- The distinctness and range check on raw frames takes polynomial time when its bound and
frame string are polynomial-time functions of the input bit string. -/
public theorem polyGcOK {m i : List Bool → List Bool} (hm : IsPolyTime m) (hi : IsPolyTime i) :
    IsPolyTime (fun s => gcOK (m s) (i s)) := by
  have he : IsPolyTime (fun s => colorEdges (i s)) := hi.comp (polyBlocks _ _ _)
  have hx : IsPolyTime (fun s =>
      delimit (true :: m s) ++ (delimit (colorEdges (i s)) ++ (true :: m s))) :=
    polyAppend ((polyCons true hm).comp polyDelimit)
      (polyAppend (he.comp polyDelimit) (polyCons true hm))
  exact (polyPair hx he).comp GraphColoring.Verification.isPolyTime_gcCheck

private theorem decodeNat_true_cons (p : List Bool) :
    decodeNat (true :: p) = 2 * decodeNat p + 1 := by
  by_cases hp : p = []
  · subst hp
    rfl
  · simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum, hp,
      PosNum.cast_bit1]
    omega

private theorem decode_frames {ι α : Type} [BitstringEncoding α] (g : ι → List Bool)
    (f : ι → α) : ∀ ps : List ι, (∀ p ∈ ps, bitDecode (α := α) (g p) = some (f p)) →
      bitDecode (α := List α) (ps.map fun p => delimit (g p)).flatten = some (ps.map f)
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.map_cons, List.flatten_cons, Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      h p (by simp), decode_frames g f ps (fun q hq => h q (by simp [hq]))]
    rfl

private theorem delimit_delimit (p : List Bool) :
    delimit (delimit p) = p.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem colorEdges_frames (ps : List (List Bool)) :
    colorEdges (ps.map delimit).flatten =
      (ps.map fun p => delimit (delimit (true :: p))).flatten := by
  induction ps with
  | nil => simp [colorEdges]
  | cons p ps ih =>
    simp only [colorEdges, List.map_cons, List.flatten_cons] at ih ⊢
    rw [blocks_frame, ih]
    simp [delimit, delimit_delimit]

private theorem ok_odd (m : ℕ) (as : List ℕ) :
    GraphColoring.Verification.ok (2 * m + 1) (2 * m + 1) (as.map fun a => (2 * a + 1, 0))
      (as.map fun a => (2 * a + 1, 0)) = true ↔ (∀ a ∈ as, a < m) ∧ as.Nodup := by
  have hr : GraphColoring.Verification.recs (as.map fun a => (2 * a + 1, 0))
      (as.map fun a => (2 * a + 1, 0)) = as.map fun a => (2 * a + 1, 0, 2 * a + 1, 0) := by
    simp [GraphColoring.Verification.recs]
  have hs (a : ℕ) : GraphColoring.Verification.single (2 * m + 1) (2 * m + 1)
      (2 * a + 1, 0, 2 * a + 1, 0) = true ↔ a < m := by
    rw [GraphColoring.Verification.single_iff]
    dsimp only
    omega
  have hp (a b : ℕ) : GraphColoring.Verification.pairOk (2 * a + 1, 0, 2 * a + 1, 0)
      (2 * b + 1, 0, 2 * b + 1, 0) = true ↔ a ≠ b := by
    rw [GraphColoring.Verification.pairOk_iff]
    dsimp only
    omega
  simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hs, GraphColoring.Verification.allPairs_iff, List.pairwise_map, hp]
  simp [List.Nodup]

/-- The GRAPH COLORING check on the frames `ps` holds exactly when their numbers are distinct and
below the number of `mR`. -/
public theorem gcOK_frames (mR : List Bool) (ps : List (List Bool)) :
    gcOK mR (ps.map delimit).flatten = true ↔
      (∀ p ∈ ps, decodeNat p < decodeNat mR) ∧ (ps.map decodeNat).Nodup := by
  have hE : bitDecode (α := List (ℕ × ℕ)) (colorEdges (ps.map delimit).flatten) =
      some ((ps.map decodeNat).map fun a => (2 * a + 1, 0)) := by
    rw [colorEdges_frames, List.map_map]
    apply decode_frames (fun p => delimit (true :: p))
    intro p _
    rw [← List.append_nil (delimit (true :: p))]
    simp only [bitDecode_prod, undelimit_delimit, bitDecode_nat, decodeNat_true_cons]
    rfl
  have hx : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (true :: mR) ++ (delimit (colorEdges (ps.map delimit).flatten) ++ (true :: mR))) =
      some (2 * decodeNat mR + 1, (ps.map decodeNat).map (fun a => (2 * a + 1, 0)),
        2 * decodeNat mR + 1) := by
    simp only [bitDecode_prod, undelimit_delimit, bitDecode_nat, decodeNat_true_cons, hE]
  have hc : gcOK mR (ps.map delimit).flatten =
      GraphColoring.Verification.ok (2 * decodeNat mR + 1) (2 * decodeNat mR + 1)
        ((ps.map decodeNat).map fun a => (2 * a + 1, 0))
        ((ps.map decodeNat).map fun a => (2 * a + 1, 0)) := by
    simp only [gcOK, GraphColoring.Verification.gcCheck, hx, hE]
  rw [hc, ok_odd]
  simp

/-! ### Selections by a mask -/

/-- The positions selected by a mask. -/
private def sel (n : ℕ) (w : List Bool) : List (Fin n) :=
  (List.finRange n).filter fun j => w.getD j false

private theorem sel_nodup (n : ℕ) (w : List Bool) : (sel n w).Nodup :=
  (List.nodup_finRange n).filter _

/-- Check every bid for distinct items below the item count, then check that the bids selected
by the mask list no item twice between them and have total price at least the target. -/
private def check (i : CombinatorialAuctionWinnerDeterminationInstance) (w : List Bool) : Bool :=
  let bids := i.2.1
  let chosen := (sel bids.length w).map bids.get
  decide ((∀ b ∈ bids, b.1.Nodup ∧ ∀ x ∈ b.1, x < i.1) ∧
    (chosen.flatMap Prod.fst).Nodup ∧ i.2.2 ≤ (chosen.map Prod.snd).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : CombinatorialAuctionWinnerDeterminationInstance ×
    List Bool => check z.1 z.2) := by
  have chosen (bids : List (List ℕ × ℕ)) (w : List Bool) :
      (sel bids.length w).map bids.get =
        ((List.range bids.length).filter fun j => w.getD j false).map fun j =>
          bids.getD j ([], 0) := by
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
    simp only [sel, Function.comp_def, List.getD_eq_getElem _ _ (Fin.isLt _)]
    rfl
  simp only [check, chosen, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and]
  fun_prop

private theorem check_iff (i : CombinatorialAuctionWinnerDeterminationInstance) (w : List Bool) :
    check i w = true ↔ WellFormed i ∧
      ((sel i.2.1.length w).flatMap fun j => (i.2.1.get j).1).Nodup ∧
      i.2.2 ≤ ((sel i.2.1.length w).map fun j => (i.2.1.get j).2).sum := by
  simp only [check, decide_eq_true_eq, List.flatMap_map, List.map_map, Function.comp_def,
    WellFormed]

/-! ### Membership in NP -/

/-- **COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem combinatorialAuctionWinnerDetermination_mem_NP :
    combinatorialAuctionWinnerDeterminationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ CombinatorialAuctionWinnerDeterminationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
        polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    ?_ polyCheck ?_ (3 * Polynomial.X) ?_
  · intro x
    unfold combinatorialAuctionWinnerDeterminationDec
    cases bitDecode (α := CombinatorialAuctionWinnerDeterminationInstance) x <;> simp
  · rintro ⟨m, bids, K⟩ w h
    obtain ⟨hw, hn, hK⟩ := (check_iff _ _).mp h
    refine ⟨hw, (sel bids.length w).toFinset, ?_, ?_⟩
    · intro i hi j hj hij
      rw [List.nodup_flatMap] at hn
      have : Std.Symm (Function.onFun List.Disjoint fun j : Fin bids.length => (bids.get j).1) :=
        ⟨fun _ _ h => h.symm⟩
      exact List.disjoint_toFinset_iff_disjoint.mpr
        (hn.2.forall (List.mem_toFinset.mp (Finset.mem_coe.mp hi))
          (List.mem_toFinset.mp (Finset.mem_coe.mp hj)) hij)
    · rw [List.sum_toFinset _ (sel_nodup _ _)]
      exact hK
  · rintro ⟨m, bids, K⟩ ⟨hw, W, hd, hK⟩
    let w := List.ofFn fun j : Fin bids.length => decide (j ∈ W)
    have hsel : (sel bids.length w).toFinset = W := by
      ext j
      simp [sel, w]
    refine ⟨w, (check_iff _ _).mpr ⟨hw, ?_, ?_⟩, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => (hw _ (List.get_mem _ _)).1, ?_⟩
      apply (sel_nodup _ _).pairwise_of_forall_ne
      intro i hi j hj hij
      have hi' : i ∈ W := hsel ▸ List.mem_toFinset.mpr hi
      have hj' : j ∈ W := hsel ▸ List.mem_toFinset.mpr hj
      exact List.disjoint_toFinset_iff_disjoint.mp
        (hd (Finset.mem_coe.mpr hi') (Finset.mem_coe.mpr hj') hij)
    · rw [← List.sum_toFinset _ (sel_nodup _ _), hsel]
      exact hK
    · have := PolyRaw.length_le_encode_list bids
      simp only [length_bitEncode_bits, w, List.length_ofFn, PolyRaw.encode_pair,
        List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X]
      omega

end MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination
