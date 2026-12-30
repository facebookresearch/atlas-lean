/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MatrixDominationHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MATRIX DOMINATION for upper triangular matrices

This module proves `satDec_polyManyOneRed_matrixDominationUpperTriangular`: SAT reduces to MATRIX
DOMINATION for upper triangular matrices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.MatrixDomination

/-! ### The block embedding -/

-- SAT reduces to MATRIX DOMINATION, so it suffices to reduce MATRIX DOMINATION to its upper
-- triangular case. The matrix `M` with `m` rows becomes the block matrix `[0 M; 0 0]`: each row
-- of `M` gets `m` zeros in front, and `m` zero rows of length `2m` follow. Every entry of the new
-- matrix lies in its first `m` rows and its last columns, so the new matrix is upper triangular,
-- and its entries are those of `M` shifted `m` columns to the right. The side length becomes
-- `n + m`, which is `2m` exactly when `M` has `n` rows; so well-formedness is preserved and
-- reflected, and only the number `m ≤ |x|`, never `n`, is written in unary.
private def embed (i : MatrixDominationInstance) : MatrixDominationInstance :=
  (i.1 + i.2.1.length,
    i.2.1.map (fun row => List.replicate i.2.1.length false ++ row) ++
      i.2.1.map (fun _ => List.replicate (i.2.1.length + i.2.1.length) false),
    i.2.2)

-- An entry of the block matrix is an entry of `M`, `m` columns further to the right.
private theorem entry_embed (i : MatrixDominationInstance) (r c : ℕ) :
    Entry (embed i) r c ↔ i.2.1.length ≤ c ∧ Entry i r (c - i.2.1.length) := by
  obtain ⟨n, M, K⟩ := i
  simp only [Entry, embed, List.getD_eq_getElem?_getD]
  rcases hr : M[r]? with _ | row
  · -- Rows past `M` are zero rows or absent.
    have hmr : M.length ≤ r := List.getElem?_eq_none_iff.mp hr
    -- Every entry of a zero row, or of an absent row, is `0`.
    have hzero (o : Option (List Bool)) :
        ((o.map fun _ => List.replicate (M.length + M.length) false).getD [])[c]?.getD false =
          false := by
      cases o with
      | none => rfl
      | some _ =>
        simp only [Option.map_some, Option.getD_some, List.getElem?_replicate]
        split <;> rfl
    rw [List.getElem?_append_right (by simpa using hmr), List.getElem?_map, hzero]
    simp
  · have hmr : r < M.length := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.getElem?_append_left (by simpa using hmr), List.getElem?_map, hr]
    simp only [Option.map_some, Option.getD_some]
    by_cases hc : c < M.length
    · simp [List.getElem?_append_left (show c < (List.replicate M.length false).length by
        simpa using hc), hc, Nat.not_le.mpr hc]
    · rw [List.getElem?_append_right (by simpa using hc)]
      simp [Nat.le_of_not_lt hc]

private theorem wellFormed_embed (i : MatrixDominationInstance) :
    WellFormed (embed i) ↔ WellFormed i := by
  obtain ⟨n, M, K⟩ := i
  simp only [WellFormed, embed, List.length_append, List.length_map, List.mem_append,
    List.mem_map]
  constructor
  · rintro ⟨hlen, hrows, hK⟩
    have hn : M.length = n := by omega
    refine ⟨hn, fun row hrow => ?_, hK⟩
    have := hrows _ (Or.inl ⟨row, hrow, rfl⟩)
    simp only [List.length_append, List.length_replicate] at this
    omega
  · rintro ⟨hn, hrows, hK⟩
    refine ⟨by omega, ?_, hK⟩
    rintro _ (⟨row, hrow, rfl⟩ | ⟨row, -, rfl⟩)
    · simp [hrows row hrow, hn]
    · simp [hn]

private theorem upperTriangular_embed (i : MatrixDominationInstance) :
    UpperTriangular (embed i) := by
  intro r c h
  obtain ⟨hc, hrc⟩ := (entry_embed i r c).mp h
  have hr : r < i.2.1.length := by
    by_contra hr
    simp [Entry, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)] at hrc
  omega

-- Dominating sets correspond by shifting the columns of their entries by `m`.
private theorem feasible_embed (i : MatrixDominationInstance) :
    MatrixDominationFeasible (embed i) ↔ MatrixDominationFeasible i := by
  set m := i.2.1.length with hm
  have hK : (embed i).2.2 = i.2.2 := rfl
  constructor
  · rintro ⟨C, hC, hent, hdom⟩
    refine ⟨C.image fun p => (p.1, p.2 - m), (Finset.card_image_le).trans (hK ▸ hC), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact ((entry_embed i q.1 q.2).mp (hent q hq)).2
    · intro r c h
      obtain ⟨q, hq, hqr⟩ := hdom r (c + m)
        ((entry_embed i r (c + m)).mpr ⟨by omega, by rw [← hm, Nat.add_sub_cancel]; exact h⟩)
      refine ⟨(q.1, q.2 - m), Finset.mem_image_of_mem _ hq, ?_⟩
      rcases hqr with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [h'])
  · rintro ⟨C, hC, hent, hdom⟩
    refine ⟨C.image fun p => (p.1, p.2 + m), (Finset.card_image_le).trans (hK ▸ hC), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      refine (entry_embed i _ _).mpr ⟨by simp [hm], ?_⟩
      simpa [← hm] using hent q hq
    · intro r c h
      obtain ⟨hc, hrc⟩ := (entry_embed i r c).mp h
      obtain ⟨q, hq, hqr⟩ := hdom r (c - m) hrc
      refine ⟨(q.1, q.2 + m), Finset.mem_image_of_mem _ hq, ?_⟩
      rcases hqr with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp only; omega)

/-! ### Polynomial time -/

private theorem polyEmbed : PolyRaw embed := by
  have hM : PolyRaw (fun i : MatrixDominationInstance => i.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hlen : PolyRaw (fun i : MatrixDominationInstance => i.2.1.length) :=
    PolyRaw.comp hM PolyRaw.length
  -- The side length `n + m`, by binary addition.
  have hside : PolyRaw (fun i : MatrixDominationInstance => i.1 + i.2.1.length) := by
    obtain ⟨L, hL, hLe⟩ := hlen
    refine ⟨fun x => encodeNat (decodeNat (FrameLoop.firstFrame x) + decodeNat (L x)),
      FrameLoop.polyEncodeAdd FrameLoop.polyFirstFrame hL, fun i => ?_⟩
    obtain ⟨n, M, K⟩ := i
    simp only [hLe]
    simp [PolyRaw.encode_pair, FrameLoop.firstFrame_delimit]
  -- The `m` zeros, as one `false` for each row.
  have hzeros : PolyRaw (fun i : MatrixDominationInstance =>
      List.replicate i.2.1.length false) :=
    (PolyRaw.listMap (h := fun i : MatrixDominationInstance => i.2.1)
      (f := fun _ _ => false) hM (PolyRaw.const false)).congr fun i => List.map_const'
  have hshifted : PolyRaw (fun i : MatrixDominationInstance =>
      i.2.1.map (fun row => List.replicate i.2.1.length false ++ row)) :=
    PolyRaw.listMap (h := fun i : MatrixDominationInstance => i.2.1)
      (f := fun i row => List.replicate i.2.1.length false ++ row) hM
      (PolyRaw.append (PolyRaw.comp PolyRaw.fst hzeros) PolyRaw.snd)
  have hzeroRows : PolyRaw (fun i : MatrixDominationInstance =>
      i.2.1.map (fun _ => List.replicate (i.2.1.length + i.2.1.length) false)) :=
    PolyRaw.listMap (h := fun i : MatrixDominationInstance => i.2.1)
      (f := fun i _ => List.replicate (i.2.1.length + i.2.1.length) false) hM
      ((PolyRaw.append (PolyRaw.comp PolyRaw.fst hzeros)
        (PolyRaw.comp PolyRaw.fst hzeros)).congr fun q => (List.replicate_add ..).symm)
  exact PolyRaw.pair hside (PolyRaw.pair (PolyRaw.append hshifted hzeroRows)
    (PolyRaw.comp PolyRaw.snd PolyRaw.snd))

/-! ### The reduction -/

-- An instance that is not well formed: its matrix has no rows, but its side length is `1`.
private def noInstance : MatrixDominationInstance := (1, [], 1)

-- The map on bit strings: a bit string that decodes as an instance goes to its block
-- embedding, and any other bit string to `noInstance`.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MatrixDominationInstance) x).elim noInstance embed)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical MatrixDominationInstance :=
    polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
        polyCanonical_nat)
  have hd : FrameLoop.PolyDecodable MatrixDominationInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool))
        FrameLoop.polyDecodable_nat)
  have h : IsPolyTime fun x : List Bool =>
      (bitDecode (α := MatrixDominationInstance) x).elim noInstance embed :=
    PolyRaw.decodeElim hc hd polyEmbed noInstance
  exact h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (x : List Bool) :
    matrixDominationDec x = matrixDominationUpperTriangularDec (reduce x) := by
  unfold reduce matrixDominationDec matrixDominationUpperTriangularDec
  cases bitDecode (α := MatrixDominationInstance) x with
  | none => simp [bitDecode_bitEncode, noInstance, WellFormed]
  | some i =>
    rw [Option.elim_some, bitDecode_bitEncode, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, wellFormed_embed, feasible_embed]
    exact ⟨fun h => ⟨h.1, upperTriangular_embed i, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- **SAT reduces to MATRIX DOMINATION for upper triangular matrices.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis and Gavril (1980) (abstract), who prove EDGE
DOMINATING SET NP-complete for bipartite graphs of maximum degree 3; listing the rows before the
columns makes the biadjacency matrix upper triangular (derived). -/
public theorem satDec_polyManyOneRed_matrixDominationUpperTriangular :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matrixDominationUpperTriangularDec :=
  satDec_polyManyOneRed_matrixDomination.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular
