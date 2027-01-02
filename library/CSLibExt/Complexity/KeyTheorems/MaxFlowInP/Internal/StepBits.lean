/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MaxFlowInP.Internal.EncodeGraph
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Polynomial-time bitstring implementation of the Edmonds-Karp residual-matrix iteration
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Algorithms.Lean EdmondsKarp

/-! ### Auxiliary bounds on `distTable` and `pathFromRes` -/

private theorem distRound_le_V {V : ℕ} (R : ResMat V) {d : Fin V → ℕ} (hd : ∀ u, d u ≤ V)
    (u : Fin V) : distRound V R d u ≤ V :=
  le_trans (distRound_le V R d u) (hd u)

private theorem distIter_le_V {V : ℕ} (snk : Fin V) (R : ResMat V) (r : ℕ) (u : Fin V) :
    (distRound V R)^[r] (distInit V snk) u ≤ V := by
  induction r generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, distInit_eq]
    split <;> omega
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact distRound_le_V R ih u

private theorem distRound_pos_of_ne {V : ℕ} (snk : Fin V) (R : ResMat V) {d : Fin V → ℕ}
    (hd : ∀ u, u ≠ snk → 1 ≤ d u) {u : Fin V} (hu : u ≠ snk) : 1 ≤ distRound V R d u := by
  have aux : ∀ (l : List (Fin V)) (init : ℕ), 1 ≤ init →
      1 ≤ l.foldl
        (fun best w => if 0 < R u w ∧ d w < V then min best (d w + 1) else best) init := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons w l ih =>
      intro init h
      simp only [List.foldl_cons]
      apply ih
      split <;> omega
  rw [distRound_eq]
  exact aux (List.finRange V) (d u) (hd u hu)

theorem distTable_pos_of_ne {V : ℕ} (snk : Fin V) (R : ResMat V) {u : Fin V} (hu : u ≠ snk) :
    1 ≤ distTable V snk R u := by
  have aux : ∀ r (v : Fin V), v ≠ snk → 1 ≤ (distRound V R)^[r] (distInit V snk) v := by
    intro r
    induction r with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero, id_eq, distInit_eq, hv, ↓reduceIte]
      exact Nat.pos_of_ne_zero fun h0 => by cases h0; exact Fin.elim0 v
    | succ r ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      exact distRound_pos_of_ne snk R ih hv
  rw [distTable_eq]
  exact aux V u hu

theorem length_pathFromRes {V : ℕ} (R : ResMat V) (d : Fin V → ℕ) (rem : ℕ) (cur : Fin V) :
    (pathFromRes V R d rem cur).length = rem + 1 := by
  induction rem generalizing cur with
  | zero => rw [pathFromRes_zero]; rfl
  | succ rem ih => simp [pathFromRes_succ, ih]

/-! ### Folds over encoded vertices -/

-- The delimited state contains the context, two counters and the accumulator.
-- Only the accumulator bound depends on the loop body.
private theorem foldNat_of_length (body : Bits → Bits → Bits → Bits) (ctx init : Bits)
    (n cap bound : ℕ) (hn : n ≤ cap) (hcap : 4 * ctx.length + 8 * n.size + 2 * bound + 7 ≤ cap)
    (hacc : ∀ m ≤ n,
      ((List.range m).foldl (fun acc j => body ctx (encodeNat j) acc) init).length ≤ bound) :
    foldNat body (List.replicate cap false) ctx (encodeNat n) init =
      (List.range n).foldl (fun acc j => body ctx (encodeNat j) acc) init := by
  rw [foldNat_spec]
  · rw [decode_encodeNat]
  · rwa [decode_encodeNat, List.length_replicate]
  · rw [decode_encodeNat]
    intro m hm
    have := hacc m hm
    have hmsz := Nat.size_le_size hm
    simp only [foldNatState_eq, List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    omega

-- When each iteration appends a block, every partial output is a prefix of the final one.
private theorem foldNat_blocks {V : ℕ} (body : Bits → Bits → Bits → Bits) (ctx : Bits)
    (N : ℕ) (blocks : Fin V → List ℕ) (hV : V ≤ N) (hc : ctx.length ≤ N)
    (hlen : (bitEncode ((List.finRange V).flatMap blocks)).length ≤ N * (2 * N + 3))
    (hstep : ∀ (u : Fin V) (acc : Bits), body ctx (encodeNat u.val) acc =
      acc ++ bitEncode (blocks u)) :
    foldNat body (List.replicate (16 * (N + 1) ^ 2) false) ctx (encodeNat V) [] =
      bitEncode ((List.finRange V).flatMap blocks) := by
  have hfold : ∀ m ≤ V, (List.range m).foldl (fun acc j => body ctx (encodeNat j) acc) [] =
      bitEncode (((List.finRange V).take m).flatMap blocks) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hlt : m < V := hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hlt.le,
        hstep ⟨m, hlt⟩, List.take_succ_eq_append_getElem (by simp [hlt]), List.flatMap_append,
        List.flatMap_singleton, bitEncode_list_append]
      simp
  have hsize : V.size ≤ V := Nat.size_le.2 Nat.lt_two_pow_self
  rw [foldNat_of_length body ctx [] V _ (N * (2 * N + 3)) (by nlinarith) (by nlinarith)]
  · rw [hfold V le_rfl, List.take_of_length_le (by simp)]
  · intro m hm
    rw [hfold m hm]
    rw [← List.take_append_drop m (List.finRange V), List.flatMap_append, bitEncode_list_append,
      List.length_append] at hlen
    exact le_trans (Nat.le_add_right _ _) hlen

private theorem foldNat_vec {V : ℕ} (body : Bits → Bits → Bits → Bits) (ctx : Bits)
    (N : ℕ) (f : Fin V → ℕ) (hV : V ≤ N) (hc : ctx.length ≤ N)
    (hsize : ∀ u, (f u).size ≤ N + 1)
    (hstep : ∀ (u : Fin V) (acc : Bits), body ctx (encodeNat u.val) acc =
      acc ++ delimit (encodeNat (f u))) :
    foldNat body (List.replicate (16 * (N + 1) ^ 2) false) ctx (encodeNat V) [] = vecBits f := by
  have hlen := length_vecBits_le f hsize
  rw [vecBits_eq, vecList_eq, List.map_eq_flatMap] at hlen ⊢
  refine foldNat_blocks body ctx N (fun u => [f u]) hV hc ?_ ?_
  · exact hlen.trans (Nat.mul_le_mul hV (by omega))
  · intro u acc
    rw [hstep, bitEncode_list_singleton, BinaryNatEncoding.bitEncode_nat]

/-! ### Computing the distance table on bit strings -/

def distInitBody (V_b u_b acc : Bits) : Bits :=
  acc ++ delimit (if decide (decodeNat u_b = 1) then [] else encodeNat (decodeNat V_b))

def distInitBits (V_b R_b : Bits) : Bits :=
  let s := delimit V_b ++ R_b
  foldNat distInitBody (List.replicate (16 * (s.length + 1) ^ 2) false) V_b V_b []

theorem polyDistInitBits {V_b R_b : Bits → Bits} (hV : IsPolyTime V_b) (hR : IsPolyTime R_b) :
    IsPolyTime fun x => distInitBits (V_b x) (R_b x) := by
  have hs := polyPack hV hR
  have hcap := polyCapSq 16 hs
  have hbody : IsPolyTime fun z =>
      distInitBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hV' := polyFirstFrame
    have hu := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have h1 := polyIte (polyNatEq hu (polyConst [true])) (polyConst []) (hV'.comp polyNormalize)
    have h := polyAppend hacc (h1.comp polyDelimit)
    simpa only [distInitBody, Function.comp_def, show decodeNat [true] = 1 from rfl] using h
  exact polyFoldNat (body := distInitBody) hbody hcap hV hV (polyConst [])

theorem distInitBits_spec {V : ℕ} (hV : 2 ≤ V) (R : ResMat V) :
    distInitBits (encodeNat V) (matBits R) = vecBits (distInit V ⟨1, by omega⟩) := by
  set s := delimit (encodeNat V) ++ matBits R
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hslen : s.length = 2 * V.size + 1 + (matBits R).length := by
    simp [s, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  refine foldNat_vec distInitBody (encodeNat V) s.length (distInit V ⟨1, by omega⟩)
    (by omega) ?_ ?_ ?_
  · rw [BinaryNatEncoding.length_encodeNat]; omega
  · intro u
    rw [distInit_eq]
    split
    · simp
    · omega
  · intro u acc
    simp only [distInitBody, distInit_eq, decode_encodeNat, Fin.ext_iff]
    by_cases h1 : u.val = 1 <;> simp [h1, show encodeNat 0 = [] from rfl]

-- A graph fold body can read the index, accumulator, vertex count, residual matrix,
-- distance vector or path, and remaining context in polynomial time.
private theorem polyGraphBody (body : Bits → Bits → Bits → Bits)
    (h : ∀ ctx i acc : Bits → Bits, IsPolyTime i → IsPolyTime acc →
      IsPolyTime (firstFrame ∘ ctx) → IsPolyTime (firstFrame ∘ afterFrame ∘ ctx) →
      IsPolyTime (firstFrame ∘ afterFrame ∘ afterFrame ∘ ctx) →
      IsPolyTime (afterFrame ∘ afterFrame ∘ afterFrame ∘ ctx) →
      IsPolyTime fun z => body (ctx z) (i z) (acc z)) :
    IsPolyTime fun z =>
      body (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) :=
  h _ _ _ (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
    (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame))
    (polyFirstFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))
    (polyFirstFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))

def distVertexBody (ctx w_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let d_b := firstFrame (afterFrame (afterFrame ctx))
  let u_b := afterFrame (afterFrame (afterFrame ctx))
  let rw_b := matGet V_b R_b u_b w_b
  let dw_b := frameAt w_b d_b
  if decide (0 < decodeNat rw_b) && decide (decodeNat dw_b < decodeNat V_b) then
    encodeNat (min (decodeNat acc) (decodeNat dw_b + 1))
  else acc

def distVertexBits (V_b R_b d_b u_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ (delimit d_b ++ u_b))
  foldNat distVertexBody (List.replicate (16 * ctx.length + 64) false) ctx V_b (frameAt u_b d_b)

theorem polyDistVertexBits {V_b R_b d_b u_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hd : IsPolyTime d_b) (hu : IsPolyTime u_b) :
    IsPolyTime fun x => distVertexBits (V_b x) (R_b x) (d_b x) (u_b x) := by
  have hctx := polyPack hV (polyPack hR (polyPack hd hu))
  have hcap := polyCapLin 16 64 hctx
  have hbody := polyGraphBody distVertexBody fun _ _ _ hw hacc hV' hR' hd' hu' => by
    have hrw := polyMatGet hV' hR' hu' hw
    have hdw := polyFrameAt hw hd'
    have hcond := combine Bool.and (polyNatLt (polyConst []) hrw) (polyNatLt hdw hV')
    have hdw1 := polyEncodeAdd hdw (polyConst [true])
    have hmin := polyMinNat hacc hdw1
    have h := polyIte hcond hmin hacc
    simpa only [distVertexBody, Function.comp_def, show decodeNat [] = 0 from rfl,
      show decodeNat [true] = 1 from rfl, decode_encodeNat] using h
  exact polyFoldNat (body := distVertexBody) hbody hcap hctx hV (polyFrameAt hu hd)

theorem distVertexBits_spec {V : ℕ} (R : ResMat V) {d : Fin V → ℕ} (hd : ∀ v, d v ≤ V)
    (u : Fin V) :
    distVertexBits (encodeNat V) (matBits R) (vecBits d) (encodeNat u.val) =
      encodeNat (distRound V R d u) := by
  set ctx := delimit (encodeNat V) ++
    (delimit (matBits R) ++ (delimit (vecBits d) ++ encodeNat u.val))
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 +
      (2 * (matBits R).length + 1 + (2 * (vecBits d).length + 1 + u.val.size)) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hfold : ∀ m (hm : m ≤ V),
      (List.range m).foldl (fun acc j => distVertexBody ctx (encodeNat j) acc) (encodeNat (d u)) =
        encodeNat (((List.finRange V).take m).foldl
          (fun best w => if 0 < R u w ∧ d w < V then min best (d w + 1) else best) (d u)) ∧
      ((List.finRange V).take m).foldl
          (fun best w => if 0 < R u w ∧ d w < V then min best (d w + 1) else best) (d u) ≤ V := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, hd u⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hmlt : m < V := by omega
      have htake : (List.finRange V).take (m + 1) = (List.finRange V).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]; simp
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h1, htake,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · simp only [distVertexBody, ctx, firstFrame_delimit, afterFrame_delimit,
          matGet_matBits R u ⟨m, hmlt⟩, frameAt_vecBits d ⟨m, hmlt⟩, decode_encodeNat]
        by_cases hcond : 0 < R u ⟨m, hmlt⟩ ∧ d ⟨m, hmlt⟩ < V
        · simp [hcond]
        · have hnot : (decide (0 < R u ⟨m, hmlt⟩) && decide (d ⟨m, hmlt⟩ < V)) = false := by
            rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
          simp [hcond, hnot]
      · split
        · exact le_trans (min_le_left _ _) h2
        · exact h2
  unfold distVertexBits
  dsimp only
  change foldNat distVertexBody (List.replicate (16 * ctx.length + 64) false)
    ctx (encodeNat V) (frameAt (encodeNat u.val) (vecBits d)) = _
  rw [frameAt_vecBits d u]
  rw [foldNat_of_length distVertexBody ctx _ V _ V.size (by omega) (by omega)]
  · rw [(hfold V le_rfl).1, List.take_of_length_le (by simp), distRound_eq]
  · intro m hm
    obtain ⟨h1, h2⟩ := hfold m hm
    rw [h1, BinaryNatEncoding.length_encodeNat]
    exact Nat.size_le_size h2

def distRoundBody (ctx u_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let d_b := afterFrame (afterFrame ctx)
  acc ++ delimit (distVertexBits V_b R_b d_b u_b)

def distRoundBits (V_b R_b d_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ d_b)
  foldNat distRoundBody (List.replicate (16 * (ctx.length + 1) ^ 2) false) ctx V_b []

theorem polyDistRoundBits {V_b R_b d_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hd : IsPolyTime d_b) :
    IsPolyTime fun x => distRoundBits (V_b x) (R_b x) (d_b x) := by
  have hctx := polyPack hV (polyPack hR hd)
  have hcap := polyCapSq 16 hctx
  have hbody : IsPolyTime fun z =>
      distRoundBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hc := polyFirstFrame
    have hu := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have h := polyAppend hacc ((polyDistVertexBits (hc.comp polyFirstFrame)
      (hc.comp (polyAfterFrame.comp polyFirstFrame))
      (hc.comp (polyAfterFrame.comp polyAfterFrame)) hu).comp polyDelimit)
    simpa only [distRoundBody, Function.comp_def] using h
  exact polyFoldNat (body := distRoundBody) hbody hcap hctx hV (polyConst [])

theorem distRoundBits_spec {V : ℕ} (R : ResMat V) {d : Fin V → ℕ} (hd : ∀ v, d v ≤ V) :
    distRoundBits (encodeNat V) (matBits R) (vecBits d) = vecBits (distRound V R d) := by
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++ vecBits d)
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 +
      (2 * (matBits R).length + 1 + (vecBits d).length) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  refine foldNat_vec distRoundBody ctx ctx.length (distRound V R d) (by omega) le_rfl ?_ ?_
  · intro u
    exact (Nat.size_le_size (distRound_le_V R hd u)).trans (by omega)
  · intro u acc
    simp only [distRoundBody, ctx, firstFrame_delimit, afterFrame_delimit,
      distVertexBits_spec R hd u]

def distTableBody (ctx _ acc : Bits) : Bits :=
  distRoundBits (firstFrame ctx) (afterFrame ctx) acc

def distTableBits (V_b R_b : Bits) : Bits :=
  let ctx := delimit V_b ++ R_b
  foldNat distTableBody (List.replicate (16 * (ctx.length + 1) ^ 2) false)
    ctx V_b (distInitBits V_b R_b)

theorem polyDistTableBits {V_b R_b : Bits → Bits} (hV : IsPolyTime V_b) (hR : IsPolyTime R_b) :
    IsPolyTime fun x => distTableBits (V_b x) (R_b x) := by
  have hctx := polyPack hV hR
  have hcap := polyCapSq 16 hctx
  have hbody : IsPolyTime fun z =>
      distTableBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hc := polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have h := polyDistRoundBits (hc.comp polyFirstFrame) (hc.comp polyAfterFrame) hacc
    simpa only [distTableBody, Function.comp_def] using h
  exact polyFoldNat (body := distTableBody) hbody hcap hctx hV (polyDistInitBits hV hR)

theorem distTableBits_spec {V : ℕ} (hV : 2 ≤ V) (R : ResMat V) :
    distTableBits (encodeNat V) (matBits R) = vecBits (distTable V ⟨1, by omega⟩ R) := by
  set ctx := delimit (encodeNat V) ++ matBits R
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (matBits R).length := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hfold : ∀ m,
      (List.range m).foldl (fun acc j => distTableBody ctx (encodeNat j) acc)
          (vecBits (distInit V ⟨1, by omega⟩)) =
        vecBits ((distRound V R)^[m] (distInit V ⟨1, by omega⟩)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      simp only [distTableBody, ctx, firstFrame_delimit, afterFrame_delimit]
      exact distRoundBits_spec R (distIter_le_V ⟨1, by omega⟩ R m)
  unfold distTableBits
  dsimp only
  change foldNat distTableBody (List.replicate (16 * (ctx.length + 1) ^ 2) false)
    ctx (encodeNat V) (distInitBits (encodeNat V) (matBits R)) = _
  rw [distInitBits_spec hV R]
  rw [foldNat_of_length distTableBody ctx _ V _ (V * (2 * V.size + 1))
    (by nlinarith) (by nlinarith)]
  · rw [hfold V, distTable_eq]
  · intro m _
    rw [hfold m]
    exact length_vecBits_le _ fun u => Nat.size_le_size (distIter_le_V ⟨1, by omega⟩ R m u)

/-! ### Finding the next vertex and reconstructing the shortest augmenting path -/

def nextVertBody (ctx w_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let d_b := firstFrame (afterFrame (afterFrame ctx))
  let rem_b := firstFrame (afterFrame (afterFrame (afterFrame ctx)))
  let cur_b := afterFrame (afterFrame (afterFrame (afterFrame ctx)))
  let found := (firstFrame acc).headD false
  if found then acc
  else
    let rw_b := matGet V_b R_b cur_b w_b
    let dw_b := frameAt w_b d_b
    if decide (0 < decodeNat rw_b) && decide (decodeNat dw_b = decodeNat rem_b) then
      delimit [true] ++ encodeNat (decodeNat w_b)
    else acc

def nextVertBits (V_b R_b d_b rem_b cur_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ (delimit d_b ++ (delimit rem_b ++ cur_b)))
  afterFrame (foldNat nextVertBody (List.replicate (16 * ctx.length + 64) false)
    ctx V_b (delimit [false] ++ cur_b))

theorem polyNextVertBits {V_b R_b d_b rem_b cur_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hd : IsPolyTime d_b) (hrem : IsPolyTime rem_b)
    (hcur : IsPolyTime cur_b) :
    IsPolyTime fun x => nextVertBits (V_b x) (R_b x) (d_b x) (rem_b x) (cur_b x) := by
  have hctx := polyPack hV (polyPack hR (polyPack hd (polyPack hrem hcur)))
  have hcap := polyCapLin 16 64 hctx
  have hbody := polyGraphBody nextVertBody fun _ _ _ hw hacc hV' hR' hd' hrest => by
    have hrem' := hrest.comp polyFirstFrame
    have hcur' := hrest.comp polyAfterFrame
    have hfound := polyHead (hacc.comp polyFirstFrame)
    have hrw := polyMatGet hV' hR' hcur' hw
    have hdw := polyFrameAt hw hd'
    have hcond := combine Bool.and (polyNatLt (polyConst []) hrw) (polyNatEq hdw hrem')
    have hset := polyPack (polyConst [true]) (hw.comp polyNormalize)
    have h := polyIte hfound hacc (polyIte hcond hset hacc)
    simpa only [nextVertBody, Function.comp_def, show decodeNat [] = 0 from rfl] using h
  have hinit := polyPack (polyConst [false]) hcur
  have h := (polyFoldNat (body := nextVertBody) hbody hcap hctx hV hinit).comp polyAfterFrame
  simpa only [nextVertBits, Function.comp_def] using h

theorem nextVertBits_spec {V : ℕ} (R : ResMat V) (d : Fin V → ℕ) (rem : ℕ) (cur : Fin V) :
    nextVertBits (encodeNat V) (matBits R) (vecBits d) (encodeNat rem) (encodeNat cur.val) =
      encodeNat (nextVert V R d rem cur).val := by
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++
    (delimit (vecBits d) ++ (delimit (encodeNat rem) ++ encodeNat cur.val)))
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (2 * (matBits R).length + 1 +
      (2 * (vecBits d).length + 1 + (2 * rem.size + 1 + cur.val.size))) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  let pred : Fin V → Bool := fun w => decide (0 < R cur w ∧ d w = rem)
  have hfold : ∀ m (hm : m ≤ V),
      (List.range m).foldl (fun acc j => nextVertBody ctx (encodeNat j) acc)
          (delimit [false] ++ encodeNat cur.val) =
        delimit [(((List.finRange V).take m).find? pred).isSome] ++
          encodeNat ((((List.finRange V).take m).find? pred).getD cur).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hmlt : m < V := by omega
      have htake : (List.finRange V).take (m + 1) = (List.finRange V).take m ++ [⟨m, hmlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmlt])]; simp
      rw [htake, List.find?_append]
      cases hf : ((List.finRange V).take m).find? pred with
      | some w =>
        simp [nextVertBody]
      | none =>
        simp only [Option.isSome_none, Option.none_or, Option.getD_none, List.find?_cons,
          List.find?_nil, nextVertBody, ctx, firstFrame_delimit, afterFrame_delimit,
          List.headD_cons, Bool.false_eq_true, ↓reduceIte, matGet_matBits R cur ⟨m, hmlt⟩,
          frameAt_vecBits d ⟨m, hmlt⟩, decode_encodeNat]
        by_cases hc : 0 < R cur ⟨m, hmlt⟩ ∧ d ⟨m, hmlt⟩ = rem
        · have hp : pred ⟨m, hmlt⟩ = true := by simp [pred, hc]
          simp [hc, hp]
        · have hp : pred ⟨m, hmlt⟩ = false := decide_eq_false hc
          have hnot : (decide (0 < R cur ⟨m, hmlt⟩) && decide (d ⟨m, hmlt⟩ = rem)) = false := by
            rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
          simp [hp, hnot]
  unfold nextVertBits
  dsimp only
  change afterFrame (foldNat nextVertBody (List.replicate (16 * ctx.length + 64) false)
    ctx (encodeNat V) (delimit [false] ++ encodeNat cur.val)) = _
  rw [foldNat_of_length nextVertBody ctx _ V _ (3 + V.size) (by omega) (by omega)]
  · rw [hfold V le_rfl, List.take_of_length_le (by simp), afterFrame_delimit, nextVert_eq]
  · intro m hm
    rw [hfold m hm, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    exact Nat.add_le_add_left (Nat.size_le_size (Fin.isLt _).le) 3

def pathAlgoBody (ctx step_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let d_b := firstFrame (afterFrame (afterFrame ctx))
  let L_b := afterFrame (afterFrame (afterFrame ctx))
  let rem_b := encodeNat (decodeNat L_b - (decodeNat step_b + 1))
  let cur_b := firstFrame acc
  let p_b := afterFrame acc
  let nxt_b := nextVertBits V_b R_b d_b rem_b cur_b
  delimit nxt_b ++ (p_b ++ delimit nxt_b)

def pathBitsAlgo (V_b R_b d_b : Bits) : Bits :=
  let L_b := frameAt [] d_b
  let ctx := delimit V_b ++ (delimit R_b ++ (delimit d_b ++ L_b))
  afterFrame (foldNat pathAlgoBody (List.replicate (16 * (ctx.length + 1) ^ 2) false)
    ctx L_b (delimit [] ++ delimit []))

theorem polyPathBitsAlgo {V_b R_b d_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hd : IsPolyTime d_b) :
    IsPolyTime fun x => pathBitsAlgo (V_b x) (R_b x) (d_b x) := by
  have hL := polyFrameAt (polyConst []) hd
  have hctx := polyPack hV (polyPack hR (polyPack hd hL))
  have hcap := polyCapSq 16 hctx
  have hbody := polyGraphBody pathAlgoBody fun _ _ _ hstep hacc hV' hR' hd' hL' => by
    have hrem := polyEncodeSub hL' (polyEncodeAdd hstep (polyConst [true]))
    have hcur := hacc.comp polyFirstFrame
    have hp := hacc.comp polyAfterFrame
    have hnxt := polyNextVertBits hV' hR' hd' hrem hcur
    have h := polyPack hnxt (polyAppend hp (hnxt.comp polyDelimit))
    simpa only [pathAlgoBody, Function.comp_def, show decodeNat [true] = 1 from rfl,
      decode_encodeNat] using h
  have hinit := polyConst (delimit [] ++ delimit [])
  have h := (polyFoldNat (body := pathAlgoBody) hbody hcap hctx hL hinit).comp polyAfterFrame
  simpa only [pathBitsAlgo, Function.comp_def] using h

theorem pathBitsAlgo_spec {V : ℕ} (hV : 2 ≤ V) (R : ResMat V) (d : Fin V → ℕ)
    (hL : d ⟨0, by omega⟩ < V) :
    pathBitsAlgo (encodeNat V) (matBits R) (vecBits d) =
      pathBits (pathFromRes V R d (d ⟨0, by omega⟩) ⟨0, by omega⟩) := by
  let src : Fin V := ⟨0, by omega⟩
  set L := d src
  have hLb : frameAt [] (vecBits d) = encodeNat L := frameAt_vecBits d src
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++
    (delimit (vecBits d) ++ encodeNat L))
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (2 * (matBits R).length + 1 +
      (2 * (vecBits d).length + 1 + L.size)) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hfold : ∀ m (hm : m ≤ L),
      let st := (pathIterStep V R d)^[m] (src, L, [src])
      st.2.1 = L - m ∧ st.2.2.length = m + 1 ∧
      (List.range m).foldl (fun acc j => pathAlgoBody ctx (encodeNat j) acc)
          (delimit [] ++ delimit []) =
        delimit (encodeNat st.1.val) ++ pathBits st.2.2 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp, by simp, ?_⟩
      simp only [Function.iterate_zero, id_eq, List.range_zero, List.foldl_nil, pathBits_eq,
        List.map_cons, List.map_nil, bitEncode_list_singleton, BinaryNatEncoding.bitEncode_nat,
        src, show encodeNat 0 = [] from rfl]
    | succ m ih =>
      obtain ⟨hrem, hlen, hacc⟩ := ih (by omega)
      rcases hst : (pathIterStep V R d)^[m] (src, L, [src]) with ⟨cur, r, p⟩
      simp only [hst] at hrem hlen hacc
      have hr : r = (L - (m + 1)) + 1 := by omega
      simp only [Function.iterate_succ_apply', hst, hr, pathIterStep_succ]
      refine ⟨trivial, by simp [hlen], ?_⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hacc]
      simp only [pathAlgoBody, ctx, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        nextVertBits_spec R d (L - (m + 1)) cur, pathBits_eq, List.map_append, List.map_singleton,
        bitEncode_list_append, bitEncode_list_singleton, BinaryNatEncoding.bitEncode_nat]
  unfold pathBitsAlgo
  dsimp only
  rw [hLb]
  change afterFrame (foldNat pathAlgoBody (List.replicate (16 * (ctx.length + 1) ^ 2) false)
    ctx (encodeNat L) (delimit [] ++ delimit [])) = _
  have hLsz : L.size ≤ V.size := Nat.size_le_size (le_of_lt hL)
  rw [foldNat_of_length pathAlgoBody ctx _ L _ ((V + 1) * (2 * V.size + 1))
    (by nlinarith) (by nlinarith)]
  · rw [(hfold L le_rfl).2.2, afterFrame_delimit,
      pathIterStep_iterate V R d L src [src]]
    congr 1
    dsimp only [src]
    cases hL0 : L with
    | zero => simp [pathFromRes_zero]
    | succ L' => simp [pathFromRes_succ]
  · intro m hm
    obtain ⟨_, hlen, hacc⟩ := hfold m hm
    rw [hacc]
    set st := (pathIterStep V R d)^[m] (src, L, [src])
    have hp_len : (pathBits st.2.2).length ≤ (m + 1) * (2 * V.size + 1) := by
      have h1 := list_nat_encode_length_le (st.2.2.map Fin.val) V.size fun a ha => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
        exact Nat.size_le_size (le_of_lt w.isLt)
      simpa [pathBits_eq, hlen] using h1
    have hcur_sz : st.1.val.size ≤ V.size := Nat.size_le_size (le_of_lt st.1.isLt)
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat, Nat.succ_mul V]
    have := hp_len.trans (Nat.mul_le_mul_right _ (show m + 1 ≤ V by omega))
    omega

/-! ### Computing the bottleneck and updating the residual matrix -/

private theorem size_matEntry {V : ℕ} (R : ResMat V) (u v : Fin V) :
    (R u v).size ≤ (matBits R).length := by
  rw [matBits_eq]
  exact size_le_length_bitEncode_of_mem (mem_matList R u v)

def bottleneckBody (ctx j_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let p_b := afterFrame (afterFrame ctx)
  let u_b := frameAt j_b p_b
  let v_b := frameAt (encodeNat (decodeNat j_b + 1)) p_b
  encodeNat (min (decodeNat acc) (decodeNat (matGet V_b R_b u_b v_b)))

def bottleneckBits (V_b R_b p_b L_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ p_b)
  let init := matGet V_b R_b (frameAt [] p_b) (frameAt [true] p_b)
  foldNat bottleneckBody (List.replicate (16 * (ctx.length + L_b.length) + 64) false)
    ctx L_b init

theorem polyBottleneckBits {V_b R_b p_b L_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hp : IsPolyTime p_b) (hL : IsPolyTime L_b) :
    IsPolyTime fun x => bottleneckBits (V_b x) (R_b x) (p_b x) (L_b x) := by
  have hctx := polyPack hV (polyPack hR hp)
  have hcap : IsPolyTime fun x =>
      List.replicate (16 * ((delimit (V_b x) ++ (delimit (R_b x) ++ p_b x)).length +
        (L_b x).length) + 64) false := by
    have h := polyCapLin 16 64 (polyAppend hctx hL)
    simpa only [List.length_append] using h
  have hbody : IsPolyTime fun z =>
      bottleneckBody (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
    have hc := polyFirstFrame
    have hj := polyAfterFrame.comp polyFirstFrame
    have hacc := polyAfterFrame.comp polyAfterFrame
    have hV' := hc.comp polyFirstFrame
    have hR' := hc.comp (polyAfterFrame.comp polyFirstFrame)
    have hp' := hc.comp (polyAfterFrame.comp polyAfterFrame)
    have hu := polyFrameAt hj hp'
    have hj1 := polyEncodeAdd hj (polyConst [true])
    have hv := polyFrameAt hj1 hp'
    have h := polyMinNat hacc (polyMatGet hV' hR' hu hv)
    simpa only [bottleneckBody, Function.comp_def, show decodeNat [true] = 1 from rfl] using h
  have hinit := polyMatGet hV hR (polyFrameAt (polyConst []) hp) (polyFrameAt (polyConst [true]) hp)
  exact polyFoldNat (body := bottleneckBody) hbody hcap hctx hL hinit

private theorem resBottleneck_eq_foldl {V : ℕ} (R : ResMat V) (d₀ : Fin V) :
    ∀ (p : List (Fin V)) (L : ℕ), 1 ≤ L → p.length = L + 1 →
      (List.range L).foldl
        (fun acc j => min acc (R (p.getD j d₀) (p.getD (j + 1) d₀)))
        (R (p.getD 0 d₀) (p.getD 1 d₀)) =
      resBottleneck R p := by
  have aux : ∀ (L : ℕ) (p : List (Fin V)) (init : ℕ), 1 ≤ L → p.length = L + 1 →
      (List.range L).foldl
        (fun acc j => min acc (R (p.getD j d₀) (p.getD (j + 1) d₀))) init =
      min init (resBottleneck R p) := by
    intro L
    induction L with
    | zero => intro _ _ h; omega
    | succ L ih =>
      intro p init _ hp
      cases p with
      | nil => simp at hp
      | cons a rest =>
        cases rest with
        | nil => simp at hp
        | cons b tail =>
          cases L with
          | zero =>
            cases tail with
            | nil => simp [resBottleneck_pair]
            | cons _ _ => simp at hp
          | succ L' =>
            cases tail with
            | nil => simp at hp
            | cons c tail' =>
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
              have hlen' : (b :: c :: tail').length = (L' + 1) + 1 := by
                simp only [List.length_cons] at hp ⊢; omega
              have h1 := ih (b :: c :: tail') (min init (R a b)) (by omega) hlen'
              simpa [Function.comp_def, resBottleneck_cons_cons_cons, min_assoc] using h1
  intro p L hL hp
  rw [aux L p _ hL hp]
  cases p with
  | nil => simp at hp
  | cons a rest =>
    cases rest with
    | nil => simp at hp; omega
    | cons b tail =>
      cases tail with
      | nil => simp [resBottleneck_pair]
      | cons c tail' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, resBottleneck_cons_cons_cons]
        omega

theorem bottleneckBits_spec {V : ℕ} (R : ResMat V) {p : List (Fin V)} {L : ℕ}
    (hL1 : 1 ≤ L) (hLV : L < V) (hp : p.length = L + 1) :
    bottleneckBits (encodeNat V) (matBits R) (pathBits p) (encodeNat L) =
      encodeNat (resBottleneck R p) := by
  let d₀ : Fin V := ⟨0, by omega⟩
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++ pathBits p)
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (2 * (matBits R).length + 1 +
      (pathBits p).length) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hp_at : ∀ j (hj : j < p.length),
      frameAt (encodeNat j) (pathBits p) = encodeNat (p.getD j d₀).val := by
    intro j hj
    have hj' : j < (p.map Fin.val).length := by simpa using hj
    rw [pathBits_eq, frameAt_bitEncode_nat (p.map Fin.val) hj']
    simp [List.getD_eq_getElem?_getD, hj]
  have hinit_eq : matGet (encodeNat V) (matBits R) (frameAt [] (pathBits p))
      (frameAt [true] (pathBits p)) =
      encodeNat (R (p.getD 0 d₀) (p.getD 1 d₀)) := by
    have h0 := hp_at 0 (by omega)
    have h1 := hp_at 1 (by omega)
    change matGet (encodeNat V) (matBits R) (frameAt (encodeNat 0) (pathBits p))
      (frameAt (encodeNat 1) (pathBits p)) = _
    rw [h0, h1, matGet_matBits]
  have hfold : ∀ m (hm : m ≤ L),
      (List.range m).foldl (fun acc j => bottleneckBody ctx (encodeNat j) acc)
          (encodeNat (R (p.getD 0 d₀) (p.getD 1 d₀))) =
        encodeNat ((List.range m).foldl
          (fun acc j => min acc (R (p.getD j d₀) (p.getD (j + 1) d₀)))
          (R (p.getD 0 d₀) (p.getD 1 d₀))) ∧
      (List.range m).foldl
          (fun acc j => min acc (R (p.getD j d₀) (p.getD (j + 1) d₀)))
          (R (p.getD 0 d₀) (p.getD 1 d₀)) ≤
        R (p.getD 0 d₀) (p.getD 1 d₀) := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h1,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, le_trans (min_le_left _ _) h2⟩
      simp only [bottleneckBody, ctx, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        hp_at m (by omega), hp_at (m + 1) (by omega), matGet_matBits]
  unfold bottleneckBits
  dsimp only
  rw [hinit_eq]
  change foldNat bottleneckBody
    (List.replicate (16 * (ctx.length + (encodeNat L).length) + 64) false)
    ctx (encodeNat L) (encodeNat (R (p.getD 0 d₀) (p.getD 1 d₀))) = _
  rw [BinaryNatEncoding.length_encodeNat,
    foldNat_of_length bottleneckBody ctx _ L _ (matBits R).length (by omega) (by omega)]
  · rw [(hfold L le_rfl).1, resBottleneck_eq_foldl R d₀ p L hL1 hp]
  · intro m hm
    obtain ⟨h1, h2⟩ := hfold m hm
    rw [h1, BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le_size h2).trans (size_matEntry R _ _)

def updateRowBody (ctx v_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let p_b := firstFrame (afterFrame (afterFrame ctx))
  let b_b := firstFrame (afterFrame (afterFrame (afterFrame ctx)))
  let u_b := afterFrame (afterFrame (afterFrame (afterFrame ctx)))
  let cur := matGet V_b R_b u_b v_b
  let val :=
    if hasPathEdge u_b v_b p_b then encodeNat (decodeNat cur - decodeNat b_b)
    else if hasPathEdge v_b u_b p_b then encodeNat (decodeNat cur + decodeNat b_b)
    else cur
  acc ++ delimit val

def updateRowBits (V_b R_b p_b b_b u_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ (delimit p_b ++ (delimit b_b ++ u_b)))
  foldNat updateRowBody (List.replicate (16 * (ctx.length + 1) ^ 2) false) ctx V_b []

theorem polyUpdateRowBits {V_b R_b p_b b_b u_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hp : IsPolyTime p_b) (hb : IsPolyTime b_b) (hu : IsPolyTime u_b) :
    IsPolyTime fun x => updateRowBits (V_b x) (R_b x) (p_b x) (b_b x) (u_b x) := by
  have hctx := polyPack hV (polyPack hR (polyPack hp (polyPack hb hu)))
  have hcap := polyCapSq 16 hctx
  have hbody := polyGraphBody updateRowBody fun _ _ _ hv hacc hV' hR' hp' hrest => by
    have hb' := hrest.comp polyFirstFrame
    have hu' := hrest.comp polyAfterFrame
    have hcur := polyMatGet hV' hR' hu' hv
    have hval := polyIte (polyHasPathEdge hu' hv hp') (polyEncodeSub hcur hb')
      (polyIte (polyHasPathEdge hv hu' hp') (polyEncodeAdd hcur hb') hcur)
    have h := polyAppend hacc (hval.comp polyDelimit)
    simpa only [updateRowBody, Function.comp_def] using h
  exact polyFoldNat (body := updateRowBody) hbody hcap hctx hV (polyConst [])

private theorem size_resUpdate {V : ℕ} (R : ResMat V) (p : List (Fin V)) (b : ℕ) (u v : Fin V) :
    (resUpdate R p b u v).size ≤ (matBits R).length + b.size + 1 := by
  have hRsz := size_matEntry R u v
  rw [resUpdate_eq]
  split
  · exact le_trans (Nat.size_le_size (Nat.sub_le _ _)) (by omega)
  · split
    · have hadd := size_add_le (R u v) b; omega
    · omega

theorem updateRowBits_spec {V : ℕ} (R : ResMat V) (p : List (Fin V)) (b : ℕ) (u : Fin V) :
    updateRowBits (encodeNat V) (matBits R) (pathBits p) (encodeNat b) (encodeNat u.val) =
      bitEncode ((List.finRange V).map fun v => resUpdate R p b u v) := by
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++
    (delimit (pathBits p) ++ (delimit (encodeNat b) ++ encodeNat u.val)))
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (2 * (matBits R).length + 1 +
      (2 * (pathBits p).length + 1 + (2 * b.size + 1 + u.val.size))) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  rw [← vecList_eq, ← vecBits_eq]
  refine foldNat_vec updateRowBody ctx ctx.length (resUpdate R p b u) (by omega) le_rfl ?_ ?_
  · intro v
    exact (size_resUpdate R p b u v).trans (by omega)
  · intro v acc
    simp only [updateRowBody, ctx, firstFrame_delimit, afterFrame_delimit, matGet_matBits R u v,
      hasPathEdge_pathBits u v p, hasPathEdge_pathBits v u p, decode_encodeNat, resUpdate_eq]
    by_cases h1 : (u, v) ∈ pathEdges p
    · simp [h1]
    · by_cases h2 : (v, u) ∈ pathEdges p <;> simp [h1, h2]

def updateMatBody (ctx u_b acc : Bits) : Bits :=
  let V_b := firstFrame ctx
  let R_b := firstFrame (afterFrame ctx)
  let p_b := firstFrame (afterFrame (afterFrame ctx))
  let b_b := afterFrame (afterFrame (afterFrame ctx))
  acc ++ updateRowBits V_b R_b p_b b_b u_b

def updateMatBits (V_b R_b p_b b_b : Bits) : Bits :=
  let ctx := delimit V_b ++ (delimit R_b ++ (delimit p_b ++ b_b))
  foldNat updateMatBody (List.replicate (16 * (ctx.length + 1) ^ 2) false) ctx V_b []

theorem polyUpdateMatBits {V_b R_b p_b b_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hR : IsPolyTime R_b) (hp : IsPolyTime p_b) (hb : IsPolyTime b_b) :
    IsPolyTime fun x => updateMatBits (V_b x) (R_b x) (p_b x) (b_b x) := by
  have hctx := polyPack hV (polyPack hR (polyPack hp hb))
  have hcap := polyCapSq 16 hctx
  have hbody := polyGraphBody updateMatBody fun _ _ _ hu hacc hV' hR' hp' hb' => by
    have h := polyAppend hacc (polyUpdateRowBits hV' hR' hp' hb' hu)
    simpa only [updateMatBody, Function.comp_def] using h
  exact polyFoldNat (body := updateMatBody) hbody hcap hctx hV (polyConst [])

theorem updateMatBits_spec {V : ℕ} (R : ResMat V) (p : List (Fin V)) (b : ℕ) :
    updateMatBits (encodeNat V) (matBits R) (pathBits p) (encodeNat b) =
      matBits (resUpdate R p b) := by
  set ctx := delimit (encodeNat V) ++ (delimit (matBits R) ++
    (delimit (pathBits p) ++ encodeNat b))
  have hVsq : V * V ≤ (matBits R).length := V_sq_le_length_matBits R
  have hVle : V ≤ (matBits R).length := V_le_length_matBits R
  have hctx_len : ctx.length = 2 * V.size + 1 + (2 * (matBits R).length + 1 +
      (2 * (pathBits p).length + 1 + b.size)) := by
    simp [ctx, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hlen := length_matBits_le (resUpdate R p b) (size_resUpdate R p b)
  rw [matBits_eq (resUpdate R p b), matList_eq] at hlen ⊢
  refine foldNat_blocks updateMatBody ctx ctx.length
    (fun u => (List.finRange V).map (resUpdate R p b u)) (by omega) le_rfl ?_ ?_
  · exact hlen.trans (Nat.mul_le_mul (by omega) (by omega))
  · intro u acc
    simp only [updateMatBody, ctx, firstFrame_delimit, afterFrame_delimit,
      updateRowBits_spec R p b u]

/-! ### Full Edmonds-Karp residual-matrix step and outer loop -/

def resStepBits (s : Bits) : Bits :=
  let V_b := firstFrame s
  let R_b := afterFrame s
  let d_b := distTableBits V_b R_b
  let L_b := frameAt [] d_b
  if decide (decodeNat L_b < decodeNat V_b) then
    let p_b := pathBitsAlgo V_b R_b d_b
    let b_b := bottleneckBits V_b R_b p_b L_b
    delimit V_b ++ updateMatBits V_b R_b p_b b_b
  else s

theorem polyResStepBits : IsPolyTime resStepBits := by
  have hV := polyFirstFrame
  have hR := polyAfterFrame
  have hd := polyDistTableBits hV hR
  have hL := polyFrameAt (polyConst []) hd
  have hp := polyPathBitsAlgo hV hR hd
  have hb := polyBottleneckBits hV hR hp hL
  have hup := polyPack hV (polyUpdateMatBits hV hR hp hb)
  have h := polyIte (polyNatLt hL hV) hup polyId
  have heq : (fun x =>
      if decide (decodeNat (frameAt [] (distTableBits (firstFrame x) (afterFrame x))) <
        decodeNat (firstFrame x)) then
      delimit (firstFrame x) ++ updateMatBits (firstFrame x) (afterFrame x)
        (pathBitsAlgo (firstFrame x) (afterFrame x) (distTableBits (firstFrame x) (afterFrame x)))
        (bottleneckBits (firstFrame x) (afterFrame x)
          (pathBitsAlgo (firstFrame x) (afterFrame x) (distTableBits (firstFrame x) (afterFrame x)))
          (frameAt [] (distTableBits (firstFrame x) (afterFrame x))))
      else x) = resStepBits := rfl
  rwa [← heq]

theorem resStepBits_spec {V : ℕ} (hV : 2 ≤ V) (R : ResMat V) :
    resStepBits (delimit (encodeNat V) ++ matBits R) =
      delimit (encodeNat V) ++ matBits (resStep V ⟨0, by omega⟩ ⟨1, by omega⟩ R) := by
  let src : Fin V := ⟨0, by omega⟩
  let snk : Fin V := ⟨1, by omega⟩
  set d := distTable V snk R
  have hd_eq : distTableBits (encodeNat V) (matBits R) = vecBits d :=
    distTableBits_spec hV R
  have hL_eq : frameAt [] (vecBits d) = encodeNat (d src) := frameAt_vecBits d src
  unfold resStepBits
  rw [resStep_eq]
  simp only [firstFrame_delimit, afterFrame_delimit, hd_eq, hL_eq, decode_encodeNat]
  by_cases hlt : d src < V
  · have hlt' : distTable V ⟨1, by omega⟩ R ⟨0, by omega⟩ < V := hlt
    simp only [hlt, hlt', decide_true, ↓reduceIte]
    have hL1 : 1 ≤ d src := distTable_pos_of_ne snk R (by
      intro h; have := congrArg Fin.val h; simp [src, snk] at this)
    set p := pathFromRes V R d (d src) src
    have hp_eq : pathBitsAlgo (encodeNat V) (matBits R) (vecBits d) = pathBits p :=
      pathBitsAlgo_spec hV R d hlt
    have hplen : p.length = d src + 1 := length_pathFromRes R d (d src) src
    rw [hp_eq, bottleneckBits_spec R hL1 hlt hplen, updateMatBits_spec R p (resBottleneck R p)]
  · have hlt' : ¬ distTable V ⟨1, by omega⟩ R ⟨0, by omega⟩ < V := hlt
    simp [hlt, hlt']

-- Bounded Edmonds-Karp residual-matrix iteration on flat bit strings.
public def ekLoopBits (V_b capMat_b : Bits) : Bits :=
  let s := delimit V_b ++ capMat_b
  afterFrame (boundedIter resStepBits (List.replicate (16 * (s.length + 1) ^ 3) false) s)

-- Polynomial-time computability of the bounded Edmonds-Karp residual-matrix loop.
public theorem polyEkLoopBits {V_b capMat_b : Bits → Bits} (hV : IsPolyTime V_b)
    (hcapMat : IsPolyTime capMat_b) :
    IsPolyTime fun x => ekLoopBits (V_b x) (capMat_b x) := by
  have hs := polyPack hV hcapMat
  have hcap := polyCapCube 16 hs
  have h := (polyBoundedIter polyResStepBits hcap hs).comp polyAfterFrame
  simpa only [ekLoopBits, Function.comp_def] using h

-- Exactness of the bit-string Edmonds-Karp loop on flat residual matrices.
public theorem ekLoopBits_spec {V : ℕ} (hV : 2 ≤ V) (cap : ResMat V) :
    ekLoopBits (encodeNat V) (matBits cap) =
      matBits ((resStep V ⟨0, by omega⟩ ⟨1, by omega⟩)^[V ^ 3] cap) := by
  let src : Fin V := ⟨0, by omega⟩
  let snk : Fin V := ⟨1, by omega⟩
  have hst : src ≠ snk := by intro h; have := congrArg Fin.val h; simp [src, snk] at this
  set s := delimit (encodeNat V) ++ matBits cap
  have hVsq : V * V ≤ (matBits cap).length := V_sq_le_length_matBits cap
  have hVle : V ≤ (matBits cap).length := V_le_length_matBits cap
  have hslen : s.length = 2 * V.size + 1 + (matBits cap).length := by
    simp [s, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hiter_eq : ∀ k, resStepBits^[k] s =
      delimit (encodeNat V) ++ matBits ((resStep V src snk)^[k] cap) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact resStepBits_spec hV ((resStep V src snk)^[k] cap)
  have hfix_res : resStep V src snk ((resStep V src snk)^[V ^ 3] cap) =
      (resStep V src snk)^[V ^ 3] cap := by
    have hT : (V ^ 3 - V) / 4 ≤ V ^ 3 := by omega
    rw [iterate_resStep_cap, iterate_step_eq_edmondsKarp cap hst hT,
      resStep_resOf (edmondsKarp_feasible cap src snk)]
    have hno := edmondsKarp_no_augmenting_path cap hst
    have hp := (shortestPath_eq_none_iff_not_reachable _ _ _).mpr hno
    simp [EdmondsKarp.step, hp]
  have hfix : resStepBits (resStepBits^[V ^ 3] s) = resStepBits^[V ^ 3] s := by
    rw [hiter_eq (V ^ 3), resStepBits_spec hV, hfix_res]
  unfold ekLoopBits
  dsimp only
  change afterFrame (boundedIter resStepBits (List.replicate (16 * (s.length + 1) ^ 3) false) s) = _
  rw [boundedIter_fixed resStepBits _ s (V ^ 3) _ hfix]
  · rw [hiter_eq (V ^ 3), afterFrame_delimit]
  · intro i _
    rw [hiter_eq i]
    have hRi_len : (matBits ((resStep V src snk)^[i] cap)).length ≤
        (matBits cap).length * (2 * ((matBits cap).length + 1) + 1) := by
      have h1 := length_matBits_le ((resStep V src snk)^[i] cap)
        (B := (matBits cap).length + 1) fun u v => by
          have hle := iterate_resStep_le_add cap src snk i u v
          have h1 := size_matEntry cap u v
          have h2 := size_matEntry cap v u
          have hadd := size_add_le (cap u v) (cap v u)
          exact le_trans (Nat.size_le_size hle) (by omega)
      exact le_trans h1 (Nat.mul_le_mul_right _ hVsq)
    simp only [List.length_replicate, List.length_append, length_delimit,
      BinaryNatEncoding.length_encodeNat]
    nlinarith [sq_nonneg s.length]
  · simp only [List.length_replicate]
    have hVs : V ≤ s.length := by omega
    have hcube : V ^ 3 ≤ s.length ^ 3 := Nat.pow_le_pow_left hVs 3
    nlinarith [sq_nonneg s.length]

end MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal
