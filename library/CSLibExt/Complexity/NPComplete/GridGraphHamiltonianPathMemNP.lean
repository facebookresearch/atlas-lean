/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# Hamiltonian path in grid graphs belongs to NP

A yes-instance admits a certificate obtained by reordering the input frames into path order.
This certificate has exactly as many bits as the input, even for noncanonical encodings. The
verifier compares sites, not their encodings. It checks that the certificate lists distinct sites
from the input, that the two lists have the same positive length, and that consecutive sites are
neighbours. This also rules out repeated sites in the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance site gridEdges
  toHamiltonianInstance)
open HamiltonianPathUndirected (Graph HamiltonianPathUndirectedFeasible)
open StatMech.Lattice

private abbrev Grid := GridGraphHamiltonianCircuitInstance

private theorem mem_gridEdges {i : Grid} {u v : ℕ} : (u, v) ∈ gridEdges i ↔
    u < i.length ∧ v < i.length ∧ u < v ∧ (hypercubicLattice 2).Adj
      (site (i.getD u ((0, 0), (0, 0)))) (site (i.getD v ((0, 0), (0, 0)))) := by
  simp only [gridEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hu, _, ⟨hv, h⟩, rfl, rfl⟩
    exact ⟨hu, hv, h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨_, hu, _, ⟨hv, h⟩, rfl, rfl⟩

private theorem graph_wellFormed {i : Grid} (hi : 0 < i.length) :
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i) := by
  refine ⟨hi, List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => congrArg Prod.snd h
  · refine List.pairwise_lt_range.imp fun {u v} huv e he he' => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, h⟩ := List.mem_map.mp he'
    exact huv.ne (congrArg Prod.fst h.symm)
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv, _⟩ := mem_gridEdges.mp he
    exact ⟨hu, hv, huv.ne, fun h => huv.not_ge (mem_gridEdges.mp h).2.2.1.le⟩

private theorem graph_adj {i : Grid} (u v : Fin i.length) :
    (Graph (toHamiltonianInstance i)).Adj u v ↔
      (hypercubicLattice 2).Adj (site (i.get u)) (site (i.get v)) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  simp only [mem_gridEdges, u.isLt, v.isLt, true_and, List.getD_eq_getElem _ _ u.isLt,
    List.getD_eq_getElem _ _ v.isLt, List.get_eq_getElem]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := fun e => h.ne (by rw [e])
    exact ⟨hne, (lt_or_gt_of_ne hne).imp (fun hlt => ⟨hlt, h⟩) (fun hlt => ⟨hlt, h.symm⟩)⟩

-- Lift an ordering of the sites to indices, or to the original payloads, respectively.
private theorem reorder {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (h : ys.Perm (xs.map f)) : ∃ zs : List α, ys = zs.map f ∧ zs.Perm xs :=
  (congrFun (congrFun (List.eq_map_comp_perm f) ys) xs).mpr h

private theorem path_iff (i : Grid) :
    WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i) ↔
      0 < i.length ∧ ∃ s : List (Site 2),
        s.Perm (i.map site) ∧ s.Nodup ∧ s.IsChain (hypercubicLattice 2).Adj := by
  let f := site ∘ i.get
  have hmap : (List.finRange i.length).map f = i.map site := by
    rw [← List.map_map, List.map_get_finRange]
  constructor
  · rintro ⟨⟨hd, hw⟩, p, hp, _, hall, hc⟩
    have hperm : p.Perm (List.finRange i.length) :=
      (List.perm_ext_iff_of_nodup hp (List.nodup_finRange _)).mpr fun a =>
        iff_of_true (hall a) (List.mem_finRange a)
    have hs := hperm.map f
    rw [hmap] at hs
    exact ⟨hw.1, _, hs, hs.nodup_iff.mpr hd, List.isChain_map_of_isChain f
      (fun a b => (graph_adj a b).mp) (List.isChain_iff_getElem.mpr hc)⟩
  · rintro ⟨hn, s, hs, hd, hc⟩
    refine ⟨⟨hs.nodup_iff.mp hd, graph_wellFormed hn⟩, ?_⟩
    rw [← hmap] at hs
    obtain ⟨p, rfl, hp⟩ := reorder hs
    exact ⟨p, hp.nodup_iff.mpr (List.nodup_finRange _),
      hp.length_eq.trans List.length_finRange, fun v => hp.mem_iff.mpr (List.mem_finRange v),
      List.isChain_iff_getElem.mp (List.isChain_of_isChain_map f
        (fun a b => (graph_adj a b).mpr) hc)⟩

/-! ### Comparisons on raw payloads -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

private def coord (p : Bits) : ℤ := (decodeNat (firstFrame p) : ℤ) - decodeNat (afterFrame p)

private def rawSite (p : Bits) : Site 2 := ![coord (firstFrame p), coord (afterFrame p)]

private theorem sites_decode {bs : List Bits} {i : Grid}
    (h : bs.mapM bitDecode = some i) : bs.map rawSite = i.map site := by
  have hc {p : Bits} {a : ℕ × ℕ} (ha : bitDecode p = some a) :
      coord p = (a.1 : ℤ) - a.2 := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields ha
    rw [coord, Option.some.inj h₁, Option.some.inj h₂]
  replace h := List.mapM_eq_some_iff_forall₂.mp h
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    rw [List.map_cons, List.map_cons, ih, rawSite, hc h₁, hc h₂, site]

private def same (a b : Bits) := decide (rawSite b = rawSite a)

private def adjacent (a b : Bits) := decide ((hypercubicLattice 2).Adj (rawSite a) (rawSite b))

-- Compare signed coordinates by adding the negative parts to the opposite sides.
private theorem polyOffset (k : ℕ) {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (coord (a s) + k = coord (b s)) := by
  have h := polyNatEq (polyEncodeAdd (polyEncodeAdd (ha.comp polyFirstFrame)
    (hb.comp polyAfterFrame)) (polyConst (encodeNat k)))
    (polyEncodeAdd (hb.comp polyFirstFrame) (ha.comp polyAfterFrame))
  convert h using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp [coord]
  omega

private theorem polySame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
  have h := combine Bool.and
    (polyOffset 0 (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (polyOffset 0 (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))
  convert h using 2 with s
  simp [same, rawSite, funext_iff, Fin.forall_fin_two]

private theorem polyAdjacent {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => adjacent (a s) (b s) := by
  have ax := ha.comp polyFirstFrame
  have ay := ha.comp polyAfterFrame
  have bx := hb.comp polyFirstFrame
  have by' := hb.comp polyAfterFrame
  have h := combine Bool.or
    (combine Bool.and (combine Bool.or (polyOffset 1 ax bx) (polyOffset 1 bx ax))
      (polyOffset 0 ay by'))
    (combine Bool.and (polyOffset 0 ax bx)
      (combine Bool.or (polyOffset 1 ay by') (polyOffset 1 by' ay)))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp [adjacent, rawSite, Fin.sum_univ_two]
  omega

/-! ### Checking the ordering -/

-- A failed check leaves the scan stuck on a nonempty suffix.
private def allowed (p r : Bits) : Bool :=
  !anyF same p r && (r.isEmpty || adjacent p (firstFrame r))

private def step (w : Bits) : Bits :=
  if allowed (firstFrame w) (afterFrame w) then afterFrame w else w

private def walk (w : Bits) : Bool := (step^[(bitEncode w).length + 1] w).isEmpty

private theorem polyWalk : IsPolyTime walk := by
  have hf := polyFirstFrame
  have hr := polyAfterFrame
  have ha := combine Bool.and (polyNotB (polyAnyF polySame hf hr))
    (combine Bool.or (hr.comp polyIsEmpty) (polyAdjacent hf (hr.comp hf)))
  have hs : IsPolyTime step := polyIte ha hr ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine (hs.iterate 0 fun w => ?_).comp polyIsEmpty
  rw [length_bitEncode_bits, length_bitEncode_bits, step]
  have := length_afterFrame_le w
  split <;> omega

private theorem any_same (p : Bits) (bs : List Bits) :
    anyF same p (bs.map delimit).flatten = true ↔ rawSite p ∈ bs.map rawSite := by
  simp only [anyF, undelimitBlocks_flatten_delimit, List.any_eq_true, same,
    decide_eq_true_eq, List.mem_map]

private theorem allowed_iff (p : Bits) (bs : List Bits) :
    allowed p (bs.map delimit).flatten = true ↔ rawSite p ∉ bs.map rawSite ∧
      ∀ q ∈ (bs.map rawSite).head?, (hypercubicLattice 2).Adj (rawSite p) q := by
  rw [allowed, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, any_same]
  apply and_congr_right
  intro _
  cases bs with
  | nil => simp
  | cons q bs =>
    have hn : delimit q ≠ [] := by simp [← List.length_eq_zero_iff, length_delimit]
    simp [List.isEmpty_iff, hn, adjacent]

private theorem walk_run (bs : List Bits) (k : ℕ) (hk : bs.length ≤ k) :
    (step^[k] (bs.map delimit).flatten).isEmpty = true ↔
      (bs.map rawSite).Nodup ∧ (bs.map rawSite).IsChain (hypercubicLattice 2).Adj := by
  induction bs generalizing k with
  | nil => simp [Function.iterate_fixed (show step [] = [] by rfl)]
  | cons p bs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.map_cons, List.flatten_cons, List.nodup_cons, List.isChain_cons]
      rw [and_and_and_comm, ← allowed_iff]
      by_cases h : allowed p (bs.map delimit).flatten = true
      · rw [Function.iterate_succ_apply, step, firstFrame_delimit, afterFrame_delimit,
          ite_eq_left h, ih k (by simpa using hk), and_iff_right h]
      · have hs : step (delimit p ++ (bs.map delimit).flatten) =
            delimit p ++ (bs.map delimit).flatten := by simp [step, h]
        rw [Function.iterate_fixed hs, List.isEmpty_iff, ← List.length_eq_zero_iff,
          List.length_append, length_delimit]
        simp [h]

private theorem walk_iff (bs : List Bits) : walk (bs.map delimit).flatten = true ↔
    (bs.map rawSite).Nodup ∧ (bs.map rawSite).IsChain (hypercubicLattice 2).Adj := by
  apply walk_run
  rw [length_bitEncode_bits]
  have := length_le_length_flatten_delimit bs
  omega

/-! ### The verifier and its linear certificate bound -/

-- Only the input must decode as an instance. The witness is a list of arbitrary payloads
-- interpreted by `rawSite`; every resulting site must occur in the input.
private def verify (p : Bits × Bits) : Bool :=
  let x := p.1
  let w := p.2
  (bitDecode (α := Grid) x).isSome && frameLt [] x && all2 (fun _ _ _ => true) [] w x &&
    allF (fun c a => anyF same a c) x w && walk w

private theorem polyVerify : IsPolyTime verify := by
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_list (polyDecodable_prod hc hc)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h₀ := polyConst []
  have hl := polyAll2 (P := fun _ _ _ => true) (h₀.comp polyIsEmpty) h₀ hw hx
  have hs := polyAllF (P := fun c a => anyF same a c)
    (polyAnyF polySame polyAfterFrame polyFirstFrame) hx hw
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (polyFrameLt h₀ hx)) hl) hs) (hw.comp polyWalk)
  apply polyFromRaw h
  intro p
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x : Bits} {i : Grid} (hx : bitDecode x = some i) (ws : List Bits) :
    verify (x, (ws.map delimit).flatten) = true ↔ 0 < i.length ∧
      (ws.map rawSite).Perm (i.map site) ∧ (ws.map rawSite).Nodup ∧
      (ws.map rawSite).IsChain (hypercubicLattice 2).Adj := by
  obtain ⟨xs, hxs, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he := sites_decode hm
  have hl : all2 (fun _ _ _ => true) [] (ws.map delimit).flatten x = true ↔
      (ws.map rawSite).length = (i.map site).length := by
    rw [← he]
    simp [all2, hxs, undelimitBlocks_flatten_delimit]
  have hs : allF (fun c a => anyF same a c) x (ws.map delimit).flatten = true ↔
      ws.map rawSite ⊆ i.map site := by
    rw [blocks_decode_sound hxs, ← he]
    simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, any_same]
    constructor
    · intro h a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact h p hp
    · exact fun h p hp => h (List.mem_map_of_mem hp)
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and, frameLt_decode hx,
    decide_eq_true_eq, hl, hs, walk_iff, and_assoc, show decodeNat [] = 0 from rfl]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hs, hd, hc⟩
    exact ⟨(hd.subperm hs).perm_of_length_le h.ge, hd, hc⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp.length_eq, hp.subset, h⟩

/-- **HAMILTONIAN PATH IN GRID GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem gridGraphHamiltonianPath_mem_NP :
    gridGraphHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Grid) x with
  | none => simp [gridGraphHamiltonianPathDec, hx, verify]
  | some i =>
    simp only [gridGraphHamiltonianPathDec, hx, decide_eq_true_eq, path_iff, Polynomial.eval_X]
    constructor
    · rintro ⟨hn, s, hs, hd, hc⟩
      obtain ⟨xs, hxs, hm⟩ := Option.bind_eq_some_iff.mp hx
      have hperm : s.Perm (xs.map rawSite) := by rwa [sites_decode hm]
      obtain ⟨ws, rfl, hp⟩ := reorder hperm
      refine ⟨(ws.map delimit).flatten, ?_, (verify_iff hx ws).mpr ⟨hn, hs, hd, hc⟩⟩
      rw [blocks_decode_sound hxs]
      exact (hp.map delimit).flatten.length_eq.le
    · rintro ⟨w, _, hv⟩
      cases hw : undelimitBlocks w with
      | none => simp [verify, all2, hw] at hv
      | some ws =>
        rw [blocks_decode_sound hw] at hv
        obtain ⟨hn, hs⟩ := (verify_iff hx ws).mp hv
        exact ⟨hn, _, hs⟩

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath
