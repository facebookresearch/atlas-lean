/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Finset.Sort

/-!
# DEGREE CONSTRAINED SUBGRAPH belongs to NP

A certificate lists pairs `(v, N_v)` of a vertex `v` and a list `N_v` of vertices, read as the
neighbours of `v` in a spanning subgraph `H`. The check `check i C` asks that the instance is
well formed, that the certificate has one entry per vertex, with pairwise distinct vertices below
the number `n` of vertices, and that every entry `(v, N_v)` lists no vertex twice, joins `v` to
each `w ∈ N_v` by an edge of the instance, has `v ∈ N_w` in the entry of `w`, and has
`|N_v| ∈ D_v`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  spanning subgraph whose degrees are allowed, and a well-formed instance with such a subgraph
  passes the certificate of its neighbourhoods (`certificateOf`), which has at most
  `n (2 (n + 1) (2 n + 1) + 1)` bits (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, built from the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Lists without repetitions are tested with the
  public `nodupRaw` of `CSLibExt.Complexity.NPComplete.BanksWinnerMemNP` (on the first frames of
  the certificate's entries for its vertices), and edges are looked up with its public `arcRaw`.
  `checkRaw_eq` relates it to `check`, and `polyCheckRaw` shows that it is polynomial-time.
* `degreeConstrainedSubgraph_mem_NP`: DEGREE CONSTRAINED SUBGRAPH belongs to NP.

The verifier, the raw-check lemmas (`listsBackRaw_eq`, `entryOkRaw_eq`, `checkRaw_eq`),
`polyCheckRaw` and the proof of `degreeConstrainedSubgraph_mem_NP` follow the corresponding
definitions, lemmas and proof of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.NPComplete.BanksWinner
  (natEqRaw arcRaw arcRaw_eq polyArcRaw nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The entry `b` is that of `w` and lists `v`. -/
private def listsBack (v w : ℕ) (b : ℕ × List ℕ) : Bool :=
  decide (b.1 = w) && b.2.any fun u => decide (u = v)

/-- The neighbour `w` of `v`: an edge joins `v` and `w`, in either orientation, and the entry of
`w` lists `v`. -/
private def nbrOk (E : List (ℕ × ℕ)) (C : List (ℕ × List ℕ)) (v w : ℕ) : Bool :=
  (E.contains (v, w) || E.contains (w, v)) && C.any (listsBack v w)

/-- The entry `(v, N)`: `v` is a vertex, `N` lists no vertex twice, every `w ∈ N` is a neighbour
of `v`, and the length of `N` is an allowed degree of `v`. -/
private def entryOk (Ds : List (List ℕ)) (E : List (ℕ × ℕ)) (C : List (ℕ × List ℕ))
    (a : ℕ × List ℕ) : Bool :=
  decide (a.1 < Ds.length) && decide a.2.Nodup && a.2.all (nbrOk E C a.1) &&
    (Ds.getD a.1 []).any fun d => decide (a.2.length = d)

/-- The check of a certificate against a decoded instance. -/
private def check (i : DegreeConstrainedSubgraphInstance) (C : List (ℕ × List ℕ)) : Bool :=
  i.1.all (fun D => decide D.Nodup) && decide i.2.Nodup &&
    i.2.all (fun e =>
      decide (e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2)) &&
    decide (i.1.length = C.length) && decide (C.map Prod.fst).Nodup && C.all (entryOk i.1 i.2 C)

/-- The graph of a certificate on `n` vertices: distinct vertices `u` and `w` are adjacent when
an entry `(u, N)` has `w ∈ N`, or an entry `(w, N)` has `u ∈ N`. -/
private def certGraph (n : ℕ) (C : List (ℕ × List ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u w => ∃ a ∈ C, a.1 = u ∧ (w : ℕ) ∈ a.2

/-- **Soundness.** A passing certificate gives a well-formed instance with a spanning subgraph
whose degrees are allowed. -/
private theorem check_sound {i : DegreeConstrainedSubgraphInstance} {C : List (ℕ × List ℕ)}
    (h : check i C = true) : WellFormed i ∧ DegreeConstrainedSubgraphFeasible i := by
  classical
  obtain ⟨Ds, E⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hD, hE⟩, hedge⟩, hlen⟩, hfst⟩, hent⟩ := h
  simp only [entryOk, nbrOk, listsBack, List.contains_eq_mem, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hent
  have hwf : WellFormed (Ds, E) := ⟨hD, hE, hedge⟩
  refine ⟨hwf, ?_⟩
  -- A listed neighbour `w` of `v` is another vertex, and the entry of `w` lists `v`.
  have hnbr : ∀ a ∈ C, ∀ w ∈ a.2, a.1 ≠ w ∧ w < Ds.length ∧ ∃ b ∈ C, b.1 = w ∧ a.1 ∈ b.2 := by
    intro a ha w hw
    obtain ⟨hvw, b, hb, hbw, u, hu, hua⟩ := (hent a ha).1.2 w hw
    refine ⟨?_, ?_, b, hb, hbw, hua ▸ hu⟩
    · rcases hvw with he | he
      · exact (hedge _ he).2.2.1
      · exact fun h => (hedge _ he).2.2.1 h.symm
    · rcases hvw with he | he
      · exact (hedge _ he).2.1
      · exact (hedge _ he).1
  -- Distinct entries have distinct vertices, and every vertex has an entry.
  have huniq : ∀ a ∈ C, ∀ b ∈ C, a.1 = b.1 → a = b := fun a ha b hb h =>
    List.inj_on_of_nodup_map hfst ha hb h
  have hcover : ∀ v < Ds.length, ∃ a ∈ C, a.1 = v := by
    have hsub : (C.map Prod.fst).toFinset ⊆ Finset.range Ds.length := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact Finset.mem_range.mpr (hent a ha).1.1.1
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_range, List.toFinset_card_of_nodup hfst, List.length_map, hlen])
    intro v hv
    have hmem : v ∈ (C.map Prod.fst).toFinset := heq ▸ Finset.mem_range.mpr hv
    rw [List.mem_toFinset, List.mem_map] at hmem
    exact hmem
  -- In the graph of the certificate, `u` and `w` are adjacent when the entry of `u` lists `w`.
  have hadjC : ∀ u w : Fin Ds.length,
      (certGraph Ds.length C).Adj u w ↔ ∃ a ∈ C, a.1 = u ∧ (w : ℕ) ∈ a.2 := by
    intro u w
    rw [certGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | ⟨a, ha, haw, hu⟩⟩
      · exact h
      · obtain ⟨-, -, b, hb, hbw, hab⟩ := hnbr a ha u hu
        exact ⟨b, hb, hbw, haw ▸ hab⟩
    · rintro ⟨a, ha, hau, hw⟩
      exact ⟨fun h => (hnbr a ha w hw).1 (hau.trans (congrArg Fin.val h)),
        Or.inl ⟨a, ha, hau, hw⟩⟩
  refine ⟨certGraph Ds.length C, fun u w huw => ?_, fun v => ?_⟩
  · obtain ⟨a, ha, hau, hw⟩ := (hadjC u w).mp huw
    obtain ⟨hvw, -⟩ := (hent a ha).1.2 w hw
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (hnbr a ha w hw).1 (hau.trans (congrArg Fin.val h)), ?_⟩
    rw [← hau]
    exact hvw
  · obtain ⟨a, ha, hav⟩ := hcover v v.isLt
    obtain ⟨⟨⟨hlt, hnd⟩, -⟩, d, hd, hdl⟩ := hent a ha
    have hadj : ∀ w : Fin Ds.length, (certGraph Ds.length C).Adj v w ↔ (w : ℕ) ∈ a.2 := by
      intro w
      rw [hadjC]
      constructor
      · rintro ⟨b, hb, hbv, hw⟩
        rwa [huniq b hb a ha (hbv.trans hav.symm)] at hw
      · intro hw
        exact ⟨a, ha, hav, hw⟩
    have hmem : a.2.length ∈ (Ds, E).1[v] := by
      rw [hdl]
      rw [List.getD_eq_getElem _ _ hlt] at hd
      simpa [← hav] using hd
    convert hmem using 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun w _ => (w : ℕ)) (fun w hw => ?_)
      (fun w₁ _ w₂ _ h => Fin.ext h) (fun x hx => ?_)
    · rw [List.mem_toFinset, ← hadj]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    · rw [List.mem_toFinset] at hx
      refine ⟨⟨x, (hnbr a ha x hx).2.1⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, hadj]
      exact hx

open Classical in
/-- The certificate of a spanning subgraph `H`: each vertex with the increasing list of its
neighbours in `H`. -/
private noncomputable def certificateOf {n : ℕ} (H : SimpleGraph (Fin n)) :
    List (ℕ × List ℕ) :=
  (List.finRange n).map fun v : Fin n => ((v : ℕ), (H.neighborFinset v).sort.map Fin.val)

open Classical in
/-- **Completeness.** A well-formed instance with a spanning subgraph whose degrees are allowed
passes the certificate of the subgraph. -/
private theorem check_complete {i : DegreeConstrainedSubgraphInstance} (hw : WellFormed i)
    {H : SimpleGraph (Fin i.1.length)} (hH : H ≤ Graph i) (hdeg : ∀ v, H.degree v ∈ i.1[v]) :
    check i (certificateOf H) = true := by
  obtain ⟨Ds, E⟩ := i
  obtain ⟨hD, hE, hedge⟩ := hw
  have hG : ∀ u w : Fin Ds.length, H.Adj u w →
      ((u : ℕ), (w : ℕ)) ∈ E ∨ ((w : ℕ), (u : ℕ)) ∈ E := by
    intro u w h
    have := hH h
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at this
    exact this.2
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hD, hE⟩, hedge⟩, ?_⟩, ?_⟩, fun a ha => ?_⟩
  · simp [certificateOf]
  · simp only [certificateOf, List.map_map]
    exact (List.nodup_finRange _).map Fin.val_injective
  · simp only [certificateOf, List.mem_map] at ha
    obtain ⟨v, -, rfl⟩ := ha
    simp only [entryOk, nbrOk, listsBack, List.contains_eq_mem, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨v.isLt, (Finset.sort_nodup _ _).map Fin.val_injective⟩, fun w hw => ?_⟩,
      _, ?_, rfl⟩
    · rw [List.mem_map] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      rw [Finset.mem_sort, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨hG v w hw, ((w : ℕ), (H.neighborFinset w).sort.map Fin.val), ?_, rfl, ?_⟩
      · simp only [certificateOf, List.mem_map]
        exact ⟨w, List.mem_finRange w, rfl⟩
      · exact ⟨(v : ℕ), List.mem_map.mpr ⟨v, (Finset.mem_sort _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mpr hw.symm), rfl⟩, rfl⟩
    · rw [List.length_map, Finset.length_sort, SimpleGraph.card_neighborFinset_eq_degree,
        List.getD_eq_getElem _ _ v.isLt]
      exact hdeg v

/-- **The certificate is short.** The certificate of a spanning subgraph on `n` vertices has at
most `n (2 (n + 1) (2 n + 1) + 1)` bits. -/
private theorem length_certificateOf_le {n : ℕ} (H : SimpleGraph (Fin n)) :
    (bitEncode (certificateOf H)).length ≤ n * (2 * ((n + 1) * (2 * n + 1)) + 1) := by
  classical
  have h := MinimumEquivalentDigraph.length_encode_list_le (certificateOf H)
    ((n + 1) * (2 * n + 1)) fun a ha => by
    simp only [certificateOf, List.mem_map] at ha
    obtain ⟨v, -, rfl⟩ := ha
    have hs : (v : ℕ).size ≤ n := Nat.size_le.mpr (v.isLt.trans Nat.lt_two_pow_self)
    have hl := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
      ((H.neighborFinset v).sort.map Fin.val) n
      (by
        rw [List.length_map, Finset.length_sort]
        exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le)
      (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨w, -, rfl⟩ := hx
        exact w.isLt)
    change (delimit (bitEncode (v : ℕ)) ++ bitEncode _).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  simpa [certificateOf] using h

/-! ### The check on raw bit strings -/

/-- The entry `b` is that of `w` and lists `v`, read on `delimit v ++ w`. -/
private def listsBackRaw (c b : List Bool) : Bool :=
  natEqRaw (afterFrame c) (firstFrame b) && anyF natEqRaw (firstFrame c) (afterFrame b)

/-- An entry `a`, read on `delimit Ds ++ (delimit E ++ C)`: its vertex is below the number of
allowed sets, its list has no repetitions, each listed `w` is joined to the vertex by an edge in
either orientation and lists the vertex in its own entry, and the length of the list is an allowed
degree of the vertex. -/
private def entryOkRaw (c a : List Bool) : Bool :=
  frameLt (firstFrame a) (firstFrame c) && nodupRaw true (afterFrame a) &&
    allF (fun d w => (arcRaw (firstFrame (afterFrame d)) (firstFrame d) w ||
        arcRaw (firstFrame (afterFrame d)) w (firstFrame d)) &&
        anyF listsBackRaw (delimit (firstFrame d) ++ w) (afterFrame (afterFrame d)))
      (delimit (firstFrame a) ++ afterFrame c) (afterFrame a) &&
    anyF (fun N k => frameCountEq k N) (afterFrame a) (frameAt (firstFrame a) (firstFrame c))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun _ D => nodupRaw true D) [] (firstFrame x) && nodupRaw false (afterFrame x) &&
    allF (fun c e => frameLt (firstFrame e) (firstFrame c) &&
        frameLt (afterFrame e) (firstFrame c) && !natEqRaw (firstFrame e) (afterFrame e) &&
        !arcRaw (afterFrame c) (afterFrame e) (firstFrame e))
      (delimit (firstFrame x) ++ afterFrame x) (afterFrame x) &&
    all2 (fun _ _ _ => true) [] (firstFrame x) w &&
    nodupRaw true (frameMap (cutStep true false) (fun _ => []) (some false) w) &&
    allF entryOkRaw (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ w)) w

/-! ### The raw check reads the decoded instance -/

private theorem listsBackRaw_eq (v w : List Bool) {br : List Bool} {b : ℕ × List ℕ}
    (hb : bitDecode br = some b) :
    listsBackRaw (delimit v ++ w) br = listsBack (decodeNat v) (decodeNat w) b := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨h1, h2⟩ := decode_pair_fields hb
  simp only [listsBackRaw, listsBack, natEqRaw, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj h1]
  rw [anyF_decode (Q := fun u => decide (u = decodeNat v)) h2]
  intro u n hu
  simp only [natEqRaw, Option.some.inj hu]

private theorem entryOkRaw_eq (Dr Er Cr : List Bool) {ar : List Bool} {Ds : List (List ℕ)}
    {E : List (ℕ × ℕ)} {C : List (ℕ × List ℕ)} {a : ℕ × List ℕ} (hDs : bitDecode Dr = some Ds)
    (hE : bitDecode Er = some E) (hC : bitDecode Cr = some C) (ha : bitDecode ar = some a) :
    entryOkRaw (delimit Dr ++ (delimit Er ++ Cr)) ar = entryOk Ds E C a := by
  obtain ⟨v, N⟩ := a
  obtain ⟨hv, hN⟩ := decode_pair_fields ha
  have ev := Option.some.inj hv
  subst ev
  simp only [entryOkRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hDs,
    nodupRaw_nat hN]
  rw [allF_decode (Q := nbrOk E C (decodeNat (firstFrame ar))) hN]
  · by_cases hlt : decodeNat (firstFrame ar) < Ds.length
    · rw [anyF_decode (Q := fun d => decide (N.length = d)) (frameAt_decode hDs hlt),
        List.getD_eq_getElem _ _ hlt]
      intro d n hd
      simp only [frameCountEq_decode hN, Option.some.inj hd]
    · simp [hlt]
  · intro w n hw
    simp only [nbrOk, firstFrame_delimit, afterFrame_delimit, arcRaw_eq hE, Option.some.inj hw]
    rw [anyF_decode (Q := listsBack (decodeNat (firstFrame ar)) n) hC]
    intro br b hb
    rw [listsBackRaw_eq _ _ hb, Option.some.inj hw]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DegreeConstrainedSubgraphInstance}
    {C : List (ℕ × List ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨Ds, E⟩ := i
  obtain ⟨hDs, hE⟩ := decode_pair_fields hx
  -- The first frames of the entries of the certificate decode as the list of its vertices.
  have hfst : bitDecode (α := List ℕ)
      (frameMap (cutStep true false) (fun _ => []) (some false) w) = some (C.map Prod.fst) := by
    obtain ⟨ps, rfl, hf⟩ := MinimumEquivalentDigraph.list_frames hw
    rw [frameMap_frames, Cslib.Complexity.PolynomialEncoding.decode_list_nat]
    have hm : (ps.map fun p => delimit (scan (cutStep true false) (fun _ => []) (some false) p)) =
        (ps.map firstFrame).map delimit := by
      simp only [← firstFrame_eq, List.map_map, Function.comp_def]
    rw [hm, undelimitBlocks_flatten_delimit, Option.map_some]
    congr 1
    clear hm hw
    induction hf with
    | nil => rfl
    | @cons p a ps C hpa _ ih =>
      obtain ⟨v, N⟩ := a
      simp only [List.map_cons, ih, Option.some.inj (decode_pair_fields hpa).1]
  simp only [checkRaw, check]
  rw [allF_decode hDs fun D ns hD => nodupRaw_nat hD, nodupRaw_pair hE,
    allF_decode (Q := fun e =>
      decide (e.1 < Ds.length ∧ e.2 < Ds.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) hE,
    all2_decode hDs hw fun _ _ _ _ _ _ => rfl, nodupRaw_nat hfst,
    allF_decode hw fun ar a ha => entryOkRaw_eq _ _ _ hDs hE hw ha,
    show ((Ds.zip C).all fun _ => true) = true from List.all_eq_true.mpr fun _ _ => rfl,
    Bool.and_true]
  intro er e he
  obtain ⟨e1, e2⟩ := e
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode hDs, natEqRaw, arcRaw_eq hE,
    Option.some.inj h1, Option.some.inj h2]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.contains_eq_mem, ne_eq, eq_comm (a := e2)]
  tauto

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hBack : IsPolyTime fun s => listsBackRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
      (polyAnyF (polyNatEq hA hF) (hF.comp hF) (hA.comp hA))
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) := by
    refine combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt (hA.comp hF) (hF.comp hF)) (polyNodupRaw true (hA.comp hA)))
      (polyAllF ?_ (polyPack (hA.comp hF) (hF.comp hA)) (hA.comp hA)))
      (polyAnyF (P := fun N k => frameCountEq k N) (polyFrameCountEq hA hF) (hA.comp hA)
        (polyFrameAt (hA.comp hF) (hF.comp hF)))
    exact combine Bool.and
      (combine Bool.or (polyArcRaw ((hF.comp hA).comp hF) (hF.comp hF) hA)
        (polyArcRaw ((hF.comp hA).comp hF) hA (hF.comp hF)))
      (polyAnyF hBack (polyPack (hF.comp hF) hA) ((hF.comp hA).comp hA))
  have hDs := hX.comp hF
  have hE := hX.comp hA
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF (P := fun _ D => nodupRaw true D) (polyNodupRaw true hA)
      (Cslib.Complexity.isPolyTime_const []) hDs) (polyNodupRaw false hE))
    (polyAllF ?_ (polyPack hDs hE) hE))
    (polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true)
      (Cslib.Complexity.isPolyTime_const []) hDs hW))
    (polyNodupRaw true (hW.comp (polyFrameMap (cutStep true false) (fun _ => []) (some false)))))
    (polyAllF hEntry (polyPack hDs (polyPack hE hW)) hW)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (hA.comp hF) (hF.comp hF)) (polyFrameLt (hA.comp hA) (hF.comp hF)))
    (polyNotB (polyNatEq (hA.comp hA) (hA.comp hF))))
    (polyNotB (polyArcRaw (hF.comp hA) (hA.comp hA) (hA.comp hF)))

/-- **DEGREE CONSTRAINED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem degreeConstrainedSubgraph_mem_NP :
    degreeConstrainedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  -- The verifier: the instance and the certificate decode, and the raw check passes.
  let R : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := DegreeConstrainedSubgraphInstance) q.1).isSome &&
      (bitDecode (α := List (ℕ × List ℕ)) q.2).isSome && checkRaw q.1 q.2
  have hR : IsPolyTime R := by
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hW := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _ hX)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat)) _ hW)) (polyCheckRaw hX hW)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, R]
  refine ⟨Polynomial.X * (2 * ((Polynomial.X + 1) * (2 * Polynomial.X + 1)) + 1), R, hR,
    fun x => ?_⟩
  cases hx : bitDecode (α := DegreeConstrainedSubgraphInstance) x with
  | none => simp [degreeConstrainedSubgraphDec, hx, R]
  | some i =>
    simp only [degreeConstrainedSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, H, hH, hdeg⟩
      refine ⟨bitEncode (certificateOf H), ?_, ?_⟩
      · obtain ⟨Ds, E⟩ := i
        have hn := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
        have h := length_certificateOf_le H
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_ofNat]
        refine h.trans ?_
        gcongr
      · simp only [R, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hH hdeg
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List (ℕ × List ℕ)) w with
      | none => simp [R, hw] at hv
      | some C =>
        simp only [R, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph
