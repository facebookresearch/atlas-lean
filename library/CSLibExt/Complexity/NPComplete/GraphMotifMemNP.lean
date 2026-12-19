/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMotifDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Finset.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# GRAPH MOTIF belongs to NP

List the selected vertices in the order of the motif, so that even repeated colors can be
checked in lockstep. A second list gives a rank for each vertex (defaulting to zero for
missing entries). Some selected root must be reachable from each selected vertex by steps
to selected neighbors of strictly lower rank. The verifier checks for a first step from
each non-root vertex; distances in the induced graph supply the ranks. For a graph with
`n` vertices both lists can have length at most `n` and entries below `n`. The input
includes `n` colors, so the certificate needs at most `7 (|x| + 1)²` bits.

The GRAPH COLORING verifier checks the input edges with their endpoints as colors. The
verifier accepts noncanonical numbers in the instance, but requires canonical vertex numbers
in the certificate. This lets it check distinctness by counting equal frames.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotif

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyLengthLe polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The certificate on decoded data -/

private def Valid (i : GraphMotifInstance) (vs ds : List ℕ) : Prop :=
  (∀ v ∈ vs, v < i.1) ∧ vs.Nodup ∧ (vs.map fun v => i.2.2.1.getD v 0) = i.2.2.2 ∧
    ∃ r ∈ vs, ∀ v ∈ vs, v = r ∨ ∃ u ∈ vs, ds.getD u 0 < ds.getD v 0 ∧
      ((v, u) ∈ i.2.1 ∨ (u, v) ∈ i.2.1)

private theorem sound {i : GraphMotifInstance} {vs ds : List ℕ} (h : Valid i vs ds) :
    GraphMotifFeasible i := by
  obtain ⟨hb, hn, hc, r, hr, step⟩ := h
  let T : Finset ℕ := ⟨vs, Multiset.coe_nodup.mpr hn⟩
  have ht : ∀ v ∈ T, v < i.1 := hb
  let S := T.attachFin ht
  let G := (Graph i).induce (S : Set (Fin i.1))
  let root : S := ⟨⟨r, hb r hr⟩, (Finset.mem_attachFin ht).mpr hr⟩
  have reach (v : S) : G.Reachable v root := by
    induction hd : ds.getD v.val.val 0 using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      rcases step v.val.val ((Finset.mem_attachFin ht).mp v.property) with he | ⟨u, hu, hl, hu'⟩
      · have : v = root := Subtype.ext (Fin.ext he)
        rw [this]
      · let w : S := ⟨⟨u, hb u hu⟩, (Finset.mem_attachFin ht).mpr hu⟩
        have ha : G.Adj v w := by
          refine ⟨?_, hu'⟩
          intro hvw
          have : v.val.val = u := congrArg Fin.val hvw
          rw [this] at hl
          exact lt_irrefl _ hl
        exact ha.reachable.trans (ih _ (hl.trans_eq hd) w rfl)
  refine ⟨S, (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (reach u).trans (reach v).symm, ⟨root⟩⟩, ?_⟩
  let f := fun v => i.2.2.1.getD v 0
  change S.val.map (f ∘ Fin.valEmbedding) = _
  rw [← Multiset.map_map, ← Finset.map_val, Finset.map_valEmbedding_attachFin]
  exact congrArg (fun l : List ℕ => (l : Multiset ℕ)) hc

private theorem complete {i : GraphMotifInstance} (h : GraphMotifFeasible i) :
    ∃ vs ds : List ℕ, Valid i vs ds ∧ vs.length ≤ i.1 ∧ ds.length ≤ i.1 ∧
      ∀ d ∈ ds, d < i.1 := by
  classical
  obtain ⟨S, hG, hm⟩ := h
  let G := (Graph i).induce (S : Set (Fin i.1))
  obtain ⟨r⟩ := hG.nonempty
  let T := S.map Fin.valEmbedding
  let f := fun v => i.2.2.1.getD v 0
  have hp : i.2.2.2.Perm (T.toList.map f) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.map_coe, Finset.coe_toList, Finset.map_val, Multiset.map_map]
    exact hm.symm
  -- Lift the permutation of colors, without assuming the coloring is injective.
  have hl : Relation.Comp (fun a b => a = List.map f b) List.Perm i.2.2.2 T.toList := by
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨vs, hvs, hperm⟩ := hl
  have mem (v : ℕ) : v ∈ vs ↔ ∃ u : S, u.val.val = v := by
    rw [hperm.mem_iff, Finset.mem_toList, Finset.mem_map]
    simp [Subtype.exists]
  let rank (v : Fin i.1) := if hv : v ∈ S then G.dist r ⟨v, hv⟩ else 0
  let ds := List.ofFn rank
  have get (v : S) : ds.getD v.val.val 0 = G.dist r v := by
    rw [List.getD_eq_getElem _ _ (by simp [ds]), List.getElem_ofFn]
    simp [rank, v.property]
  refine ⟨vs, ds, ⟨?_, hperm.nodup_iff.mpr T.nodup_toList, hvs.symm,
    r.val.val, (mem _).mpr ⟨r, rfl⟩, ?_⟩, ?_, by simp [ds], ?_⟩
  · intro v hv
    obtain ⟨u, rfl⟩ := (mem v).mp hv
    exact u.val.isLt
  · intro a ha
    obtain ⟨v, rfl⟩ := (mem a).mp ha
    by_cases hv : v = r
    · left; rw [hv]
    obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent (G := G) hG hv
    exact Or.inr ⟨u.val.val, (mem _).mpr ⟨u, rfl⟩, by rw [get, get]; omega,
      (SimpleGraph.induce_adj.mp hu).2⟩
  · rw [hperm.length_eq, Finset.length_toList, Finset.card_map]
    simpa using Finset.card_le_univ S
  · intro d hd
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
    have hcard : Fintype.card S ≤ i.1 := by simpa using Finset.card_le_univ S
    unfold rank
    split
    · rename_i hv
      obtain ⟨p, hpath, hp⟩ := (hG.preconnected r ⟨v, hv⟩).exists_path_of_dist
      exact lt_of_eq_of_lt hp.symm (lt_of_lt_of_le hpath.length_lt hcard)
    · exact Nat.zero_lt_of_lt v.isLt

/-! ### Checks on raw frames -/

private abbrev Bits := List Bool

-- Test for the ordered pair encoded as `c` among the edges.
private def sameEdge (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))

-- Context: vertex, ranks, edges. Either orientation of the edge is allowed.
private def lower (c u : Bits) : Bool :=
  let v := firstFrame c
  let D := firstFrame (afterFrame c)
  let E := afterFrame (afterFrame c)
  decide (decodeNat (frameAt u D) < decodeNat (frameAt v D)) &&
    (anyF sameEdge (delimit v ++ u) E || anyF sameEdge (delimit u ++ v) E)

-- Context: root, selected vertices, ranks, edges.
private def step (c v : Bits) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame c)) ||
    anyF lower (delimit v ++ afterFrame (afterFrame c)) (firstFrame (afterFrame c))

private def rootOK (c r : Bits) : Bool := allF step (delimit r ++ c) (firstFrame c)

private def matchColor (C v m : Bits) : Bool := decide (decodeNat (frameAt v C) = decodeNat m)

private def edgeOK (N E : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E

-- Normalization adds a bit precisely for noncanonical numbers. Only the list of selected
-- vertices in the witness needs unique representations, not the given graph or motif.
private def vertexOK (N v : Bits) : Bool :=
  decide ((normalizeNat v).length ≤ v.length) && decide (decodeNat v < decodeNat N)

private def verticesOK (N V : Bits) : Bool :=
  allF vertexOK N V && FrameCount.countCheck false V [true, true]

private def check (N E C M V D : Bits) : Bool :=
  edgeOK N E && frameCountEq N C && verticesOK N V && all2 matchColor C V M &&
    anyF rootOK (delimit V ++ (delimit D ++ E)) V

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := GraphMotifInstance) x).isSome &&
    (bitDecode (α := List ℕ × List ℕ) w).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (afterFrame w)

/-! ### Reading the checks on decoded instances -/

private theorem lookup {X : Bits} {xs : List ℕ} (h : bitDecode X = some xs) (v : Bits) :
    decodeNat (frameAt v X) = xs.getD (decodeNat v) 0 := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

private theorem someFrame {α : Type} [BitstringEncoding α] {X c : Bits} {xs : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (h : bitDecode X = some xs)
    (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c X = true ↔ ∃ a ∈ xs, Q a := by
  classical
  rw [anyF_decode (P := P) (c := c) (Q := fun a => decide (Q a)) h
    (fun b a hb => Bool.eq_iff_iff.mpr ((hp b a hb).trans decide_eq_true_iff.symm))]
  simp [List.any_eq_true]

private theorem everyFrame {X c : Bits} {xs : List ℕ} {P : Bits → Bits → Bool} {Q : ℕ → Prop}
    (h : bitDecode X = some xs) (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c X = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode (P := P) (c := c) (Q := fun a => decide (Q a)) h
    (fun b a hb => Bool.eq_iff_iff.mpr ((hp b a hb).trans decide_eq_true_iff.symm))]
  simp [List.all_eq_true]

private theorem sameEdge_iff {E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (v u : Bits) : anyF sameEdge (delimit v ++ u) E = true ↔ (decodeNat v, decodeNat u) ∈ es := by
  have h := someFrame (P := sameEdge) (c := delimit v ++ u)
    (Q := fun e => e = (decodeNat v, decodeNat u)) he (by
      rintro b ⟨a, d⟩ hb
      obtain ⟨ha, hd⟩ := decode_pair_fields hb
      simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
        Option.some.inj hd, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq])
  simpa using h

private theorem connected_iff {E V D : Bits} {es : List (ℕ × ℕ)} {vs ds : List ℕ}
    (he : bitDecode E = some es) (hv : bitDecode V = some vs) (hd : bitDecode D = some ds) :
    anyF rootOK (delimit V ++ (delimit D ++ E)) V = true ↔
      ∃ r ∈ vs, ∀ v ∈ vs, v = r ∨ ∃ u ∈ vs, ds.getD u 0 < ds.getD v 0 ∧
        ((v, u) ∈ es ∨ (u, v) ∈ es) := by
  refine someFrame hv fun R r hr => ?_
  rw [rootOK, firstFrame_delimit]
  refine everyFrame hv fun b v h => ?_
  simp only [step, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq,
    Option.some.inj hr, Option.some.inj h]
  refine or_congr Iff.rfl (someFrame hv fun a u ha => ?_)
  simp only [lower, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, sameEdge_iff he, lookup hd, Option.some.inj ha, Option.some.inj h]

private theorem colors_iff {C V M : Bits} {cs vs ms : List ℕ} (hc : bitDecode C = some cs)
    (hv : bitDecode V = some vs) (hm : bitDecode M = some ms) :
    all2 matchColor C V M = true ↔ (vs.map fun v => cs.getD v 0) = ms := by
  rw [all2_decode (P := matchColor) (c := C) (Q := fun v m => decide (cs.getD v 0 = m)) hv hm
    (by
      intro a b v m ha hb
      simp only [matchColor, lookup hc, Option.some.inj ha, Option.some.inj hb])]
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

-- The identity coloring gives a deterministic well-formedness check with no extra witness.
open GraphColoring.Verification in
private theorem edgeOK_iff {N E : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) :
    edgeOK N E = true ↔ GraphColoring.WellFormed (n, es, n) := by
  have h : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ N)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [edgeOK, gcCheck, h, he]
  refine ⟨fun hok => (GraphColoring.Verification.sound hok).1, fun hw => ?_⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e he' => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hw.2 e he'
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine List.Pairwise.imp_of_mem ?_ hw.1
    intro e f he' hf hne
    apply (pairOk_iff _ _).mpr
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hw.2 e he').2.2.2 ?_,
      id, id, id, id⟩
    exact (show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hf

private theorem vertices_iff {N V : Bits} {n : ℕ} {vs : List ℕ}
    (hn : bitDecode N = some n) (hv : bitDecode V = some vs) :
    verticesOK N V = true ↔ undelimitBlocks V = some (vs.map encodeNat) ∧
      (∀ v ∈ vs, v < n) ∧ vs.Nodup := by
  rw [decode_list_nat] at hv
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hv
  have canon (b : Bits) : (normalizeNat b).length ≤ b.length ↔ encodeNat (decodeNat b) = b := by
    rw [← normalizeNat_eq_encode_decode, normalizeNat]
    split <;> simp
  have unique : (∀ b ∈ bs, ¬ 2 ≤ bs.count b) ↔ bs.Nodup := by
    rw [List.nodup_iff_count_eq_one]
    refine forall_congr' fun b => forall_congr' fun h => ?_
    have := List.count_pos_iff.mpr h
    omega
  simp only [verticesOK, allF, FrameCount.countCheck, hb, Bool.and_eq_true,
    List.all_eq_true, vertexOK, decide_eq_true_eq, canon, Option.some.inj hn, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, unique, Option.some.injEq,
    List.forall_mem_map, List.map_map]
  constructor
  · rintro ⟨hall, hnd⟩
    have hmap : bs.map (encodeNat ∘ decodeNat) = bs := by
      simpa only [List.map_id] using
        (List.map_congr_left (f := encodeNat ∘ decodeNat) (g := id) (l := bs)
          (fun b h => (hall b h).1))
    refine ⟨hmap.symm, fun b h => (hall b h).2, ?_⟩
    apply List.Nodup.of_map encodeNat
    rwa [List.map_map, hmap]
  · rintro ⟨hmap, hrange, hnd⟩
    have heq : bs.map (encodeNat ∘ decodeNat) = bs.map id := by rw [List.map_id, ← hmap]
    exact ⟨fun b h => ⟨List.map_inj_left.mp heq b h, hrange b h⟩,
      List.Nodup.of_map decodeNat hnd⟩

private theorem check_iff {x w : Bits} {i : GraphMotifInstance} {vs ds : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (vs, ds)) :
    verify (x, w) = true ↔ WellFormed i ∧
      undelimitBlocks (firstFrame w) = some (vs.map encodeNat) ∧ Valid i vs ds := by
  obtain ⟨n, es, cs, ms⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hrest'⟩ := decode_pair_fields hrest
  obtain ⟨hc, hm⟩ := decode_pair_fields hrest'
  obtain ⟨hv, hd⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    edgeOK_iff hn he, frameCountEq_decode hc, Option.some.inj hn, decide_eq_true_eq,
    vertices_iff hn hv, colors_iff hc hv hm, connected_iff he hv hd, WellFormed,
    GraphColoring.WellFormed, Valid, and_assoc]

/-! ### Polynomial time and witness size -/

private theorem polyRootOK : IsPolyTime fun s => rootOK (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hEdge : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A))
  have hLower : IsPolyTime fun s => lower (firstFrame s) (afterFrame s) := by
    have v := F.comp F
    have D := (F.comp A).comp F
    have E := (F.comp A).comp A
    exact combine Bool.and (polyNatLt (polyFrameAt A D) (polyFrameAt v D))
      (combine Bool.or (polyAnyF hEdge (polyPack v A) E) (polyAnyF hEdge (polyPack A v) E))
  have hStep : IsPolyTime fun s => step (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq A (F.comp F))
      (polyAnyF hLower (polyPack A ((F.comp A).comp A)) ((F.comp A).comp F))
  exact polyAllF hStep (polyPack A F) (F.comp F)

private theorem polyCheck {N E C M V D : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hc : IsPolyTime C) (hm : IsPolyTime M) (hv : IsPolyTime V) (hd : IsPolyTime D) :
    IsPolyTime fun s => check (N s) (E s) (C s) (M s) (V s) (D s) := by
  have hEdge : IsPolyTime fun s => edgeOK (N s) (E s) :=
    (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have hMatch : IsPolyTime fun s => matchColor (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)
  have hGraph := combine Bool.and hEdge (polyFrameCountEq hn hc)
  have hVertex : IsPolyTime fun s => vertexOK (firstFrame s) (afterFrame s) := by
    have hNorm := polyAfterFrame.comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
    exact combine Bool.and ((StreamScan.polyPair polyAfterFrame hNorm).comp polyLengthLe)
      (polyNatLt polyAfterFrame polyFirstFrame)
  have hVertices : IsPolyTime fun s => verticesOK (N s) (V s) :=
    combine Bool.and (polyAllF hVertex hn hv)
      ((StreamScan.polyPair hv (polyConst [true, true])).comp
        (FrameCount.isPolyTime_countCheck false))
  have hList := combine Bool.and hGraph hVertices
  exact combine Bool.and (combine Bool.and hList (polyAll2 hMatch hc hv hm))
    (polyAnyF polyRootOK (polyPack hv (polyPack hd he)) hv)

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := F.comp unpack
  have W := A.comp unpack
  have nums := polyDecodable_list polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cert := polyDecodable_prod nums nums
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges cert)
  have h := combine Bool.and (combine Bool.and (inst _ X) (cert _ W))
    (polyCheck (X.comp F) ((X.comp A).comp F) (((X.comp A).comp A).comp F)
      (((X.comp A).comp A).comp A) (W.comp F) (W.comp A))
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **GRAPH MOTIF belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem graphMotif_mem_NP :
    graphMotifDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphMotifInstance) x with
  | none => simp [graphMotifDec, verify, hx]
  | some i =>
    simp only [graphMotifDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨vs, ds, hv, lv, ld, hd⟩ := complete hf
      have hcanon : undelimitBlocks (firstFrame (bitEncode (vs, ds))) =
          some (vs.map encodeNat) := by
        change undelimitBlocks (firstFrame (delimit (bitEncode vs) ++ bitEncode ds)) = _
        rw [firstFrame_delimit]
        exact undelimitBlocks_flatten_delimit _
      refine ⟨bitEncode (vs, ds), ?_, (check_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hw, hcanon, hv⟩⟩
      have hn : i.1 ≤ x.length := by
        have hc := decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
        rw [← hw.2]
        exact hc.trans ((length_afterFrame_le _).trans (length_afterFrame_le _))
      have bv := bounded_nat_list_encode_length_le vs i.1 lv hv.1
      have bd := bounded_nat_list_encode_length_le ds i.1 ld hd
      change (delimit (bitEncode vs) ++ bitEncode ds).length ≤ _
      simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · rintro ⟨w, -, h⟩
      have h' := h
      simp only [verify, Bool.and_eq_true] at h'
      obtain ⟨⟨vs, ds⟩, hw⟩ := Option.isSome_iff_exists.mp h'.1.2
      obtain ⟨hf, -, hv⟩ := (check_iff hx hw).mp h
      exact ⟨hf, sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.GraphMotif
