/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CographEdgeDeletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# COGRAPH EDGE DELETION belongs to NP

The certificate gives the deleted edges and caches their complement in the input list.
Both lists can be chosen as sublists, keeping the certificate linear even for binary vertex
counts. We check the partition on ordered pairs, so changing an edge's orientation cannot
hide it. The remaining list goes directly to the fixed induced-subgraph test: every vertex
of the four-vertex path has a neighbour, so searching just the listed endpoints suffices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

/-- Each listed pair represents exactly one edge, with no collisions under reversal. -/
private theorem count_edges {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K)) :
    (edgeGraph n E).edgeSet.ncard = E.length := by
  have hm {e} (h : e ∈ (E.toFinset : Set (ℕ × ℕ))) : e ∈ E := List.mem_toFinset.mp h
  rw [← List.toFinset_card_of_nodup hw.1, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e he => s((⟨e.1, (hw.2 e (hm he)).1⟩ : Fin n),
    (⟨e.2, (hw.2 e (hm he)).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro e he
    exact ⟨fun h => (hw.2 e (hm he)).2.2.1 (congrArg Fin.val h), Or.inl (hm he)⟩
  · intro e f he hf h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
    · have hs : (e.2, e.1) = f := Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
      exact ((hw.2 e (hm he)).2.2.2 (hs.symm ▸ hm hf)).elim
  · intro z hz
    induction z using Sym2.ind with
    | mk a b =>
      rw [mem_edgeSet, edgeGraph, fromRel_adj] at hz
      rcases hz.2 with h | h
      · exact ⟨(a.val, b.val), List.mem_toFinset.mpr h, rfl⟩
      · exact ⟨(b.val, a.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private def Split (E D R : Edges) : Prop :=
  D ⊆ E ∧ R ⊆ E ∧ ∀ e ∈ E, (e ∈ D ↔ e ∉ R)

private theorem sound_split {n K : ℕ} {E D R : Edges} (hw : WellFormed (n, E, K))
    (hr : WellFormed (n, R, n)) (hs : Split E D R) (hk : D.length ≤ K)
    (hp : ¬ (pathGraph 4).IsIndContained (edgeGraph n R)) :
    CographEdgeDeletionFeasible (n, E, K) := by
  have hle : edgeGraph n R ≤ edgeGraph n E := by
    intro a b h
    exact ⟨h.1, h.2.imp (@hs.2.1 _) (@hs.2.1 _)⟩
  refine ⟨edgeGraph n R, hle, ?_, hp⟩
  have sub : E ⊆ D ++ R := by
    intro e he
    rw [List.mem_append, hs.2.2 e he]
    exact (em _).symm
  have hl : E.length ≤ (D ++ R).length := hw.1.length_le_of_subset sub
  rw [List.length_append] at hl
  change ((edgeGraph n E).edgeSet \ (edgeGraph n R).edgeSet).ncard ≤ K
  have h := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
  rw [count_edges hw, count_edges hr] at h
  omega

/-- Filtering preserves the orientation chosen for each input edge. -/
private theorem complete_split {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : CographEdgeDeletionFeasible (n, E, K)) :
    ∃ D R : Edges, D.Sublist E ∧ R.Sublist E ∧ WellFormed (n, R, n) ∧ Split E D R ∧
      D.length ≤ K ∧ ¬ (pathGraph 4).IsIndContained (edgeGraph n R) := by
  classical
  obtain ⟨H, hle, hk, hp⟩ := hf
  let keep : ℕ × ℕ → Bool := fun e => decide (s(e.1, e.2) ∈ Sym2.map Fin.val '' H.edgeSet)
  let R := E.filter keep
  let D := E.filter (fun e => !keep e)
  have hr : R.Sublist E := List.filter_sublist
  have hd : D.Sublist E := List.filter_sublist
  have wr : WellFormed (n, R, n) := by
    refine ⟨hw.1.sublist hr, fun e he => ?_⟩
    obtain ⟨ha, hb, hn, hs⟩ := hw.2 e (hr.subset he)
    exact ⟨ha, hb, hn, fun h => hs (hr.subset h)⟩
  have eq : edgeGraph n R = H := by
    ext a b
    have test (u v : Fin n) : keep (u.val, v.val) = true ↔ H.Adj u v := by
      change decide (Sym2.map Fin.val s(u, v) ∈ Sym2.map Fin.val '' H.edgeSet) = true ↔ _
      simp only [decide_eq_true_eq, Set.mem_image, (Sym2.map.injective Fin.val_injective).eq_iff,
        exists_eq_right, mem_edgeSet]
    rw [edgeGraph, fromRel_adj]
    simp only [R, List.mem_filter, test]
    constructor
    · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      exact ⟨h.ne, (hle h).2.imp (fun he => ⟨he, h⟩) (fun he => ⟨he, h.symm⟩)⟩
  refine ⟨D, R, hd, hr, wr, ⟨hd.subset, hr.subset, fun e he => by simp [D, R, he]⟩, ?_,
    by rwa [eq]⟩
  have hc := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
  have hR : H.edgeSet.ncard = R.length := eq ▸ count_edges wr
  have hE : (Graph (n, E, K)).edgeSet.ncard = E.length := count_edges hw
  rw [hR, hE] at hc
  have hl : E.length = R.length + D.length := E.length_eq_length_filter_add keep
  change ((Graph (n, E, K)).edgeSet \ H.edgeSet).ncard ≤ K at hk
  omega

/-! ### Checking a partition of the edge list -/

private def samePair (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private def hasPair (L a : Bits) : Bool := anyF samePair a L

private theorem hasPair_iff {L a : Bits} {E : Edges} {e : ℕ × ℕ}
    (hL : bitDecode L = some E) (ha : bitDecode a = some e) : hasPair L a = true ↔ e ∈ E := by
  unfold hasPair
  rw [anyF_decode hL (Q := fun f => decide (e = f))]
  · simp
  · intro b f hb
    obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
    obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
    rw [Bool.eq_iff_iff]
    simp only [samePair, Bool.and_eq_true, decide_eq_true_eq,
      (Option.some.inj ha₁ : decodeNat (firstFrame a) = e.1),
      (Option.some.inj ha₂ : decodeNat (afterFrame a) = e.2),
      (Option.some.inj hb₁ : decodeNat (firstFrame b) = f.1),
      (Option.some.inj hb₂ : decodeNat (afterFrame b) = f.2), Prod.ext_iff]

private theorem subset_iff {L M : Bits} {E D : Edges}
    (hL : bitDecode L = some E) (hM : bitDecode M = some D) : allF hasPair L M = true ↔ D ⊆ E := by
  rw [allF_decode hM (Q := fun e => decide (e ∈ E))]
  · simp [List.subset_def]
  · intro a e ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hasPair_iff hL ha]

private def exclusive (w a : Bits) : Bool :=
  hasPair (firstFrame w) a == !hasPair (afterFrame w) a

private def partitionB (L w : Bits) : Bool :=
  allF hasPair L (firstFrame w) && (allF hasPair L (afterFrame w) && allF exclusive w L)

private theorem partitionB_iff {L w : Bits} {E D R : Edges}
    (hL : bitDecode L = some E) (hw : bitDecode w = some (D, R)) :
    partitionB L w = true ↔ Split E D R := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hw
  simp only [partitionB, Bool.and_eq_true, subset_iff hL hd, subset_iff hL hr, Split]
  rw [allF_decode hL (Q := fun e => decide (e ∈ D ↔ e ∉ R))]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro a e ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq, exclusive, beq_iff_eq, Bool.eq_iff_iff,
      hasPair_iff hd ha, Bool.not_eq_true', ← Bool.not_eq_true, hasPair_iff hr ha]

private theorem polyHasPair {L a : Bits → Bits} (hL : IsPolyTime L) (ha : IsPolyTime a) :
    IsPolyTime fun s => hasPair (L s) (a s) :=
  polyAnyF (P := samePair) (combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))) ha hL

private theorem polyPartition {L w : Bits → Bits} (hL : IsPolyTime L) (hw : IsPolyTime w) :
    IsPolyTime fun s => partitionB (L s) (w s) := by
  have h := polyHasPair polyFirstFrame polyAfterFrame
  have hx := combine (fun a b => a == !b)
    (polyHasPair (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyHasPair (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
  exact combine Bool.and (polyAllF (P := hasPair) h hL (hw.comp polyFirstFrame))
    (combine Bool.and (polyAllF (P := hasPair) h hL (hw.comp polyAfterFrame))
      (polyAllF (P := exclusive) hx hw hL))

/-! ### Simple graphs and the induced-path test -/

private def asColoring (N L : Bits) : Bits := delimit N ++ (delimit L ++ N)

private theorem decode_coloring {N L : Bits} {n : ℕ} {E : Edges}
    (hn : bitDecode N = some n) (he : bitDecode L = some E) :
    bitDecode (asColoring N L) = some (n, E, n) := by
  simp [asColoring, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hn, he]

/-- A vertex is its own color. The coloring verifier then enforces precisely simplicity
and the endpoint bounds. -/
private theorem simple_iff {N L : Bits} {n : ℕ} {E : Edges} (K : ℕ)
    (hn : bitDecode N = some n) (he : bitDecode L = some E) :
    gcCheck (asColoring N L) L = true ↔ WellFormed (n, E, K) := by
  rw [gcCheck, decode_coloring hn he, he]
  change ok n n E E = true ↔ _
  refine ⟨fun h => (sound h).1, fun hw => ?_⟩
  have recEq := recs_map E id
  rw [List.map_id] at recEq
  simp only [ok, recEq, allPairs_iff, List.pairwise_map, List.all_eq_true, List.forall_mem_map,
    single_iff, pairOk_iff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, id_eq]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, fun e h => ?_⟩, hw.1.imp_of_mem fun {e f} he h ne => ?_⟩
  · obtain ⟨a, b, c, -⟩ := hw.2 e h
    exact ⟨a, b, a, b, c, c⟩
  · refine ⟨fun h => ne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    rintro ⟨h₁, h₂⟩
    exact (hw.2 f h).2.2.2 (by rw [← h₁, ← h₂]; exact he)

private def verify (path : Bits → Bool) (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let L := firstFrame (afterFrame q.1)
  let R := afterFrame q.2
  (bitDecode (α := CographEdgeDeletionInstance) q.1).isSome &&
    (bitDecode (α := Edges × Edges) q.2).isSome &&
    gcCheck (asColoring N L) L && gcCheck (asColoring N R) R &&
    partitionB L q.2 && !frameLt (afterFrame (afterFrame q.1)) (firstFrame q.2) &&
    !path (asColoring N R)

private theorem verify_iff {path : Bits → Bool}
    (spec : ∀ x (i : GraphColoring.GraphColoringInstance), bitDecode x = some i →
      GraphColoring.WellFormed i → (path x = true ↔ (pathGraph 4).IsIndContained
        (GraphColoring.Graph i))) {x w : Bits} {n K : ℕ} {E D R : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (D, R)) :
    verify path (x, w) = true ↔ WellFormed (n, E, K) ∧ WellFormed (n, R, n) ∧ Split E D R ∧
      D.length ≤ K ∧ ¬ (pathGraph 4).IsIndContained (edgeGraph n R) := by
  obtain ⟨hn, hl⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hl
  obtain ⟨hd, hr⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    simple_iff K hn he, simple_iff n hn hr, partitionB_iff he hw, Bool.not_eq_true',
    ← Bool.not_eq_true, frameLt_decode hd, decide_eq_true_eq, not_lt, and_assoc,
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K)]
  refine and_congr_right fun _ => and_congr_right fun hR => ?_
  rw [spec _ _ (decode_coloring hn hr) hR]
  rfl

private theorem polyVerify {path : Bits → Bool} (ht : IsPolyTime path) :
    IsPolyTime (verify path) := by
  have hp : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have readBits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have n := x.comp polyFirstFrame
  have E := (x.comp polyAfterFrame).comp polyFirstFrame
  have R := w.comp polyAfterFrame
  have k := (x.comp polyAfterFrame).comp polyAfterFrame
  have G := polyPack n (polyPack E n)
  have H := polyPack n (polyPack R n)
  have decode := combine Bool.and
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat) _ x)
    (polyDecodable_prod hp hp _ w)
  have graphs := combine Bool.and (combine Bool.and decode
    ((StreamScan.polyPair G E).comp isPolyTime_gcCheck))
    ((StreamScan.polyPair H R).comp isPolyTime_gcCheck)
  have split := combine Bool.and graphs (polyPartition E w)
  have cost := polyNotB (polyFrameLt k (w.comp polyFirstFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and split cost) (polyNotB (H.comp ht))) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify, asColoring]

/-! ### Size of the certificate -/

private theorem encoded_bound {x : Bits} {n K : ℕ} {E D R : Edges}
    (hx : bitDecode x = some (n, E, K)) (hd : D.Sublist E) (hr : R.Sublist E) :
    (bitEncode (D, R)).length ≤ 24 * x.length + 1 := by
  have input : (bitEncode E).length ≤ 8 * x.length := by
    obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
    obtain ⟨l, k, rfl, he, -⟩ := decoded_pair_parts hb
    have proj := ListNatPair.projection_length_le he
    have aux (F : Edges) : (bitEncode F).length ≤
        2 * ((bitEncode (F.map Prod.fst)).length + (bitEncode (F.map Prod.snd)).length) := by
      induction F with
      | nil => simp; rfl
      | cons e F ih =>
        change (delimit (bitEncode e) ++ bitEncode F).length ≤
          2 * ((delimit (bitEncode e.1) ++ bitEncode (F.map Prod.fst)).length +
            (delimit (bitEncode e.2) ++ bitEncode (F.map Prod.snd)).length)
        simp only [show bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 from rfl,
          List.length_append, length_delimit]
        omega
    have := aux E
    simp only [List.length_append, length_delimit]
    omega
  have mono {F : Edges} (h : F.Sublist E) : (bitEncode F).length ≤ (bitEncode E).length := by
    rw [encoded_pairs_length, encoded_pairs_length]
    exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  change (delimit (bitEncode D) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  have := mono hd
  have := mono hr
  omega

/-- **COGRAPH EDGE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cographEdgeDeletion_mem_NP :
    cographEdgeDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨path, ht, spec⟩ := GraphColoring.exists_isPolyTime_isIndContained (pathGraph 4)
    (by decide)
  refine ⟨Polynomial.C 24 * Polynomial.X + 1, verify path, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := CographEdgeDeletionInstance) x with
  | none => simp [cographEdgeDeletionDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [cographEdgeDeletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, R, hd, hr, wr, hs, hk, hp⟩ := complete_split hw hf
      exact ⟨bitEncode (D, R), by simpa using encoded_bound hx hd hr,
        (verify_iff spec hx (bitDecode_bitEncode (D, R))).mpr ⟨hw, wr, hs, hk, hp⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Edges × Edges) w with
      | none => simp [verify, hw] at hv
      | some p =>
        obtain ⟨D, R⟩ := p
        obtain ⟨he, hr, hs, hk, hp⟩ := (verify_iff spec hx hw).mp hv
        exact ⟨he, sound_split he hr hs hk hp⟩

end MetaMathlibExt.Complexity.NPComplete.CographEdgeDeletion
