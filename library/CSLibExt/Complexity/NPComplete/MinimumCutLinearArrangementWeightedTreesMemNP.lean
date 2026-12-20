/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.List.Perm.Subperm
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP

The verifier checks the unweighted projection by asking for a spanning tree with at least zero
leaves and requiring exactly `n - 1` edges. This also bounds `n` by one plus the input length.
The certificate gives a permutation and a table of positions. A row for each `j < n` checks the
inverse lookup at vertex `j` and the cut after position `j` (the last cut is empty). Each row
lists one summand per edge, zero for a non-crossing edge. The SUBSET-SUM verifier adds them in
binary with every mask bit set, and we compare the result with `K`.

In `check`, `N`, `X`, `K` are the three raw input fields; the certificate fields are the
unweighted list `E`, a spanning-tree witness `A`, the permutation `P`, the position table `I`
and the rows `R`. Only the witness rows must use canonical SUBSET-SUM encodings. On the input
side we compare decoded numbers, so noncanonical encodings are handled too. We read `I` as a
total function with a default value: what matters is that `P[I[v]] = v` for every vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edge := (ℕ × ℕ) × ℕ

/-! ### Certifying the tree -/

private theorem edgeCount {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, 0)) :
    Nat.card (edgeGraph n es).edgeSet = es.length := by
  classical
  obtain ⟨_, hnd, h⟩ := hw
  let f : {e // e ∈ es} → (edgeGraph n es).edgeSet := fun ⟨e, he⟩ =>
    ⟨s((⟨e.1, (h e he).1⟩ : Fin n), (⟨e.2, (h e he).2.1⟩ : Fin n)), by
      rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun eq => (h e he).2.2.1 (congrArg Fin.val eq), Or.inl he⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
      have he := congrArg Subtype.val heq
      simp only [f, Sym2.eq_iff, Fin.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact ((h _ hab).2.2.2 hcd).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, edgeGraph, SimpleGraph.fromRel_adj] at he
        rcases he.2 with huv | hvu
        · exact ⟨⟨_, huv⟩, Subtype.ext rfl⟩
        · exact ⟨⟨_, hvu⟩, Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have hs : {e | e ∈ es} = (es.toFinset : Set (ℕ × ℕ)) := by ext; simp
  change Nat.card ↥{e | e ∈ es} = _
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

private def treeInput (N E : Bits) := delimit N ++ delimit E

private theorem tree_iff {N E : Bits} {es : List (ℕ × ℕ)} (he : bitDecode E = some es) :
    let n := decodeNat N
    MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (treeInput N E) = true ∧
      frameCountEq N (delimit [false] ++ E) = true ↔
    (es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) ∧
      (edgeGraph n es).IsTree := by
  classical
  intro n
  have hd : bitDecode (treeInput N E) = some (n, es, (0 : ℕ)) := by
    have ht : bitDecode (delimit E) = some (es, (0 : ℕ)) := by
      rw [← List.append_nil (delimit E)]
      simp only [ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
        Option.bind_some, he]
      rfl
    rw [ManipulationInstance.bitDecode_prod_eq, treeInput, undelimit_delimit]
    simp only [Option.bind_some, ht]; rfl
  have hc : bitDecode (delimit [false] ++ E) = some (((0, 0) : ℕ × ℕ) :: es) := by
    rw [decode_list_delimit, he]; rfl
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq,
    frameCountEq_decode hc, List.length_cons, SimpleGraph.isTree_iff_connected_and_card,
    Nat.card_fin]
  constructor
  · rintro ⟨⟨hw, T, hsub, -, hlen, hconn, -⟩, hcnt⟩
    change T.Sublist es at hsub
    change T.length = decodeNat N - 1 at hlen
    obtain rfl := hsub.eq_of_length (by omega)
    exact ⟨hw.2, hconn, by rw [edgeCount hw]; exact hcnt⟩
  · rintro ⟨hw, hconn, hcard⟩
    have hw' : MaximumLeafSpanningTree.WellFormed (n, es, 0) :=
      ⟨by change 0 < n; omega, hw⟩
    rw [edgeCount hw'] at hcard
    exact ⟨⟨hw', es, List.Sublist.refl _, hw.1, by change es.length = n - 1; omega,
      hconn, ∅, Nat.zero_le _, by simp⟩, hcard⟩

/-! ### Synchronous scans and cut weights -/

private theorem scanMap {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits}
    {as : List α} {bs : List β} (hx : bitDecode x = some as) (hy : bitDecode y = some bs)
    (f : α → β) (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b →
      (P c u v = true ↔ f a = b)) :
    all2 P c x y = true ↔ as.map f = bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (f a = b)) hx hy
    (fun u v a b hu hv => Bool.eq_iff_iff.mpr (by rw [h u v a b hu hv, decide_eq_true_eq]))]
  conv_rhs => rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp [List.all_eq_true, Prod.forall]

private def projection (_ e uv : Bits) : Bool :=
  decide (decodeNat (firstFrame (firstFrame e)) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame (firstFrame e)) = decodeNat (afterFrame uv))

private theorem projection_iff {X E : Bits} {xs : List Edge} {es : List (ℕ × ℕ)}
    (hx : bitDecode X = some xs) (he : bitDecode E = some es) :
    all2 projection [] X E = true ↔ xs.map Prod.fst = es := by
  apply scanMap hx he
  rintro u v ⟨⟨a, b⟩, w⟩ ⟨d, e⟩ hu hv
  obtain ⟨ha, hb⟩ := decode_pair_fields (decode_pair_fields hu).1
  obtain ⟨hd, he⟩ := decode_pair_fields hv
  simp only [projection, Option.some.inj ha, Option.some.inj hb, Option.some.inj hd,
    Option.some.inj he, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]

private def cost (p : ℕ → ℕ) (j : ℕ) (e : Edge) : ℕ :=
  if (p e.1.1 ≤ j ∧ j < p e.1.2) ∨ (p e.1.2 ≤ j ∧ j < p e.1.1) then e.2 else 0

private theorem sum_cost (p : ℕ → ℕ) (j : ℕ) (xs : List Edge) :
    (xs.map (cost p j)).sum = ((xs.filter fun e =>
      (p e.1.1 ≤ j ∧ j < p e.1.2) ∨ (p e.1.2 ≤ j ∧ j < p e.1.1)).map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, cost, List.filter_cons, decide_eq_true_eq]
    split <;> simp

private def pos (I : Bits) (v : ℕ) := decodeNat (frameAt (encodeNat v) I)

private theorem pos_eq (I u : Bits) : decodeNat (frameAt u I) = pos I (decodeNat u) := by
  simp [pos, frameAt]

private def contribution (c e w : Bits) : Bool :=
  let j := decodeNat (firstFrame c)
  let a := decodeNat (frameAt (firstFrame (firstFrame e)) (afterFrame c))
  let b := decodeNat (frameAt (afterFrame (firstFrame e)) (afterFrame c))
  let cross := (!decide (j < a) && decide (j < b)) || (!decide (j < b) && decide (j < a))
  if cross then decide (decodeNat (afterFrame e) = decodeNat w) else decide (0 = decodeNat w)

private def cut (X I K j s : Bits) : Bool :=
  SSVerify.ssCheck s (marks [true] (afterFrame s)) &&
    !decide (decodeNat K < decodeNat (firstFrame s)) &&
    all2 contribution (delimit j ++ I) X (afterFrame s)

private theorem encodeSS_eq (ws : List ℕ) (t : ℕ) :
    encodeSS ws t = delimit (encodeNat t) ++ bitEncode ws := by
  unfold encodeSS
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, ih]; rfl

private theorem allMarks (ws : List ℕ) : marks [true] (bitEncode ws) =
    List.replicate ws.length true := by
  induction ws with
  | nil => change marks [true] [] = []; simp [marks]
  | cons w ws ih =>
    change marks [true] (delimit (bitEncode w) ++ bitEncode ws) = _
    have hz : (bitEncode w).flatMap (fun _ => ([] : Bits)) = [] := by simp
    unfold marks at ih ⊢
    rw [blocks_frame, hz, ih, List.length_cons, List.replicate_succ]; rfl

private theorem cut_encode {X : Bits} {xs : List Edge} (hx : bitDecode X = some xs)
    (I K j : Bits) (ws : List ℕ) (t : ℕ) :
    cut X I K j (encodeSS ws t) = true ↔ ws.sum = t ∧ t ≤ decodeNat K ∧
      xs.map (cost (pos I) (decodeNat j)) = ws := by
  unfold cut
  rw [Bool.and_eq_true, Bool.and_eq_true, SSVerify.ssCheck_encode, encodeSS_eq,
    afterFrame_delimit, firstFrame_delimit, decode_encodeNat, allMarks,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply scanMap hx (bitDecode_bitEncode ws)
  rintro u v ⟨⟨a, b⟩, w⟩ d hu hv
  obtain ⟨hab, hw⟩ := decode_pair_fields hu
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  simp only [contribution, firstFrame_delimit, afterFrame_delimit, pos_eq I,
    Option.some.inj ha, Option.some.inj hb, Option.some.inj hw, Option.some.inj hv,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, cost]
  split <;> simp

/-! ### Rows, numbered by the cuts -/

-- Each raw row holds a binary index followed by a canonical SUBSET-SUM input.
private def index (r : Bits) := decodeNat (firstFrame r)

private def ordered (_ r s : Bits) := decide (index r < index s)

private def frames (rs : List Bits) := (rs.map delimit).flatten

private def numbering (N R : Bits) :=
  frameCountEq N R && all2 ordered [] R (afterFrame R ++ delimit (delimit N))

private theorem numbering_iff {N : Bits} {rs : List Bits} (hne : rs ≠ []) :
    numbering N (frames rs) = true ↔ (rs.map index).Perm (List.range (decodeNat N)) ∧
      (rs.map index).Pairwise (· < ·) := by
  have ht : afterFrame (frames rs) ++ delimit (delimit N) = frames (rs.tail ++ [delimit N]) := by
    cases rs with
    | nil => contradiction
    | cons r rs => simp [frames]
  have hend : index (delimit N) = decodeNat N := by
    rw [index, ← List.append_nil (delimit N), firstFrame_delimit]
  have hchain : all2 ordered [] (frames rs) (frames (rs.tail ++ [delimit N])) = true ↔
      (rs.map index).Pairwise (· < ·) ∧ ∀ r ∈ rs, index r < decodeNat N := by
    have hi : ((rs ++ [delimit N]).map index).IsChain (· < ·) ↔
        (rs.map index).Pairwise (· < ·) ∧ ∀ r ∈ rs, index r < decodeNat N := by
      rw [List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
      simp [hend]
    rw [← hi, List.isChain_map]
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
      simp only [frames, all2_frames]
      simp [ordered, Prod.forall]
  rw [numbering, ht, Bool.and_eq_true, hchain]
  simp only [frames, frameCountEq, undelimitBlocks_flatten_delimit, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hp, hb⟩
    refine ⟨(List.subperm_of_subset (hp.imp ne_of_lt) ?_).perm_of_length_le (by simp [hl]), hp⟩
    rintro _ hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact List.mem_range.mpr (hb r hr)
  · rintro ⟨hp, hs⟩
    exact ⟨by simpa using hp.length_eq, hs, fun r hr =>
      List.mem_range.mp (hp.mem_iff.mp (List.mem_map_of_mem hr))⟩

private def lookup (c r : Bits) : Bool :=
  let p := frameAt (firstFrame r) (afterFrame c)
  frameLt p (firstFrame c) && decide (decodeNat (frameAt p (firstFrame c)) = index r)

private theorem lookup_iff {P : Bits} {perm : List ℕ} (hp : bitDecode P = some perm)
    (I r : Bits) : lookup (delimit P ++ I) r = true ↔
      ∃ h : pos I (index r) < perm.length, perm[pos I (index r)] = index r := by
  simp only [lookup, firstFrame_delimit, afterFrame_delimit, frameLt_decode hp,
    Bool.and_eq_true, decide_eq_true_eq, index, ← pos_eq]
  constructor
  · rintro ⟨hl, he⟩
    exact ⟨hl, (Option.some.inj (frameAt_decode hp hl)).symm.trans he⟩
  · rintro ⟨hl, he⟩
    exact ⟨hl, (Option.some.inj (frameAt_decode hp hl)).trans he⟩

private def rowCut (c r : Bits) :=
  cut (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c))
    (firstFrame r) (afterFrame r)

private def arrangement (N X K P I R : Bits) :=
  frameCountEq N P && numbering N R && allF lookup (delimit P ++ I) R &&
    allF rowCut (delimit X ++ (delimit I ++ K)) R

private theorem cost_table {n k : ℕ} {xs : List Edge} {perm : List ℕ} {I : Bits}
    (hw : WellFormed (n, xs, k)) (hpos : ∀ v < n, pos I v = perm.idxOf v) (j : ℕ) :
    xs.map (cost (fun v => perm.idxOf v) j) = xs.map (cost (pos I) j) := by
  apply List.map_congr_left
  intro e he
  have hends := hw.1.2 e.1 (List.mem_map_of_mem he)
  simp only [cost, hpos _ hends.1, hpos _ hends.2.1]

private theorem arrangement_sound {N X K P I R : Bits} {xs : List Edge} {perm : List ℕ}
    (hx : bitDecode X = some xs) (hp : bitDecode P = some perm)
    (hw : WellFormed (decodeNat N, xs, decodeNat K)) (h : arrangement N X K P I R = true) :
    MinimumCutLinearArrangementWeightedTreesFeasible (decodeNat N, xs, decodeNat K) := by
  simp only [arrangement, Bool.and_eq_true, frameCountEq_decode hp, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hn⟩, hi⟩, hc⟩ := h
  obtain ⟨rs, rfl⟩ : ∃ rs, R = frames rs := by
    cases hr : undelimitBlocks R with
    | none => simp [allF, hr] at hi
    | some rs => exact ⟨rs, blocks_decode_sound hr⟩
  have hne : rs ≠ [] := by
    rintro rfl
    have ht : frameCountEq N (frames []) = true := (Bool.and_eq_true _ _).mp hn |>.1
    have hn0 : 0 = decodeNat N := by
      simpa only [frameCountEq, frames, undelimitBlocks_flatten_delimit,
        List.length_nil, decide_eq_true_eq] using ht
    obtain ⟨v⟩ := hw.2.1.connected.nonempty
    exact (Nat.not_lt_zero v.val) (hn0.symm ▸ (show v.val < decodeNat N from v.isLt))
  have hrows := ((numbering_iff hne).mp hn).1
  have row (v : ℕ) (hv : v < decodeNat N) : ∃ r ∈ rs, index r = v :=
    List.mem_map.mp (hrows.mem_iff.mpr (List.mem_range.mpr hv))
  simp only [frames, allF, undelimitBlocks_flatten_delimit, List.all_eq_true,
    rowCut, firstFrame_delimit, afterFrame_delimit] at hi hc
  have inv (v : ℕ) (hv : v < decodeNat N) : ∃ h : pos I v < perm.length, perm[pos I v] = v := by
    obtain ⟨r, hr, rfl⟩ := row v hv
    exact (lookup_iff hp I r).mp (hi r hr)
  have hperm : perm.Perm (List.range (decodeNat N)) := by
    refine ((List.subperm_of_subset List.nodup_range ?_).perm_of_length_le (by simp [hl])).symm
    intro v hv
    obtain ⟨h, he⟩ := inv v (List.mem_range.mp hv)
    exact he ▸ List.getElem_mem h
  have hpos (v : ℕ) (hv : v < decodeNat N) : pos I v = perm.idxOf v := by
    obtain ⟨h, he⟩ := inv v hv
    simpa only [he] using ((hperm.symm.nodup List.nodup_range).idxOf_getElem _ h).symm
  refine ⟨perm, hperm, fun j hj => ?_⟩
  obtain ⟨r, hr, rfl⟩ := row j (Nat.lt_of_succ_lt hj)
  have ht := hc r hr
  obtain ⟨ws, t, hs⟩ : ∃ ws t, encodeSS ws t = afterFrame r := by
    cases hd : SSVerify.decodeSS (afterFrame r) with
    | none => simp [cut, SSVerify.ssCheck, hd] at ht
    | some p => exact ⟨p.1, p.2, SSVerify.decodeSS_eq_some.mp hd⟩
  rw [← hs, cut_encode hx] at ht
  obtain ⟨rfl, hb, rfl⟩ := ht
  rw [← sum_cost (fun v => perm.idxOf v) (index r) xs, cost_table hw hpos]
  exact hb

private def makeRow (I : Bits) (xs : List Edge) (j : ℕ) : Bits :=
  let ws := xs.map (cost (pos I) j)
  delimit (encodeNat j) ++ encodeSS ws ws.sum

private theorem frames_size (rs : List Bits) (m : ℕ) (h : ∀ r ∈ rs, r.length ≤ m) :
    (frames rs).length ≤ rs.length * (2 * m + 1) := by
  induction rs with
  | nil => simp [frames]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih fun a ha => h a (by simp [ha])
    change (delimit r ++ frames rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem arrangement_complete {N X K : Bits} {xs : List Edge} {m : ℕ}
    (hx : bitDecode X = some xs) (hw : WellFormed (decodeNat N, xs, decodeNat K))
    (hf : MinimumCutLinearArrangementWeightedTreesFeasible (decodeNat N, xs, decodeNat K))
    (hn : decodeNat N ≤ m) (he : xs.length ≤ m) (hk : (decodeNat K).size ≤ m) :
    ∃ P I R : Bits, (bitDecode (α := List ℕ) P).isSome ∧ arrangement N X K P I R ∧
      P.length ≤ m * (2 * m + 1) ∧ I.length ≤ m * (2 * m + 1) ∧
      R.length ≤ m * (2 * (4 * m + 2 + m * (2 * m + 1)) + 1) := by
  obtain ⟨p, hp, hc⟩ := hf
  let n := decodeNat N
  let inv := (List.range n).map fun v => p.idxOf v
  let I := bitEncode inv
  let rs := (List.range n).map (makeRow I xs)
  have hplen : p.length = n := by simpa using hp.length_eq
  have hidx (v : ℕ) (hv : v < n) : p.idxOf v < p.length :=
    List.idxOf_lt_length_iff.mpr (hp.mem_iff.mpr (List.mem_range.mpr hv))
  have hi (v : ℕ) (hv : v < n) : pos I v = p.idxOf v := by
    have hv' : decodeNat (encodeNat v) < inv.length := by simpa [inv] using hv
    have hh := Option.some.inj (frameAt_decode (bitDecode_bitEncode inv) hv')
    change pos I v = inv[decodeNat (encodeNat v)] at hh
    simpa [inv] using hh
  have hb (j : ℕ) (hj : j < n) : (xs.map (cost (pos I) j)).sum ≤ decodeNat K := by
    rw [← cost_table hw hi, sum_cost]
    by_cases h : j + 1 < n
    · exact hc j h
    · rw [List.filter_eq_nil_iff.mpr]
      · simp
      intro e he
      have hends := hw.1.2 e.1 (List.mem_map_of_mem he)
      have ha := hidx _ hends.1
      have hb := hidx _ hends.2.1
      simp only [decide_eq_true_eq]
      omega
  have hkeys : rs.map index = List.range n := by
    simp [rs, List.map_map, Function.comp_def, makeRow, index]
  have hne : rs ≠ [] := by
    obtain ⟨v⟩ := hw.2.1.connected.nonempty
    have hv : v.val < n := v.isLt
    intro h
    have hl := congrArg List.length hkeys
    simp [h] at hl
    omega
  refine ⟨bitEncode p, I, frames rs, by simp, ?_, ?_, ?_, ?_⟩
  · simp only [arrangement, frameCountEq_decode (bitDecode_bitEncode p), Bool.and_eq_true,
      decide_eq_true_eq, numbering_iff hne, hkeys]
    refine ⟨⟨⟨hplen, List.Perm.refl _, List.pairwise_lt_range⟩, ?_⟩, ?_⟩
    · simp only [frames, allF, undelimitBlocks_flatten_delimit, List.all_eq_true,
        lookup_iff (bitDecode_bitEncode p)]
      intro r hr
      have hj := List.mem_map_of_mem (f := index) hr
      rw [hkeys, List.mem_range] at hj
      simp only [hi _ hj]
      exact ⟨hidx _ hj, List.getElem_idxOf _⟩
    · simp only [frames, allF, undelimitBlocks_flatten_delimit, List.all_eq_true, rs,
        List.forall_mem_map, List.mem_range, rowCut, firstFrame_delimit, afterFrame_delimit,
        makeRow, cut_encode hx, decode_encodeNat]
      exact fun j hj => ⟨trivial, hb j hj, trivial⟩
  · exact bounded_nat_list_encode_length_le p m (hplen.le.trans hn) fun v hv =>
      (List.mem_range.mp (hp.mem_iff.mp hv)).trans_le hn
  · apply bounded_nat_list_encode_length_le inv m (by simpa [inv] using hn)
    simp only [inv, List.forall_mem_map, List.mem_range]
    exact fun v hv => (hidx v hv).trans_le (hplen.le.trans hn)
  · refine (frames_size rs _ ?_).trans (Nat.mul_le_mul_right _ (by simpa [rs] using hn))
    simp only [rs, List.forall_mem_map, List.mem_range]
    intro j hj
    let ws := xs.map (cost (pos I) j)
    have hs := (Nat.size_le_size (hb j hj)).trans hk
    have hws := list_nat_encode_length_le ws m fun _ h => (Nat.size_le_size
      (List.le_sum_of_mem h)).trans hs
    have hwl : ws.length ≤ m := by simpa [ws] using he
    have hlen := hws.trans (Nat.mul_le_mul_right _ hwl)
    have hj' : j.size ≤ m := Nat.size_le.mpr ((hj.trans_le hn).trans Nat.lt_two_pow_self)
    change (delimit (encodeNat j) ++ encodeSS ws ws.sum).length ≤ _
    rw [encodeSS_eq]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    change ws.sum.size ≤ m at hs
    omega

/-! ### The verifier and its running time -/

private def positive (_ e : Bits) := decide (decodeNat [] < decodeNat (afterFrame e))

private theorem positive_iff {X : Bits} {xs : List Edge} (hx : bitDecode X = some xs) :
    allF positive [] X = true ↔ ∀ e ∈ xs, 0 < e.2 := by
  rw [allF_decode (Q := fun e => decide (0 < e.2)) hx]
  · simp
  · rintro u ⟨e, w⟩ hu
    unfold positive
    rw [show decodeNat (afterFrame u) = w from Option.some.inj (decode_pair_fields hu).2]
    rfl

private abbrev Verifier := Bits × Bits → Bool

-- `p` and `V` are supplied by membership of MAXIMUM LEAF SPANNING TREE in NP.
-- Enforce its own length bound, not just the larger bound on the whole certificate.
private def check (p : Polynomial ℕ) (V : Verifier) (N X K E A P I R : Bits) : Bool :=
  let y := treeInput N E
  (bitDecode (α := List (ℕ × ℕ)) E).isSome && (bitDecode (α := List ℕ) P).isSome &&
    all2 projection [] X E && allF positive [] X && decide (0 < decodeNat K) &&
    (decide (A.length ≤ p.eval y.length) && V (y, A)) &&
    frameCountEq N (delimit [false] ++ E) && arrangement N X K P I R

private def verify (p : Polynomial ℕ) (V : Verifier) (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let t := afterFrame (afterFrame w)
  (bitDecode (α := MinimumCutLinearArrangementWeightedTreesInstance) x).isSome &&
    check p V (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame t) (firstFrame (afterFrame t))
      (afterFrame (afterFrame t))

private theorem polyRowCut : IsPolyTime fun s => rowCut (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have e := a.comp f
  have v := a.comp a
  have j := f.comp f
  have i := f.comp a
  have ha := polyNatLt j (polyFrameAt ((e.comp f).comp f) i)
  have hb := polyNatLt j (polyFrameAt ((e.comp f).comp a) i)
  have hc : IsPolyTime fun s => contribution (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (combine Bool.or (combine Bool.and (polyNotB ha) hb)
      (combine Bool.and (polyNotB hb) ha)) (polyNatEq (e.comp a) v) (polyNatEq (polyConst []) v)
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  exact combine Bool.and (combine Bool.and
    ((polyPair v ((v.comp a).comp hm)).comp isPolyTime_ssCheck)
    (polyNotB (polyNatLt (i.comp a) (v.comp f))))
    (polyAll2 hc (polyPack e (i.comp f)) j (v.comp a))

private theorem polyArrangement {N X K P I R : Bits → Bits}
    (hn : IsPolyTime N) (hx : IsPolyTime X) (hk : IsPolyTime K) (hp : IsPolyTime P)
    (hi : IsPolyTime I) (hr : IsPolyTime R) :
    IsPolyTime fun s => arrangement (N s) (X s) (K s) (P s) (I s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ho : IsPolyTime fun s => ordered (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hpos := polyFrameAt (a.comp f) (f.comp a)
  have hl : IsPolyTime fun s => lookup (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hpos (f.comp f)) (polyNatEq (polyFrameAt hpos (f.comp f))
      (a.comp f))
  have hnum := combine Bool.and (polyFrameCountEq hn hr) (polyAll2 ho (polyConst []) hr
    (polyAppend (hr.comp a) ((hn.comp polyDelimit).comp polyDelimit)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq hn hp) hnum)
    (polyAllF hl (polyPack hp hi) hr)) (polyAllF polyRowCut (polyPack hx (polyPack hi hk)) hr)

private theorem polyCheck (p : Polynomial ℕ) {V : Verifier} (hv : IsPolyTime V)
    {N X K E A P I R : Bits → Bits} (hn : IsPolyTime N) (hx : IsPolyTime X)
    (hk : IsPolyTime K) (he : IsPolyTime E) (ha : IsPolyTime A) (hp : IsPolyTime P)
    (hi : IsPolyTime I) (hr : IsPolyTime R) :
    IsPolyTime fun s => check p V (N s) (X s) (K s) (E s) (A s) (P s) (I s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := (a.comp f).comp f
  have v := a.comp a
  have hproj : IsPolyTime fun s => projection (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.and (polyNatEq (u.comp f) (v.comp f))
    (polyNatEq (u.comp a) (v.comp a))
  have hpos : IsPolyTime fun s => positive (firstFrame s) (afterFrame s) :=
    polyNatLt (polyConst []) v
  have hy : IsPolyTime fun s => treeInput (N s) (E s) := polyPack hn (he.comp polyDelimit)
  have hlen : IsPolyTime fun s =>
      decide ((A s).length ≤ p.eval (treeInput (N s) (E s)).length) := by
    simpa only [Function.comp_def, List.length_replicate] using
      (polyPair (hy.comp (polySize p)) ha).comp polyLengthLe
  have hd := combine Bool.and
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) _ he)
    (polyDecodable_list polyDecodable_nat _ hp)
  have hedges := combine Bool.and (combine Bool.and hd (polyAll2 hproj (polyConst []) hx he))
    (polyAllF hpos (polyConst []) hx)
  have htree := combine Bool.and (combine Bool.and hedges (polyNatLt (polyConst []) hk))
    (combine Bool.and hlen ((polyPair hy ha).comp hv))
  exact combine Bool.and (combine Bool.and htree (polyFrameCountEq hn
    (polyAppend (polyConst (delimit [false])) he))) (polyArrangement hn hx hk hp hi hr)

private theorem polyVerify (p : Polynomial ℕ) {V : Verifier} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have t := (w.comp a).comp a
  have hnat := polyDecodable_nat
  have hd : PolyDecodable MinimumCutLinearArrangementWeightedTreesInstance :=
    polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_prod hnat hnat) hnat)) hnat)
  have h := combine Bool.and (hd _ x) (polyCheck p hv (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) ((w.comp a).comp f) (t.comp f) ((t.comp a).comp f)
    ((t.comp a).comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Soundness and the certificate bound -/

private def TreeSpec (p : Polynomial ℕ) (V : Verifier) : Prop :=
  ∀ y, MaximumLeafSpanningTree.maximumLeafSpanningTreeDec y = true ↔
    ∃ a : Bits, a.length ≤ p.eval y.length ∧ V (y, a) = true

private theorem check_sound {p : Polynomial ℕ} {V : Verifier} (hv : TreeSpec p V)
    {N X K E A P I R : Bits} {xs : List Edge} (hx : bitDecode X = some xs)
    (h : check p V N X K E A P I R = true) :
    WellFormed (decodeNat N, xs, decodeNat K) ∧
      MinimumCutLinearArrangementWeightedTreesFeasible (decodeNat N, xs, decodeNat K) := by
  simp only [check, Bool.and_eq_true, positive_iff hx, decide_eq_true_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨es, he⟩, ⟨perm, hp⟩⟩, hproj⟩, hw⟩, hk⟩, ha⟩, hc⟩, harr⟩ := h
  obtain rfl := (projection_iff hx he).mp hproj
  obtain ⟨hs, ht⟩ := (tree_iff he).mp ⟨(hv _).mpr ⟨A, ha⟩, hc⟩
  have hwf : WellFormed (decodeNat N, xs, decodeNat K) := ⟨hs, ht, hw, hk⟩
  exact ⟨hwf, arrangement_sound hx hp hwf harr⟩

private noncomputable def bound (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * p.comp (Polynomial.C 22 * (Polynomial.X + 1) ^ 2) +
    Polynomial.C 60 * (Polynomial.X + 1) ^ 3

private def pack (E A P I R : Bits) :=
  delimit E ++ (delimit A ++ (delimit P ++ (delimit I ++ R)))

private theorem pack_size {p : Polynomial ℕ} {N E A P I R : Bits} (l : ℕ)
    (hn : N.length ≤ l) (ha : A.length ≤ p.eval (treeInput N E).length)
    (he : E.length ≤ (l + 1) * (6 * (l + 1) + 3))
    (hp : P.length ≤ (l + 1) * (2 * (l + 1) + 1))
    (hi : I.length ≤ (l + 1) * (2 * (l + 1) + 1))
    (hr : R.length ≤ (l + 1) * (2 * (4 * (l + 1) + 2 + (l + 1) * (2 * (l + 1) + 1)) + 1)) :
    (pack E A P I R).length ≤ (bound p).eval l := by
  have hy : (treeInput N E).length ≤ 22 * (l + 1) ^ 2 := by
    simp only [treeInput, List.length_append, length_delimit]
    nlinarith
  have hb := ha.trans (TM2Composition.eval_mono p hy)
  simp only [pack, List.length_append, length_delimit, bound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith [Nat.zero_le (l ^ 3)]

private theorem check_complete {p : Polynomial ℕ} {V : Verifier} (hv : TreeSpec p V)
    {N X K : Bits} {xs : List Edge} (hx : bitDecode X = some xs)
    (hw : WellFormed (decodeNat N, xs, decodeNat K))
    (hf : MinimumCutLinearArrangementWeightedTreesFeasible (decodeNat N, xs, decodeNat K))
    (l : ℕ) (hn : N.length ≤ l) (hxlen : X.length ≤ l) (hk : K.length ≤ l) :
    ∃ E A P I R, (pack E A P I R).length ≤ (bound p).eval l ∧ check p V N X K E A P I R := by
  let es := xs.map Prod.fst
  let E := bitEncode es
  have he : bitDecode E = some es := bitDecode_bitEncode es
  obtain ⟨ht, hc⟩ := (tree_iff he (N := N)).mpr ⟨hw.1, hw.2.1⟩
  obtain ⟨A, ha, hva⟩ := (hv _).mp ht
  have hxs := (decoded_list_length_le hx).trans hxlen
  have hcnt : es.length + 1 = decodeNat N := by
    have hd : bitDecode (delimit [false] ++ E) = some (((0, 0) : ℕ × ℕ) :: es) := by
      rw [decode_list_delimit, he]; rfl
    simpa only [frameCountEq_decode hd, List.length_cons, decide_eq_true_eq] using hc
  have hn' : decodeNat N ≤ l + 1 := by simpa [← hcnt, es] using hxs
  have hk' : (decodeNat K).size ≤ l + 1 := by
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le K
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at h
    exact h.trans (Nat.succ_le_succ hk)
  obtain ⟨P, I, R, hd, harr, hp, hi, hr⟩ :=
    arrangement_complete hx hw hf hn' (hxs.trans (Nat.le_succ _)) hk'
  have he' : E.length ≤ (l + 1) * (6 * (l + 1) + 3) := by
    refine (GraphColoring.Verification.witness_length_le es (l + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro e hem
    have h := hw.1.2 e hem
    exact ⟨h.1.trans_le hn', h.2.1.trans_le hn'⟩
  refine ⟨E, A, P, I, R, pack_size l hn ha he' hp hi hr, ?_⟩
  simp only [check, Bool.and_eq_true, he, Option.isSome_some, projection_iff hx he,
    positive_iff hx, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨trivial, hd⟩, rfl⟩, hw.2.2.1⟩, hw.2.2.2⟩, ha, hva⟩, hc⟩, harr⟩

/-- **MINIMUM CUT LINEAR ARRANGEMENT on edge-weighted trees belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementWeightedTrees_mem_NP :
    minimumCutLinearArrangementWeightedTreesDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hV, hv⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  refine ⟨bound p, verify p V, polyVerify p hV, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumCutLinearArrangementWeightedTreesInstance) x with
  | none => simp [minimumCutLinearArrangementWeightedTreesDec, verify, hx]
  | some i =>
    obtain ⟨n, xs, k⟩ := i
    obtain ⟨N, t, rfl, hn, ht⟩ := decoded_pair_parts hx
    obtain ⟨X, K, rfl, he, hk⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := Option.some.inj hn
    obtain rfl : decodeNat K = k := Option.some.inj hk
    simp only [minimumCutLinearArrangementWeightedTreesDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨E, A, P, I, R, hlen, hc⟩ := check_complete hv he hw hf
        (delimit N ++ (delimit X ++ K)).length (by simp [length_delimit]; omega)
          (by simp [length_delimit]; omega) (by simp [length_delimit]; omega)
      exact ⟨pack E A P I R, hlen, by simpa only [pack, firstFrame_delimit,
        afterFrame_delimit] using hc⟩
    · rintro ⟨w, -, hc⟩
      exact check_sound hv he hc

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
