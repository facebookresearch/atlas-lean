/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# STRONG CONNECTIVITY AUGMENTATION belongs to NP

The certificate lists the added arcs and their costs in parallel. Two frame lookups check
one cost against the matrix. The target field of the PARTITION to SUBSET-SUM reduction
then gives the binary sum of the costs. The certificate also lists the vertices in strictly
increasing order and supplies walks to and from vertex zero for each. The walk checker for
MINIMUM EQUIVALENT DIGRAPH runs on the concatenation of the original and added arc lists.

There are at most `n²` distinct added arcs. Simple paths suffice for both walks, and the
matrix has `n` rows, so even the explicit vertex list is short. For an empty digraph there
are no walks to check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MinimumEquivalentDigraph (Arc arc_iff walkOk walkOkRaw)

private abbrev Arcs := List (ℕ × ℕ)
private abbrev Routes := List ℕ × List ℕ
private abbrev Certificate := Arcs × List ℕ × List ℕ × List Routes

private def Within (n : ℕ) (E : Arcs) := ∀ a ∈ E, a.1 < n ∧ a.2 < n

private def Joins (F : Arcs) (v : ℕ) (p : Routes) : Prop :=
  walkOk F (v, 0) p.1 = true ∧ walkOk F (0, v) p.2 = true

private def Accept (i : StrongConnectivityAugmentationInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ Within i.1 c.1 ∧
    c.1.map (fun a => weight i.2.2.1 a.1 a.2) = c.2.1 ∧ c.2.1.sum ≤ i.2.2.2 ∧
    c.2.2.1.length = i.1 ∧ (c.2.2.1 ++ [i.1]).Pairwise (· < ·) ∧
    List.Forall₂ (Joins (i.2.1 ++ c.1)) c.2.2.1 c.2.2.2

/-! ### Soundness and short witnesses -/

private theorem within_append {n : ℕ} {E A : Arcs} {M : List (List ℕ)} {B : ℕ}
    (hw : WellFormed (n, E, M, B)) (ha : Within n A) : Within n (E ++ A) := by
  intro a h
  rcases List.mem_append.mp h with h | h
  · exact ⟨(hw.1 a h).1, (hw.1 a h).2.1⟩
  · exact ha a h

private theorem reach_fin {n : ℕ} {F : Arcs} (hf : Within n F) {u v : ℕ}
    (h : Relation.ReflTransGen (Arc F) u v) (hu : u < n) (hv : v < n) :
    Relation.ReflTransGen (arcDigraph n F).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact .refl
  | tail h e ih => exact .tail (ih (hf _ (arc_iff.mp e)).1) (arc_iff.mp e)

private theorem accept_sound {i : StrongConnectivityAugmentationInstance} {c : Certificate}
    (h : Accept i c) : WellFormed i ∧ StrongConnectivityAugmentationFeasible i := by
  obtain ⟨n, E, M, B⟩ := i
  obtain ⟨A, costs, V, P⟩ := c
  dsimp only [Accept] at h
  obtain ⟨hw, ha, rfl, hb, hv, hs, hp⟩ := h
  obtain ⟨hs, _, hlt⟩ := List.pairwise_append.mp hs
  have heq : V.toFinset = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun v h => ?_) ?_
    · exact Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp h) n (by simp))
    · rw [List.toFinset_card_of_nodup hs.nodup, Finset.card_range, hv]
  have paths (v : Fin n) : ∃ p, Joins (E ++ A) v.val p := by
    have hm : v.val ∈ V := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr v.isLt)
    obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hm
    have hj' : j < P.length := hp.length_eq ▸ hj
    rw [← hval]
    exact ⟨_, List.forall₂_iff_get.mp hp |>.2 j hj hj'⟩
  refine ⟨hw, A, ha, hb, fun u v => ?_⟩
  obtain ⟨p, h₁, _⟩ := paths u
  obtain ⟨q, _, h₂⟩ := paths v
  exact reach_fin (within_append hw ha) ((MinimumEquivalentDigraph.walkOk_reflTransGen h₁).trans
    (MinimumEquivalentDigraph.walkOk_reflTransGen h₂)) u.isLt v.isLt

private def Short (n : ℕ) (l : List ℕ) : Prop := l.length ≤ n ∧ ∀ a ∈ l, a < n

private theorem short_walk {n : ℕ} {F : Arcs} (hf : Within n F) (u v : Fin n)
    (h : Relation.ReflTransGen (arcDigraph n F).Adj u v) :
    ∃ l, walkOk F (u.val, v.val) l = true ∧ Short n l := by
  have hr : Relation.ReflTransGen (Arc F) u.val v.val :=
    Relation.ReflTransGen.lift Fin.val (fun _ _ h => arc_iff.mpr h) u v h
  obtain ⟨l, hn, hl, hu, hv⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen hr
  obtain ⟨p, hp, hd⟩ :=
    (⟨hl, hn, hu, hv⟩ : l.IsChainFromTo (Arc F) u.val v.val).exists_nodup
  have hb := MinimumEquivalentDigraph.lt_of_mem_chain hf hp u.isLt
  refine ⟨p, MinimumEquivalentDigraph.walkOk_of_chain hp, ?_, hb⟩
  have hsub : p ⊆ List.range n := fun a ha => List.mem_range.mpr (hb a ha)
  simpa using (hd.subperm hsub).length_le

private theorem accept_complete {i : StrongConnectivityAugmentationInstance} (hw : WellFormed i)
    (hf : StrongConnectivityAugmentationFeasible i) :
    ∃ c : Certificate, Accept i c ∧ c.1.Nodup ∧
      ∀ p ∈ c.2.2.2, Short i.1 p.1 ∧ Short i.1 p.2 := by
  classical
  obtain ⟨n, E, M, B⟩ := i
  obtain ⟨A, ha, hb, hr⟩ := hf
  dsimp only at ha hb hr ⊢
  have hd : Within n A.dedup := fun a h => ha a (List.mem_dedup.mp h)
  have hf' := within_append hw hd
  have hreach (u v : Fin n) : Relation.ReflTransGen (arcDigraph n (E ++ A.dedup)).Adj u v := by
    refine Relation.ReflTransGen.mono ?_ u v (hr u v)
    intro a b h
    simpa [arcDigraph] using h
  have routes : ∀ v ∈ List.range n, ∃ p : Routes, Joins (E ++ A.dedup) v p ∧
      Short n p.1 ∧ Short n p.2 := by
    intro v hv
    have h := List.mem_range.mp hv
    let x : Fin n := ⟨v, h⟩
    let z : Fin n := ⟨0, by omega⟩
    obtain ⟨p, hp, sp⟩ := short_walk hf' x z (hreach x z)
    obtain ⟨q, hq, sq⟩ := short_walk hf' z x (hreach z x)
    exact ⟨(p, q), ⟨hp, hq⟩, sp, sq⟩
  choose! g hg using routes
  refine ⟨(A.dedup, A.dedup.map (fun a => weight M a.1 a.2), List.range n,
    (List.range n).map g), ⟨hw, hd, rfl, ?_, List.length_range, ?_, ?_⟩, List.nodup_dedup _, ?_⟩
  · exact (((List.dedup_sublist A).map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans hb
  · dsimp only
    rw [← List.range_succ]
    exact List.pairwise_lt_range
  · rw [List.forall₂_map_right_iff, List.forall₂_iff_get]
    exact ⟨rfl, fun j hj _ => (hg _ (List.getElem_mem hj)).1⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact (hg v hv).2

/-! ### Checks on the raw frames -/

private abbrev Bits := List Bool

private def positiveRaw (_ x : Bits) := decide (decodeNat [] < decodeNat x)

private def rowRaw (N r : Bits) := frameCountEq N r && allF positiveRaw N r

private def wellRaw (N E M B : Bits) :=
  allF MinimumEquivalentDigraph.arcOkRaw N E && (frameCountEq N M &&
    (allF rowRaw N M && positiveRaw N B))

private def endpointsRaw (N a : Bits) :=
  decide (decodeNat (firstFrame a) < decodeNat N) &&
    decide (decodeNat (afterFrame a) < decodeNat N)

private def priceRaw (M a t : Bits) :=
  decide (decodeNat (frameAt (afterFrame a) (frameAt (firstFrame a) M)) = decodeNat t)

private def increasingRaw (_ u v : Bits) := decide (decodeNat u < decodeNat v)

private def verticesRaw (N V : Bits) :=
  frameCountEq N V && (decide (decodeNat N = decodeNat []) ||
    all2 increasingRaw N V (afterFrame V ++ delimit N))

private def routesRaw (F v p : Bits) :=
  walkOkRaw F (delimit v ++ []) (firstFrame p) &&
    walkOkRaw F (delimit [] ++ v) (afterFrame p)

private def checkRaw (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let M := firstFrame (afterFrame (afterFrame x))
  let B := afterFrame (afterFrame (afterFrame x))
  let A := firstFrame w
  let C := firstFrame (afterFrame w)
  let V := firstFrame (afterFrame (afterFrame w))
  let P := afterFrame (afterFrame (afterFrame w))
  wellRaw N E M B && (allF endpointsRaw N A && (all2 priceRaw M A C &&
    (!decide (decodeNat B < decodeNat (firstFrame (Partition.reduceToSubsetSum C))) &&
      (verticesRaw N V && all2 routesRaw (E ++ A) V P))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := StrongConnectivityAugmentationInstance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2)

/-! ### Agreement with the decoded checks -/

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} (R : α → β → Prop) {c x y : Bits} {l : List α} {r : List β}
    (hx : bitDecode x = some l) (hy : bitDecode y = some r)
    (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ R a b)) :
    all2 P c x y = true ↔ List.Forall₂ R l r := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun u v a b hu hv =>
    Bool.eq_iff_iff.mpr ((h u v a b hu hv).trans decide_eq_true_iff.symm)),
    Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.forall₂_iff_zip]
  simp only [Prod.forall, decide_eq_true_eq]

private theorem rowRaw_eq (N : Bits) {r : Bits} {l : List ℕ} (h : bitDecode r = some l) :
    rowRaw N r = (decide (l.length = decodeNat N) && l.all fun t => decide (0 < t)) := by
  rw [rowRaw, frameCountEq_decode h, allF_decode (Q := fun t => decide (0 < t)) h]
  intro b a ha
  unfold positiveRaw
  rw [Option.some.inj ha]
  rfl

private theorem wellRaw_iff {N E M B : Bits} {n b : ℕ} {e : Arcs} {m : List (List ℕ)}
    (hn : bitDecode N = some n) (he : bitDecode E = some e)
    (hm : bitDecode M = some m) (hb : bitDecode B = some b) :
    wellRaw N E M B = true ↔ WellFormed (n, e, m, b) := by
  rw [wellRaw, allF_decode he (fun _ _ h => MinimumEquivalentDigraph.arcOkRaw_eq N h),
    frameCountEq_decode hm, allF_decode hm (fun _ _ h => rowRaw_eq N h), positiveRaw,
    Option.some.inj hn, Option.some.inj hb]
  have hz : decodeNat [] = 0 := rfl
  simp only [hz, WellFormed, Bool.and_eq_true, List.all_eq_true, MinimumEquivalentDigraph.arcOk,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
  constructor
  · rintro ⟨ha, hl, hr, hpos⟩
    refine ⟨ha, hl, fun r h => (hr r h).1, ?_, hpos⟩
    intro u hu v hv
    have hu' : u < m.length := hl.symm ▸ hu
    have hh := hr _ (List.getElem_mem hu')
    have hv' : v < m[u].length := hh.1.symm ▸ hv
    rw [weight, List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv']
    exact hh.2 _ (List.getElem_mem hv')
  · rintro ⟨ha, hl, hr, hw, hpos⟩
    refine ⟨ha, hl, ?_, hpos⟩
    intro r h
    refine ⟨hr r h, ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp h
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp ht
    have hh := hw u (hu.trans_eq hl) v (hv.trans_eq (hr _ h))
    rwa [weight, List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at hh

private theorem frameAt_getD {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (j : Bits) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (frameAt j x) = some (l.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hp, hl⟩ := Option.bind_eq_some_iff.mp h
  have he := (List.mapM_eq_some_iff_forall₂.mp hl).length_eq
  have h' : ¬decodeNat j < ps.length := by rwa [he]
  simpa [frameAt, hp, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
    List.getElem?_eq_none (not_lt.mp h')] using hd

private theorem priceRaw_iff {M a t : Bits} {m : List (List ℕ)} {e : ℕ × ℕ} {k : ℕ}
    (hm : bitDecode M = some m) (ha : bitDecode a = some e) (ht : bitDecode t = some k) :
    priceRaw M a t = true ↔ weight m e.1 e.2 = k := by
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  have hrow := frameAt_getD hm (firstFrame a) (d := []) rfl
  have hcell := frameAt_getD hrow (afterFrame a) (d := 0) rfl
  rw [priceRaw, decide_eq_true_eq, Option.some.inj hcell, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj ht, weight]

private theorem successive_iff (n : ℕ) : ∀ l : List ℕ, l ≠ [] →
    (List.Forall₂ (· < ·) l (l.tail ++ [n]) ↔ (l ++ [n]).IsChain (· < ·))
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    simpa only [List.tail_cons, List.cons_append, List.forall₂_cons, List.isChain_cons_cons]
      using and_congr_right' (a := a < b) (successive_iff n (b :: l) (by simp))

private theorem verticesRaw_iff {N V : Bits} {n : ℕ} {l : List ℕ} (hn : bitDecode N = some n)
    (hv : bitDecode V = some l) :
    verticesRaw N V = true ↔ l.length = n ∧ (l ++ [n]).Pairwise (· < ·) := by
  rw [verticesRaw, Bool.and_eq_true, frameCountEq_decode hv, decide_eq_true_eq,
    Bool.or_eq_true, decide_eq_true_eq, all2_iff (· < ·) hv
      (MinimumEquivalentDigraph.decode_tail_append hv N) (fun u v a b hu hv => by
        rw [increasingRaw, decide_eq_true_eq, Option.some.inj hu, Option.some.inj hv]),
    Option.some.inj hn, show decodeNat [] = 0 from rfl]
  apply and_congr_right
  intro h
  cases l with
  | nil => simp [← h]
  | cons a l =>
    have hn' : n ≠ 0 := by simp [← h]
    rw [or_iff_right hn', successive_iff _ _ (by simp), List.isChain_iff_pairwise]

private theorem append_arcs {x y : Bits} {e a : Arcs}
    (he : bitDecode x = some e) (ha : bitDecode y = some a) :
    bitDecode (x ++ y) = some (e ++ a) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some e at he
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some a at ha
  change (undelimitBlocks (x ++ y)).bind (List.mapM bitDecode) = some (e ++ a)
  obtain ⟨p, hp, hep⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨q, hq, haq⟩ := Option.bind_eq_some_iff.mp ha
  rw [blocks_decode_sound hp, blocks_decode_sound hq, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hep, haq]

private theorem routesRaw_iff {F v p : Bits} {f : Arcs} {u : ℕ} {r : Routes}
    (hf : bitDecode F = some f) (hv : bitDecode v = some u) (hp : bitDecode p = some r) :
    routesRaw F v p = true ↔ Joins f u r := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  have pair (a b : Bits) : bitDecode (delimit a ++ b) = some (decodeNat a, decodeNat b) := by
    change (match undelimit (delimit a ++ b) with
      | none => none
      | some (p, q) => some (decodeNat p, decodeNat q)) = _
    rw [undelimit_delimit]
  rw [routesRaw, Bool.and_eq_true, MinimumEquivalentDigraph.walkOkRaw_eq hf (pair v []) hp₁,
    MinimumEquivalentDigraph.walkOkRaw_eq hf (pair [] v) hp₂, Option.some.inj hv]
  rfl

private theorem checkRaw_iff {x w : Bits} {i : StrongConnectivityAugmentationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = true ↔ Accept i c := by
  obtain ⟨n, E, M, B⟩ := i
  obtain ⟨A, C, V, P⟩ := c
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hm, hb⟩ := decode_pair_fields hrest
  obtain ⟨ha, hrest⟩ := decode_pair_fields hw
  obtain ⟨hc, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hv, hp⟩ := decode_pair_fields hrest
  have hend : allF endpointsRaw (firstFrame x) (firstFrame w) = true ↔ Within n A := by
    rw [allF_decode (Q := fun a => decide (a.1 < n) && decide (a.2 < n)) ha, List.all_eq_true]
    · simp only [Within, Bool.and_eq_true, decide_eq_true_eq]
    · intro a e h
      obtain ⟨hu, hv⟩ := decode_pair_fields h
      rw [endpointsRaw, Option.some.inj hu, Option.some.inj hv, Option.some.inj hn]
  have hsum : decodeNat (firstFrame (Partition.reduceToSubsetSum (firstFrame (afterFrame w)))) =
      C.sum := by
    rw [Partition.reduceToSubsetSum, hc]
    simp only [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
    exact Option.some.inj (bitDecode_bitEncode C.sum)
  dsimp only [checkRaw, Accept]
  simp only [Bool.and_eq_true, wellRaw_iff hn he hm hb, hend, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, hsum, Option.some.inj hb, verticesRaw_iff hn hv,
    all2_iff (fun a t => weight M a.1 a.2 = t) ha hc (fun _ _ _ _ => priceRaw_iff hm),
    all2_iff (Joins (E ++ A)) hv hp (fun _ _ _ _ => routesRaw_iff (append_arcs he ha)),
    and_assoc]
  rw [← List.forall₂_map_left_iff (R := Eq) (f := fun a : ℕ × ℕ => weight M a.1 a.2),
    List.forall₂_eq_eq_eq]

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyRoutesRaw : IsPolyTime fun s => routesRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hv := polyAfterFrame.comp polyFirstFrame
  have hp := polyAfterFrame.comp polyAfterFrame
  have walk {e p : Bits → Bits} (he : IsPolyTime e) (hp : IsPolyTime p) :
      IsPolyTime fun s => walkOkRaw (firstFrame s) (e s) (p s) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (polyPack he hp)).comp MinimumEquivalentDigraph.polyWalkOkRaw
  exact combine Bool.and (walk (polyPack hv (polyConst [])) (hp.comp polyFirstFrame))
    (walk (polyPack (polyConst []) hv) (hp.comp polyAfterFrame))

private theorem polyCheckRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  have hN := hx.comp f
  have hE := hx.comp u
  have hM := (hx.comp v).comp f
  have hB := (hx.comp v).comp a
  have hA := hw.comp f
  have hC := hw.comp u
  have hV := (hw.comp v).comp f
  have hP := (hw.comp v).comp a
  have hpos : IsPolyTime fun s => positiveRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (polyConst []) a
  have hrow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameCountEq f a) (polyAllF hpos f a)
  have hwell : IsPolyTime fun s => wellRaw (firstFrame (x s)) (firstFrame (afterFrame (x s)))
      (firstFrame (afterFrame (afterFrame (x s)))) (afterFrame (afterFrame (afterFrame (x s)))) :=
    combine Bool.and (polyAllF MinimumEquivalentDigraph.polyArcOkRaw hN hE)
      (combine Bool.and (polyFrameCountEq hN hM)
        (combine Bool.and (polyAllF hrow hN hM) (polyNatLt (polyConst []) hB)))
  have hend : IsPolyTime fun s => endpointsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt u f) (polyNatLt v f)
  have hprice : IsPolyTime fun s => priceRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt (u.comp a) (polyFrameAt (u.comp f) f)) v
  have hsum := (hC.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp f
  have hlt : IsPolyTime fun s => increasingRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt u v
  have hvertex := combine Bool.and (polyFrameCountEq hN hV)
    (combine Bool.or (polyNatEq hN (polyConst []))
      (polyAll2 hlt hN hV (StreamScan.polyAppend (hV.comp a) (hN.comp StreamScan.polyDelimit))))
  exact combine Bool.and hwell (combine Bool.and (polyAllF hend hN hA)
    (combine Bool.and (polyAll2 hprice hM hA hC) (combine Bool.and (polyNotB (polyNatLt hB hsum))
      (combine Bool.and hvertex (polyAll2 polyRoutesRaw (StreamScan.polyAppend hE hA) hV hP)))))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he : PolyDecodable Arcs := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable StrongConnectivityAugmentationInstance :=
    polyDecodable_prod hn (polyDecodable_prod he (polyDecodable_prod (polyDecodable_list hl) hn))
  have hc : PolyDecodable Certificate := polyDecodable_prod he (polyDecodable_prod hl
    (polyDecodable_prod hl (polyDecodable_list (polyDecodable_prod hl hl))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (hi _ hx)
    (combine Bool.and (hc _ hw) (polyCheckRaw hx hw))) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size -/

private theorem input_bounds {x : Bits} {n B : ℕ} {E : Arcs} {M : List (List ℕ)}
    (hx : bitDecode x = some (n, E, M, B)) (hm : M.length = n) :
    n ≤ x.length + 1 ∧ n.size ≤ x.length + 1 ∧ B.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, s, rfl, _, hs⟩ := decoded_pair_parts hr
  obtain ⟨m, b, rfl, hM, hb⟩ := decoded_pair_parts hs
  have h₁ := decoded_list_length_le hM
  have h₂ := MinimumEquivalentDigraph.size_decodeNat_le p
  have h₃ := MinimumEquivalentDigraph.size_decodeNat_le b
  rw [Option.some.inj hp] at h₂
  rw [Option.some.inj hb] at h₃
  simp only [List.length_append, length_delimit]
  omega

private theorem pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem certificate_length {x : Bits} {i : StrongConnectivityAugmentationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hc : Accept i c) (hd : c.1.Nodup)
    (hs : ∀ p ∈ c.2.2.2, Short i.1 p.1 ∧ Short i.1 p.2) :
    (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, M, B⟩ := i
  obtain ⟨A, C, V, P⟩ := c
  dsimp only [Accept] at hc
  obtain ⟨hw, ha, hcost, hb, hv, hsort, hp⟩ := hc
  obtain ⟨hn, hsize, hB⟩ := input_bounds hx hw.2.1
  set m := x.length + 1
  have hA : A.length ≤ m * m := by
    have hsub : A.toFinset ⊆ Finset.range m ×ˢ Finset.range m := by
      intro a h
      obtain ⟨hu, hv⟩ := ha a (List.mem_toFinset.mp h)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hu.trans_le hn),
        Finset.mem_range.mpr (hv.trans_le hn)⟩
    simpa only [List.toFinset_card_of_nodup hd, Finset.card_product, Finset.card_range]
      using Finset.card_le_card hsub
  have h₁ : (bitEncode A).length ≤ m * m * (2 * (3 * m + 1) + 1) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le A (3 * m + 1) ?_).trans
      (Nat.mul_le_mul_right _ hA)
    intro a h
    have hu := (Nat.size_le_size (ha a h).1.le).trans hsize
    have hv := (Nat.size_le_size (ha a h).2.le).trans hsize
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have h₂ : (bitEncode C).length ≤ m * m * (2 * m + 1) := by
    have hl : C.length ≤ m * m := by rw [← hcost, List.length_map]; exact hA
    exact (list_nat_encode_length_le C m fun t ht =>
      (Nat.size_le_size ((List.le_sum_of_mem ht).trans hb)).trans hB).trans
      (Nat.mul_le_mul_right _ hl)
  have short (l : List ℕ) (h : Short n l) : (bitEncode l).length ≤ m * (2 * m + 1) :=
    (list_nat_encode_length_le l m fun t ht => (Nat.size_le_size (h.2 t ht).le).trans hsize).trans
      (Nat.mul_le_mul_right _ (h.1.trans hn))
  have h₃ := short V ⟨hv.le, fun v h => (List.pairwise_append.mp hsort).2.2 v h n (by simp)⟩
  have h₄ : (bitEncode P).length ≤ m * (2 * (3 * (m * (2 * m + 1)) + 1) + 1) := by
    have hl : P.length ≤ m := hp.length_eq.symm.trans_le (hv.trans_le hn)
    refine (MinimumEquivalentDigraph.length_encode_list_le P (3 * (m * (2 * m + 1)) + 1)
      ?_).trans (Nat.mul_le_mul_right _ hl)
    rintro ⟨p, q⟩ h
    have h₅ := short p (hs _ h).1
    have h₆ := short q (hs _ h).2
    rw [pair_length]
    omega
  rw [pair_length, pair_length, pair_length]
  unfold m at *
  nlinarith [Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-- **STRONG CONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem strongConnectivityAugmentation_mem_NP :
    strongConnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := StrongConnectivityAugmentationInstance) x with
  | none => simp [strongConnectivityAugmentationDec, hx, verify]
  | some i =>
    simp only [strongConnectivityAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hd, hs⟩ := accept_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using certificate_length hx hc hd hs
      · have h := (checkRaw_iff hx (bitDecode_bitEncode c)).mpr hc
        simp [verify, hx, h]
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        apply accept_sound (c := c)
        simpa [verify, hx, hw, checkRaw_iff hx hw] using h

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation
