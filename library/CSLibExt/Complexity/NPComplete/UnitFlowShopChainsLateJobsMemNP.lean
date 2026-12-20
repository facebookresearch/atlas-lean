/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine unit flow shop with chains and a late-job budget

A certificate gives the start times on each machine in job order and a list of at most `K`
second-machine start times that may miss their deadlines. Distinctness on that machine makes
these times unambiguous job identifiers. The precedence checks also rule out cycles, so the
verifier need not compute a transitive closure. Ranking the occupied start times on both
machines together preserves all strict comparisons and never makes an operation later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job dueDate Arc WellFormed)
open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Input := TwoProcessorUnitFlowShopChainsTardinessInstance
private abbrev Certificate := List ℕ × List ℕ × List ℕ

/-! ### Checking decoded schedules -/

private def Timed (u v : List ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 < v.length ∧ e.2 < u.length ∧ v.getD e.1 0 < u.getD e.2 0

private def Valid (i : Input) (u v late : List ℕ) : Prop :=
  u.Nodup ∧ v.Nodup ∧ late.length ≤ i.2.2 ∧
  (u.length = v.length ∧ ∀ p ∈ u.zip v, p.1 < p.2) ∧
  (i.1.length = v.length ∧ ∀ p ∈ i.1.zip v, p.2 < p.1 ∨ p.2 ∈ late) ∧
  (∀ e ∈ i.2.1, Timed u v e) ∧
  ∀ e ∈ i.2.1, ∀ f ∈ i.2.1, (e.1 = f.1 ↔ e.2 = f.2)

private theorem zip_iff {u v : List ℕ} (h : u.length = v.length) (P : ℕ × ℕ → Prop) :
    (∀ p ∈ u.zip v, P p) ↔ ∀ j < v.length, P (u.getD j 0, v.getD j 0) := by
  constructor
  · intro hall j hj
    have hj' : j < (u.zip v).length := by simp [h, hj]
    have hp := hall _ (List.getElem_mem hj')
    rwa [List.getElem_zip, ← List.getD_eq_getElem u 0 (h.symm ▸ hj),
      ← List.getD_eq_getElem v 0 hj] at hp
  · intro hall p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < v.length := by simpa [h] using hj
    rw [List.getElem_zip, ← List.getD_eq_getElem u 0 (h.symm ▸ hj'),
      ← List.getD_eq_getElem v 0 hj']
    exact hall j hj'

private theorem sound {i : Input} {u v late : List ℕ} (h : Valid i u v late) :
    WellFormed i ∧ UnitFlowShopChainsLateJobsFeasible i := by
  obtain ⟨hu, hv, hk, ⟨huv, hflow⟩, ⟨hdv, hlate⟩, ht, hc⟩ := h
  let σ : Fin 2 → Job i → ℕ := fun m j => (if m = 0 then u else v).getD j.val 0
  have inj (m : Fin 2) : Function.Injective (σ m) := by
    let l := if m = 0 then u else v
    have hl : l.Nodup := by unfold l; split <;> assumption
    have he : i.1.length = l.length := by unfold l; split <;> omega
    intro j k hjk
    change l.getD j.val 0 = l.getD k.val 0 at hjk
    rw [List.getD_eq_getElem _ _ (he ▸ j.isLt), List.getD_eq_getElem _ _ (he ▸ k.isLt)] at hjk
    exact Fin.ext (hl.getElem_inj_iff.mp hjk)
  have flow (j : Job i) : σ 0 j < σ 1 j :=
    (zip_iff huv (fun p => p.1 < p.2)).mp hflow j.val (hdv ▸ j.isLt)
  have prec (j k : Job i) (he : Arc i j k) : σ 1 j < σ 0 k := (ht _ he).2.2
  have path {j k : Job i} (he : Relation.TransGen (Arc i) j k) : σ 0 j < σ 0 k := by
    induction he with
    | single e => exact (flow _).trans (prec _ _ e)
    | tail _ e ih => exact ih.trans ((flow _).trans (prec _ _ e))
  refine ⟨⟨?_, ?_, ?_, fun j e => (lt_irrefl (σ 0 j)) (path e)⟩,
    σ, ⟨fun m => ⟨inj m, fun _ _ hlt => hlt⟩, flow⟩, prec, ?_⟩
  · intro e he
    obtain ⟨ha, hb, -⟩ := ht e he
    omega
  · exact fun e he f hf heq => Prod.ext heq ((hc e he f hf).mp heq)
  · exact fun e he f hf heq => Prod.ext ((hc e he f hf).mpr heq) heq
  · refine le_trans (Finset.card_le_card_of_injOn (σ 1) ?_ (inj 1).injOn)
      (late.toFinset_card_le.trans hk)
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hp : v.getD j.val 0 < i.1.getD j.val 0 ∨ v.getD j.val 0 ∈ late :=
      (zip_iff hdv (fun p => p.2 < p.1 ∨ p.2 ∈ late)).mp hlate j.val (hdv ▸ j.isLt)
    rw [List.getD_eq_get i.1 0 j] at hp
    exact List.mem_toFinset.mpr (hp.resolve_left (not_lt.mpr (Nat.le_of_lt_succ hj')))

/-! ### A short certificate exists -/

private theorem compress {i : Input} (hf : UnitFlowShopChainsLateJobsFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, IsUnitFlowShopSchedule (fun _ => 0) σ ∧
      (∀ a b, Arc i a b → σ 1 a + 1 ≤ σ 0 b) ∧
      (Finset.univ.filter fun j => dueDate i j < σ 1 j + 1).card ≤ i.2.2 ∧
      ∀ m j, σ m j < 2 * i.1.length := by
  obtain ⟨σ, ⟨hm, hf⟩, hp, hk⟩ := hf
  let times := Finset.univ.image (fun p : Fin 2 × Job i => σ p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (m : Fin 2) (j : Job i) : σ m j ∈ times :=
    Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩
  have mono {m n : Fin 2} {j k : Job i} (hlt : σ m j < σ n k) :
      rank (σ m j) < rank (σ n k) := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ h => h.trans hlt), ?_⟩
    intro h
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨mem m j, hlt⟩))).2
  have le (t : ℕ) : rank t ≤ t := by
    exact (Finset.card_le_card (t := Finset.range t)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans (Finset.card_range t).le
  refine ⟨fun m j => rank (σ m j), ⟨fun m => ⟨?_, fun _ _ h => h⟩,
    fun j => mono (hf j)⟩, fun a b h => mono (hp a b h), ?_, ?_⟩
  · intro j k he
    apply (hm m).1
    exact le_antisymm (le_of_not_gt (fun h => (mono h).ne he.symm))
      (le_of_not_gt (fun h => (mono h).ne he))
  · refine le_trans (Finset.card_le_card ?_) hk
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Nat.succ_le_succ (le _))⟩
  · intro m j
    have hb : times.card ≤ 2 * i.1.length := by
      simpa [Job, Fintype.card_prod] using
        (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 2 × Job i => σ p.1 p.2))
    refine lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩) hb
    intro h
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (mem m j))).2

private theorem atTime {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : UnitFlowShopChainsLateJobsFeasible i) :
    ∃ u v late, Valid i u v late ∧ (bitEncode (u, v, late)).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨σ, ⟨hm, hflow⟩, hp, hk, hb⟩ := compress hf
  let u := List.ofFn (σ 0)
  let v := List.ofFn (σ 1)
  let jobs := Finset.univ.filter fun j => dueDate i j < σ 1 j + 1
  let late := jobs.toList.map (σ 1)
  have hu : u.length = i.1.length := List.length_ofFn
  have hv : v.length = i.1.length := List.length_ofFn
  have hl : late.length = jobs.card := by simp [late]
  refine ⟨u, v, late, ⟨List.nodup_ofFn.mpr (hm 0).1, List.nodup_ofFn.mpr (hm 1).1,
    hl.le.trans hk, ⟨hu.trans hv.symm, ?_⟩, ⟨hv.symm, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine (zip_iff (hu.trans hv.symm) (fun p => p.1 < p.2)).mpr ?_
    intro j hj
    let k : Job i := ⟨j, hv ▸ hj⟩
    change u.getD k.val 0 < v.getD k.val 0
    rw [atTime, atTime]
    exact hflow k
  · refine (zip_iff hv.symm (fun p => p.2 < p.1 ∨ p.2 ∈ late)).mpr ?_
    intro j hj
    let k : Job i := ⟨j, hv ▸ hj⟩
    change v.getD k.val 0 < i.1.getD k.val 0 ∨ v.getD k.val 0 ∈ late
    rw [atTime, List.getD_eq_get i.1 0 k]
    refine or_iff_not_imp_left.mpr fun h => List.mem_map.mpr ⟨k, Finset.mem_toList.mpr ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (le_of_not_gt h)⟩
  · intro e he
    obtain ⟨ha, hb⟩ := hw.1 e he
    refine ⟨hv.symm ▸ ha, hu.symm ▸ hb, ?_⟩
    rw [atTime (σ 1) ⟨e.1, ha⟩, atTime (σ 0) ⟨e.2, hb⟩]
    exact hp _ _ he
  · exact fun e he f hf => ⟨fun h => congrArg Prod.snd (hw.2.1 e he f hf h),
      fun h => congrArg Prod.fst (hw.2.2.1 e he f hf h)⟩
  · have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    have hj : jobs.card ≤ i.1.length := by simpa [Job] using jobs.card_le_univ
    have bound (m : Fin 2) := bounded_nat_list_encode_length_le (List.ofFn (σ m))
      (2 * x.length) (by simp; omega) (by
        intro t ht
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
        exact (hb m j).trans_le (by omega))
    have bl := bounded_nat_list_encode_length_le late (2 * x.length) (by omega) (by
      intro t ht
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact (hb 1 j).trans_le (by omega))
    change (delimit (bitEncode u) ++ (delimit (bitEncode v) ++ bitEncode late)).length ≤ _
    rw [List.length_append, List.length_append, length_delimit, length_delimit]
    dsimp only [u, v]
    nlinarith [bound 0, bound 1]

/-! ### The verifier on bit strings -/

-- The multiplicity test compares payloads, not numbers. Restore the implicit high bit of a
-- noncanonical payload before counting, so two encodings of one start time cannot pass.
private def canonicalTimes := StreamScan.blocks [] (fun b => [true, b])
  (fun last => delimit (if last = some false then [true] else []))

private def distinctTimes (xs : List Bool) : Bool :=
  FrameCount.countCheck false (canonicalTimes xs) [true, true]

private def forwardRaw (_c a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

private def dueRaw (late d b : List Bool) : Bool :=
  decide (decodeNat b < decodeNat d) ||
    anyF (fun t s => decide (decodeNat t = decodeNat s)) b late

private def timedRaw (w e : List Bool) : Bool :=
  let u := firstFrame w
  let v := firstFrame (afterFrame w)
  frameLt (firstFrame e) v && frameLt (afterFrame e) u &&
    decide (decodeNat (frameAt (firstFrame e) v) < decodeNat (frameAt (afterFrame e) u))

private def compatibleRaw (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) ==
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f))

private def checkRaw (x w : List Bool) : Bool :=
  let u := firstFrame w
  let v := firstFrame (afterFrame w)
  let late := afterFrame (afterFrame w)
  let edges := firstFrame (afterFrame x)
  distinctTimes u && distinctTimes v && !frameLt (afterFrame (afterFrame x)) late &&
    all2 forwardRaw [] u v && all2 dueRaw late (firstFrame x) v &&
    allF timedRaw w edges && allF (fun es e => allF compatibleRaw e es) edges edges

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

private theorem canonicalTimes_eq {xs : List Bool} {ts : List ℕ} (h : bitDecode xs = some ts) :
    canonicalTimes xs = bitEncode ts := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, encode_decoded_nat_blocks]
  clear h hp
  induction ps with
  | nil => simp [canonicalTimes]
  | cons p ps ih =>
    have norm : Cslib.Complexity.FramedCNF.normalizeNat p =
        p ++ (if p.getLast? = some false then [true] else []) := by
      unfold Cslib.Complexity.FramedCNF.normalizeNat
      split <;> simp
    simp only [canonicalTimes, List.map_cons, List.flatten_cons, StreamScan.blocks_frame,
      List.nil_append, norm, FrameMap.delimit_append] at ih ⊢
    rw [ih]

private theorem distinctTimes_iff {xs : List Bool} {ts : List ℕ} (h : bitDecode xs = some ts) :
    distinctTimes xs = true ↔ ts.Nodup := by
  rw [distinctTimes, canonicalTimes_eq h]
  change FrameCount.countCheck false ((ts.map encodeNat).map delimit).flatten [true, true] =
    true ↔ ts.Nodup
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [← List.nodup_map_iff inj, List.nodup_iff_count_eq_one]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not]
  exact forall_congr' fun t => forall_congr' fun ht => by
    have := List.count_pos_iff.mpr ht
    omega

private theorem timedRaw_iff {w e : List Bool} {u v late : List ℕ} {a : ℕ × ℕ}
    (hw : bitDecode w = some (u, v, late)) (he : bitDecode e = some a) :
    timedRaw w e = true ↔ Timed u v a := by
  obtain ⟨hu, hr⟩ := decode_pair_fields hw
  obtain ⟨hv, -⟩ := decode_pair_fields hr
  obtain ⟨j, k⟩ := a
  obtain ⟨hj, hk⟩ := decode_pair_fields he
  have ej : decodeNat (firstFrame e) = j := Option.some.inj hj
  have ek : decodeNat (afterFrame e) = k := Option.some.inj hk
  subst j k
  simp only [timedRaw, frameLt_decode hv, frameLt_decode hu, Bool.and_eq_true,
    decide_eq_true_eq, Timed, and_assoc]
  refine and_congr_right fun hj' => and_congr_right fun hk' => ?_
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
  have ev : decodeNat (frameAt (firstFrame e) (firstFrame (afterFrame w))) = _ :=
    Option.some.inj (frameAt_decode hv hj')
  have eu : decodeNat (frameAt (afterFrame e) (firstFrame w)) = _ :=
    Option.some.inj (frameAt_decode hu hk')
  rw [ev, eu]

private theorem compatibleRaw_iff {e f : List Bool} {a b : ℕ × ℕ}
    (he : bitDecode e = some a) (hf : bitDecode f = some b) :
    compatibleRaw e f = true ↔ (a.1 = b.1 ↔ a.2 = b.2) := by
  obtain ⟨j, k⟩ := a
  obtain ⟨r, s⟩ := b
  obtain ⟨hj, hk⟩ := decode_pair_fields he
  obtain ⟨hr, hs⟩ := decode_pair_fields hf
  rw [compatibleRaw, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
    (Option.some.inj hj : decodeNat (firstFrame e) = j),
    (Option.some.inj hk : decodeNat (afterFrame e) = k),
    (Option.some.inj hr : decodeNat (firstFrame f) = r),
    (Option.some.inj hs : decodeNat (afterFrame f) = s)]

private theorem edges_iff {w edges : List Bool} {u v late : List ℕ} {es : List (ℕ × ℕ)}
    (hw : bitDecode w = some (u, v, late)) (he : bitDecode edges = some es) :
    (allF timedRaw w edges && allF (fun r e => allF compatibleRaw e r) edges edges) = true ↔
      (∀ e ∈ es, Timed u v e) ∧ ∀ e ∈ es, ∀ f ∈ es, (e.1 = f.1 ↔ e.2 = f.2) := by
  classical
  let Q (a b : ℕ × ℕ) := decide (a.1 = b.1 ↔ a.2 = b.2)
  have ht (e a) (ha : bitDecode e = some a) : timedRaw w e = decide (Timed u v a) := by
    rw [Bool.eq_iff_iff, timedRaw_iff hw ha, decide_eq_true_eq]
  have hc (e a) (ha : bitDecode e = some a) : allF compatibleRaw e edges = es.all (Q a) := by
    apply allF_decode he
    intro f b hb
    unfold Q
    rw [Bool.eq_iff_iff, compatibleRaw_iff ha hb, decide_eq_true_eq]
  rw [allF_decode he ht, allF_decode he (P := fun r e => allF compatibleRaw e r)
    (Q := fun a => es.all (Q a)) hc]
  simp only [Bool.and_eq_true, List.all_eq_true, Q, decide_eq_true_eq]

private theorem dueRaw_eq {lb d b : List Bool} {late : List ℕ} {D B : ℕ}
    (hl : bitDecode lb = some late) (hd : bitDecode d = some D) (hb : bitDecode b = some B) :
    dueRaw lb d b = decide (B < D ∨ B ∈ late) := by
  rw [dueRaw, anyF_decode hl (Q := fun s => decide (B = s)) (by
    intro p s hs
    rw [(Option.some.inj hb : decodeNat b = B), (Option.some.inj hs : decodeNat p = s)]),
    (Option.some.inj hb : decodeNat b = B), (Option.some.inj hd : decodeNat d = D)]
  rw [Bool.eq_iff_iff]
  simp

private theorem verify_iff {x w : List Bool} {i : Input} {u v late : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (u, v, late)) :
    verify (x, w) = true ↔ Valid i u v late := by
  obtain ⟨ds, es, k⟩ := i
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hu, hr'⟩ := decode_pair_fields hw
  obtain ⟨hv, hl⟩ := decode_pair_fields hr'
  have hf (a b : List Bool) (j k : ℕ) (hj : bitDecode a = some j) (hk : bitDecode b = some k) :
      forwardRaw [] a b = decide (j < k) := by
    rw [forwardRaw, (Option.some.inj hj : decodeNat a = j), (Option.some.inj hk : decodeNat b = k)]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw]
  rw [Bool.and_assoc, Bool.and_eq_true, edges_iff hw he]
  rw [all2_decode hu hv hf, all2_decode hd hv (fun d b D B hD hB => dueRaw_eq hl hD hB),
    frameLt_decode hl, (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = k)]
  simp only [Valid, Bool.and_eq_true, distinctTimes_iff hu, distinctTimes_iff hv,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.all_eq_true, decide_eq_true_eq,
    and_assoc]

/-! ### Polynomial running time and NP membership -/

private theorem polyRaw {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have distinct {f : List Bool → List Bool} (h : IsPolyTime f) :
      IsPolyTime fun s => distinctTimes (f s) :=
    (StreamScan.polyPair (h.comp (show IsPolyTime canonicalTimes from StreamScan.polyBlocks _ _ _))
      (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have forward : IsPolyTime fun s => forwardRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt (A.comp F) (A.comp A)
  have due : IsPolyTime fun s => dueRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatLt (A.comp A) (A.comp F))
      (polyAnyF (P := fun t s => decide (decodeNat t = decodeNat s)) (polyNatEq F A) (A.comp A) F)
  have timed : IsPolyTime fun s => timedRaw (firstFrame s) (afterFrame s) := by
    have u := F.comp F
    have v := (F.comp A).comp F
    exact combine Bool.and
      (combine Bool.and (polyFrameLt (A.comp F) v) (polyFrameLt (A.comp A) u))
      (polyNatLt (polyFrameAt (A.comp F) v) (polyFrameAt (A.comp A) u))
  have compat : IsPolyTime fun s => compatibleRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b => a == b) (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  have edges := (hx.comp A).comp F
  have u := hw.comp F
  have v := (hw.comp A).comp F
  have late := (hw.comp A).comp A
  have times := combine Bool.and (distinct u) (distinct v)
  have budget := combine Bool.and times (polyNotB (polyFrameLt ((hx.comp A).comp A) late))
  have flow := combine Bool.and budget (polyAll2 forward (polyConst []) u v)
  have deadlines := combine Bool.and flow (polyAll2 due late (hx.comp F) v)
  exact combine Bool.and (combine Bool.and deadlines (polyAllF timed hw edges))
    (polyAllF (P := fun es e => allF compatibleRaw e es) (polyAllF compat A F) edges edges)

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have left := polyFirstFrame.comp unpack
  have right := polyAfterFrame.comp unpack
  have times := polyDecodable_list polyDecodable_nat
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have input : PolyDecodable Input :=
    polyDecodable_prod times (polyDecodable_prod edges polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod times (polyDecodable_prod times times)
  have test := combine Bool.and (combine Bool.and (input _ left) (cert _ right))
    (polyRaw left right)
  refine polyFromRaw test ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **FLOW SHOP `F2|p_ij=1;chains|∑ U_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopChainsLateJobs_mem_NP :
    unitFlowShopChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [unitFlowShopChainsLateJobsDec, verify, hx]
  | some i =>
    simp only [unitFlowShopChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨u, v, late, h, hlen⟩ := complete hx hwf hf
      exact ⟨bitEncode (u, v, late), by simpa using hlen,
        (verify_iff hx (bitDecode_bitEncode _)).mpr h⟩
    · rintro ⟨w, -, hw⟩
      cases h : bitDecode (α := Certificate) w with
      | none => simp [verify, h] at hw
      | some c => exact sound ((verify_iff hx h).mp hw)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
